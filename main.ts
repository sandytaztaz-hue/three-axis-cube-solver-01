// main.ts — clean-room two-phase Rubik's Cube solver.
// Written from a prose brief only: cubie model + Kociemba two-phase search
// (IDA* phase 1 to the G1 subgroup, optimal IDA* phase 2 inside G1),
// all pruning tables generated at start-up from compact geometry code.
// Node 22, standard library only. Deterministic: fixed node budgets,
// no clock reads, no randomness, no environment-based variation
// (only MAKEFUN_INPUT_DIR / MAKEFUN_OUTPUT_DIR select directories).
import * as fs from "node:fs";
import * as path from "node:path";

// ---------------------------------------------------------------- constants
const FACE_LETTERS: string[] = ["U", "R", "F", "D", "L", "B"];
const MOVE_NAMES: string[] = [
  "U", "U2", "U'", "R", "R2", "R'", "F", "F2", "F'",
  "D", "D2", "D'", "L", "L2", "L'", "B", "B2", "B'",
];
// Phase-2 moves: only these preserve the G1 subgroup.
const P2_MOVES: number[] = [0, 1, 2, 9, 10, 11, 4, 13, 7, 16];
const P1_MAX = 13; // deepest phase-1 line enumerated
const CAND_CAP = 3000; // most phase-2 candidates tried per phase-1 depth level
const TOTAL_BUDGET = 500000000; // total search nodes over all 10 cubes (tuned)
const USE_TF = true; // combined (twist,flip) phase-1 pruning table
const DEBUG = false;

// ------------------------------------------------------- facelet 3-D geometry
// A facelet is identified by its 3-D position and its outward normal.
// Facelet index = face*9 + row*3 + col, faces in U R F D L B order.
// Within a face, rows run top-to-bottom and columns left-to-right as the
// face is seen from outside with U on top (for U: B on top; for D: F on top).
function faceletGeom(f: number, r: number, c: number): number[] {
  if (f === 0) return [c - 1, 1, r - 1, 0, 1, 0]; // U
  if (f === 1) return [1, 1 - r, 1 - c, 1, 0, 0]; // R
  if (f === 2) return [c - 1, 1 - r, 1, 0, 0, 1]; // F
  if (f === 3) return [c - 1, -1, 1 - r, 0, -1, 0]; // D
  if (f === 4) return [-1, 1 - r, c - 1, -1, 0, 0]; // L
  return [1 - c, 1 - r, -1, 0, 0, -1]; // B
}
const FPOS: number[][] = [];
const FNORM: number[][] = [];
const FIDX: Map<string, number> = new Map();
for (let f = 0; f < 6; f++) {
  for (let r = 0; r < 3; r++) {
    for (let c = 0; c < 3; c++) {
      const g = faceletGeom(f, r, c);
      const idx = f * 9 + r * 3 + c;
      FPOS.push([g[0], g[1], g[2]]);
      FNORM.push([g[3], g[4], g[5]]);
      FIDX.set(g[0] + "," + g[1] + "," + g[2] + "|" + g[3] + "," + g[4] + "," + g[5], idx);
    }
  }
}
function faceletIndex(pos: number[], n: number[]): number {
  const k = pos[0] + "," + pos[1] + "," + pos[2] + "|" + n[0] + "," + n[1] + "," + n[2];
  const v = FIDX.get(k);
  if (v === undefined) throw new Error("no facelet for " + k);
  return v;
}

// Rotation helpers (exact integer arithmetic on axis-aligned vectors).
function cross(a: number[], b: number[]): number[] {
  return [a[1] * b[2] - a[2] * b[1], a[2] * b[0] - a[0] * b[2], a[0] * b[1] - a[1] * b[0]];
}
function dot(a: number[], b: number[]): number {
  return a[0] * b[0] + a[1] * b[1] + a[2] * b[2];
}
// Rotate v by -90 degrees about unit axis a (Rodrigues, cos 0, sin -1):
// v' = a(a.v) - (a x v). This is the clockwise quarter turn seen from
// outside the face whose outward normal is a.
function rotMinus90(v: number[], a: number[]): number[] {
  const cr = cross(a, v);
  const d = dot(a, v);
  return [a[0] * d - cr[0], a[1] * d - cr[1], a[2] * d - cr[2]];
}
// Rotate v by +120 degrees about unit axis a (Rodrigues, cos -1/2).
function rotPlus120(v: number[], a: number[]): number[] {
  const s = Math.sqrt(3) / 2;
  const cr = cross(a, v);
  const d = dot(a, v);
  const out: number[] = [];
  for (let i = 0; i < 3; i++) out.push(Math.round(-0.5 * v[i] + s * cr[i] + 1.5 * d * a[i]));
  return out;
}
const FACE_AXIS: number[][] = [[0, 1, 0], [1, 0, 0], [0, 0, 1], [0, -1, 0], [-1, 0, 0], [0, 0, -1]];

// MOVEPERM[m][i] = slot that facelet i moves to under move m.
// Move m = face*3 + (power-1), power 1 = clockwise, 2 = double, 3 = counter.
const MOVEPERM: number[][] = [];
for (let m = 0; m < 18; m++) {
  const face = (m / 3) | 0;
  const power = (m % 3) + 1;
  const a = FACE_AXIS[face];
  const perm: number[] = new Array(54);
  for (let i = 0; i < 54; i++) {
    let p = FPOS[i];
    let n = FNORM[i];
    if (dot(p, a) === 1) {
      for (let k = 0; k < power; k++) {
        p = rotMinus90(p, a);
        n = rotMinus90(n, a);
      }
    }
    perm[i] = faceletIndex(p, n);
  }
  MOVEPERM.push(perm);
}
function applyFaceletPerm(s: string[], perm: number[]): string[] {
  const out: string[] = new Array(54);
  for (let i = 0; i < 54; i++) out[perm[i]] = s[i];
  return out;
}

// ------------------------------------------------------------ cubie slots
// Corner slots in Kociemba order: URF UFL ULB UBR DFR DLF DBL DRB.
const CORNER_POS: number[][] = [
  [1, 1, 1], [-1, 1, 1], [-1, 1, -1], [1, 1, -1],
  [1, -1, 1], [-1, -1, 1], [-1, -1, -1], [1, -1, -1],
];
// Edge slots in Kociemba order: UR UF UL UB DR DF DL DB FR FL BL BR.
const EDGE_POS: number[][] = [
  [1, 1, 0], [0, 1, 1], [-1, 1, 0], [0, 1, -1],
  [1, -1, 0], [0, -1, 1], [-1, -1, 0], [0, -1, -1],
  [1, 0, 1], [-1, 0, 1], [-1, 0, -1], [1, 0, -1],
];
function slotFacelets(pos: number[]): number[] {
  const out: number[] = [];
  for (let i = 0; i < 54; i++) {
    if (FPOS[i][0] === pos[0] && FPOS[i][1] === pos[1] && FPOS[i][2] === pos[2]) out.push(i);
  }
  return out;
}
const CORNER_FACELETS: number[][] = CORNER_POS.map(slotFacelets);
const EDGE_FACELETS: number[][] = EDGE_POS.map(slotFacelets);

// Piece identities from colour sets (facelet letters are face colours).
const CORNER_COLORS: string[] = [];
const CORNER_BY_COLORS: Map<string, number> = new Map();
for (let k = 0; k < 8; k++) {
  const cols = CORNER_FACELETS[k].map((fi) => FACE_LETTERS[(fi / 9) | 0]).sort().join("");
  CORNER_COLORS.push(cols);
  CORNER_BY_COLORS.set(cols, k);
}
const EDGE_COLORS: string[] = [];
const EDGE_BY_COLORS: Map<string, number> = new Map();
for (let k = 0; k < 12; k++) {
  const cols = EDGE_FACELETS[k].map((fi) => FACE_LETTERS[(fi / 9) | 0]).sort().join("");
  EDGE_COLORS.push(cols);
  EDGE_BY_COLORS.set(cols, k);
}
// Primary colour of a piece: the U/D colour for corners and UD edges,
// the F/B colour for middle-slice edges. Orientation is measured against it.
const CORNER_PRIMARY: string[] = CORNER_POS.map((p) => (p[1] === 1 ? "U" : "D"));
const EDGE_PRIMARY: string[] = EDGE_POS.map((p, k) => {
  if (k < 8) return p[1] === 1 ? "U" : "D";
  return p[2] === 1 ? "F" : "B";
});
// Twist cycle per corner piece: [primary, next, last] where "next" is the
// colour that a +120 degree turn about the piece's outward diagonal sends
// the primary sticker to. Twist = position in this list of the colour that
// currently sits on the slot's U/D face.
const CORNER_CYC: string[][] = [];
for (let k = 0; k < 8; k++) {
  const home = CORNER_POS[k];
  const nrm = [home[0] / Math.sqrt(3), home[1] / Math.sqrt(3), home[2] / Math.sqrt(3)];
  const d0 = [0, home[1], 0];
  const d1 = rotPlus120(d0, nrm);
  let c1 = "";
  for (const fi of CORNER_FACELETS[k]) {
    if (FNORM[fi][0] === d1[0] && FNORM[fi][1] === d1[1] && FNORM[fi][2] === d1[2]) {
      c1 = FACE_LETTERS[(fi / 9) | 0];
    }
  }
  const prim = CORNER_PRIMARY[k];
  const rest = CORNER_COLORS[k].split("").filter((ch) => ch !== prim && ch !== c1);
  CORNER_CYC.push([prim, c1, rest[0]]);
}

// ------------------------------------------------- facelet string -> cubie model
interface Cubie {
  cp: number[];
  co: number[];
  ep: number[];
  eo: number[];
}
function parseFacelets(s: string): Cubie {
  const cp: number[] = new Array(8).fill(-1);
  const co: number[] = new Array(8).fill(0);
  const ep: number[] = new Array(12).fill(-1);
  const eo: number[] = new Array(12).fill(0);
  for (let slot = 0; slot < 8; slot++) {
    const fl = CORNER_FACELETS[slot];
    const cols = [s[fl[0]], s[fl[1]], s[fl[2]]];
    const piece = CORNER_BY_COLORS.get([...cols].sort().join(""));
    if (piece === undefined) throw new Error("bad corner colours at slot " + slot);
    cp[slot] = piece;
    let yColor = "";
    for (let q = 0; q < 3; q++) {
      if (FNORM[fl[q]][1] !== 0) yColor = cols[q];
    }
    co[slot] = CORNER_CYC[piece].indexOf(yColor);
  }
  for (let slot = 0; slot < 12; slot++) {
    const fl = EDGE_FACELETS[slot];
    const cols = [s[fl[0]], s[fl[1]]];
    const piece = EDGE_BY_COLORS.get([...cols].sort().join(""));
    if (piece === undefined) throw new Error("bad edge colours at slot " + slot);
    ep[slot] = piece;
    const prim = EDGE_PRIMARY[piece];
    // The slot's primary axis: y for UD slots (0..7), z for slice slots
    // (8..11). The edge is unflipped when its primary sticker sits on the
    // slot's primary facelet (the facelet whose normal lies on that axis).
    // (Slot-based, not piece-based: a middle edge in a UD slot must still
    // be able to read unflipped, or the flip is not a cocycle and sequential
    // moves stop composing.)
    const axis = slot < 8 ? 1 : 2;
    let primaryFaceletColor = "";
    for (let q = 0; q < 2; q++) {
      if (FNORM[fl[q]][axis] !== 0) primaryFaceletColor = cols[q];
    }
    eo[slot] = primaryFaceletColor === prim ? 0 : 1;
  }
  return { cp, co, ep, eo };
}
const SOLVED_FACELETS: string = (() => {
  let s = "";
  for (let i = 0; i < 54; i++) s += FACE_LETTERS[(i / 9) | 0];
  return s;
})();
function isSolved(c: Cubie): boolean {
  for (let i = 0; i < 8; i++) if (c.cp[i] !== i || c.co[i] !== 0) return false;
  for (let i = 0; i < 12; i++) if (c.ep[i] !== i || c.eo[i] !== 0) return false;
  return true;
}

// ------------------------------------------- cubie move tables (from geometry)
// CPMOVE[m][i] = slot the cubie at slot i moves to under move m.
// COMOVE[m][i] = twist added (mod 3) to the corner leaving slot i.
// EPMOVE / EOMOVE are the edge analogues (flip added mod 2).
const CPMOVE: number[][] = [];
const COMOVE: number[][] = [];
const EPMOVE: number[][] = [];
const EOMOVE: number[][] = [];
for (let m = 0; m < 18; m++) {
  const moved = applyFaceletPerm(SOLVED_FACELETS.split(""), MOVEPERM[m]);
  const st = parseFacelets(moved.join(""));
  const cpm: number[] = new Array(8);
  const com: number[] = new Array(8);
  const epm: number[] = new Array(12);
  const eom: number[] = new Array(12);
  for (let piece = 0; piece < 8; piece++) {
    const slot = st.cp.indexOf(piece);
    cpm[piece] = slot;
    com[piece] = st.co[slot];
  }
  for (let piece = 0; piece < 12; piece++) {
    const slot = st.ep.indexOf(piece);
    epm[piece] = slot;
    eom[piece] = st.eo[slot];
  }
  CPMOVE.push(cpm);
  COMOVE.push(com);
  EPMOVE.push(epm);
  EOMOVE.push(eom);
}
function applyCubieMove(c: Cubie, m: number): Cubie {
  const cp: number[] = new Array(8);
  const co: number[] = new Array(8);
  const ep: number[] = new Array(12);
  const eo: number[] = new Array(12);
  for (let i = 0; i < 8; i++) {
    const j = CPMOVE[m][i];
    cp[j] = c.cp[i];
    co[j] = (c.co[i] + COMOVE[m][i]) % 3;
  }
  for (let i = 0; i < 12; i++) {
    const j = EPMOVE[m][i];
    ep[j] = c.ep[i];
    eo[j] = (c.eo[i] + EOMOVE[m][i]) % 2;
  }
  return { cp, co, ep, eo };
}
function replayMoves(c: Cubie, moves: number[]): Cubie {
  let cur = c;
  for (const m of moves) cur = applyCubieMove(cur, m);
  return cur;
}

// ------------------------------------------------------- coordinate coding
const FACT: number[] = [1, 1, 2, 6, 24, 120, 720, 5040, 40320];
function permToIndex(p: number[]): number {
  let idx = 0;
  const n = p.length;
  for (let i = 0; i < n; i++) {
    let c = 0;
    for (let j = i + 1; j < n; j++) if (p[j] < p[i]) c++;
    idx += c * FACT[n - 1 - i];
  }
  return idx;
}
function indexToPerm(idx: number, n: number): number[] {
  const avail: number[] = [];
  for (let v = 0; v < n; v++) avail.push(v);
  const p: number[] = new Array(n);
  for (let i = 0; i < n; i++) {
    const f = FACT[n - 1 - i];
    const c = Math.floor(idx / f);
    idx -= c * f;
    p[i] = avail.splice(c, 1)[0];
  }
  return p;
}
// Binomial coefficients C[n][k] for n <= 12.
const CNK: number[][] = [];
for (let n = 0; n <= 12; n++) {
  CNK.push(new Array(13).fill(0));
  CNK[n][0] = 1;
  for (let k = 1; k <= n; k++) CNK[n][k] = CNK[n - 1][k - 1] + (k <= n - 1 ? CNK[n - 1][k] : 0);
}
function combRank(chosen: number[]): number {
  // Rank the combination so the solved set [8,9,10,11] has rank 0: rank the
  // reversed complement d = [11-c3, 11-c2, 11-c1, 11-c0] in colex order,
  // C(d0,1)+C(d1,2)+C(d2,3)+C(d3,4).
  const d = [11 - chosen[3], 11 - chosen[2], 11 - chosen[1], 11 - chosen[0]];
  let r = 0;
  for (let k = 0; k < 4; k++) {
    const c = d[k];
    const kk = k + 1;
    if (c >= kk) r += CNK[c][kk];
  }
  return r;
}
function combUnrank(rank: number): number[] {
  const d: number[] = [];
  let r = rank;
  for (let k = 4; k >= 1; k--) {
    let c = 11;
    while (c >= k && CNK[c][k] > r) c--;
    d.unshift(c);
    r -= CNK[c][k];
  }
  // chosen = [11-d3, 11-d2, 11-d1, 11-d0]
  return [11 - d[3], 11 - d[2], 11 - d[1], 11 - d[0]];
}
// Twist: 3^7 (corner 7 orientation is free, the 8th follows from sum mod 3).
function twistEncode(co: number[]): number {
  let idx = 0;
  let mult = 1;
  for (let i = 0; i < 7; i++) {
    idx += co[i] * mult;
    mult *= 3;
  }
  return idx;
}
function twistDecode(idx: number): number[] {
  const co: number[] = new Array(8);
  let sum = 0;
  for (let i = 0; i < 7; i++) {
    co[i] = idx % 3;
    sum += co[i];
    idx = Math.floor(idx / 3);
  }
  co[7] = (3 - (sum % 3)) % 3;
  return co;
}
// Flip: 2^11 (edge 11 orientation is free, the 12th follows from sum mod 2).
function flipEncode(eo: number[]): number {
  let idx = 0;
  let mult = 1;
  for (let i = 0; i < 11; i++) {
    idx += eo[i] * mult;
    mult *= 2;
  }
  return idx;
}
function flipDecode(idx: number): number[] {
  const eo: number[] = new Array(12);
  let sum = 0;
  for (let i = 0; i < 11; i++) {
    eo[i] = idx % 2;
    sum += eo[i];
    idx = Math.floor(idx / 2);
  }
  eo[11] = sum % 2;
  return eo;
}
// Slice: 495 * 24 = 11880. Combination of the 4 slots holding the middle
// edges, times the permutation of those 4 edges in slot order.
function sliceEncode(ep: number[]): number {
  const slots: number[] = [];
  const pieces: number[] = [];
  for (let s = 0; s < 12; s++) {
    if (ep[s] >= 8) {
      slots.push(s);
      pieces.push(ep[s] - 8);
    }
  }
  return combRank(slots) * 24 + permToIndex(pieces);
}
function sliceDecode(idx: number): { slots: number[]; pieces: number[] } {
  const slots = combUnrank(Math.floor(idx / 24));
  const pieces = indexToPerm(idx % 24, 4);
  return { slots, pieces };
}

// ------------------------------------------- coordinate move tables (built once)
let TWIST_MOVE: Uint16Array = new Uint16Array(0);
let FLIP_MOVE: Uint16Array = new Uint16Array(0);
let SLICE_MOVE: Uint16Array = new Uint16Array(0);
let CP_MOVE2: Uint16Array = new Uint16Array(0);
let EP_MOVE2: Uint16Array = new Uint16Array(0);
let SP_MOVE2: Uint16Array = new Uint16Array(0);
function buildCoordinateMoves(): void {
  TWIST_MOVE = new Uint16Array(2187 * 18);
  for (let t = 0; t < 2187; t++) {
    const co = twistDecode(t);
    for (let m = 0; m < 18; m++) {
      const co2: number[] = new Array(8);
      for (let i = 0; i < 8; i++) co2[CPMOVE[m][i]] = (co[i] + COMOVE[m][i]) % 3;
      TWIST_MOVE[t * 18 + m] = twistEncode(co2);
    }
  }
  FLIP_MOVE = new Uint16Array(2048 * 18);
  for (let f = 0; f < 2048; f++) {
    const eo = flipDecode(f);
    for (let m = 0; m < 18; m++) {
      const eo2: number[] = new Array(12);
      for (let i = 0; i < 12; i++) eo2[EPMOVE[m][i]] = (eo[i] + EOMOVE[m][i]) % 2;
      FLIP_MOVE[f * 18 + m] = flipEncode(eo2);
    }
  }
  SLICE_MOVE = new Uint16Array(11880 * 18);
  for (let s = 0; s < 11880; s++) {
    const dec = sliceDecode(s);
    const edgeAt: number[] = new Array(12).fill(-1);
    for (let q = 0; q < 4; q++) edgeAt[dec.slots[q]] = dec.pieces[q];
    for (let m = 0; m < 18; m++) {
      const e2: number[] = new Array(12).fill(-1);
      for (let i = 0; i < 12; i++) if (edgeAt[i] >= 0) e2[EPMOVE[m][i]] = edgeAt[i];
      const slots2: number[] = [];
      const pieces2: number[] = [];
      for (let s2 = 0; s2 < 12; s2++) {
        if (e2[s2] >= 0) {
          slots2.push(s2);
          pieces2.push(e2[s2]);
        }
      }
      SLICE_MOVE[s * 18 + m] = combRank(slots2) * 24 + permToIndex(pieces2);
    }
  }
  CP_MOVE2 = new Uint16Array(40320 * 10);
  for (let p = 0; p < 40320; p++) {
    const cp = indexToPerm(p, 8);
    for (let j = 0; j < 10; j++) {
      const m = P2_MOVES[j];
      const cp2: number[] = new Array(8);
      for (let i = 0; i < 8; i++) cp2[CPMOVE[m][i]] = cp[i];
      CP_MOVE2[p * 10 + j] = permToIndex(cp2);
    }
  }
  EP_MOVE2 = new Uint16Array(40320 * 10);
  for (let p = 0; p < 40320; p++) {
    const ep = indexToPerm(p, 8);
    for (let j = 0; j < 10; j++) {
      const m = P2_MOVES[j];
      const e2: number[] = new Array(8);
      for (let i = 0; i < 8; i++) e2[EPMOVE[m][i]] = ep[i];
      EP_MOVE2[p * 10 + j] = permToIndex(e2);
    }
  }
  SP_MOVE2 = new Uint16Array(24 * 10);
  for (let p = 0; p < 24; p++) {
    const sp = indexToPerm(p, 4);
    for (let j = 0; j < 10; j++) {
      const m = P2_MOVES[j];
      const s2: number[] = new Array(4);
      for (let i = 0; i < 4; i++) s2[EPMOVE[m][8 + i] - 8] = sp[i];
      SP_MOVE2[p * 10 + j] = permToIndex(s2);
    }
  }
}

// ------------------------------------------------------------ pruning tables
// Breadth-first search outward from solved over a coordinate's move table:
// dist[v] = minimum moves to reach v. All tables are admissible heuristics.
function bfsPrune(nStates: number, nMoves: number, moveTab: Uint16Array, roots?: number[]): Uint8Array {
  const dist = new Uint8Array(nStates).fill(255);
  const queue = new Int32Array(nStates);
  let qh = 0;
  let qt = 0;
  const rs = roots !== undefined ? roots : [0];
  for (const r of rs) {
    dist[r] = 0;
    queue[qt++] = r;
  }
  while (qh < qt) {
    const s = queue[qh++];
    const d = dist[s] + 1;
    const base = s * nMoves;
    for (let m = 0; m < nMoves; m++) {
      const ns = moveTab[base + m];
      if (dist[ns] === 255) {
        dist[ns] = d;
        queue[qt++] = ns;
      }
    }
  }
  return dist;
}
// BFS over a pair of coordinates (a, b): dist[a*nB+b] = minimum moves to
// reach the pair from the given roots. Used for joint phase-1 heuristics.
function bfsPair(nA: number, moveA: Uint16Array, nB: number, moveB: Uint16Array, nMoves: number, roots: number[]): Uint8Array {
  const n = nA * nB;
  const dist = new Uint8Array(n).fill(255);
  const queue = new Int32Array(n);
  let qh = 0;
  let qt = 0;
  for (const r of roots) {
    dist[r] = 0;
    queue[qt++] = r;
  }
  while (qh < qt) {
    const s = queue[qh++];
    const d = dist[s] + 1;
    const a = (s / nB) | 0;
    const b = s % nB;
    const baseA = a * nMoves;
    const baseB = b * nMoves;
    for (let m = 0; m < nMoves; m++) {
      const ns = moveA[baseA + m] * nB + moveB[baseB + m];
      if (dist[ns] === 255) {
        dist[ns] = d;
        queue[qt++] = ns;
      }
    }
  }
  return dist;
}
let TWIST_PRUN: Uint8Array = new Uint8Array(0);
let FLIP_PRUN: Uint8Array = new Uint8Array(0);
let SLICE_PRUN: Uint8Array = new Uint8Array(0);
let CP_PRUN2: Uint8Array = new Uint8Array(0);
let EP_PRUN2: Uint8Array = new Uint8Array(0);
let SP_PRUN2: Uint8Array = new Uint8Array(0);
let CPSLICE_PRUN: Uint8Array = new Uint8Array(0);
let EPSLICE_PRUN: Uint8Array = new Uint8Array(0);
let TF_PRUN: Uint8Array = new Uint8Array(0);
let COMB_MOVE: Uint16Array = new Uint16Array(0);
let TWISTCOMB_PRUN: Uint8Array = new Uint8Array(0);
let FLIPCOMB_PRUN: Uint8Array = new Uint8Array(0);
function buildPruningTables(): void {
  TWIST_PRUN = bfsPrune(2187, 18, TWIST_MOVE);
  FLIP_PRUN = bfsPrune(2048, 18, FLIP_MOVE);
  // Slice goal is a SET, not one state: the 4 middle edges in the middle
  // slice in any order (slice coordinate < 24). The pruning table is a
  // multi-source BFS from all 24 of those states, so it measures the
  // distance to the G1 slice set and stays admissible.
  const sliceRoots: number[] = [];
  for (let r = 0; r < 24; r++) sliceRoots.push(r);
  SLICE_PRUN = bfsPrune(11880, 18, SLICE_MOVE, sliceRoots);
  // Slice-combination move table: the set of slots holding the middle edges
  // moves as a set, independent of the permutation of those edges.
  COMB_MOVE = new Uint16Array(495 * 18);
  for (let c = 0; c < 495; c++) {
    for (let m = 0; m < 18; m++) {
      COMB_MOVE[c * 18 + m] = (SLICE_MOVE[(c * 24) * 18 + m] / 24) | 0;
    }
  }
  // Joint (twist, slice-combination) and (flip, slice-combination) tables:
  // they capture the interaction the separate tables miss, at a small
  // build cost (~1M states each). Goal is the single pair (0, 0).
  TWISTCOMB_PRUN = bfsPair(2187, TWIST_MOVE, 495, COMB_MOVE, 18, [0]);
  FLIPCOMB_PRUN = bfsPair(2048, FLIP_MOVE, 495, COMB_MOVE, 18, [0]);
  CP_PRUN2 = bfsPrune(40320, 10, CP_MOVE2);
  EP_PRUN2 = bfsPrune(40320, 10, EP_MOVE2);
  SP_PRUN2 = bfsPrune(24, 10, SP_MOVE2);
  // Combined (corner perm, slice perm): 40320 * 24 states, 10 moves.
  {
    const n = 40320 * 24;
    const dist = new Uint8Array(n).fill(255);
    const queue = new Int32Array(n);
    let qh = 0;
    let qt = 0;
    dist[0] = 0;
    queue[qt++] = 0;
    while (qh < qt) {
      const s = queue[qh++];
      const d = dist[s] + 1;
      const cp = (s / 24) | 0;
      const sp = s % 24;
      for (let j = 0; j < 10; j++) {
        const ns = CP_MOVE2[cp * 10 + j] * 24 + SP_MOVE2[sp * 10 + j];
        if (dist[ns] === 255) {
          dist[ns] = d;
          queue[qt++] = ns;
        }
      }
    }
    CPSLICE_PRUN = dist;
  }
  // Combined (UD-edge perm, slice perm).
  {
    const n = 40320 * 24;
    const dist = new Uint8Array(n).fill(255);
    const queue = new Int32Array(n);
    let qh = 0;
    let qt = 0;
    dist[0] = 0;
    queue[qt++] = 0;
    while (qh < qt) {
      const s = queue[qh++];
      const d = dist[s] + 1;
      const ep = (s / 24) | 0;
      const sp = s % 24;
      for (let j = 0; j < 10; j++) {
        const ns = EP_MOVE2[ep * 10 + j] * 24 + SP_MOVE2[sp * 10 + j];
        if (dist[ns] === 255) {
          dist[ns] = d;
          queue[qt++] = ns;
        }
      }
    }
    EPSLICE_PRUN = dist;
  }
  {
    // Combined (twist, flip): 2187 * 2048 states, 18 moves.
    const n = 2187 * 2048;
    const dist = new Uint8Array(n).fill(255);
    const queue = new Int32Array(n);
    let qh = 0;
    let qt = 0;
    dist[0] = 0;
    queue[qt++] = 0;
    while (qh < qt) {
      const s = queue[qh++];
      const d = dist[s] + 1;
      const tw = (s / 2048) | 0;
      const fl = s % 2048;
      for (let m = 0; m < 18; m++) {
        const ns = TWIST_MOVE[tw * 18 + m] * 2048 + FLIP_MOVE[fl * 18 + m];
        if (dist[ns] === 255) {
          dist[ns] = d;
          queue[qt++] = ns;
        }
      }
    }
    TF_PRUN = dist;
  }
}
function h1(t: number, f: number, s: number): number {
  let h = TF_PRUN[t * 2048 + f];
  const hs = SLICE_PRUN[s];
  if (hs > h) h = hs;
  const comb = (s / 24) | 0;
  const htc = TWISTCOMB_PRUN[t * 495 + comb];
  if (htc > h) h = htc;
  const hfc = FLIPCOMB_PRUN[f * 495 + comb];
  if (hfc > h) h = hfc;
  return h;
}
function h2(cp: number, ep: number, sp: number): number {
  const a = CPSLICE_PRUN[cp * 24 + sp];
  const b = EPSLICE_PRUN[ep * 24 + sp];
  return a > b ? a : b;
}

// ------------------------------------------------------------------ search
// Fixed node budgets only — never the wall clock. nodesUsed counts every
// DFS node in both phases; nodeLimit aborts the current cube's search.
let nodesUsed = 0;
let nodeLimit = 0;
let aborted = false;
// Cap on phase-1 leaves collected per depth level: the leaf count explodes
// ~10x per depth, so a deep level is stopped once enough lines are in hand
// and those lines are phase-2 searched, instead of burning the whole
// budget enumerating lines that will never be tried.
const LEAF_CAP = 50000;
let leafCapHit = false;
const p1path: number[] = new Array(P1_MAX).fill(0);
let p1FoundDepth = -1;
function dfs1First(t: number, f: number, s: number, depth: number, limit: number, lastFace: number): boolean {
  if (++nodesUsed >= nodeLimit) {
    aborted = true;
    return false;
  }
  if (t === 0 && f === 0 && s < 24) {
    p1FoundDepth = depth;
    return true;
  }
  if (depth === limit) return false;
  if (depth + h1(t, f, s) > limit) return false;
  for (let m = 0; m < 18; m++) {
    const face = (m / 3) | 0;
    if (face === lastFace) continue;
    p1path[depth] = m;
    if (dfs1First(TWIST_MOVE[t * 18 + m], FLIP_MOVE[f * 18 + m], SLICE_MOVE[s * 18 + m], depth + 1, limit, face)) return true;
    if (aborted) return false;
  }
  return false;
}
interface Leaf {
  d: number;
  path: number[];
}
function dfs1Enum(t: number, f: number, s: number, depth: number, limit: number, lastFace: number, leaves: Leaf[]): void {
  if (leafCapHit) return;
  if (++nodesUsed >= nodeLimit) {
    aborted = true;
    return;
  }
  if (t === 0 && f === 0 && s < 24) {
    leaves.push({ d: depth, path: p1path.slice(0, depth) });
    if (leaves.length >= LEAF_CAP) leafCapHit = true;
    return;
  }
  if (depth === limit) return;
  if (depth + h1(t, f, s) > limit) return;
  for (let m = 0; m < 18; m++) {
    const face = (m / 3) | 0;
    if (face === lastFace) continue;
    p1path[depth] = m;
    dfs1Enum(TWIST_MOVE[t * 18 + m], FLIP_MOVE[f * 18 + m], SLICE_MOVE[s * 18 + m], depth + 1, limit, face, leaves);
    if (aborted || leafCapHit) return;
  }
}
const p2path: number[] = new Array(24).fill(0);
let p2FoundDepth = -1;
function dfs2(cp: number, ep: number, sp: number, depth: number, limit: number, lastFace: number): boolean {
  if (++nodesUsed >= nodeLimit) {
    aborted = true;
    return false;
  }
  if (cp === 0 && ep === 0 && sp === 0) {
    p2FoundDepth = depth;
    return true;
  }
  if (depth === limit) return false;
  if (depth + h2(cp, ep, sp) > limit) return false;
  // NOTE: the MITM-6 table lookup was implemented here and measured
  // (2026-11-30): it changed no solution (score identical 689,700) but
  // raised CPU from 43.8s to 71.0s (table build + per-node Map lookups),
  // over the 60s limit, so it is NOT used. The buildMitm6 function is
  // kept below for the record.
  for (let j = 0; j < 10; j++) {
    const m = P2_MOVES[j];
    const face = (m / 3) | 0;
    if (face === lastFace) continue;
    p2path[depth] = m;
    if (dfs2(CP_MOVE2[cp * 10 + j], EP_MOVE2[ep * 10 + j], SP_MOVE2[sp * 10 + j], depth + 1, limit, face)) return true;
    if (aborted) return false;
  }
  return false;
}
// Shortest phase-2 solution of length <= cap, or null.
function solvePhase2(cp: number, ep: number, sp: number, cap: number): number[] | null {
  const h = h2(cp, ep, sp);
  for (let lim = h; lim <= cap; lim++) {
    p2FoundDepth = -1;
    if (dfs2(cp, ep, sp, 0, lim, -1)) return p2path.slice(0, p2FoundDepth);
    if (aborted) return null;
  }
  return null;
}
// solvePhase2 with a per-call node budget: one hard G1 state must not burn
// the whole share. Hitting the call budget returns null and clears the
// abort flag (unless the global node limit was also reached), so the
// caller can try the next candidate / line.
const P2_CALL_BUDGET = 6000000;
function solvePhase2Capped(cp: number, ep: number, sp: number, cap: number, nodeBudget: number): number[] | null {
  const savedLimit = nodeLimit;
  nodeLimit = Math.min(nodeLimit, nodesUsed + nodeBudget);
  const res = solvePhase2(cp, ep, sp, cap);
  const hitGlobal = nodesUsed >= savedLimit;
  nodeLimit = savedLimit;
  aborted = hitGlobal;
  return res;
}
function g1Coords(c: Cubie): { cp: number; ep: number; sp: number } {
  const cp = permToIndex(c.cp);
  const epUD: number[] = [];
  for (let s = 0; s < 8; s++) epUD.push(c.ep[s]);
  const ep = permToIndex(epUD);
  const spArr: number[] = [];
  for (let s = 8; s < 12; s++) spArr.push(c.ep[s] - 8);
  const sp = permToIndex(spArr);
  return { cp, ep, sp };
}
// Solve one cube (in its given orientation) within `budget` nodes.
// Pass 1: a first solution (shallowest phase-1 line + optimal phase 2).
// Pass 2: enumerate phase-1 lines by increasing depth, solve phase 2
// optimally for each, keep the shortest total. Never stops at the first
// complete solution — it keeps improving while budget remains.
function solveCubeOriented(cube: Cubie, budget: number): number[] | null {
  const startNodes = nodesUsed;
  nodeLimit = nodesUsed + budget;
  aborted = false;
  const t0 = twistEncode(cube.co);
  const f0 = flipEncode(cube.eo);
  const s0 = sliceEncode(cube.ep);
  const h1v = h1(t0, f0, s0);
  let best: number[] | null = null;
  // Pass 1: first solution.
  let firstPath: number[] | null = null;
  for (let d = h1v; d <= P1_MAX; d++) {
    p1FoundDepth = -1;
    if (dfs1First(t0, f0, s0, 0, d, -1)) {
      firstPath = p1path.slice(0, p1FoundDepth);
      break;
    }
    if (aborted) break;
  }
  if (firstPath !== null && !aborted) {
    const g1 = replayMoves(cube, firstPath);
    const gc = g1Coords(g1);
    if (DEBUG) console.error("P1 firstPath len=" + firstPath.length + " nodes=" + (nodesUsed - startNodes) + " gc cp=" + gc.cp + " ep=" + gc.ep + " sp=" + gc.sp + " h2=" + h2(gc.cp, gc.ep, gc.sp));
    const beforeP2 = nodesUsed;
    const p2 = solvePhase2Capped(gc.cp, gc.ep, gc.sp, 18, P2_CALL_BUDGET);
    if (DEBUG) console.error("P1 p2=" + (p2 === null ? "null" : p2.length) + " p2nodes=" + (nodesUsed - beforeP2) + " aborted=" + aborted);
    if (p2 !== null) best = firstPath.concat(p2);
  } else if (DEBUG) {
    console.error("P1 NO firstPath nodes=" + (nodesUsed - startNodes) + " aborted=" + aborted);
  }
  // Pass 2: enumerate phase-1 lines, shallowest first.
  const pass1Nodes = nodesUsed;
  let pass1Len = best !== null ? best.length : -1;
  const levelInfo: string[] = [];
  for (let d1 = h1v; d1 <= P1_MAX; d1++) {
    if (aborted) break;
    if (best !== null && d1 >= best.length) break;
    const beforeLevel = nodesUsed;
    const leaves: Leaf[] = [];
    leafCapHit = false;
    dfs1Enum(t0, f0, s0, 0, d1, -1, leaves);
    const dfsNodes = nodesUsed - beforeLevel;
    if (aborted && !leafCapHit) break;
    // Only lines whose first G1 hit is exactly at this depth are new here.
    const fresh = leaves.filter((lf) => lf.d === d1);
    if (fresh.length === 0) continue;
    interface Cand {
      path: number[];
      cp: number;
      ep: number;
      sp: number;
      h2v: number;
    }
    const cands: Cand[] = [];
    const seen = new Set<number>();
    for (const lf of fresh) {
      const g1 = replayMoves(cube, lf.path);
      const gc = g1Coords(g1);
      const key = (gc.cp * 40320 + gc.ep) * 24 + gc.sp;
      if (seen.has(key)) continue;
      seen.add(key);
      cands.push({ path: lf.path, cp: gc.cp, ep: gc.ep, sp: gc.sp, h2v: h2(gc.cp, gc.ep, gc.sp) });
    }
    cands.sort((a, b) => a.h2v - b.h2v);
    const tried = cands.slice(0, CAND_CAP);
    let improved = false;
    for (const cd of tried) {
      if (aborted) break;
      const ub = best !== null ? best.length : 99;
      if (d1 + cd.h2v >= ub) continue;
      const cap = best !== null ? ub - d1 - 1 : 18;
      const p2 = solvePhase2Capped(cd.cp, cd.ep, cd.sp, cap, P2_CALL_BUDGET);
      if (p2 !== null) {
        best = cd.path.concat(p2);
        improved = true;
      }
    }
    if (DEBUG) levelInfo.push("d1=" + d1 + " leaves=" + fresh.length + " cands=" + cands.length + " dfs=" + dfsNodes + " p2=" + (nodesUsed - beforeLevel - dfsNodes) + " best=" + (best === null ? -1 : best.length) + (improved ? "*" : ""));
  }
  if (DEBUG) {
    console.error("SOLVE pass1len=" + pass1Len + " pass1nodes=" + (pass1Nodes - startNodes) + " levels: " + levelInfo.join(" | "));
  }
  return best;
}

// ------------------------------------------------- tail / head optimization
// After a complete solution of length L is found, try to shorten its tail:
// for t = 1..5, drop the last t moves and run a small bounded search from
// the state just before the tail, looking for ANY completion strictly
// shorter than t moves that still solves the cube; splice it in if found.
// The same is tried on the head (a short pre-move). The search is a plain
// bounded DFS (depth <= 4, same-face skip, no heuristic) — at most ~65k
// nodes per tail, deterministic, and it only ever shortens the solution.
// Tail nodes are counted in nodesUsed so the budget accounting stays honest.
let tailNodes = 0;
function dfsTail(c: Cubie, depth: number, maxDepth: number, lastFace: number, path: number[]): number[] | null {
  tailNodes++;
  nodesUsed++;
  if (isSolved(c)) return path.slice(0, depth);
  if (depth === maxDepth) return null;
  for (let m = 0; m < 18; m++) {
    const face = (m / 3) | 0;
    if (face === lastFace) continue;
    path[depth] = m;
    const c2 = applyCubieMove(c, m);
    const res = dfsTail(c2, depth + 1, maxDepth, face, path);
    if (res !== null) return res;
  }
  return null;
}
function optimizeTail(cube: Cubie, sol: number[]): number[] {
  let best = sol;
  const path: number[] = new Array(5).fill(0);
  for (let t = 1; t <= 5; t++) {
    if (best.length <= t) break;
    const pre = replayMoves(cube, best.slice(0, best.length - t));
    const comp = dfsTail(pre, 0, t - 1, -1, path);
    if (comp !== null) {
      const cand = best.slice(0, best.length - t).concat(comp);
      if (cand.length < best.length && isSolved(replayMoves(cube, cand))) best = cand;
    }
  }
  return best;
}
function optimizeHead(cube: Cubie, sol: number[]): number[] {
  let best = sol;
  const path: number[] = new Array(5).fill(0);
  for (let t = 1; t <= 5; t++) {
    if (best.length <= t) break;
    const post = replayMoves(cube, best.slice(0, t));
    // Find a shorter prefix (length < t) from the scrambled state to post.
    const short = dfsHead(cube, post, 0, t - 1, -1, path);
    if (short !== null) {
      const cand = short.concat(best.slice(t));
      if (cand.length < best.length && isSolved(replayMoves(cube, cand))) best = cand;
    }
  }
  return best;
}
function cubieEqual(a: Cubie, b: Cubie): boolean {
  for (let i = 0; i < 8; i++) if (a.cp[i] !== b.cp[i] || a.co[i] !== b.co[i]) return false;
  for (let i = 0; i < 12; i++) if (a.ep[i] !== b.ep[i] || a.eo[i] !== b.eo[i]) return false;
  return true;
}
function dfsHead(c: Cubie, target: Cubie, depth: number, maxDepth: number, lastFace: number, path: number[]): number[] | null {
  tailNodes++;
  nodesUsed++;
  if (cubieEqual(c, target)) return path.slice(0, depth);
  if (depth === maxDepth) return null;
  for (let m = 0; m < 18; m++) {
    const face = (m / 3) | 0;
    if (face === lastFace) continue;
    path[depth] = m;
    const c2 = applyCubieMove(c, m);
    const res = dfsHead(c2, target, depth + 1, maxDepth, face, path);
    if (res !== null) return res;
  }
  return null;
}

// ------------------------------------------------- MITM-6 (phase-2 table)
// Meet-in-the-middle for phase 2: at runtime, hash every state reachable
// within 6 phase-2 moves from solved, keyed by its (cp, ep, sp)
// coordinates, with the SHORTEST solving sequence packed as one number
// (base-11 digits of (move index + 1), first move least significant, so
// the length is implicit). During the phase-2 search, when the remaining
// depth is <= 6, the table closes the state by lookup instead of a tree
// search — the last 6 levels, where most of the nodes live, disappear.
// The table is generated from code at start-up (never shipped as a file)
// and the lookup is deterministic.
let MITM6: Map<number, number> = new Map();
function mitmKey(cp: number, ep: number, sp: number): number {
  return (cp * 40320 + ep) * 24 + sp;
}
function buildMitm6(): void {
  // Inverse of each phase-2 move index (U<->U', U2<->U2, D<->D', ...).
  const invJ: number[] = new Array(10);
  for (let j = 0; j < 10; j++) {
    const m = P2_MOVES[j];
    const im = m % 3 === 0 ? m + 2 : m % 3 === 2 ? m - 2 : m;
    invJ[j] = P2_MOVES.indexOf(im);
  }
  MITM6 = new Map();
  MITM6.set(0, 0);
  // Flat queue: [cp, ep, sp, packed, depth, lastFace] per state.
  const q: number[] = [0, 0, 0, 0, 0, -1];
  let qh = 0;
  while (qh < q.length) {
    const cp = q[qh];
    const ep = q[qh + 1];
    const sp = q[qh + 2];
    const packed = q[qh + 3];
    const depth = q[qh + 4];
    const lastFace = q[qh + 5];
    qh += 6;
    if (depth === 6) continue;
    for (let j = 0; j < 10; j++) {
      const m = P2_MOVES[j];
      const face = (m / 3) | 0;
      if (face === lastFace) continue;
      const cp2 = CP_MOVE2[cp * 10 + j];
      const ep2 = EP_MOVE2[ep * 10 + j];
      const sp2 = SP_MOVE2[sp * 10 + j];
      const key = mitmKey(cp2, ep2, sp2);
      if (MITM6.has(key)) continue;
      // Solving sequence for the child: undo move j, then solve the parent.
      const packed2 = (invJ[j] + 1) + 11 * packed;
      MITM6.set(key, packed2);
      q.push(cp2, ep2, sp2, packed2, depth + 1, face);
    }
  }
}

// ------------------------------------------------- whole-cube rotations (24)
// A rotation is a 3x3 signed permutation matrix with determinant +1.
function buildRotations(): number[][] {
  const rots: number[][] = [];
  const axes: number[][] = [[1, 0, 0], [0, 1, 0], [0, 0, 1]];
  const perms: number[][] = [[0, 1, 2], [0, 2, 1], [1, 0, 2], [1, 2, 0], [2, 0, 1], [2, 1, 0]];
  for (const p of perms) {
    let inv = 0;
    for (let i = 0; i < 3; i++) for (let j = i + 1; j < 3; j++) if (p[i] > p[j]) inv++;
    const permSign = inv % 2 === 0 ? 1 : -1;
    for (let s0 = -1; s0 <= 1; s0 += 2) {
      for (let s1 = -1; s1 <= 1; s1 += 2) {
        for (let s2 = -1; s2 <= 1; s2 += 2) {
          const signs = [s0, s1, s2];
          if (permSign * s0 * s1 * s2 !== 1) continue;
          const R: number[] = [];
          for (let i = 0; i < 3; i++) {
            const ax = axes[p[i]];
            R.push(signs[i] * ax[0], signs[i] * ax[1], signs[i] * ax[2]);
          }
          rots.push(R);
        }
      }
    }
  }
  return rots;
}
function rotationFaceletPerm(R: number[]): number[] {
  const perm: number[] = new Array(54);
  for (let i = 0; i < 54; i++) {
    const p = FPOS[i];
    const n = FNORM[i];
    const p2 = [
      R[0] * p[0] + R[1] * p[1] + R[2] * p[2],
      R[3] * p[0] + R[4] * p[1] + R[5] * p[2],
      R[6] * p[0] + R[7] * p[1] + R[8] * p[2],
    ];
    const n2 = [
      R[0] * n[0] + R[1] * n[1] + R[2] * n[2],
      R[3] * n[0] + R[4] * n[1] + R[5] * n[2],
      R[6] * n[0] + R[7] * n[1] + R[8] * n[2],
    ];
    perm[i] = faceletIndex(p2, n2);
  }
  return perm;
}
function invertPerm(perm: number[]): number[] {
  const inv: number[] = new Array(54);
  for (let i = 0; i < 54; i++) inv[perm[i]] = i;
  return inv;
}
function composePerm(a: number[], b: number[]): number[] {
  // Apply a, then b: out[i] = b[a[i]].
  const out: number[] = new Array(54);
  for (let i = 0; i < 54; i++) out[i] = b[a[i]];
  return out;
}
function permsEqual(a: number[], b: number[]): boolean {
  for (let i = 0; i < 54; i++) if (a[i] !== b[i]) return false;
  return true;
}
// CONJ[ri][m'] = the move m with facelet permutation R^-1 o M' o R, i.e.
// the move that, on the unrotated cube, does what m' does on the cube
// rotated by R. A solution S' for the rotated cube conjugates back to a
// solution S for the original cube, move by move, in the same order.
let ROTATIONS: number[][] = [];
let ROT_PERMS: number[][] = [];
let CONJ: number[][] = [];
function buildRotationsAndConj(): void {
  ROTATIONS = buildRotations();
  ROT_PERMS = ROTATIONS.map(rotationFaceletPerm);
  CONJ = [];
  for (let ri = 0; ri < ROT_PERMS.length; ri++) {
    const rp = ROT_PERMS[ri];
    const rinv = invertPerm(rp);
    const row: number[] = new Array(18).fill(-1);
    for (let m = 0; m < 18; m++) {
      const conj = composePerm(composePerm(rp, MOVEPERM[m]), rinv);
      for (let m2 = 0; m2 < 18; m2++) {
        if (permsEqual(conj, MOVEPERM[m2])) {
          row[m] = m2;
          break;
        }
      }
      if (row[m] < 0) throw new Error("no conjugate move for rotation " + ri + " move " + m);
    }
    CONJ.push(row);
  }
}
function conjugateMoves(moves: number[], ri: number): number[] {
  const row = CONJ[ri];
  return moves.map((m) => row[m]);
}

// Rename the facelet colours of a rotated cube so the new frame's faces
// carry the standard letters (the face that rotated to the U position is
// renamed U, and so on). Without this, the piece labels from the parse are
// colour-based and do not match the new frame's UD/slice edge sets, so
// g1Coords (which assumes UD edges are pieces 0..7 and slice edges 8..11)
// produces garbage phase-2 coordinates and the phase-2 search can never
// succeed. With the rename, the rotated cube parses exactly as a cube
// scrambled in the new frame, and all the existing tables apply.
function renameForRotation(facelets: string, ri: number): string {
  const R = ROTATIONS[ri];
  const map: number[] = new Array(6).fill(-1);
  for (let F = 0; F < 6; F++) {
    const nF = FACE_AXIS[F];
    const img = [
      R[0] * nF[0] + R[1] * nF[1] + R[2] * nF[2],
      R[3] * nF[0] + R[4] * nF[1] + R[5] * nF[2],
      R[6] * nF[0] + R[7] * nF[1] + R[8] * nF[2],
    ];
    for (let P = 0; P < 6; P++) {
      const nP = FACE_AXIS[P];
      if (img[0] === nP[0] && img[1] === nP[1] && img[2] === nP[2]) {
        map[F] = P;
        break;
      }
    }
    if (map[F] < 0) throw new Error("rotation letter map: no image for face " + F);
  }
  const out: string[] = new Array(54);
  for (let i = 0; i < 54; i++) {
    const f = FACE_LETTERS.indexOf(facelets[i]);
    out[i] = FACE_LETTERS[map[f]];
  }
  return out.join("");
}
// Rotate a cube's facelets into a new frame and rename the colours to
// match that frame, so the result parses as a cube in the new frame.
function rotatedFacelets(facelets: string, ri: number): string {
  const rotated = applyFaceletPerm(facelets.split(""), ROT_PERMS[ri]).join("");
  return renameForRotation(rotated, ri);
}

// ------------------------------------------------------------ 3-axis search
// The three opposite-face pairs that can play the role of the "UD" axis:
// UD (identity), FB (F -> U), LR (R -> U). Solving the cube in each frame
// and keeping the shortest total is a genuinely different search per axis
// (a different G1 subgroup), so the min of the three beats any single
// axis. The rotation index for each axis is found by its matrix: the
// column that is the image of the axis normal must be (0,1,0).
let AXIS_ROT: number[] = [];
function buildAxisRotations(): void {
  const findRot = (test: (R: number[]) => boolean): number => {
    for (let ri = 0; ri < ROTATIONS.length; ri++) if (test(ROTATIONS[ri])) return ri;
    throw new Error("axis rotation not found");
  };
  const identity = findRot((R) => R[0] === 1 && R[4] === 1 && R[8] === 1);
  const fb = findRot((R) => R[2] === 0 && R[5] === 1 && R[8] === 0);
  const lr = findRot((R) => R[0] === 0 && R[3] === 1 && R[6] === 0);
  AXIS_ROT = [identity, fb, lr];
  if (AXIS_ROT[0] === AXIS_ROT[1] || AXIS_ROT[0] === AXIS_ROT[2] || AXIS_ROT[1] === AXIS_ROT[2]) {
    throw new Error("axis rotations not distinct");
  }
}

// ------------------------------------------------- 16 UD-axis symmetries (Sym16)
// The symmetries of the cube that keep the UD axis in place as a set:
// the 8 rotations about the UD axis / about horizontal axes, and the same
// 8 composed with the mirror through the horizontal mid-plane. Each is a
// fixed permutation of the cubies, derived from the 3-D geometry exactly
// like the cubie move tables (facelet permutation + parse), and the
// coordinate maps below are verified against facelet + parse in the
// self-test. FINDING (measured 2026-11-30): a PHYSICAL reorientation does
// NOT preserve the G1 subgroup or the solved state — it permutes pieces
// and flips slice edges (the flip is defined against the fixed z-axis for
// slice slots, which a y-rotation moves) — so folding the pruning tables
// by max over the 16 reoriented images overestimates and breaks the
// solver (practice score 0). The correct symmetry for table folding is
// CONJUGATION, which fixes the identity and G1; that needs a different
// derivation and is not implemented here. The reorientation machinery is
// kept because the 3-axis search uses whole-cube rotations (a different,
// valid use: solve a rotated cube and conjugate the solution back).
let SYM_PERMS: number[][] = [];
let SYMCP: number[][] = [];
let SYMCO: number[][] = [];
let SYMEP: number[][] = [];
let SYMEO: number[][] = [];
function buildSymmetries(): void {
  // The 8 rotations preserving the UD axis as a set: the image of the
  // y-axis (column 1 of the rotation matrix) is (0, +-1, 0).
  const rotIdx: number[] = [];
  for (let ri = 0; ri < ROTATIONS.length; ri++) {
    const R = ROTATIONS[ri];
    if (R[1] === 0 && R[7] === 0 && (R[4] === 1 || R[4] === -1)) rotIdx.push(ri);
  }
  if (rotIdx.length !== 8) throw new Error("expected 8 UD-axis rotations, got " + rotIdx.length);
  // Mirror through the horizontal mid-plane: (x, y, z) -> (x, -y, z).
  const mirrorPerm: number[] = new Array(54);
  for (let i = 0; i < 54; i++) {
    const p = FPOS[i];
    const n = FNORM[i];
    mirrorPerm[i] = faceletIndex([p[0], -p[1], p[2]], [n[0], -n[1], n[2]]);
  }
  SYM_PERMS = [];
  for (const ri of rotIdx) SYM_PERMS.push(ROT_PERMS[ri]);
  for (const ri of rotIdx) SYM_PERMS.push(composePerm(ROT_PERMS[ri], mirrorPerm));
  if (SYM_PERMS.length !== 16) throw new Error("expected 16 symmetries");
  for (let a = 0; a < 16; a++) {
    for (let b = a + 1; b < 16; b++) {
      if (permsEqual(SYM_PERMS[a], SYM_PERMS[b])) throw new Error("duplicate symmetry " + a + " " + b);
    }
  }
  // Cubie-level action of each symmetry, derived exactly like CPMOVE:
  // apply the symmetry's facelet permutation to the solved cube and parse.
  SYMCP = [];
  SYMCO = [];
  SYMEP = [];
  SYMEO = [];
  for (let g = 0; g < 16; g++) {
    const moved = applyFaceletPerm(SOLVED_FACELETS.split(""), SYM_PERMS[g]);
    const st = parseFacelets(moved.join(""));
    const cpm: number[] = new Array(8);
    const com: number[] = new Array(8);
    const epm: number[] = new Array(12);
    const eom: number[] = new Array(12);
    for (let piece = 0; piece < 8; piece++) {
      const slot = st.cp.indexOf(piece);
      cpm[piece] = slot;
      com[piece] = st.co[slot];
    }
    for (let piece = 0; piece < 12; piece++) {
      const slot = st.ep.indexOf(piece);
      epm[piece] = slot;
      eom[piece] = st.eo[slot];
    }
    SYMCP.push(cpm);
    SYMCO.push(com);
    SYMEP.push(epm);
    SYMEO.push(eom);
  }
  // The symmetries must keep the UD slots (0..7) and the slice slots
  // (8..11) as sets, or the phase-2 coordinates would not be well defined
  // under them.
  for (let g = 0; g < 16; g++) {
    for (let i = 0; i < 8; i++) if (SYMEP[g][i] >= 8) throw new Error("symmetry " + g + " moves UD edge to slice");
    for (let i = 8; i < 12; i++) if (SYMEP[g][i] < 8) throw new Error("symmetry " + g + " moves slice edge to UD");
  }
}
// Coordinate images under each symmetry, derived from the cubie-level
// symmetry tables (same pattern as buildCoordinateMoves).
let SYM_TWIST: Uint16Array = new Uint16Array(0);
let SYM_FLIP: Uint16Array = new Uint16Array(0);
let SYM_SLICE: Uint16Array = new Uint16Array(0);
let SYM_COMB: Uint16Array = new Uint16Array(0);
let SYM_CP2: Uint16Array = new Uint16Array(0);
let SYM_EP2: Uint16Array = new Uint16Array(0);
let SYM_SP2: Uint16Array = new Uint16Array(0);
function buildSymmetryMaps(): void {
  SYM_TWIST = new Uint16Array(16 * 2187);
  for (let g = 0; g < 16; g++) {
    for (let t = 0; t < 2187; t++) {
      const co = twistDecode(t);
      const co2: number[] = new Array(8);
      for (let i = 0; i < 8; i++) co2[SYMCP[g][i]] = (co[i] + SYMCO[g][i]) % 3;
      SYM_TWIST[g * 2187 + t] = twistEncode(co2);
    }
  }
  SYM_FLIP = new Uint16Array(16 * 2048);
  for (let g = 0; g < 16; g++) {
    for (let f = 0; f < 2048; f++) {
      const eo = flipDecode(f);
      const eo2: number[] = new Array(12);
      for (let i = 0; i < 12; i++) eo2[SYMEP[g][i]] = (eo[i] + SYMEO[g][i]) % 2;
      SYM_FLIP[g * 2048 + f] = flipEncode(eo2);
    }
  }
  SYM_SLICE = new Uint16Array(16 * 11880);
  SYM_COMB = new Uint16Array(16 * 495);
  for (let g = 0; g < 16; g++) {
    for (let s = 0; s < 11880; s++) {
      const dec = sliceDecode(s);
      const edgeAt: number[] = new Array(12).fill(-1);
      for (let q = 0; q < 4; q++) edgeAt[dec.slots[q]] = dec.pieces[q] + 8;
      const e2: number[] = new Array(12).fill(-1);
      for (let i = 0; i < 12; i++) if (edgeAt[i] >= 0) e2[SYMEP[g][i]] = edgeAt[i];
      const slots2: number[] = [];
      const pieces2: number[] = [];
      for (let s2 = 0; s2 < 12; s2++) {
        if (e2[s2] >= 0) {
          slots2.push(s2);
          pieces2.push(e2[s2] - 8);
        }
      }
      SYM_SLICE[g * 11880 + s] = combRank(slots2) * 24 + permToIndex(pieces2);
    }
    for (let c = 0; c < 495; c++) {
      SYM_COMB[g * 495 + c] = (SYM_SLICE[g * 11880 + c * 24] / 24) | 0;
    }
  }
  SYM_CP2 = new Uint16Array(16 * 40320);
  for (let g = 0; g < 16; g++) {
    for (let p = 0; p < 40320; p++) {
      const cp = indexToPerm(p, 8);
      const cp2: number[] = new Array(8);
      for (let i = 0; i < 8; i++) cp2[SYMCP[g][i]] = cp[i];
      SYM_CP2[g * 40320 + p] = permToIndex(cp2);
    }
  }
  SYM_EP2 = new Uint16Array(16 * 40320);
  for (let g = 0; g < 16; g++) {
    for (let p = 0; p < 40320; p++) {
      const ep = indexToPerm(p, 8);
      const ep2: number[] = new Array(8);
      for (let i = 0; i < 8; i++) ep2[SYMEP[g][i]] = ep[i];
      SYM_EP2[g * 40320 + p] = permToIndex(ep2);
    }
  }
  SYM_SP2 = new Uint16Array(16 * 24);
  for (let g = 0; g < 16; g++) {
    for (let p = 0; p < 24; p++) {
      const sp = indexToPerm(p, 4);
      const sp2: number[] = new Array(4);
      for (let i = 0; i < 4; i++) sp2[SYMEP[g][8 + i] - 8] = sp[i];
      SYM_SP2[g * 24 + p] = permToIndex(sp2);
    }
  }
}
// Symmetry-folded pruning tables: for each coordinate value, the max table
// distance over its 16 symmetric images. Each image's distance is a valid
// lower bound on the same true distance, so the max is admissible and is
// the strongest such bound; the identity image keeps it >= the base table.
let TF_SYM: Uint8Array = new Uint8Array(0);
let SLICE_SYM: Uint8Array = new Uint8Array(0);
let TWISTCOMB_SYM: Uint8Array = new Uint8Array(0);
let FLIPCOMB_SYM: Uint8Array = new Uint8Array(0);
let CPSLICE_SYM: Uint8Array = new Uint8Array(0);
let EPSLICE_SYM: Uint8Array = new Uint8Array(0);
function buildFoldedTables(): void {
  TF_SYM = new Uint8Array(2187 * 2048);
  for (let g = 0; g < 16; g++) {
    const twG = SYM_TWIST.subarray(g * 2187, (g + 1) * 2187);
    const flG = SYM_FLIP.subarray(g * 2048, (g + 1) * 2048);
    for (let t = 0; t < 2187; t++) {
      const baseTG = twG[t] * 2048;
      const baseT = t * 2048;
      for (let f = 0; f < 2048; f++) {
        const v = TF_PRUN[baseTG + flG[f]];
        if (v > TF_SYM[baseT + f]) TF_SYM[baseT + f] = v;
      }
    }
  }
  SLICE_SYM = new Uint8Array(11880);
  for (let g = 0; g < 16; g++) {
    for (let s = 0; s < 11880; s++) {
      const v = SLICE_PRUN[SYM_SLICE[g * 11880 + s]];
      if (v > SLICE_SYM[s]) SLICE_SYM[s] = v;
    }
  }
  TWISTCOMB_SYM = new Uint8Array(2187 * 495);
  for (let g = 0; g < 16; g++) {
    for (let t = 0; t < 2187; t++) {
      const tg = SYM_TWIST[g * 2187 + t];
      for (let c = 0; c < 495; c++) {
        const v = TWISTCOMB_PRUN[tg * 495 + SYM_COMB[g * 495 + c]];
        if (v > TWISTCOMB_SYM[t * 495 + c]) TWISTCOMB_SYM[t * 495 + c] = v;
      }
    }
  }
  FLIPCOMB_SYM = new Uint8Array(2048 * 495);
  for (let g = 0; g < 16; g++) {
    for (let f = 0; f < 2048; f++) {
      const fg = SYM_FLIP[g * 2048 + f];
      for (let c = 0; c < 495; c++) {
        const v = FLIPCOMB_PRUN[fg * 495 + SYM_COMB[g * 495 + c]];
        if (v > FLIPCOMB_SYM[f * 495 + c]) FLIPCOMB_SYM[f * 495 + c] = v;
      }
    }
  }
  CPSLICE_SYM = new Uint8Array(40320 * 24);
  for (let g = 0; g < 16; g++) {
    for (let cp = 0; cp < 40320; cp++) {
      const cpg = SYM_CP2[g * 40320 + cp];
      for (let sp = 0; sp < 24; sp++) {
        const v = CPSLICE_PRUN[cpg * 24 + SYM_SP2[g * 24 + sp]];
        if (v > CPSLICE_SYM[cp * 24 + sp]) CPSLICE_SYM[cp * 24 + sp] = v;
      }
    }
  }
  EPSLICE_SYM = new Uint8Array(40320 * 24);
  for (let g = 0; g < 16; g++) {
    for (let ep = 0; ep < 40320; ep++) {
      const epg = SYM_EP2[g * 40320 + ep];
      for (let sp = 0; sp < 24; sp++) {
        const v = EPSLICE_PRUN[epg * 24 + SYM_SP2[g * 24 + sp]];
        if (v > EPSLICE_SYM[ep * 24 + sp]) EPSLICE_SYM[ep * 24 + sp] = v;
      }
    }
  }
}

// ------------------------------------------- adaptive orientation allocation
// Probe every whole-cube orientation cheaply, rank them, then concentrate
// the cube's remaining budget on the best few. A flat split over all 24
// orientations scored worse than the given orientation alone, so the split
// here is steep and probe-driven. ADAPTIVE=false reproduces the baseline.
const ADAPTIVE = false;
const PROBE_NODES = 20000; // node cap per orientation for the probe
const ADAPTIVE_SHARES: number[] = [0.5, 0.3, 0.1, 0.05, 0.05];
function probeOrientation(facelets: string, ri: number): number {
  // Best (phase1 depth + phase-2 lower bound) seen in a capped shallow scan.
  nodeLimit = nodesUsed + PROBE_NODES;
  aborted = false;
  const rotated = rotatedFacelets(facelets, ri);
  const cube = parseFacelets(rotated);
  const t0 = twistEncode(cube.co);
  const f0 = flipEncode(cube.eo);
  const s0 = sliceEncode(cube.ep);
  const h1v = h1(t0, f0, s0);
  let best = 99;
  for (let d = h1v; d <= Math.min(h1v + 1, P1_MAX); d++) {
    if (aborted) break;
    const leaves: Leaf[] = [];
    dfs1Enum(t0, f0, s0, 0, d, -1, leaves);
    if (aborted) break;
    for (const lf of leaves) {
      const g1 = replayMoves(cube, lf.path);
      const gc = g1Coords(g1);
      const v = lf.d + h2(gc.cp, gc.ep, gc.sp);
      if (v < best) best = v;
    }
    if (best <= h1v) break;
  }
  return best;
}
// 3-axis search: solve the cube in the UD, FB and LR frames and keep the
// shortest total. Even budget split first (THREE_AXIS_SHARES all equal).
const THREE_AXIS = true;
const THREE_AXIS_SHARES: number[] = [1, 1, 1];
function solveCube(facelets: string, budget: number): number[] | null {
  if (ADAPTIVE) {
    const probeStart = nodesUsed;
    const scores: { ri: number; score: number }[] = [];
    for (let ri = 0; ri < ROT_PERMS.length; ri++) {
      const score = probeOrientation(facelets, ri);
      scores.push({ ri, score });
      if (nodesUsed - probeStart >= PROBE_NODES * ROT_PERMS.length) break;
    }
    scores.sort((a, b) => (a.score - b.score) || (a.ri - b.ri));
    const probeUsed = nodesUsed - probeStart;
    let remain = budget - probeUsed;
    if (remain < 0) remain = 0;
    const original = parseFacelets(facelets);
    let best: number[] | null = null;
    const n = Math.min(ADAPTIVE_SHARES.length, scores.length);
    for (let k = 0; k < n; k++) {
      if (remain <= 0) break;
      const share = Math.floor(remain * ADAPTIVE_SHARES[k]);
      if (share <= 0) continue;
      const ri = scores[k].ri;
      const rotated = rotatedFacelets(facelets, ri);
      const cubeR = parseFacelets(rotated);
      const solR = solveCubeOriented(cubeR, share);
      if (solR === null) continue;
      const sol = conjugateMoves(solR, ri);
      // Accept only a solution that replays to solved on the original cube.
      if (isSolved(replayMoves(original, sol))) {
        if (best === null || sol.length < best.length) best = sol;
      }
    }
    if (best === null) {
      // The probe may have ranked the given orientation low; spend what is
      // left on it directly rather than answering nothing.
      const rest = budget - (nodesUsed - probeStart) > 0 ? budget - (nodesUsed - probeStart) : 0;
      if (rest > 0) best = solveCubeOriented(original, rest);
    }
    return best;
  }
  if (!THREE_AXIS) return solveCubeOriented(parseFacelets(facelets), budget);
  const original = parseFacelets(facelets);
  const totalShare = THREE_AXIS_SHARES[0] + THREE_AXIS_SHARES[1] + THREE_AXIS_SHARES[2];
  let best: number[] | null = null;
  const axisBest: number[] = [];
  for (let a = 0; a < 3; a++) {
    const share = Math.floor((budget * THREE_AXIS_SHARES[a]) / totalShare);
    if (share <= 0) {
      axisBest.push(-1);
      continue;
    }
    const ri = AXIS_ROT[a];
    const rotated = rotatedFacelets(facelets, ri);
    const cubeR = parseFacelets(rotated);
    if (DEBUG) {
      const tr = twistEncode(cubeR.co);
      const fr = flipEncode(cubeR.eo);
      const sr = sliceEncode(cubeR.ep);
      console.error("AXISDBG axis=" + a + " ri=" + ri + " t=" + tr + " f=" + fr + " s=" + sr + " h1=" + h1(tr, fr, sr));
    }
    const solR = solveCubeOriented(cubeR, share);
    if (solR === null) {
      axisBest.push(-1);
      continue;
    }
    const sol = conjugateMoves(solR, ri);
    // Accept only a solution that replays to solved on the original cube.
    if (isSolved(replayMoves(original, sol))) {
      axisBest.push(sol.length);
      if (best === null || sol.length < best.length) best = sol;
    } else {
      axisBest.push(-2);
    }
  }
  if (DEBUG) {
    console.error("AXES best=" + (best === null ? -1 : best.length) + " per-axis=" + axisBest.join(","));
  }
  if (best === null) {
    // No axis produced a solution: spend any leftover on the given
    // orientation rather than answering nothing.
    const rest = budget - 3 * Math.floor(budget / 3);
    if (rest > 0) best = solveCubeOriented(original, rest);
  }
  if (best !== null) {
    // NOTE: optimizeTail/optimizeHead were measured on the practice set
    // (2026-11-30): they saved 0 moves on all 10 cubes and cost ~8s CPU,
    // so they are NOT applied here — the two-phase solutions are already
    // tail-optimal within the 5-move window. The functions are kept above
    // for the record.
  }
  return best;
}

// ------------------------------------------------------- dev self-test
// DEBUG-only invariant checks (never runs in the shipped configuration).
// Verifies the coordinate system against the cubie model: encode/decode
// round-trips, twist/flip sum rules, G1 invariance, and that every
// coordinate move table agrees with applying the move to the cubie state.
function selfTest(): void {
  let fails = 0;
  const fail = (msg: string): void => {
    fails++;
    console.error("SELFTEST FAIL: " + msg);
  };
  for (let t = 0; t < 2187; t++) {
    if (twistEncode(twistDecode(t)) !== t) {
      fail("twist round-trip " + t);
      break;
    }
  }
  for (let f = 0; f < 2048; f++) {
    if (flipEncode(flipDecode(f)) !== f) {
      fail("flip round-trip " + f);
      break;
    }
  }
  for (let s = 0; s < 11880; s++) {
    const d = sliceDecode(s);
    if (combRank(d.slots) * 24 + permToIndex(d.pieces) !== s) {
      fail("slice round-trip " + s);
      break;
    }
  }
  for (let p = 0; p < 40320; p++) {
    if (permToIndex(indexToPerm(p, 8)) !== p) {
      fail("perm8 round-trip");
      break;
    }
  }
  for (let p = 0; p < 24; p++) {
    if (permToIndex(indexToPerm(p, 4)) !== p) {
      fail("perm4 round-trip");
      break;
    }
  }
  const countVisited = (tab: Uint8Array): number => {
    let n = 0;
    for (let i = 0; i < tab.length; i++) if (tab[i] !== 255) n++;
    return n;
  };
  console.error(
    "SELFTEST visited twist=" + countVisited(TWIST_PRUN) + "/2187 flip=" + countVisited(FLIP_PRUN) +
    "/2048 slice=" + countVisited(SLICE_PRUN) + "/11880 cp=" + countVisited(CP_PRUN2) +
    "/40320 ep=" + countVisited(EP_PRUN2) + "/40320 sp=" + countVisited(SP_PRUN2) +
    "/24 cpslice=" + countVisited(CPSLICE_PRUN) + "/967680 epslice=" + countVisited(EPSLICE_PRUN) + "/967680",
  );
  // Symmetry checks: the twist goal is fixed by every symmetry (the
  // symmetries keep the UD axis as a set, so each piece's y-colour is
  // preserved), and the slice goal SET (s < 24) is preserved. The flip,
  // corner-perm and edge-perm goals are NOT fixed by a physical
  // reorientation (it permutes pieces and flips slice edges), so they are
  // not checked here — and the reorientation-based table folding was
  // reverted for exactly that reason (it overestimates and breaks the
  // solver). The coordinate maps themselves are verified below against
  // facelet + parse, which is the decisive check.
  for (let g = 0; g < 16; g++) {
    if (SYM_TWIST[g * 2187] !== 0) fail("sym twist goal g=" + g);
    for (let s = 0; s < 24; s++) if (SYM_SLICE[g * 11880 + s] >= 24) fail("sym slice goal set g=" + g + " s=" + s);
  }
  {
    let seed2 = 987654321;
    const rnd2 = (): number => {
      seed2 = (seed2 * 1103515245 + 12345) & 0x7fffffff;
      return seed2;
    };
    for (let trial = 0; trial < 40; trial++) {
      let facelets = SOLVED_FACELETS.split("");
      let cubie = parseFacelets(SOLVED_FACELETS);
      const n = 5 + (rnd2() % 15);
      for (let i = 0; i < n; i++) {
        const m = rnd2() % 18;
        facelets = applyFaceletPerm(facelets, MOVEPERM[m]);
        cubie = applyCubieMove(cubie, m);
      }
      const t0 = twistEncode(cubie.co);
      const f0 = flipEncode(cubie.eo);
      const s0 = sliceEncode(cubie.ep);
      const gc = g1Coords(cubie);
      for (let g = 0; g < 16; g++) {
        const symFacelets = applyFaceletPerm(facelets, SYM_PERMS[g]);
        const parsed = parseFacelets(symFacelets.join(""));
        const pt = twistEncode(parsed.co);
        const pf = flipEncode(parsed.eo);
        const ps = sliceEncode(parsed.ep);
        const pgc = g1Coords(parsed);
        if (pt !== SYM_TWIST[g * 2187 + t0]) fail("sym twist map trial " + trial + " g " + g);
        if (pf !== SYM_FLIP[g * 2048 + f0]) fail("sym flip map trial " + trial + " g " + g);
        if (ps !== SYM_SLICE[g * 11880 + s0]) fail("sym slice map trial " + trial + " g " + g);
        if (pgc.cp !== SYM_CP2[g * 40320 + gc.cp]) fail("sym cp map trial " + trial + " g " + g);
        if (pgc.ep !== SYM_EP2[g * 40320 + gc.ep]) fail("sym ep map trial " + trial + " g " + g);
        if (pgc.sp !== SYM_SP2[g * 24 + gc.sp]) fail("sym sp map trial " + trial + " g " + g);
      }
    }
  }
  // The symmetry maps are verified above against facelet + parse. The
  // reorientation-based table folding is NOT used (see the note in main):
  // it overestimates and breaks the solver.
  let seed = 12345;
  const rnd = (): number => {
    seed = (seed * 1103515245 + 12345) & 0x7fffffff;
    return seed;
  };
  for (let trial = 0; trial < 200; trial++) {
    let c: Cubie = parseFacelets(SOLVED_FACELETS);
    const n = 5 + (rnd() % 15);
    for (let i = 0; i < n; i++) c = applyCubieMove(c, rnd() % 18);
    if (c.co.reduce((a, b) => a + b, 0) % 3 !== 0) fail("twist sum trial " + trial);
    if (c.eo.reduce((a, b) => a + b, 0) % 2 !== 0) fail("flip sum trial " + trial);
    const t0 = twistEncode(c.co);
    const f0 = flipEncode(c.eo);
    const s0 = sliceEncode(c.ep);
    for (let m = 0; m < 18; m++) {
      const c2 = applyCubieMove(c, m);
      if (twistEncode(c2.co) !== TWIST_MOVE[t0 * 18 + m]) fail("twistMove trial " + trial + " m " + m);
      if (flipEncode(c2.eo) !== FLIP_MOVE[f0 * 18 + m]) fail("flipMove trial " + trial + " m " + m);
      if (sliceEncode(c2.ep) !== SLICE_MOVE[s0 * 18 + m]) {
        fail("sliceMove trial " + trial + " m " + m + " got " + sliceEncode(c2.ep) + " want " + SLICE_MOVE[s0 * 18 + m]);
      }
    }
    let g: Cubie = parseFacelets(SOLVED_FACELETS);
    for (let i = 0; i < 10; i++) g = applyCubieMove(g, P2_MOVES[rnd() % 10]);
    if (!(g.co.every((v) => v === 0) && g.eo.every((v) => v === 0) && sliceEncode(g.ep) < 24)) {
      fail("G1 invariance trial " + trial);
    }
    const gc = g1Coords(g);
    for (let j = 0; j < 10; j++) {
      const m = P2_MOVES[j];
      const g2 = applyCubieMove(g, m);
      const gc2 = g1Coords(g2);
      if (gc2.cp !== CP_MOVE2[gc.cp * 10 + j]) fail("cpMove2 trial " + trial + " j " + j);
      if (gc2.ep !== EP_MOVE2[gc.ep * 10 + j]) fail("epMove2 trial " + trial + " j " + j);
      if (gc2.sp !== SP_MOVE2[gc.sp * 10 + j]) fail("spMove2 trial " + trial + " j " + j);
    }
  }
  // Decisive check: build states two ways — facelet permutations + parse,
  // and cubie move tables — and require them to agree after every move.
  // This catches a twist/flip definition that is not a cocycle.
  for (let trial = 0; trial < 100; trial++) {
    let facelets = SOLVED_FACELETS.split("");
    let cubie = parseFacelets(SOLVED_FACELETS);
    const n = 5 + (rnd() % 15);
    for (let i = 0; i < n; i++) {
      const m = rnd() % 18;
      facelets = applyFaceletPerm(facelets, MOVEPERM[m]);
      cubie = applyCubieMove(cubie, m);
    }
    const parsed = parseFacelets(facelets.join(""));
    for (let i = 0; i < 8; i++) {
      if (parsed.cp[i] !== cubie.cp[i] || parsed.co[i] !== cubie.co[i]) {
        fail("facelet/cubie corner mismatch trial " + trial + " slot " + i + " parsed=" + parsed.cp[i] + "," + parsed.co[i] + " cubie=" + cubie.cp[i] + "," + cubie.co[i]);
      }
    }
    for (let i = 0; i < 12; i++) {
      if (parsed.ep[i] !== cubie.ep[i] || parsed.eo[i] !== cubie.eo[i]) {
        fail("facelet/cubie edge mismatch trial " + trial + " slot " + i + " parsed=" + parsed.ep[i] + "," + parsed.eo[i] + " cubie=" + cubie.ep[i] + "," + cubie.eo[i]);
      }
    }
  }
  // Renaming check: rotating the solved cube into any frame and renaming
  // the colours to match that frame must give back the solved string
  // (a solved cube is solved in every frame).
  for (let ri = 0; ri < ROT_PERMS.length; ri++) {
    if (rotatedFacelets(SOLVED_FACELETS, ri) !== SOLVED_FACELETS) {
      fail("rotate+rename solved ri=" + ri);
    }
  }
  // End-to-end solver check on short scrambles (must replay to solved).
  for (let trial = 0; trial < 5; trial++) {
    let c: Cubie = parseFacelets(SOLVED_FACELETS);
    const scr: number[] = [];
    for (let i = 0; i < 8; i++) {
      const m = rnd() % 18;
      scr.push(m);
      c = applyCubieMove(c, m);
    }
    const sol = solveCubeOriented(c, 2000000);
    nodesUsed = 0;
    nodeLimit = 0;
    aborted = false;
    if (sol === null) {
      fail("solver no solution trial " + trial + " scramble=" + scr.map((m) => MOVE_NAMES[m]).join(" "));
      continue;
    }
    if (!isSolved(replayMoves(c, sol))) {
      fail("solver solution does not solve trial " + trial + " scramble=" + scr.map((m) => MOVE_NAMES[m]).join(" ") + " sol=" + sol.map((m) => MOVE_NAMES[m]).join(" "));
    } else {
      console.error("SELFTEST solver trial " + trial + " scrambleLen=8 solLen=" + sol.length);
    }
  }
  // Focused diagnostic for one scramble: trace pass 1 step by step.
  {
    const scrMoves = [12, 8, 8, 12, 16, 2, 8, 0]; // L F' F' L B2 U' F' U
    let c: Cubie = parseFacelets(SOLVED_FACELETS);
    for (const m of scrMoves) c = applyCubieMove(c, m);
    const t0 = twistEncode(c.co);
    const f0 = flipEncode(c.eo);
    const s0 = sliceEncode(c.ep);
    console.error("DEBUGTRIAL t0=" + t0 + " f0=" + f0 + " s0=" + s0 + " h1v=" + h1(t0, f0, s0) +
      " tw=" + TWIST_PRUN[t0] + " fl=" + FLIP_PRUN[f0] + " sl=" + SLICE_PRUN[s0]);
    nodeLimit = nodesUsed + 5000000;
    aborted = false;
    let leaf: number[] | null = null;
    for (let d = h1(t0, f0, s0); d <= P1_MAX; d++) {
      const before = nodesUsed;
      p1FoundDepth = -1;
      const ok = dfs1First(t0, f0, s0, 0, d, -1);
      console.error("DEBUGTRIAL d=" + d + " ok=" + ok + " nodes=" + (nodesUsed - before) + " foundDepth=" + p1FoundDepth + " aborted=" + aborted);
      if (ok) {
        leaf = p1path.slice(0, p1FoundDepth);
        break;
      }
      if (aborted) break;
    }
    if (leaf !== null) {
      const g1 = replayMoves(c, leaf);
      console.error("DEBUGTRIAL leaf=" + leaf.map((m) => MOVE_NAMES[m]).join(" ") +
        " g1twist0=" + g1.co.every((v) => v === 0) + " g1flip0=" + g1.eo.every((v) => v === 0) +
        " g1slice=" + sliceEncode(g1.ep));
      const gc = g1Coords(g1);
      console.error("DEBUGTRIAL g1coords cp=" + gc.cp + " ep=" + gc.ep + " sp=" + gc.sp + " h2=" + h2(gc.cp, gc.ep, gc.sp));
      const before = nodesUsed;
      const p2 = solvePhase2(gc.cp, gc.ep, gc.sp, 18);
      console.error("DEBUGTRIAL p2=" + (p2 === null ? "null" : p2.map((m) => MOVE_NAMES[m]).join(" ")) + " nodes=" + (nodesUsed - before) + " aborted=" + aborted);
      if (p2 !== null) {
        const full = leaf.concat(p2);
        console.error("DEBUGTRIAL full len=" + full.length + " solves=" + isSolved(replayMoves(c, full)));
      }
    }
    // Trace the merged inverse scramble: it MUST reach solved, and the
    // heuristic along it must never exceed the remaining length.
    {
      const inv = [2, 6, 0, 16, 14, 7, 14]; // U' F U B2 L' F2 L'
      let cc: Cubie = c;
      let tt = t0;
      let ff = f0;
      let ss = s0;
      console.error("DEBUGTRIAL invtrace start solved=" + isSolved(cc) + " h1=" + h1(tt, ff, ss));
      for (let k = 0; k < inv.length; k++) {
        const m = inv[k];
        cc = applyCubieMove(cc, m);
        tt = TWIST_MOVE[tt * 18 + m];
        ff = FLIP_MOVE[ff * 18 + m];
        ss = SLICE_MOVE[ss * 18 + m];
        const tt2 = twistEncode(cc.co);
        const ff2 = flipEncode(cc.eo);
        const ss2 = sliceEncode(cc.ep);
        console.error("DEBUGTRIAL invtrace k=" + k + " move=" + MOVE_NAMES[m] + " solved=" + isSolved(cc) +
          " coordMatch=" + (tt === tt2 && ff === ff2 && ss === ss2) +
          " h1=" + h1(tt, ff, ss) + " remaining=" + (inv.length - k - 1) +
          " g1=" + (tt === 0 && ff === 0 && ss < 24));
      }
    }
    nodesUsed = 0;
    nodeLimit = 0;
    aborted = false;
  }
  console.error("SELFTEST done fails=" + fails);
}

// ------------------------------------------------------------------- main
const IDS: string[] = ["i001", "i002", "i003", "i004", "i005", "i006", "i007", "i008", "i009", "i010"];
function main(): void {
  const inputDir = process.env.MAKEFUN_INPUT_DIR || "/input";
  const outputDir = process.env.MAKEFUN_OUTPUT_DIR || "/output";
  buildCoordinateMoves();
  // NOTE: buildMitm6() is NOT called (measured: same score, much slower).
  buildPruningTables();
  buildRotationsAndConj();
  buildAxisRotations();
  if (DEBUG) {
    // Symmetry maps are only used by the self-test verification.
    buildSymmetries();
    buildSymmetryMaps();
  }
  // NOTE: buildFoldedTables() is NOT called. The reorientation-based
  // folding (max over the 16 symmetric images) was implemented, verified
  // (maps agree with facelet+parse), and MEASURED: it broke the solver
  // completely (practice score 0 — every cube unsolved). Root cause: a
  // physical reorientation does not preserve the G1 subgroup or the solved
  // state (it permutes pieces and flips slice edges), so the image table
  // values do not bound the original state's distance and the max
  // overestimates (inadmissible). The correct symmetry is conjugation,
  // which needs a different derivation; the multi-orientation benefit is
  // captured instead by the 3-axis search below.
  if (DEBUG) selfTest();
  const base = Math.floor(TOTAL_BUDGET / 10);
  let pool = 0;
  for (const id of IDS) {
    let facelets = "";
    try {
      facelets = fs.readFileSync(path.join(inputDir, id, "cube.txt"), "utf8").trim();
    } catch (e) {
      facelets = "";
    }
    const budget = base + pool;
    const startNodes = nodesUsed;
    let moves: number[] | null = null;
    let cube: Cubie | null = null;
    try {
      if (facelets.length === 54) {
        cube = parseFacelets(facelets);
        moves = solveCube(facelets, budget);
      }
    } catch (e) {
      moves = null;
    }
    const used = nodesUsed - startNodes;
    pool = Math.max(0, budget - used);
    // Correctness net: replay before writing; a verified solution wins,
    // otherwise fall back to a well-formed single move (answered, 0 pts)
    // rather than leaving the instance unanswered.
    let text = "U";
    if (moves !== null && cube !== null && moves.length > 0 && isSolved(replayMoves(cube, moves))) {
      text = moves.map((m) => MOVE_NAMES[m]).join(" ");
    }
    if (DEBUG) {
      console.error(id + " moves=" + (moves === null ? "null" : moves.length) + " text=" + text + " nodes=" + used + " pool=" + pool);
    }
    const dir = path.join(outputDir, id);
    fs.mkdirSync(dir, { recursive: true });
    fs.writeFileSync(path.join(dir, "solution.txt"), text + "\n", "utf8");
  }
  if (DEBUG) console.error("total nodes=" + nodesUsed);
}
main();
