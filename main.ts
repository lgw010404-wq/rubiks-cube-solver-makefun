// Rubik's Cube solver for make.fun bounty rubiks-cube-solver-01-run-20261129.
//
// Approach: Herbert Kociemba's two-phase algorithm (public algorithm, see
// https://kociemba.org/), implemented from scratch for this entry. The cube
// model (cubie representation, facelet order U,R,F,D,L,B, the 18 moves) follows
// the checker's published spec in the kit (program/scorer/checker/cube.mjs),
// because the checker defines the input format; the coordinates, move tables,
// pruning tables and the search below are my own implementation, written
// independently for this entry -- not copied from the house baseline's
// twophase.mjs. Determinism: the search is bounded by node counts only, never
// by the wall clock, so two executions write identical bytes.
//
// Scoring reminder: a solved cube earns 200 + 800 * min(1, par/moves)^2, par
// is 14..16 on the practice set, so every move saved below 22 is worth a lot.
// The search therefore finds a first solution (<=22 moves) and then keeps
// looking for shorter ones until its per-cube node budget is spent.
//
// Node 22 runs `node /bot/main.ts` with TypeScript types stripped, so this
// file is plain JavaScript (erasable syntax only) plus ESM imports.

import { mkdirSync, readdirSync, readFileSync, writeFileSync } from 'node:fs';
import { join } from 'node:path';

// ---------------------------------------------------------------- cube model
// Cubie representation: cp/co (8 corners), ep/eo (12 edges). A quarter turn
// of face f is BASIC[f]; move number m = face*3 + power (power 0 = quarter,
// 1 = half, 2 = counter-quarter). Multiplying: new[place] = old[m.place].

const FACES = 'URFDLB';
const BASIC = [
  { cp: [3, 0, 1, 2, 4, 5, 6, 7], co: [0, 0, 0, 0, 0, 0, 0, 0], ep: [3, 0, 1, 2, 4, 5, 6, 7, 8, 9, 10, 11], eo: [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] }, // U
  { cp: [4, 1, 2, 0, 7, 5, 6, 3], co: [2, 0, 0, 1, 1, 0, 0, 2], ep: [8, 1, 2, 3, 11, 5, 6, 7, 4, 9, 10, 0], eo: [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] }, // R
  { cp: [1, 5, 2, 3, 0, 4, 6, 7], co: [1, 2, 0, 0, 2, 1, 0, 0], ep: [0, 9, 2, 3, 4, 8, 6, 7, 1, 5, 10, 11], eo: [0, 1, 0, 0, 0, 1, 0, 0, 1, 1, 0, 0] }, // F
  { cp: [0, 1, 2, 3, 5, 6, 7, 4], co: [0, 0, 0, 0, 0, 0, 0, 0], ep: [0, 1, 2, 3, 5, 6, 7, 4, 8, 9, 10, 11], eo: [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] }, // D
  { cp: [0, 2, 6, 3, 4, 1, 5, 7], co: [0, 1, 2, 0, 0, 2, 1, 0], ep: [0, 1, 10, 3, 4, 5, 9, 7, 8, 2, 6, 11], eo: [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] }, // L
  { cp: [0, 1, 3, 7, 4, 5, 2, 6], co: [0, 0, 1, 2, 0, 0, 2, 1], ep: [0, 1, 2, 11, 4, 5, 6, 10, 8, 9, 3, 7], eo: [0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 1, 1] }, // B
];

function newCube() {
  return { cp: [0, 1, 2, 3, 4, 5, 6, 7], co: [0, 0, 0, 0, 0, 0, 0, 0], ep: [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], eo: [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] };
}
function cloneCube(c) {
  return { cp: c.cp.slice(), co: c.co.slice(), ep: c.ep.slice(), eo: c.eo.slice() };
}
function applyQuarter(c, face) {
  const m = BASIC[face];
  const cp = new Array(8); const co = new Array(8);
  const ep = new Array(12); const eo = new Array(12);
  for (let i = 0; i < 8; i++) { cp[i] = c.cp[m.cp[i]]; co[i] = (c.co[m.cp[i]] + m.co[i]) % 3; }
  for (let i = 0; i < 12; i++) { ep[i] = c.ep[m.ep[i]]; eo[i] = (c.eo[m.ep[i]] + m.eo[i]) % 2; }
  c.cp = cp; c.co = co; c.ep = ep; c.eo = eo;
}
function applyMove(c, m) {
  const f = (m / 3) | 0;
  for (let k = 0; k <= m % 3; k++) applyQuarter(c, f);
}
function isSolved(c) {
  for (let i = 0; i < 8; i++) if (c.cp[i] !== i || c.co[i] !== 0) return false;
  for (let i = 0; i < 12; i++) if (c.ep[i] !== i || c.eo[i] !== 0) return false;
  return true;
}

// Facelet string (Kociemba order U,R,F,D,L,B), as the checker defines it.
const CORNER_FACELET = [[8, 9, 20], [6, 18, 38], [0, 36, 47], [2, 45, 11], [29, 26, 15], [27, 44, 24], [33, 53, 42], [35, 17, 51]];
const EDGE_FACELET = [[5, 10], [7, 19], [3, 37], [1, 46], [32, 16], [28, 25], [30, 43], [34, 52], [23, 12], [21, 41], [50, 39], [48, 14]];
const CORNER_COLOR = ['URF', 'UFL', 'ULB', 'UBR', 'DFR', 'DLF', 'DBL', 'DRB'];
const EDGE_COLOR = ['UR', 'UF', 'UL', 'UB', 'DR', 'DF', 'DL', 'DB', 'FR', 'FL', 'BL', 'BR'];

function cubeFromFacelets(s) {
  if (typeof s !== 'string' || !/^[URFDLB]{54}$/.test(s)) return null;
  for (let i = 0; i < 6; i++) if (s[9 * i + 4] !== FACES[i]) return null;
  const c = newCube();
  const seenC = new Set();
  for (let i = 0; i < 8; i++) {
    let ori = 0;
    while (ori < 3 && s[CORNER_FACELET[i][ori]] !== 'U' && s[CORNER_FACELET[i][ori]] !== 'D') ori++;
    if (ori === 3) return null;
    const col1 = s[CORNER_FACELET[i][(ori + 1) % 3]];
    const col2 = s[CORNER_FACELET[i][(ori + 2) % 3]];
    const j = CORNER_COLOR.findIndex((cc) => cc[0] === s[CORNER_FACELET[i][ori]] && cc[1] === col1 && cc[2] === col2);
    if (j < 0 || seenC.has(j)) return null;
    seenC.add(j);
    c.cp[i] = j;
    c.co[i] = ori;
  }
  const seenE = new Set();
  for (let i = 0; i < 12; i++) {
    const a = s[EDGE_FACELET[i][0]];
    const b = s[EDGE_FACELET[i][1]];
    let j = EDGE_COLOR.findIndex((ec) => ec[0] === a && ec[1] === b);
    let o = 0;
    if (j < 0) { j = EDGE_COLOR.findIndex((ec) => ec[0] === b && ec[1] === a); o = 1; }
    if (j < 0 || seenE.has(j)) return null;
    seenE.add(j);
    c.ep[i] = j;
    c.eo[i] = o;
  }
  return c;
}

const moveName = (m) => FACES[(m / 3) | 0] + ['', '2', "'"][m % 3];

// ---------------------------------------------------------------- combinatorics
// Ranking of combinations (colex) and permutations (Lehmer code), used to
// index Kociemba's coordinates.

function binom(n, k) {
  if (k < 0 || k > n) return 0;
  if (k > n - k) k = n - k;
  let r = 1;
  for (let i = 0; i < k; i++) r = (r * (n - i)) / (i + 1);
  return Math.round(r);
}
const FACT = [1, 1, 2, 6, 24, 120, 720, 5040];
// pos: ascending positions of k distinguished cubies. rank = sum C(pos[i], i+1).
function combRank(pos, k) {
  let r = 0;
  for (let i = 0; i < k; i++) r += binom(pos[i], i + 1);
  return r;
}
function combUnrank(rank, k) {
  const pos = new Array(k);
  let r = rank;
  for (let i = k - 1; i >= 0; i--) {
    let p = i;
    while (binom(p + 1, i + 1) <= r) p++;
    pos[i] = p;
    r -= binom(p, i + 1);
  }
  return pos;
}
// seq: values 0..k-1 in some order.
function permRank(seq) {
  const k = seq.length;
  let r = 0;
  for (let i = 0; i < k; i++) {
    let cnt = 0;
    for (let j = i + 1; j < k; j++) if (seq[j] < seq[i]) cnt++;
    r += cnt * FACT[k - 1 - i];
  }
  return r;
}
function permUnrank(rank, k) {
  const avail = [];
  for (let i = 0; i < k; i++) avail.push(i);
  const seq = [];
  let r = rank;
  for (let i = 0; i < k; i++) {
    const f = FACT[k - 1 - i];
    const idx = (r / f) | 0;
    r %= f;
    seq.push(avail.splice(idx, 1)[0]);
  }
  return seq;
}

// ---------------------------------------------------------------- coordinates
// twist: corner orientation of the first 7 corners, base 3 (2187).
// flip: edge orientation of the first 11 edges, base 2 (2048).
// frtobr: positions + order of the 4 slice edges FR,FL,BL,BR (11880).
// urftodlf: positions + order of corners URF..DLF (20160).
// urtodf: positions + order of edges UR..DF (20160).
// slicePerm: order of the 4 slice edges while they sit in slice places (24).

function twistGet(c) { let v = 0; for (let i = 0; i < 7; i++) v = 3 * v + c.co[i]; return v; }
function twistSet(c, v) {
  let s = 0;
  for (let i = 6; i >= 0; i--) { c.co[i] = v % 3; s += c.co[i]; v = (v / 3) | 0; }
  c.co[7] = (3 - (s % 3)) % 3;
}
function flipGet(c) { let v = 0; for (let i = 0; i < 11; i++) v = 2 * v + c.eo[i]; return v; }
function flipSet(c, v) {
  let s = 0;
  for (let i = 10; i >= 0; i--) { c.eo[i] = v % 2; s += c.eo[i]; v = (v / 2) | 0; }
  c.eo[11] = (2 - (s % 2)) % 2;
}
function frtobrGet(c) {
  const pos = []; const seq = [];
  for (let p = 0; p < 12; p++) if (c.ep[p] >= 8) { pos.push(p); seq.push(c.ep[p] - 8); }
  return combRank(pos, 4) * 24 + permRank(seq);
}
function frtobrSet(c, v) {
  const pos = combUnrank((v / 24) | 0, 4);
  const seq = permUnrank(v % 24, 4);
  for (let i = 0; i < 12; i++) c.ep[i] = -1;
  for (let i = 0; i < 4; i++) c.ep[pos[i]] = seq[i] + 8;
}
function urftodlfGet(c) {
  const pos = []; const seq = [];
  for (let p = 0; p < 8; p++) if (c.cp[p] >= 0 && c.cp[p] <= 5) { pos.push(p); seq.push(c.cp[p]); }
  return combRank(pos, 6) * 720 + permRank(seq);
}
function urftodlfSet(c, v) {
  const pos = combUnrank((v / 720) | 0, 6);
  const seq = permUnrank(v % 720, 6);
  for (let i = 0; i < 8; i++) c.cp[i] = -1;
  for (let i = 0; i < 6; i++) c.cp[pos[i]] = seq[i];
}
function urtodfGet(c) {
  const pos = []; const seq = [];
  for (let p = 0; p < 12; p++) if (c.ep[p] >= 0 && c.ep[p] <= 5) { pos.push(p); seq.push(c.ep[p]); }
  return combRank(pos, 6) * 720 + permRank(seq);
}
function urtodfSet(c, v) {
  const pos = combUnrank((v / 720) | 0, 6);
  const seq = permUnrank(v % 720, 6);
  for (let i = 0; i < 12; i++) c.ep[i] = -1;
  for (let i = 0; i < 6; i++) c.ep[pos[i]] = seq[i];
}
function slicePermGet(c) {
  return permRank([c.ep[8] - 8, c.ep[9] - 8, c.ep[10] - 8, c.ep[11] - 8]);
}
function cornerParity(c) {
  let s = 0;
  for (let i = 7; i >= 1; i--) for (let j = i - 1; j >= 0; j--) if (c.cp[j] > c.cp[i]) s++;
  return s % 2;
}

// ---------------------------------------------------------------- tables
const N_TWIST = 2187;
const N_FLIP = 2048;
const N_FRTOBR = 11880;
const N_SLICE = 495;      // combinations of 4 slice-edge places out of 12
const N_SLICE_PERM = 24;
const N_URFTODLF = 20160;
const N_URTODF = 20160;
const N_PARITY = 2;

// Phase 2 moves: U,U2,U',R2,F2,D,D2,D',L2,B2 (quarter turns of U/D, half turns else).
const MOVES2 = [0, 1, 2, 4, 7, 9, 10, 11, 13, 16];
const COL_OF_MOVE2 = new Int8Array(18).fill(-1);
for (let i = 0; i < MOVES2.length; i++) COL_OF_MOVE2[MOVES2[i]] = i;
const IN_MOVES2 = new Uint8Array(18);
for (const m of MOVES2) IN_MOVES2[m] = 1;

// Moves allowed after a move of face `last` (6 = none): no face twice in a
// row, and opposite faces only in the order U before D, R before L, F before B.
function allowedNext(moves) {
  const out = [];
  for (let last = 0; last < 7; last++) {
    const arr = [];
    for (const m of moves) {
      const f = (m / 3) | 0;
      if (last === 6 || (f !== last && f !== last - 3)) arr.push(m);
    }
    out.push(arr);
  }
  return out;
}
let NEXT1 = allowedNext(Array.from({ length: 18 }, (_, i) => i));
// NEXT2 entries are indexes into MOVES2, not move numbers.
let NEXT2 = allowedNext(MOVES2).map((arr) => arr.map((m) => COL_OF_MOVE2[m]));
function setOrder(order) {
  NEXT1 = allowedNext(order.map((i) => i));
  NEXT2 = allowedNext(MOVES2.filter((m) => true).sort((a, b) => order.indexOf(a) - order.indexOf(b))).map((arr) => arr.map((m) => COL_OF_MOVE2[m]));
}

const T = {};

function buildMoveTable(size, setFn, getFn, tenOnly) {
  const cols = tenOnly ? 10 : 18;
  const t = new Uint16Array(size * cols);
  for (let i = 0; i < size; i++) {
    const c = newCube();
    setFn(c, i);
    for (let f = 0; f < 6; f++) {
      for (let p = 0; p < 3; p++) {
        applyQuarter(c, f);
        const m = f * 3 + p;
        if (!tenOnly) t[i * 18 + m] = getFn(c);
        else if (COL_OF_MOVE2[m] >= 0) t[i * 10 + COL_OF_MOVE2[m]] = getFn(c);
      }
      applyQuarter(c, f); // fourth quarter turn restores the set state
    }
  }
  return t;
}

function buildSlicePermTable() {
  const t = new Int8Array(N_SLICE_PERM * 10);
  for (let perm = 0; perm < N_SLICE_PERM; perm++) {
    const seq = permUnrank(perm, 4);
    for (let mi = 0; mi < 10; mi++) {
      const c = newCube();
      for (let k = 0; k < 4; k++) c.ep[8 + k] = seq[k] + 8;
      applyMove(c, MOVES2[mi]);
      t[perm * 10 + mi] = slicePermGet(c);
    }
  }
  return t;
}

function buildPruning(size, moveCount, next, start = 0) {
  const t = new Uint8Array(size).fill(255);
  t[start] = 0;
  let done = 1;
  for (let depth = 0; done < size; depth++) {
    for (let i = 0; i < size; i++) {
      if (t[i] !== depth) continue;
      for (let m = 0; m < moveCount; m++) {
        const j = next(i, m);
        if (t[j] === 255) { t[j] = depth + 1; done++; }
      }
    }
  }
  return t;
}

function initTables() {
  if (T.ready) return;
  T.twist = buildMoveTable(N_TWIST, twistSet, twistGet, false);
  T.flip = buildMoveTable(N_FLIP, flipSet, flipGet, false);
  // Phase 1 only needs the slice *combination* (495 states), not the full
  // frtobr coordinate (11880): the combination after a move depends only on
  // the old combination. A 495x18 table stays in L1/L2; the 855KB frtobr
  // table does not. (The full coordinate is still recovered at subgroup
  // leaves by replaying the path on a cube, as startPhase2 already does.)
  T.sliceMove = (() => {
    const t = new Uint16Array(N_SLICE * 18);
    for (let s = 0; s < N_SLICE; s++) {
      const c = newCube();
      frtobrSet(c, s * 24);
      for (let f = 0; f < 6; f++) {
        for (let p = 0; p < 3; p++) {
          applyQuarter(c, f);
          t[s * 18 + f * 3 + p] = (frtobrGet(c) / 24) | 0;
        }
        applyQuarter(c, f);
      }
    }
    return t;
  })();
  // Phase-2 coordinate tables only need the 10 phase-2 moves. (The URtoDF
  // table is only valid for subgroup states under phase-2 moves, which is
  // exactly how the search uses it.)
  T.urftodlf = buildMoveTable(N_URFTODLF, urftodlfSet, urftodlfGet, true);
  T.urtodf = buildMoveTable(N_URTODF, urtodfSet, urtodfGet, true);
  T.slicePerm = buildSlicePermTable();
  // Phase-1 pruning: (flip, slice) and (twist, slice). The slice combination
  // after a move depends only on the old combination, so the representative
  // row slice*24 (permutation 0) gives the right new combination.
  // NOTE: in this coordinate the solved cube has slice = 494 (the colex rank
  // of the slice places {8,9,10,11}), so the BFS must start there, not at 0.
  const SOLVED_SLICE = N_SLICE - 1;
  T.sliceFlip = buildPruning(N_FLIP * N_SLICE, 18, (i, m) => {
    const flip = (i / N_SLICE) | 0;
    const slice = i % N_SLICE;
    return T.flip[flip * 18 + m] * N_SLICE + T.sliceMove[slice * 18 + m];
  }, SOLVED_SLICE);
  T.sliceTwist = buildPruning(N_TWIST * N_SLICE, 18, (i, m) => {
    const twist = (i / N_SLICE) | 0;
    const slice = i % N_SLICE;
    return T.twist[twist * 18 + m] * N_SLICE + T.sliceMove[slice * 18 + m];
  }, SOLVED_SLICE);
  // Phase-2 pruning: (urtodf, slicePerm, parity) and (urftodlf, slicePerm, parity).
  // A quarter turn flips corner parity, a half turn does not.
  const parityAfter = (parity, mi) => parity ^ (MOVES2[mi] % 3 === 1 ? 0 : 1);
  T.sliceURtoDFParity = buildPruning(N_URTODF * N_SLICE_PERM * N_PARITY, 10, (i, m) => {
    const parity = i % 2;
    const slice = ((i / 2) | 0) % N_SLICE_PERM;
    const coord = (i / 2 / N_SLICE_PERM) | 0;
    return (T.urtodf[coord * 10 + m] * N_SLICE_PERM + T.slicePerm[slice * 10 + m]) * 2 + parityAfter(parity, m);
  });
  // Combined (twist, flip) pruning table: 2187*2048 entries. The two slice
  // tables bound orientation+slice separately; this one bounds the two
  // orientations jointly, which is stronger whenever they interact.
  {
    const N = N_TWIST * N_FLIP;
    const t = new Uint8Array(N).fill(255);
    t[0] = 0;
    let done = 1;
    const tw = T.twist, fl = T.flip;
    for (let depth = 0; done < N; depth++) {
      for (let i = 0; i < N; i++) {
        if (t[i] !== depth) continue;
        const twist = (i / N_FLIP) | 0;
        const flip = i % N_FLIP;
        const tb = twist * 18, fb = flip * 18;
        for (let m = 0; m < 18; m++) {
          const j = tw[tb + m] * N_FLIP + fl[fb + m];
          if (t[j] === 255) { t[j] = depth + 1; done++; }
        }
      }
    }
    T.flipTwist = t;
  }
  T.sliceURFtoDLFParity = buildPruning(N_URFTODLF * N_SLICE_PERM * N_PARITY, 10, (i, m) => {
    const parity = i % 2;
    const slice = ((i / 2) | 0) % N_SLICE_PERM;
    const coord = (i / 2 / N_SLICE_PERM) | 0;
    return (T.urftodlf[coord * 10 + m] * N_SLICE_PERM + T.slicePerm[slice * 10 + m]) * 2 + parityAfter(parity, m);
  });
  T.ready = true;
}

// ---------------------------------------------------------------- search
// Two-phase IDA*: phase 1 reaches the subgroup <U,D,R2,F2,L2,B2> (flip = 0,
// twist = 0, slice edges in slice places); phase 2 finishes inside it.
// Node counts (never the clock) bound the search, so output is deterministic.

function makeSolver() {
  const dist1 = (flip, twist, slice) =>
    Math.max(T.sliceFlip[flip * N_SLICE + slice], T.sliceTwist[twist * N_SLICE + slice], T.flipTwist[(twist << 11) + flip]);
  const dist2 = (urtodf, urftodlf, slicePerm, parity) => {
    const b = slicePerm * 2 + parity;
    return Math.max(T.sliceURtoDFParity[urtodf * 48 + b], T.sliceURFtoDLFParity[urftodlf * 48 + b]);
  };

  // Search for the first solution of length <= maxLen, within nodeCap nodes.
  // Returns { moves, nodes, proved } where proved means the whole space up
  // to maxLen was explored (so no solution of that length or shorter exists).
  function search(startCube, maxLen, nodeCap) {
    const flip0 = flipGet(startCube);
    const twist0 = twistGet(startCube);
    const slice0 = (frtobrGet(startCube) / 24) | 0;
    const path = new Int8Array(64);
    let best = null;
    let bestLen = maxLen + 1;
    let spent = 0;
    let stop = false;

    function phase2(depth, togo, urtodf, urftodlf, slicePerm, parity, last) {
      if (++spent > nodeCap) { stop = true; return false; }
      if (togo === 0) return dist2(urtodf, urftodlf, slicePerm, parity) === 0;
      if (dist2(urtodf, urftodlf, slicePerm, parity) > togo) return false;
      const next = NEXT2[last];
      const ub = urtodf * 10, cb = urftodlf * 10, sb = slicePerm * 10;
      for (let k = 0; k < next.length; k++) {
        const mi = next[k];
        const m = MOVES2[mi];
        path[depth] = m;
        if (phase2(depth + 1, togo - 1,
          T.urtodf[ub + mi], T.urftodlf[cb + mi],
          T.slicePerm[sb + mi], parity ^ (m % 3 === 1 ? 0 : 1), (m / 3) | 0)) return true;
        if (stop) return false;
      }
      return false;
    }

    function startPhase2(d1) {
      const c = cloneCube(startCube);
      for (let i = 0; i < d1; i++) applyMove(c, path[i]);
      const urftodlf = urftodlfGet(c);
      const urtodf = urtodfGet(c);
      const slicePerm = slicePermGet(c);
      const parity = cornerParity(c);
      const last = d1 === 0 ? 6 : (path[d1 - 1] / 3) | 0;
      const d2min = dist2(urtodf, urftodlf, slicePerm, parity);
      for (let d2 = d2min; d1 + d2 < bestLen; d2++) {
        if (phase2(d1, d2, urtodf, urftodlf, slicePerm, parity, last)) {
          best = Array.from(path.subarray(0, d1 + d2));
          bestLen = d1 + d2;
          return;
        }
        if (stop) return;
      }
    }

    function phase1(depth, togo, flip, twist, slice, last) {
      if (++spent > nodeCap) { stop = true; return; }
      if (togo === 0) {
        if (dist1(flip, twist, slice) === 0 && (depth === 0 || !IN_MOVES2[path[depth - 1]])) startPhase2(depth);
        return;
      }
      if (dist1(flip, twist, slice) > togo) return;
      const next = NEXT1[last];
      const fb = flip * 18, tb = twist * 18, sb = slice * 18;
      for (let k = 0; k < next.length; k++) {
        const m = next[k];
        path[depth] = m;
        phase1(depth + 1, togo - 1, T.flip[fb + m], T.twist[tb + m], T.sliceMove[sb + m], (m / 3) | 0);
        if (stop) return;
      }
    }

    let proved = false;
    let d1 = 0;
    for (; d1 < bestLen && !stop; d1++) phase1(0, d1, flip0, twist0, slice0, 6);
    if (!stop && d1 >= bestLen) proved = true;
    return { moves: best, nodes: spent, proved };
  }

  // Solve one cube: first solution (<=22, then fall back to 24/26), then
  // repeatedly look for a shorter one until the node budget is spent or the
  // search proves no shorter solution exists.
  function solveCube(cube, budget) {
    let spentTotal = 0;
    let best = null;
    for (const maxLen of [22, 24, 26]) {
      if (best) break;
      if (spentTotal >= budget) break;
      const r = search(cube, maxLen, budget - spentTotal);
      spentTotal += r.nodes;
      best = r.moves;
      if (!best && !r.proved) break;
    }
    return { moves: best, nodes: spentTotal };
  }

  return { search, solveCube };
}

// ---------------------------------------------------------------- driver
// Total node budget for the whole set; the per-cube share is the remaining
// budget divided by the cubes still to solve. Calibrated locally (see
// NOTES.md in the work directory): init takes ~2s and the search runs at
// roughly 20M nodes/second, so 450M nodes is ~22s locally -- well inside the
// 60s wall even if the grading container's CPU is twice as slow. The budget
// is a node count, never the wall clock, so two runs write identical bytes.
const TOTAL_NODES = 400000000;

function main() {
  const I = process.env.MAKEFUN_INPUT_DIR ?? '/input';
  const O = process.env.MAKEFUN_OUTPUT_DIR ?? '/output';
  initTables();
  const { solveCube } = makeSolver();
  const ids = readdirSync(I).sort();
  let spentGlobal = 0;
  for (let idx = 0; idx < ids.length; idx++) {
    const id = ids[idx];
    const cube = cubeFromFacelets(readFileSync(join(I, id, 'cube.txt'), 'utf8').trim());
    if (cube === null) throw new Error(`${id}/cube.txt names no cube`);
    const remaining = ids.length - idx;
    const cubeBudget = Math.max(100000, Math.floor((TOTAL_NODES - spentGlobal) / remaining));
    const { moves, nodes } = solveCube(cube, cubeBudget);
    spentGlobal += nodes;
    mkdirSync(join(O, id), { recursive: true });
    writeFileSync(join(O, id, 'solution.txt'), (moves ?? []).map(moveName).join(' ') + '\n');
    console.error(`${id}: ${moves === null ? 'no solution' : moves.length + ' moves'}, ${nodes} nodes`);
  }
  console.error(`total nodes: ${spentGlobal}`);
}

// Exported for local unit tests (test harness imports this file as a module);
// the driver only runs when executed directly as main.ts.
export { setOrder, newCube, cloneCube, applyMove, applyQuarter, isSolved, cubeFromFacelets, moveName, binom, combRank, combUnrank, permRank, permUnrank, twistGet, twistSet, flipGet, flipSet, frtobrGet, frtobrSet, urftodlfGet, urftodlfSet, urtodfGet, urtodfSet, slicePermGet, cornerParity, initTables, makeSolver, T, MOVES2 };

if (process.argv[1] && process.argv[1].endsWith('main.ts')) main();
