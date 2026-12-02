// Nonogram solver: exact line solving by forward/backward dynamic
// programming, constraint propagation to a fixed point (incremental:
// only lines a change touches are re-solved), full probing (each unknown
// cell tried both ways; a value that contradicts is ruled out and cells
// both trials agree on are kept), and depth-first search branching on
// the first unknown cell of the line with the fewest unknowns.
//
// Deterministic by construction: every choice follows a fixed order and
// the total work is capped by counted operations, never by the wall
// clock, so two executions write the same bytes. No network, no
// environment, no clock reads; only node:fs / node:path, only /input
// and /output.
import { mkdirSync, readdirSync, readFileSync, writeFileSync } from 'node:fs';
import { join } from 'node:path';

const UNKNOWN = 0;
const FILLED = 1;
const EMPTY = 2;

// ---------------------------------------------------------------------------
// Puzzle parsing
// ---------------------------------------------------------------------------
// puzzle.txt: "<width> <height>", then one clue line per row (top to
// bottom), then one per column (left to right); an empty clue is "0".
function parsePuzzle(text: string) {
  const lines = text.trim().split('\n');
  const [width, height] = lines[0]!.split(' ').map(Number);
  const clue = (l: string) =>
    l.trim() === '0' ? [] : l.trim().split(/\s+/).map(Number);
  const rows: number[][] = [];
  const cols: number[][] = [];
  for (let y = 0; y < height; y++) rows.push(clue(lines[1 + y]!));
  for (let x = 0; x < width; x++) cols.push(clue(lines[1 + height + x]!));
  return { width, height, rows, cols };
}

// ---------------------------------------------------------------------------
// Scratch buffers shared by every line solve of one puzzle (single
// threaded, never re-entered, so reuse is safe and allocation-free).
// ---------------------------------------------------------------------------
class Scratch {
  fwd: Uint8Array;
  bwd: Uint8Array;
  prefE: Int32Array;
  prefF: Int32Array;
  canEmpty: Uint8Array;
  cover: Int32Array;
  line: Int8Array;
  dirtyR: Uint8Array;
  dirtyC: Uint8Array;
  tR: Uint8Array;
  tC: Uint8Array;
  q: number[];
  constructor(maxL: number, maxK: number) {
    this.fwd = new Uint8Array((maxK + 1) * (maxL + 1));
    this.bwd = new Uint8Array((maxK + 1) * (maxL + 1));
    this.prefE = new Int32Array(maxL + 1);
    this.prefF = new Int32Array(maxL + 1);
    this.canEmpty = new Uint8Array(maxL);
    this.cover = new Int32Array(maxL + 1);
    this.line = new Int8Array(maxL);
    this.dirtyR = new Uint8Array(maxL);
    this.dirtyC = new Uint8Array(maxL);
    this.tR = new Uint8Array(maxL);
    this.tC = new Uint8Array(maxL);
    this.q = [];
  }
}

// ---------------------------------------------------------------------------
// Exact line solve.
// Solves `line` (length L, values UNKNOWN/FILLED/EMPTY) against `clue`
// in place: writes every cell all consistent arrangements agree on.
// Returns -1 on contradiction, 0 when nothing changed, 1 when cells
// were settled. Forward table: first j blocks fit in the first i cells;
// backward table: blocks j..k-1 fit in cells [i, L).
// ---------------------------------------------------------------------------
function solveLine(line: Int8Array, clue: number[], s: Scratch): number {
  const L = line.length;
  const k = clue.length;
  const Sf = L + 1;
  const { fwd, bwd, prefE, prefF, canEmpty, cover } = s;
  // The tables are reused across lines of different lengths (different
  // strides), and cells the recurrences never write (fwd[j][0],
  // bwd[j][L]) are still read: clear the used region first, or stale
  // values from an earlier line leak in and weaken the solve.
  fwd.fill(0, 0, (k + 1) * Sf);
  bwd.fill(0, 0, (k + 1) * Sf);
  for (let i = 0; i < L; i++) {
    prefE[i + 1] = prefE[i] + (line[i] === EMPTY ? 1 : 0);
    prefF[i + 1] = prefF[i] + (line[i] === FILLED ? 1 : 0);
  }
  const noEmpty = (a: number, b: number) => prefE[b] - prefE[a] === 0;
  const noFilled = (a: number, b: number) => prefF[b] - prefF[a] === 0;

  for (let i = 0; i <= L; i++) fwd[i] = noFilled(0, i) ? 1 : 0;
  for (let j = 1; j <= k; j++) {
    const len = clue[j - 1]!;
    const base = j * Sf;
    const prev = (j - 1) * Sf;
    for (let i = 1; i <= L; i++) {
      let ok = 0;
      // Leave cell i-1 empty.
      if (fwd[base + i - 1] === 1 && line[i - 1] !== FILLED) ok = 1;
      else {
        // End block j-1 at i (it occupies [s, i)).
        const st = i - len;
        if (st >= 0 && noEmpty(st, i)) {
          if (j === 1) ok = fwd[st] === 1 ? 1 : 0;
          else if (
            st >= 1 &&
            line[st - 1] !== FILLED &&
            fwd[prev + st - 1] === 1
          )
            ok = 1;
        }
      }
      fwd[base + i] = ok;
    }
  }
  if (fwd[k * Sf + L] !== 1) return -1;

  for (let i = 0; i <= L; i++) bwd[k * Sf + i] = noFilled(i, L) ? 1 : 0;
  for (let j = k - 1; j >= 0; j--) {
    const len = clue[j]!;
    const base = j * Sf;
    const next = (j + 1) * Sf;
    for (let i = L - 1; i >= 0; i--) {
      let ok = 0;
      // Leave cell i empty.
      if (line[i] !== FILLED && bwd[base + i + 1] === 1) ok = 1;
      else {
        // Start block j at i (it occupies [i, e)).
        const e = i + len;
        if (e <= L && noEmpty(i, e)) {
          if (j === k - 1) ok = bwd[k * Sf + e] === 1 ? 1 : 0;
          else if (e < L && line[e] !== FILLED && bwd[next + e + 1] === 1)
            ok = 1;
        }
      }
      bwd[base + i] = ok;
    }
  }

  // Cells that may stay empty in some arrangement.
  for (let c = 0; c < L; c++) {
    canEmpty[c] = 0;
    if (line[c] === FILLED) continue;
    for (let j = 0; j <= k; j++) {
      if (fwd[j * Sf + c] === 1 && bwd[j * Sf + c + 1] === 1) {
        canEmpty[c] = 1;
        break;
      }
    }
  }
  // Cells some feasible placement of a block covers (difference array).
  cover.fill(0, 0, L + 1);
  for (let j = 0; j < k; j++) {
    const len = clue[j]!;
    for (let st = 0; st + len <= L; st++) {
      if (!noEmpty(st, st + len)) continue;
      const left =
        j === 0
          ? fwd[st] === 1
          : st >= 1 && line[st - 1] !== FILLED && fwd[j * Sf + st - 1] === 1;
      if (!left) continue;
      const e = st + len;
      const right =
        j === k - 1
          ? bwd[k * Sf + e] === 1
          : e < L && line[e] !== FILLED && bwd[(j + 1) * Sf + e + 1] === 1;
      if (!right) continue;
      cover[st]++;
      cover[e]--;
    }
  }
  let changed = 0;
  let run = 0;
  for (let c = 0; c < L; c++) {
    run += cover[c];
    if (line[c] !== UNKNOWN) continue;
    const canF = run > 0;
    const canE = canEmpty[c] === 1;
    if (canF && !canE) {
      line[c] = FILLED;
      changed++;
    } else if (canE && !canF) {
      line[c] = EMPTY;
      changed++;
    } else if (!canF && !canE) {
      return -1;
    }
  }
  return changed > 0 ? 1 : 0;
}

// ---------------------------------------------------------------------------
// Propagation to a fixed point.
// Returns 0 solved, 1 stuck with unknowns left, -1 contradiction.
// initR / initC name the lines to start from (null = every line); a
// line is re-queued only when a crossing cell changed, and a line with
// no unknown cell is skipped (it was consistent when it became full,
// and every change marks its own row and column dirty, so a fully
// known line can never silently turn inconsistent).
// ---------------------------------------------------------------------------
function propagate(
  grid: Int8Array,
  W: number,
  H: number,
  rows: number[][],
  cols: number[][],
  s: Scratch,
  ctx: Ctx,
  initR: Uint8Array | null,
  initC: Uint8Array | null,
): number {
  ctx.propCalls++;
  const dirtyR = s.dirtyR;
  const dirtyC = s.dirtyC;
  dirtyR.fill(0, 0, H);
  dirtyC.fill(0, 0, W);
  const q = s.q;
  q.length = 0;
  if (initR === null) {
    for (let y = 0; y < H; y++) {
      dirtyR[y] = 1;
      q.push(y);
    }
  } else {
    for (let y = 0; y < H; y++) {
      if (initR[y] === 1) {
        dirtyR[y] = 1;
        q.push(y);
      }
    }
  }
  if (initC === null) {
    for (let x = 0; x < W; x++) {
      dirtyC[x] = 1;
      q.push(H + x);
    }
  } else {
    for (let x = 0; x < W; x++) {
      if (initC[x] === 1) {
        dirtyC[x] = 1;
        q.push(H + x);
      }
    }
  }
  let head = 0;
  const buf = s.line;
  while (head < q.length) {
    const id = q[head++]!;
    if (id < H) {
      const y = id;
      dirtyR[y] = 0;
      const off = y * W;
      let unk = 0;
      for (let x = 0; x < W; x++) {
        buf[x] = grid[off + x]!;
        if (buf[x] === UNKNOWN) unk++;
      }
      if (unk === 0) continue;
      const r = solveLine(buf.subarray(0, W), rows[y]!, s);
      if (r === -1) return -1;
      if (r === 1) {
        for (let x = 0; x < W; x++) {
          if (buf[x] !== grid[off + x]) {
            grid[off + x] = buf[x]!;
            if (dirtyC[x] === 0) {
              dirtyC[x] = 1;
              q.push(H + x);
            }
          }
        }
      }
    } else {
      const x = id - H;
      dirtyC[x] = 0;
      let unk = 0;
      for (let y = 0; y < H; y++) {
        buf[y] = grid[y * W + x]!;
        if (buf[y] === UNKNOWN) unk++;
      }
      if (unk === 0) continue;
      const r = solveLine(buf.subarray(0, H), cols[x]!, s);
      if (r === -1) return -1;
      if (r === 1) {
        for (let y = 0; y < H; y++) {
          if (buf[y] !== grid[y * W + x]) {
            grid[y * W + x] = buf[y]!;
            if (dirtyR[y] === 0) {
              dirtyR[y] = 1;
              q.push(y);
            }
          }
        }
      }
    }
  }
  for (let i = 0; i < W * H; i++) if (grid[i] === UNKNOWN) return 1;
  // A grid with no unknown cell is solved only if every clue holds:
  // cells fixed directly by a branch (never re-solved, since their
  // line has no unknown cell left) can complete a line wrongly.
  return checkGrid(grid, W, H, rows, cols) ? 0 : -1;
}

// Work counters and budgets (counted operations only, never the clock).
interface Ctx {
  propCalls: number;
  nodes: number;
  probes: number;
  bpSweeps: number;
  nodeBudget: number;
  probeBudget: number;
  bpSweepBudget: number;
}

// ---------------------------------------------------------------------------
// Full probing on a grid already propagated to a fixed point.
// For each unknown cell, both values are tried under incremental
// propagation (only the cell's row and column start dirty). A value
// that contradicts is ruled out and the other one is set; when both
// values survive, every cell the two trials agree on is kept as well.
// Returns -1 contradiction, 0 solved, 1 stuck (nothing more to learn
// here, or the counted probe budget ran out).
// ---------------------------------------------------------------------------
function probe(
  grid: Int8Array,
  W: number,
  H: number,
  rows: number[][],
  cols: number[][],
  s: Scratch,
  ctx: Ctx,
): number {
  const N = W * H;
  // One pass tries every unknown cell once, in index order, and
  // keeps scanning after a fix: restarting the scan after each fix
  // re-tries the earliest cells hundreds of times and burns the
  // trial budget before reaching the cells that yield fixes. A pass
  // repeats only while a whole pass still changed something.
  for (let round = 0; round < 200; round++) {
    let unknowns = 0;
    for (let i = 0; i < N; i++) if (grid[i] === UNKNOWN) unknowns++;
    if (unknowns === 0) return 0;
    // Probing costs a propagation per trial value; the counted
    // budget caps it. No unknown-count guard: on the large puzzles
    // probing is what collapses the grid (the kit's probe takes
    // i005 from 1874 unknowns to 26), so it must run there too.
    if (ctx.probes >= ctx.probeBudget) return 1;
    let fixed = false;
    let passFixed = 0;
    for (let cell = 0; cell < N; cell++) {
      if (grid[cell] !== UNKNOWN) continue;
      if (ctx.probes >= ctx.probeBudget) return 1;
      const y = (cell / W) | 0;
      const x = cell % W;
      const tR = s.tR;
      const tC = s.tC;
      tR.fill(0, 0, H);
      tC.fill(0, 0, W);
      tR[y] = 1;
      tC[x] = 1;
      const trialF = grid.slice();
      trialF[cell] = FILLED;
      ctx.probes++;
      const stF = propagate(trialF, W, H, rows, cols, s, ctx, tR, tC);
      if (stF === 0) {
        grid.set(trialF);
        return 0;
      }
      const trialE = grid.slice();
      trialE[cell] = EMPTY;
      ctx.probes++;
      const stE = propagate(trialE, W, H, rows, cols, s, ctx, tR, tC);
      if (stE === 0) {
        grid.set(trialE);
        return 0;
      }
      if (stF === -1 && stE === -1) return -1;
      // One value contradicts: the other trial's whole grid is the
      // consequence of fixing this cell the other way, so adopt it.
      if (stF === -1) {
        grid.set(trialE);
        fixed = true;
        passFixed++;
        continue;
      }
      if (stE === -1) {
        grid.set(trialF);
        fixed = true;
        passFixed++;
        continue;
      }
      // Both values survive: keep the cells both trials settled the
      // same way, then re-propagate from the rows/columns they touch.
      const changedCells: number[] = [];
      for (let i = 0; i < N; i++) {
        if (
          grid[i] === UNKNOWN &&
          trialF[i] !== UNKNOWN &&
          trialF[i] === trialE[i]
        ) {
          grid[i] = trialF[i]!;
          changedCells.push(i);
        }
      }
      if (changedCells.length > 0) {
        tR.fill(0, 0, H);
        tC.fill(0, 0, W);
        for (const i of changedCells) {
          tR[(i / W) | 0] = 1;
          tC[i % W] = 1;
        }
        const st = propagate(grid, W, H, rows, cols, s, ctx, tR, tC);
        if (st === -1) return -1;
        if (st === 0) return 0;
        fixed = true;
        passFixed++;
      }
    }
    if (!fixed) return 1;
    // A pass that fixes almost nothing is not worth another full
    // scan: the remaining cells are for the search, not the probe.
    if (passFixed < 4) return 1;
  }
  return 1;
}

// The unknown cell to branch on: the first unknown cell of the line
// (row or column) with the fewest unknown cells; -1 when none is left.
function branchCell(grid: Int8Array, W: number, H: number): number {
  let best = -1;
  let bestCount = Infinity;
  for (let y = 0; y < H; y++) {
    let n = 0;
    let first = -1;
    for (let x = 0; x < W; x++) {
      if (grid[y * W + x] === UNKNOWN) {
        n++;
        if (first < 0) first = y * W + x;
      }
    }
    if (n > 0 && n < bestCount) {
      bestCount = n;
      best = first;
    }
  }
  for (let x = 0; x < W; x++) {
    let n = 0;
    let first = -1;
    for (let y = 0; y < H; y++) {
      if (grid[y * W + x] === UNKNOWN) {
        n++;
        if (first < 0) first = y * W + x;
      }
    }
    if (n > 0 && n < bestCount) {
      bestCount = n;
      best = first;
    }
  }
  return best;
}

// ---------------------------------------------------------------------------
// Depth-first search. At each node the grid is settled by propagation
// and, while the probe budget lasts, by full probing; then one cell is
// branched on (filled first: planted grids are dense). The dirty set
// passed in names the lines the parent's change touched, so each node
// only re-solves what its own change can affect. Returns a solved
// grid, or null when the budget ran out or the branch is exhausted.
// ---------------------------------------------------------------------------
// A belief order: unknown cells ranked by how sure belief
// propagation is about them, with each cell's likelier value.
// Shared read-only down a search path; the position is passed by
// value so siblings never consume each other's place in it.
type Order = { cells: number[]; vals: number[]; atDepth: number };

function search(
  grid: Int8Array,
  W: number,
  H: number,
  rows: number[][],
  cols: number[][],
  s: Scratch,
  bps: BPS,
  ctx: Ctx,
  depth: number,
  dirtyR: Uint8Array | null,
  dirtyC: Uint8Array | null,
  ord: Order | null,
  pos: number,
): Int8Array | null {
  if (++ctx.nodes > ctx.nodeBudget) return null;
  const st = propagate(grid, W, H, rows, cols, s, ctx, dirtyR, dirtyC);
  if (st === -1) return null;
  if (st === 0) return grid;
  if (depth <= 1 && ctx.probes < ctx.probeBudget) {
    const pr = probe(grid, W, H, rows, cols, s, ctx);
    if (pr === -1) return null;
    if (pr === 0) return grid;
  }
  // Branch one cell at a time, in belief order. The order comes
  // from a cold belief-propagation run (uniform messages, two
  // sweeps) and is refreshed every 8 levels down a path: warm
  // messages go stale and overconfident within a few dozen
  // decisions, while a cold run stays well calibrated, and
  // refreshing every few levels amortises the belief run over
  // several decisions. Fixing several cells at once from one belief
  // run (bulk decimation) was tried and dropped: the joint fix is
  // often inconsistent even when each cell alone looks near-certain,
  // and it prunes the solution away. Single-cell branches keep the
  // search complete; the order only decides what to try first.
  const KREF = 8;
  let cell = -1;
  let pref = FILLED;
  let o = ord;
  let p = pos;
  for (let tries = 0; tries < 2; tries++) {
    if (
      o === null ||
      p >= o.cells.length ||
      depth - o.atDepth >= KREF
    ) {
      if (ctx.bpSweeps >= ctx.bpSweepBudget) {
        o = null;
        break;
      }
      const b = runBP(
        grid,
        W,
        H,
        rows,
        cols,
        s,
        bps,
        ctx,
        bps.msgR,
        bps.msgC,
        2,
        true,
      );
      if (b === null) {
        o = null;
        break;
      }
      const cells: number[] = [];
      for (let i = 0; i < W * H; i++)
        if (grid[i] === UNKNOWN) cells.push(i);
      cells.sort((a, c2) => Math.abs(b[c2]! - 0.5) - Math.abs(b[a]! - 0.5));
      o = {
        cells,
        vals: cells.map((i) => (b[i]! >= 0.5 ? FILLED : EMPTY)),
        atDepth: depth,
      };
      p = 0;
    }
    // Next unknown cell in the order, skipping cells the search
    // has already fixed since the order was computed.
    let found = -1;
    let foundPos = -1;
    for (let j = p; j < o.cells.length; j++) {
      if (grid[o.cells[j]!] === UNKNOWN) {
        found = o.cells[j]!;
        foundPos = j;
        break;
      }
    }
    if (found >= 0) {
      cell = found;
      pref = o.vals[foundPos]!;
      p = foundPos + 1;
      break;
    }
    // Order exhausted: refresh it on the next try.
    o = null;
  }
  if (cell < 0) {
    // No belief order available: fall back to the fewest-unknowns
    // line, trying FILLED first.
    cell = branchCell(grid, W, H);
    if (cell < 0) return null;
    pref = FILLED;
    o = ord;
    p = pos;
  }
  const y = (cell / W) | 0;
  const x = cell % W;
  const order: number[] = pref === FILLED ? [FILLED, EMPTY] : [EMPTY, FILLED];
  for (const v of order) {
    if (ctx.nodes > ctx.nodeBudget) return null;
    const child = grid.slice();
    child[cell] = v;
    const dR = s.tR;
    const dC = s.tC;
    dR.fill(0, 0, H);
    dC.fill(0, 0, W);
    dR[y] = 1;
    dC[x] = 1;
    const found = search(
      child,
      W,
      H,
      rows,
      cols,
      s,
      bps,
      ctx,
      depth + 1,
      dR,
      dC,
      o,
      p,
    );
    if (found !== null) return found;
  }
  return null;
}

// ---------------------------------------------------------------------------
// Verify a grid against every clue.
// ---------------------------------------------------------------------------
function checkGrid(
  grid: Int8Array,
  W: number,
  H: number,
  rows: number[][],
  cols: number[][],
): boolean {
  const clueOf = (cells: number[]) => {
    const out: number[] = [];
    let run = 0;
    for (const c of cells) {
      if (c === FILLED) run++;
      else if (run > 0) {
        out.push(run);
        run = 0;
      }
    }
    if (run > 0) out.push(run);
    return out;
  };
  const same = (a: number[], b: number[]) =>
    a.length === b.length && a.every((v, i) => v === b[i]);
  for (let y = 0; y < H; y++) {
    const cells: number[] = [];
    for (let x = 0; x < W; x++) cells.push(grid[y * W + x]!);
    if (!same(clueOf(cells), rows[y]!)) return false;
  }
  for (let x = 0; x < W; x++) {
    const cells: number[] = [];
    for (let y = 0; y < H; y++) cells.push(grid[y * W + x]!);
    if (!same(clueOf(cells), cols[x]!)) return false;
  }
  return true;
}

// ---------------------------------------------------------------------------
// Belief propagation over the line factors.
// Each row/column clue is a factor over its cells; messages carry, per
// cell, the probability it is filled. A line's marginals come from a
// weighted forward/backward DP over its placements: a placement's
// weight is the product of the cavity probabilities (the other
// direction's messages) of the values it assigns. Products are kept
// in log space with explicit zero counts, so a zero cavity kills
// exactly the placements it contradicts and nothing else.
// ---------------------------------------------------------------------------
class BPS {
  fwd: Float64Array;
  bwd: Float64Array;
  logQ: Float64Array;
  logE: Float64Array;
  pq: Float64Array;
  pe: Float64Array;
  zQ: Int32Array;
  zE: Int32Array;
  diff: Float64Array;
  belief: Float64Array;
  marg: Float64Array;
  cav: Float64Array;
  msgR: Float64Array;
  msgC: Float64Array;
  constructor(maxL: number, maxK: number, n: number) {
    this.fwd = new Float64Array((maxK + 1) * (maxL + 1));
    this.bwd = new Float64Array((maxK + 1) * (maxL + 1));
    this.logQ = new Float64Array(maxL + 1);
    this.logE = new Float64Array(maxL + 1);
    this.pq = new Float64Array(maxL + 1);
    this.pe = new Float64Array(maxL + 1);
    this.zQ = new Int32Array(maxL + 1);
    this.zE = new Int32Array(maxL + 1);
    this.diff = new Float64Array(maxL + 1);
    this.belief = new Float64Array(n);
    this.marg = new Float64Array(maxL);
    this.cav = new Float64Array(maxL);
    this.msgR = new Float64Array(n);
    this.msgC = new Float64Array(n);
  }
}

// Marginal filled-probability of every cell of one line, given the
// cavity probability `cavity[c]` that cell c is filled (from the other
// direction). Writes into `out`, returns false when no placement has
// positive weight (caller then falls back to plain branching).
function lineMarginals(
  line: Int8Array,
  clue: number[],
  cavity: Float64Array,
  bps: BPS,
  out: Float64Array,
): boolean {
  const L = line.length;
  const k = clue.length;
  const Sf = L + 1;
  const { fwd, bwd, logQ, logE, pq, pe, zQ, zE, diff } = bps;
  // As in solveLine: the tables are reused across lines of different
  // lengths, and cells the recurrences never write (fwd[j][0],
  // bwd[j][L]) are still read, so clear the used region first.
  fwd.fill(0, 0, (k + 1) * Sf);
  bwd.fill(0, 0, (k + 1) * Sf);
  logQ[0] = 0;
  logE[0] = 0;
  pq[0] = 1;
  pe[0] = 1;
  zQ[0] = 0;
  zE[0] = 0;
  for (let i = 0; i < L; i++) {
    const q = cavity[i]!;
    zQ[i + 1] = zQ[i]! + (q <= 0 ? 1 : 0);
    zE[i + 1] = zE[i]! + (q >= 1 ? 1 : 0);
    logQ[i + 1] = logQ[i]! + (q > 0 ? Math.log(q) : 0);
    logE[i + 1] = logE[i]! + (q < 1 ? Math.log(1 - q) : 0);
    pq[i + 1] = pq[i]! * q;
    pe[i + 1] = pe[i]! * (1 - q);
  }
  // Range products from plain prefix products (one division); the
  // log fallback covers a prefix that underflowed to zero.
  const prodQ = (a: number, b: number) => {
    if (zQ[b]! - zQ[a]! > 0) return 0;
    if (pq[a]! === 0) return Math.exp(logQ[b]! - logQ[a]!);
    return pq[b]! / pq[a]!;
  };
  const prodE = (a: number, b: number) => {
    if (zE[b]! - zE[a]! > 0) return 0;
    if (pe[a]! === 0) return Math.exp(logE[b]! - logE[a]!);
    return pe[b]! / pe[a]!;
  };

  for (let i = 0; i <= L; i++) fwd[i] = prodE(0, i);
  for (let j = 1; j <= k; j++) {
    const len = clue[j - 1]!;
    const base = j * Sf;
    const prev = (j - 1) * Sf;
    for (let i = 1; i <= L; i++) {
      let v = fwd[base + i - 1]! * prodE(i - 1, i);
      const s = i - len;
      if (s >= 0) {
        const bp = prodQ(s, i);
        if (bp > 0) {
          const left =
            j === 1
              ? prodE(0, s)
              : s >= 1
                ? fwd[prev + s - 1]! * prodE(s - 1, s)
                : 0;
          v += left * bp;
        }
      }
      fwd[base + i] = v;
    }
  }
  const Z = fwd[k * Sf + L]!;
  if (!(Z > 0) || !Number.isFinite(Z)) return false;

  for (let i = 0; i <= L; i++) bwd[k * Sf + i] = prodE(i, L);
  for (let j = k - 1; j >= 0; j--) {
    const len = clue[j]!;
    const base = j * Sf;
    const next = (j + 1) * Sf;
    for (let i = L - 1; i >= 0; i--) {
      let v = prodE(i, i + 1) * bwd[base + i + 1]!;
      const e = i + len;
      if (e <= L) {
        const bp = prodQ(i, e);
        if (bp > 0) {
          const right =
            j === k - 1
              ? prodE(e, L)
              : e < L
                ? prodE(e, e + 1) * bwd[next + e + 1]!
                : 0;
          v += bp * right;
        }
      }
      bwd[base + i] = v;
    }
  }

  diff.fill(0, 0, L + 1);
  for (let j = 0; j < k; j++) {
    const len = clue[j]!;
    for (let s = 0; s + len <= L; s++) {
      const bp = prodQ(s, s + len);
      if (bp <= 0) continue;
      const left =
        j === 0
          ? prodE(0, s)
          : s >= 1
            ? fwd[j * Sf + s - 1]! * prodE(s - 1, s)
            : 0;
      if (left <= 0) continue;
      const e = s + len;
      const right =
        j === k - 1
          ? prodE(e, L)
          : e < L
            ? prodE(e, e + 1) * bwd[(j + 1) * Sf + e + 1]!
            : 0;
      if (right <= 0) continue;
      const w = (left * bp * right) / Z;
      diff[s] = diff[s]! + w;
      diff[e] = diff[e]! - w;
    }
  }
  let run = 0;
  for (let c = 0; c < L; c++) {
    run += diff[c]!;
    out[c] = run;
  }
  return true;
}

// Run loopy belief propagation for a fixed number of sweeps and return
// the per-cell filled belief (or null when a line has no live
// placement). Messages are warm-started: the caller passes the
// parent node's messages (a fresh 1/2 start when `init` is set), so
// one or two sweeps per search node keep them current. Each sweep's
// marginals are damped 1/2 into the messages; known cells stay pinned.
function runBP(
  grid: Int8Array,
  W: number,
  H: number,
  rows: number[][],
  cols: number[][],
  s: Scratch,
  bps: BPS,
  ctx: Ctx,
  rMsg: Float64Array,
  cMsg: Float64Array,
  iters: number,
  init: boolean,
): Float64Array | null {
  const N = W * H;
  const { belief, marg, cav } = bps;
  if (init) {
    for (let i = 0; i < N; i++) {
      const g = grid[i]!;
      rMsg[i] = g === FILLED ? 1 : g === EMPTY ? 0 : 0.5;
      cMsg[i] = rMsg[i]!;
    }
  } else {
    for (let i = 0; i < N; i++) {
      const g = grid[i]!;
      if (g !== UNKNOWN) {
        rMsg[i] = g === FILLED ? 1 : 0;
        cMsg[i] = rMsg[i]!;
      }
    }
  }
  const buf = s.line;
  for (let it = 0; it < iters; it++) {
    ctx.bpSweeps++;
    for (let y = 0; y < H; y++) {
      for (let x = 0; x < W; x++) {
        buf[x] = grid[y * W + x]!;
        const c = cMsg[y * W + x]!;
        cav[x] =
          buf[x] === UNKNOWN
            ? Math.min(1 - 1e-6, Math.max(1e-6, c))
            : buf[x] === FILLED
              ? 1
              : 0;
      }
      if (!lineMarginals(buf.subarray(0, W), rows[y]!, cav, bps, marg))
        return null;
      for (let x = 0; x < W; x++) {
        const idx = y * W + x;
        if (grid[idx] === UNKNOWN)
          rMsg[idx] = 0.5 * rMsg[idx]! + 0.5 * marg[x]!;
      }
    }
    for (let x = 0; x < W; x++) {
      for (let y = 0; y < H; y++) {
        buf[y] = grid[y * W + x]!;
        const r = rMsg[y * W + x]!;
        cav[y] =
          buf[y] === UNKNOWN
            ? Math.min(1 - 1e-6, Math.max(1e-6, r))
            : buf[y] === FILLED
              ? 1
              : 0;
      }
      if (!lineMarginals(buf.subarray(0, H), cols[x]!, cav, bps, marg))
        return null;
      for (let y = 0; y < H; y++) {
        const idx = y * W + x;
        if (grid[idx] === UNKNOWN)
          cMsg[idx] = 0.5 * cMsg[idx]! + 0.5 * marg[y]!;
      }
    }
  }
  for (let i = 0; i < N; i++) {
    const g = grid[i]!;
    if (g !== UNKNOWN) {
      belief[i] = g === FILLED ? 1 : 0;
      continue;
    }
    const r = rMsg[i]!;
    const c = cMsg[i]!;
    const num = r * c;
    const den = num + (1 - r) * (1 - c);
    belief[i] = den > 0 ? num / den : 0.5;
  }
  return belief;
}

// ---------------------------------------------------------------------------
// Driver: one run over the whole set, budgets by puzzle size.
// ---------------------------------------------------------------------------
const I = process.env.MAKEFUN_INPUT_DIR ?? '/input';
const O = process.env.MAKEFUN_OUTPUT_DIR ?? '/output';
for (const id of readdirSync(I).sort()) {
  const puzzle = parsePuzzle(
    readFileSync(join(I, id, 'puzzle.txt'), 'utf8'),
  );
  const { width: W, height: H, rows, cols } = puzzle;
  let maxK = 0;
  for (const c of [...rows, ...cols]) if (c.length > maxK) maxK = c.length;
  const s = new Scratch(Math.max(W, H), Math.max(1, maxK));
  const bps = new BPS(Math.max(W, H), Math.max(1, maxK), W * H);
  const cells = W * H;
  // Work budgets scale with puzzle size only: 60 s for the whole set is
  // shared by construction, and a per-puzzle cap keeps one hard puzzle
  // from eating the set. Probing is capped separately, in trial
  // propagations; belief propagation in sweeps. The root probe only
  // pays off below the largest tier (there it collapses the grid to
  // ~25 unknowns); on the 60-70 tier it barely moves the grid, so
  // those puzzles skip probing and spend their time on the search.
  // The search cap for the largest tier is a time guard: with the
  // current search those puzzles do not finish even at 50,000 nodes,
  // so a small cap fails them fast instead of burning the set.
  const big = cells > 3000;
  const ctx: Ctx = {
    propCalls: 0,
    nodes: 0,
    probes: 0,
    bpSweeps: 0,
    nodeBudget: big ? 200 : 1500,
    probeBudget: big ? 0 : 20000,
    bpSweepBudget: big ? 100 : 400,
  };
  const grid = new Int8Array(cells);
  const solved = search(
    grid,
    W,
    H,
    rows,
    cols,
    s,
    bps,
    ctx,
    0,
    null,
    null,
    null,
    0,
  );
  const out = solved ?? grid;
  const ok = solved !== null && checkGrid(out, W, H, rows, cols);
  process.stderr.write(
    `${id} ${W}x${H} solved=${ok} nodes=${ctx.nodes} ` +
      `prop=${ctx.propCalls} probes=${ctx.probes} bpSweeps=${ctx.bpSweeps}\n`,
  );
  const lines: string[] = [];
  for (let y = 0; y < H; y++) {
    let row = '';
    for (let x = 0; x < W; x++)
      row += out[y * W + x] === FILLED ? '#' : '.';
    lines.push(row);
  }
  mkdirSync(join(O, id), { recursive: true });
  writeFileSync(join(O, id, 'solution.txt'), lines.join('\n') + '\n');
}
