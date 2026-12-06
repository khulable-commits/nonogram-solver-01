// Nonogram solver: exact DP line solver + probing + DFS branching on whole-line
// placements. Deterministic: budgets are counted in line solves / search nodes,
// never wall clock. No clock, no environment reads (except MAKEFUN_INPUT_DIR /
// MAKEFUN_OUTPUT_DIR), no files outside /bot, /input, /output, /tmp.
import { mkdirSync, readdirSync, readFileSync, writeFileSync } from 'node:fs';
import { join } from 'node:path';

const UNK = 0;
const FIL = 1;
const EMP = 2;

// ---------------------------------------------------------------------------
// Puzzle parsing
// ---------------------------------------------------------------------------
function parsePuzzle(text) {
  const lines = text.split('\n').map((s) => s.trim()).filter((s) => s.length > 0);
  const [w, h] = lines[0].split(/\s+/).map(Number);
  const clue = (s) => (s === '0' ? [] : s.split(/\s+/).map(Number));
  const rows = [];
  const cols = [];
  for (let y = 0; y < h; y++) rows.push(clue(lines[1 + y]));
  for (let x = 0; x < w; x++) cols.push(clue(lines[1 + h + x]));
  return { width: w, height: h, rows, cols };
}

function verify(puz, grid) {
  const { width: W, height: H, rows, cols } = puz;
  const same = (a, b) => a.length === b.length && a.every((v, i) => v === b[i]);
  const lineClue = (get, n) => {
    const out = [];
    let run = 0;
    for (let i = 0; i < n; i++) {
      if (get(i) === FIL) run++;
      else if (run > 0) {
        out.push(run);
        run = 0;
      }
    }
    if (run > 0) out.push(run);
    return out;
  };
  for (let y = 0; y < H; y++) {
    if (!same(lineClue((x) => grid[y * W + x], W), rows[y])) return false;
  }
  for (let x = 0; x < W; x++) {
    if (!same(lineClue((y) => grid[y * W + x], H), cols[x])) return false;
  }
  return true;
}

// ---------------------------------------------------------------------------
// Per-puzzle solver state (scratch buffers reused across line solves)
// ---------------------------------------------------------------------------
function makeSolver(puz) {
  const { width: W, height: H, rows, cols } = puz;
  const maxL = Math.max(W, H);
  let maxK = 0;
  for (const c of rows) maxK = Math.max(maxK, c.length);
  for (const c of cols) maxK = Math.max(maxK, c.length);
  const fwd = new Uint8Array((maxK + 1) * (maxL + 1));
  const bwd = new Uint8Array((maxK + 1) * (maxL + 1));
  const cnt = new Int32Array((maxK + 1) * (maxL + 1));
  const cnt2 = new Int32Array((maxK + 1) * (maxL + 1));
  const fillDiff = new Int32Array(maxL + 1);
  const empPre = new Int32Array(maxL + 1);
  const filPre = new Int32Array(maxL + 1);
  const canEmpty = new Uint8Array(maxL);
  const fillMark = new Int32Array(maxL + 1);
  const lineBuf = new Int8Array(maxL);
  const outBuf = new Int8Array(maxL);

  function prefix(line) {
    const L = line.length;
    empPre[0] = 0;
    filPre[0] = 0;
    for (let i = 0; i < L; i++) {
      empPre[i + 1] = empPre[i] + (line[i] === EMP ? 1 : 0);
      filPre[i + 1] = filPre[i] + (line[i] === FIL ? 1 : 0);
    }
  }
  const noEmp = (a, b) => empPre[b] - empPre[a] === 0;
  const noFil = (a, b) => filPre[b] - filPre[a] === 0;

  // Exact line solve: `line` (length L, values UNK/FIL/EMP) against `clue`.
  // Writes forced cells into `out` (UNK where not forced). Returns false on
  // contradiction. Uses forward/backward DP over block placements.
  function solveLine(line, clue, out) {
    const L = line.length;
    const k = clue.length;
    const W1 = L + 1;
    // Only the entries the recurrences read but never write need clearing:
    // fwd[j][0] (j>=1) and bwd[j][L] (j<k); the rest is fully overwritten.
    for (let j = 1; j <= k; j++) fwd[j * W1] = 0;
    for (let j = 0; j < k; j++) bwd[j * W1 + L] = 0;
    prefix(line);
    for (let i = 0; i <= L; i++) fwd[i] = noFil(0, i) ? 1 : 0;
    for (let j = 1; j <= k; j++) {
      const len = clue[j - 1];
      const base = j * W1;
      for (let i = 1; i <= L; i++) {
        let ok = fwd[base + i - 1] === 1 && line[i - 1] !== FIL;
        const s = i - len;
        if (!ok && s >= 0 && noEmp(s, i)) {
          if (j === 1) ok = fwd[s] === 1;
          else ok = s >= 1 && line[s - 1] !== FIL && fwd[(j - 1) * W1 + s - 1] === 1;
        }
        fwd[base + i] = ok ? 1 : 0;
      }
    }
    if (fwd[k * W1 + L] !== 1) return false;
    for (let i = 0; i <= L; i++) bwd[k * W1 + i] = noFil(i, L) ? 1 : 0;
    for (let j = k - 1; j >= 0; j--) {
      const len = clue[j];
      const base = j * W1;
      for (let i = L - 1; i >= 0; i--) {
        let ok = line[i] !== FIL && bwd[base + i + 1] === 1;
        const e = i + len;
        if (!ok && e <= L && noEmp(i, e)) {
          if (j === k - 1) ok = bwd[k * W1 + e] === 1;
          else ok = e < L && line[e] !== FIL && bwd[(j + 1) * W1 + e + 1] === 1;
        }
        bwd[base + i] = ok ? 1 : 0;
      }
    }
    for (let c = 0; c < L; c++) {
      if (line[c] === FIL) {
        canEmpty[c] = 0;
        continue;
      }
      let e = 0;
      for (let j = 0; j <= k; j++) {
        if (fwd[j * W1 + c] === 1 && bwd[j * W1 + c + 1] === 1) {
          e = 1;
          break;
        }
      }
      canEmpty[c] = e;
    }
    for (let i = 0; i <= L; i++) fillMark[i] = 0;
    for (let j = 0; j < k; j++) {
      const len = clue[j];
      for (let s = 0; s + len <= L; s++) {
        if (!noEmp(s, s + len)) continue;
        let left;
        if (j === 0) left = fwd[s] === 1;
        else left = s >= 1 && line[s - 1] !== FIL && fwd[j * W1 + s - 1] === 1;
        if (!left) continue;
        const e = s + len;
        let right;
        if (j === k - 1) right = bwd[k * W1 + e] === 1;
        else right = e < L && line[e] !== FIL && bwd[(j + 1) * W1 + e + 1] === 1;
        if (!right) continue;
        fillMark[s]++;
        fillMark[e]--;
      }
    }
    let run = 0;
    for (let c = 0; c < L; c++) {
      run += fillMark[c];
      const f = run > 0;
      const e = canEmpty[c] === 1;
      if (!f && !e) return false;
      if (line[c] !== UNK) out[c] = line[c];
      else out[c] = f && e ? UNK : f ? FIL : EMP;
    }
    return true;
  }

  // Number of placements of `clue` consistent with `line`, capped at cap+1.
  function countPlacements(line, clue, cap) {
    const L = line.length;
    const k = clue.length;
    const W1 = L + 1;
    prefix(line);
    for (let i = 0; i <= L; i++) cnt[i] = noFil(0, i) ? 1 : 0;
    for (let j = 1; j <= k; j++) {
      const len = clue[j - 1];
      const base = j * W1;
      for (let i = 0; i <= L; i++) {
        let v = 0;
        if (i > 0 && line[i - 1] !== FIL) v += cnt[base + i - 1];
        const s = i - len;
        if (s >= 0 && noEmp(s, i)) {
          if (j === 1) v += cnt[s];
          else if (s >= 1 && line[s - 1] !== FIL) v += cnt[(j - 1) * W1 + s - 1];
        }
        cnt[base + i] = v > cap ? cap + 1 : v;
      }
    }
    return cnt[k * W1 + L];
  }

  // Per-cell fill counts over all placements of `clue` consistent with `line`
  // (forward/backward counting DP, counts capped at cap+1). Writes the capped
  // fill count of each cell into `fillOut` and returns the capped total count.
  function lineMarginals(line, clue, cap, fillOut) {
    const L = line.length;
    const k = clue.length;
    const W1 = L + 1;
    prefix(line);
    for (let i = 0; i <= L; i++) cnt[i] = noFil(0, i) ? 1 : 0;
    for (let j = 1; j <= k; j++) {
      const len = clue[j - 1];
      const base = j * W1;
      for (let i = 0; i <= L; i++) {
        let v = 0;
        if (i > 0 && line[i - 1] !== FIL) v += cnt[base + i - 1];
        const s = i - len;
        if (s >= 0 && noEmp(s, i)) {
          if (j === 1) v += cnt[s];
          else if (s >= 1 && line[s - 1] !== FIL) v += cnt[(j - 1) * W1 + s - 1];
        }
        cnt[base + i] = v > cap ? cap + 1 : v;
      }
    }
    const total = cnt[k * W1 + L];
    for (let i = 0; i <= L; i++) cnt2[k * W1 + i] = noFil(i, L) ? 1 : 0;
    for (let j = k - 1; j >= 0; j--) {
      const len = clue[j];
      const base = j * W1;
      cnt2[base + L] = 0;
      for (let i = L - 1; i >= 0; i--) {
        let v = 0;
        if (line[i] !== FIL) v += cnt2[base + i + 1];
        const e = i + len;
        if (e <= L && noEmp(i, e)) {
          if (j === k - 1) v += cnt2[k * W1 + e];
          else if (e < L && line[e] !== FIL) v += cnt2[(j + 1) * W1 + e + 1];
        }
        cnt2[base + i] = v > cap ? cap + 1 : v;
      }
    }
    for (let i = 0; i <= L; i++) fillDiff[i] = 0;
    for (let j = 0; j < k; j++) {
      const len = clue[j];
      for (let s = 0; s + len <= L; s++) {
        if (!noEmp(s, s + len)) continue;
        let left;
        if (j === 0) left = cnt[s];
        else left = s >= 1 && line[s - 1] !== FIL ? cnt[j * W1 + s - 1] : 0;
        if (!left) continue;
        const e = s + len;
        let right;
        if (j === k - 1) right = cnt2[k * W1 + e];
        else right = e < L && line[e] !== FIL ? cnt2[(j + 1) * W1 + e + 1] : 0;
        if (!right) continue;
        let contrib = left * right;
        if (contrib > cap) contrib = cap + 1;
        fillDiff[s] += contrib;
        fillDiff[e] -= contrib;
      }
    }
    let run = 0;
    for (let c = 0; c < L; c++) {
      run += fillDiff[c];
      fillOut[c] = run > cap ? cap + 1 : run;
    }
    return total;
  }

  // Enumerate placements of `clue` consistent with `line`, up to `cap` of them.
  // Returns {placements, complete}: complete=false when the cap or the step
  // budget cut the enumeration short.
  function enumPlacements(line, clue, cap, stepBudget) {
    const L = line.length;
    const k = clue.length;
    const res = [];
    const cur = new Int8Array(L).fill(EMP);
    const suf = new Int32Array(k + 1);
    for (let j = k - 1; j >= 0; j--) suf[j] = suf[j + 1] + clue[j] + (j + 1 < k ? 1 : 0);
    let steps = 0;
    let cut = false;
    function rec(j, pos) {
      if (cut || res.length >= cap) return;
      if (++steps > stepBudget) {
        cut = true;
        return;
      }
      if (j === k) {
        for (let i = pos; i < L; i++) if (line[i] === FIL) return;
        res.push(cur.slice());
        return;
      }
      const len = clue[j];
      const last = j === k - 1;
      for (let s = pos; s + suf[j] <= L; s++) {
        if (cut || res.length >= cap) return;
        let bad = false;
        for (let i = pos; i < s; i++) {
          if (line[i] === FIL) {
            bad = true;
            break;
          }
        }
        if (bad) break;
        let ok = true;
        for (let i = s; i < s + len; i++) {
          if (line[i] === EMP) {
            ok = false;
            break;
          }
        }
        if (!ok) continue;
        if (!last && (s + len >= L || line[s + len] === FIL)) continue;
        for (let i = s; i < s + len; i++) cur[i] = FIL;
        rec(j + 1, last ? s + len : s + len + 1);
        for (let i = s; i < s + len; i++) cur[i] = EMP;
      }
    }
    rec(0, 0);
    return { placements: res, complete: !cut && res.length < cap };
  }

  // Propagate line solving to a fixed point. `st` carries the work budget.
  // Dirty flags limit re-solves to lines touched since the last pass.
  // Returns 'solved' | 'stuck' | 'contradiction' | 'budget'.
  function propagate(grid, st, rowDirty, colDirty) {
    const rd = rowDirty || new Uint8Array(H).fill(1);
    const cd = colDirty || new Uint8Array(W).fill(1);
    let changed = true;
    while (changed) {
      changed = false;
      for (let y = 0; y < H; y++) {
        if (!rd[y]) continue;
        rd[y] = 0;
        let unk = 0;
        for (let x = 0; x < W; x++) {
          const v = grid[y * W + x];
          lineBuf[x] = v;
          if (v === UNK) unk++;
        }
        if (unk === 0) continue;
        if (++st.work > st.limit) {
          st.over = true;
          return 'budget';
        }
        const line = lineBuf.subarray(0, W);
        const out = outBuf.subarray(0, W);
        if (!solveLine(line, rows[y], out)) return 'contradiction';
        for (let x = 0; x < W; x++) {
          if (out[x] !== UNK && out[x] !== line[x]) {
            grid[y * W + x] = out[x];
            cd[x] = 1;
            changed = true;
          }
        }
      }
      for (let x = 0; x < W; x++) {
        if (!cd[x]) continue;
        cd[x] = 0;
        let unk = 0;
        for (let y = 0; y < H; y++) {
          const v = grid[y * W + x];
          lineBuf[y] = v;
          if (v === UNK) unk++;
        }
        if (unk === 0) continue;
        if (++st.work > st.limit) {
          st.over = true;
          return 'budget';
        }
        const line = lineBuf.subarray(0, H);
        const out = outBuf.subarray(0, H);
        if (!solveLine(line, cols[x], out)) return 'contradiction';
        for (let y = 0; y < H; y++) {
          if (out[y] !== UNK && out[y] !== line[y]) {
            grid[y * W + x] = out[y];
            rd[y] = 1;
            changed = true;
          }
        }
      }
    }
    for (let i = 0; i < grid.length; i++) if (grid[i] === UNK) return 'stuck';
    return verify(puz, grid) ? 'solved' : 'contradiction';
  }

  // Probing: try every unknown cell both ways with propagation; a value that
  // contradicts is ruled out, and cells both trials agree on are fixed.
  // Runs under a soft work cap (st.probeLimit); hitting it just stops probing
  // (the grid keeps only sound deductions) and clears st.over.
  function probe(grid, st) {
    const fullLimit = st.limit;
    st.limit = Math.min(fullLimit, st.probeLimit);
    let moved = true;
    let result = 'stuck';
    while (moved) {
      moved = false;
      const s0 = propagate(grid, st);
      if (s0 !== 'stuck') {
        result = s0;
        break;
      }
      for (let cell = 0; cell < grid.length; cell++) {
        if (st.over) break;
        if (grid[cell] !== UNK) continue;
        const x = cell % W;
        const y = (cell / W) | 0;
        const gA = grid.slice();
        gA[cell] = FIL;
        const rdA = new Uint8Array(H);
        const cdA = new Uint8Array(W);
        rdA[y] = 1;
        cdA[x] = 1;
        const sA = propagate(gA, st, rdA, cdA);
        if (sA === 'solved') {
          grid.set(gA);
          result = 'solved';
          break;
        }
        const gB = grid.slice();
        gB[cell] = EMP;
        const rdB = new Uint8Array(H);
        const cdB = new Uint8Array(W);
        rdB[y] = 1;
        cdB[x] = 1;
        const sB = propagate(gB, st, rdB, cdB);
        if (sB === 'solved') {
          grid.set(gB);
          result = 'solved';
          break;
        }
        if (st.over) break;
        if (sA === 'contradiction' && sB === 'contradiction') {
          result = 'contradiction';
          break;
        }
        if (sA === 'contradiction') {
          grid.set(gB);
          moved = true;
        } else if (sB === 'contradiction') {
          grid.set(gA);
          moved = true;
        } else {
          let ch = false;
          for (let i = 0; i < grid.length; i++) {
            if (grid[i] === UNK && gA[i] !== UNK && gA[i] === gB[i]) {
              grid[i] = gA[i];
              ch = true;
            }
          }
          if (ch) {
            moved = true;
            const s2 = propagate(grid, st);
            if (s2 !== 'stuck') {
              result = s2;
              break;
            }
          }
        }
      }
      if (result !== 'stuck') break;
    }
    st.limit = fullLimit;
    if (st.over) st.over = false;
    return result;
  }

  function gatherLine(grid, isRow, idx, buf) {
    let unk = 0;
    if (isRow) {
      for (let x = 0; x < W; x++) {
        const v = grid[idx * W + x];
        buf[x] = v;
        if (v === UNK) unk++;
      }
    } else {
      for (let y = 0; y < H; y++) {
        const v = grid[y * W + idx];
        buf[y] = v;
        if (v === UNK) unk++;
      }
    }
    return unk;
  }

  function applyPlacement(grid, isRow, idx, placement) {
    const rd = new Uint8Array(H);
    const cd = new Uint8Array(W);
    if (isRow) {
      for (let x = 0; x < W; x++) {
        if (placement[x] !== grid[idx * W + x]) {
          grid[idx * W + x] = placement[x];
          cd[x] = 1;
        }
      }
    } else {
      for (let y = 0; y < H; y++) {
        if (placement[y] !== grid[y * W + idx]) {
          grid[y * W + idx] = placement[y];
          rd[y] = 1;
        }
      }
    }
    return { rd, cd };
  }

  // Pick the unsolved line with the fewest placements (count capped at 129),
  // looking only at the lines with the fewest unknown cells (counting every
  // line's placements each node is the dominant node cost). Returns
  // {isRow, idx, count} or null when no unknown cell is left.
  function bestLine(grid) {
    const tmpLine = new Int8Array(maxL);
    const cands = [];
    for (let y = 0; y < H; y++) {
      let unk = 0;
      for (let x = 0; x < W; x++) if (grid[y * W + x] === UNK) unk++;
      if (unk > 0) cands.push({ isRow: true, idx: y, unk });
    }
    for (let x = 0; x < W; x++) {
      let unk = 0;
      for (let y = 0; y < H; y++) if (grid[y * W + x] === UNK) unk++;
      if (unk > 0) cands.push({ isRow: false, idx: x, unk });
    }
    if (cands.length === 0) return null;
    cands.sort((a, b) => a.unk - b.unk || (a.isRow === b.isRow ? a.idx - b.idx : a.isRow ? -1 : 1));
    const short = cands.slice(0, 5);
    let best = null;
    for (const c of short) {
      const len = c.isRow ? W : H;
      const clue = c.isRow ? rows[c.idx] : cols[c.idx];
      gatherLine(grid, c.isRow, c.idx, tmpLine);
      const n = countPlacements(tmpLine.subarray(0, len), clue, 129);
      if (n < 2) continue;
      if (!best || n < best.count) best = { isRow: c.isRow, idx: c.idx, count: n };
      if (n === 2) break;
    }
    if (best) return best;
    // No counted line had >= 2 placements (all are 1-placement lines, which
    // propagation would already have forced): fall back to the most
    // constrained line for a cell branch.
    const c = short[0];
    return { isRow: c.isRow, idx: c.idx, count: 200 };
  }

  function dfsRest(grid, st) {
    const best = bestLine(grid);
    if (!best) return null;
    const len = best.isRow ? W : H;
    const clue = best.isRow ? rows[best.idx] : cols[best.idx];
    const tmpLine = new Int8Array(maxL);
    gatherLine(grid, best.isRow, best.idx, tmpLine);
    const line = tmpLine.subarray(0, len);
    if (best.count <= 128) {
      const { placements } = enumPlacements(line, clue, best.count, 20000);
      for (const p of placements) {
        const g2 = grid.slice();
        const { rd, cd } = applyPlacement(g2, best.isRow, best.idx, p);
        const r = dfsWithDirty(g2, st, rd, cd);
        if (r) return r;
        if (st.over) return null;
      }
      return null;
    }
    // Many placements: branch on the unknown cell of that line whose fill /
    // empty split over placements is most even (most informative binary
    // branch), trying the majority value first.
    const fillOut = new Int32Array(maxL);
    const total = lineMarginals(line, clue, 129, fillOut);
    let cell = -1;
    let cellFirst = FIL;
    let bestScore = -1;
    for (let i = 0; i < len; i++) {
      if (line[i] !== UNK) continue;
      const f = fillOut[i];
      const e = total - f;
      if (f <= 0 || e <= 0) continue;
      const score = f < e ? f : e;
      if (score > bestScore) {
        bestScore = score;
        cell = best.isRow ? best.idx * W + i : i * W + best.idx;
        cellFirst = f >= e ? FIL : EMP;
      }
    }
    if (cell < 0) {
      for (let i = 0; i < len; i++) {
        if (line[i] === UNK) {
          cell = best.isRow ? best.idx * W + i : i * W + best.idx;
          break;
        }
      }
    }
    if (cell < 0) return null;
    for (const v of [cellFirst, cellFirst === FIL ? EMP : FIL]) {
      const g2 = grid.slice();
      g2[cell] = v;
      const rd = new Uint8Array(H);
      const cd = new Uint8Array(W);
      rd[(cell / W) | 0] = 1;
      cd[cell % W] = 1;
      const r = dfsWithDirty(g2, st, rd, cd);
      if (r) return r;
      if (st.over) return null;
    }
    return null;
  }

  function dfsWithDirty(grid, st, rd, cd) {
    if (st.over) return null;
    if (++st.nodes > st.nodeLimit) {
      st.over = true;
      return null;
    }
    const status = propagate(grid, st, rd, cd);
    if (status === 'solved') return grid;
    if (status !== 'stuck') return null;
    return dfsRest(grid, st);
  }

  // ---- Belief propagation + decimation (for large puzzles) ----
  // Rows and columns pass log-odds messages via cells; each line's outgoing
  // message is its weighted-placement marginal (weighted forward/backward DP
  // with a cavity correction, so a cell's own incoming message is excluded).
  // Decimation then fixes the most certain cells in batches, re-running BP
  // from scratch (cold start) each round, with line solving after each fix.
  const bpEf = new Float64Array(maxL);
  const bpFf = new Float64Array(maxL);
  const bpF = new Float64Array((maxK + 1) * (maxL + 1));
  const bpB = new Float64Array((maxK + 1) * (maxL + 1));
  const bpDiff = new Float64Array(maxL + 1);
  const bpOut = new Float64Array(maxL);
  const bpProdPool = new Map();
  const bpProdDone = new Set();
  const bpLineBuf = new Int8Array(maxL);
  const bpLam = new Float64Array(maxL);

  function bpBlockProd(ff, len, L) {
    if (bpProdDone.has(len)) return bpProdPool.get(len);
    let arr = bpProdPool.get(len);
    if (!arr) {
      arr = new Float64Array(maxL + 1);
      bpProdPool.set(len, arr);
    }
    let prod = 1;
    let zeros = 0;
    for (let t = 0; t < len; t++) {
      if (ff[t] === 0) zeros++;
      else prod *= ff[t];
    }
    arr[0] = zeros > 0 ? 0 : prod;
    for (let s = 1; s + len <= L; s++) {
      const rem = ff[s - 1];
      const add = ff[s + len - 1];
      if (rem === 0) zeros--;
      else prod /= rem;
      if (add === 0) zeros++;
      else prod *= add;
      arr[s] = zeros > 0 ? 0 : prod;
    }
    bpProdDone.add(len);
    return arr;
  }

  // Posterior log-odds per cell of `line` under `clue`, given incoming
  // log-odds `lam` from the other lines. Returns bpOut (reused) or null when
  // the line has no consistent placement.
  function linePosterior(line, clue, lam) {
    const L = line.length;
    const k = clue.length;
    const W1 = L + 1;
    bpProdDone.clear();
    const ef = bpEf;
    const ff = bpFf;
    for (let i = 0; i < L; i++) {
      if (line[i] === FIL) {
        ef[i] = 0;
        ff[i] = 1;
      } else if (line[i] === EMP) {
        ef[i] = 1;
        ff[i] = 0;
      } else {
        ef[i] = 1;
        ff[i] = Math.exp(Math.max(-8, Math.min(8, lam[i])));
      }
    }
    const F = bpF;
    const B = bpB;
    F[0] = 1;
    for (let i = 1; i <= L; i++) F[i] = F[i - 1] * ef[i - 1];
    for (let j = 1; j <= k; j++) {
      const len = clue[j - 1];
      const base = j * W1;
      const bp = bpBlockProd(ff, len, L);
      for (let i = 0; i <= L; i++) {
        let v = 0;
        if (i > 0) v += F[base + i - 1] * ef[i - 1];
        const s = i - len;
        if (s >= 0) {
          const prod = bp[s];
          if (prod !== 0) {
            if (j === 1) v += F[s] * prod;
            else if (s >= 1) v += F[(j - 1) * W1 + s - 1] * ef[s - 1] * prod;
          }
        }
        F[base + i] = v;
      }
    }
    const Z = F[k * W1 + L];
    if (!(Z > 0)) return null;
    B[k * W1 + L] = 1;
    for (let i = L - 1; i >= 0; i--) B[k * W1 + i] = B[k * W1 + i + 1] * ef[i];
    for (let j = k - 1; j >= 0; j--) {
      const len = clue[j];
      const base = j * W1;
      const bp = bpBlockProd(ff, len, L);
      B[base + L] = 0;
      for (let i = L - 1; i >= 0; i--) {
        let v = 0;
        v += B[base + i + 1] * ef[i];
        const e = i + len;
        if (e <= L) {
          const prod = bp[i];
          if (prod !== 0) {
            if (j === k - 1) v += B[k * W1 + e] * prod;
            else if (e < L) v += B[(j + 1) * W1 + e + 1] * ef[e] * prod;
          }
        }
        B[base + i] = v;
      }
    }
    const diff = bpDiff;
    for (let i = 0; i <= L; i++) diff[i] = 0;
    for (let j = 0; j < k; j++) {
      const len = clue[j];
      const bp = bpBlockProd(ff, len, L);
      for (let s = 0; s + len <= L; s++) {
        const prod = bp[s];
        if (prod === 0) continue;
        let left;
        if (j === 0) left = F[s];
        else left = s >= 1 ? F[j * W1 + s - 1] * ef[s - 1] : 0;
        if (left === 0) continue;
        const e = s + len;
        let right;
        if (j === k - 1) right = B[k * W1 + e];
        else right = e < L ? B[(j + 1) * W1 + e + 1] * ef[e] : 0;
        if (right === 0) continue;
        const contrib = left * prod * right;
        diff[s] += contrib;
        diff[e] -= contrib;
      }
    }
    const out = bpOut;
    let run = 0;
    for (let c = 0; c < L; c++) {
      run += diff[c];
      const pFill = run / Z;
      const p = Math.max(1e-9, Math.min(1 - 1e-9, pFill));
      out[c] = Math.log(p / (1 - p));
    }
    return out;
  }

  // One BP sweep set: `iters` synchronous row+column passes over `grid`,
  // updating rowMsg/colMsg (damped, alpha 0.5), skipping fully known lines,
  // stopping early when messages converge. Counts linePosterior calls in
  // st.bpCalls; returns false when the BP call budget is exhausted.
  function runBP(grid, rowMsg, colMsg, iters, st) {
    const ALPHA = 0.5;
    for (let it = 0; it < iters; it++) {
      let maxChange = 0;
      for (let y = 0; y < H; y++) {
        let unk = 0;
        for (let x = 0; x < W; x++) {
          const v = grid[y * W + x];
          bpLineBuf[x] = v;
          bpLam[x] = colMsg[x][y];
          if (v === UNK) unk++;
        }
        if (unk === 0) continue;
        if (++st.bpCalls > st.bpCallLimit) return false;
        const post = linePosterior(bpLineBuf.subarray(0, W), rows[y], bpLam.subarray(0, W));
        if (!post) continue;
        for (let x = 0; x < W; x++) {
          const nv = (1 - ALPHA) * rowMsg[y][x] + ALPHA * (post[x] - bpLam[x]);
          const d = Math.abs(nv - rowMsg[y][x]);
          if (d > maxChange) maxChange = d;
          rowMsg[y][x] = nv;
        }
      }
      for (let x = 0; x < W; x++) {
        let unk = 0;
        for (let y = 0; y < H; y++) {
          const v = grid[y * W + x];
          bpLineBuf[y] = v;
          bpLam[y] = rowMsg[y][x];
          if (v === UNK) unk++;
        }
        if (unk === 0) continue;
        if (++st.bpCalls > st.bpCallLimit) return false;
        const post = linePosterior(bpLineBuf.subarray(0, H), cols[x], bpLam.subarray(0, H));
        if (!post) continue;
        for (let y = 0; y < H; y++) {
          const nv = (1 - ALPHA) * colMsg[x][y] + ALPHA * (post[y] - bpLam[y]);
          const d = Math.abs(nv - colMsg[x][y]);
          if (d > maxChange) maxChange = d;
          colMsg[x][y] = nv;
        }
      }
      if (maxChange < 0.02) break;
    }
    return true;
  }

  // Batched BP decimation: repeat {cold-start BP, fix the BATCH most certain
  // cells (propagating after each)} until solved, contradiction, or budget.
  // Returns 'solved' | 'contradiction' | 'stuck' | 'budget'. Mutates grid
  // with sound deductions only (a contradiction means some fixed belief was
  // wrong; the caller then falls back to DFS on the pre-decimation grid, so
  // this function works on a copy when the caller wants to keep the original).
  function bpDecimate(grid, st) {
    const BATCH = 80;
    const FIRST_ITERS = 30;
    const REFRESH_ITERS = 8;
    const MAX_ROUNDS = 40;
    const rowMsg = Array.from({ length: H }, () => new Float64Array(W));
    const colMsg = Array.from({ length: W }, () => new Float64Array(H));
    const beliefs = new Float64Array(W * H);
    for (let round = 0; round < MAX_ROUNDS; round++) {
      for (let y = 0; y < H; y++) rowMsg[y].fill(0);
      for (let x = 0; x < W; x++) colMsg[x].fill(0);
      if (!runBP(grid, rowMsg, colMsg, round === 0 ? FIRST_ITERS : REFRESH_ITERS, st)) return 'budget';
      for (let y = 0; y < H; y++) {
        for (let x = 0; x < W; x++) {
          const lo = rowMsg[y][x] + colMsg[x][y];
          beliefs[y * W + x] = 1 / (1 + Math.exp(-Math.max(-30, Math.min(30, lo))));
        }
      }
      const order = [];
      for (let i = 0; i < grid.length; i++) if (grid[i] === UNK) order.push(i);
      if (order.length === 0) return verify(puz, grid) ? 'solved' : 'contradiction';
      order.sort((a, b) => {
        const da = Math.abs(beliefs[a] - 0.5);
        const db = Math.abs(beliefs[b] - 0.5);
        return db - da || a - b;
      });
      let fixed = 0;
      for (const cell of order) {
        if (fixed >= BATCH) break;
        if (grid[cell] !== UNK) continue;
        const x = cell % W;
        const y = (cell / W) | 0;
        grid[cell] = beliefs[cell] >= 0.5 ? FIL : EMP;
        fixed++;
        const rd = new Uint8Array(H);
        const cd = new Uint8Array(W);
        rd[y] = 1;
        cd[x] = 1;
        const s = propagate(grid, st, rd, cd);
        if (s === 'solved') return 'solved';
        if (s === 'contradiction') return 'contradiction';
        if (s === 'budget' || st.over) return 'budget';
      }
      if (fixed === 0) return 'stuck';
    }
    return 'stuck';
  }

  function unkCount(grid) {
    let u = 0;
    for (let i = 0; i < grid.length; i++) if (grid[i] === UNK) u++;
    return u;
  }

  function solve(grid, st) {
    const s0 = propagate(grid, st);
    if (s0 === 'solved') return grid;
    if (s0 !== 'stuck') return null;
    if (st.bpCallLimit > 0) {
      // Large puzzle: try BP decimation on a copy; adopt it only if it solves.
      const g2 = grid.slice();
      const bd = bpDecimate(g2, st);
      if (bd === 'solved') {
        grid.set(g2);
        return grid;
      }
      if (st.over) return null;
      const s1 = propagate(grid, st);
      if (s1 === 'solved') return grid;
      if (s1 !== 'stuck') return null;
      return dfsRest(grid, st);
    }
    if (st.probeLimit > 0) {
      const sp = probe(grid, st);
      if (sp === 'solved') return grid;
      if (sp === 'contradiction' || st.over) return null;
      const s1 = propagate(grid, st);
      if (s1 === 'solved') return grid;
      if (s1 !== 'stuck') return null;
    }
    return dfsRest(grid, st);
  }

  return { solve };
}

// ---------------------------------------------------------------------------
// Driver: solve all instances, smallest first, with per-instance work budgets.
// ---------------------------------------------------------------------------
const IN = process.env.MAKEFUN_INPUT_DIR ?? '/input';
const OUT = process.env.MAKEFUN_OUTPUT_DIR ?? '/output';

const ids = readdirSync(IN).sort();
const jobs = [];
for (const id of ids) {
  const puz = parsePuzzle(readFileSync(join(IN, id, 'puzzle.txt'), 'utf8'));
  jobs.push({ id, puz, cells: puz.width * puz.height });
}
jobs.sort((a, b) => a.cells - b.cells || (a.id < b.id ? -1 : 1));

const GLOBAL_WORK_LIMIT = 250000;
let globalWork = 0;

for (const { id, puz, cells } of jobs) {
  const limit = cells > 3000 ? 30000 : Math.min(60000 + 150 * cells, 120000);
  const nodeLimit = cells > 3000 ? 4000 : 30000;
  const st = {
    work: 0,
    limit: Math.min(limit, GLOBAL_WORK_LIMIT - globalWork),
    nodes: 0,
    nodeLimit,
    over: false,
    probeLimit: cells > 3000 ? 0 : Math.min(60000 + 120 * cells, 90000),
    bpCalls: 0,
    bpCallLimit: cells > 3000 ? 24000 : 0,
  };
  const grid = new Int8Array(cells);
  let solved = null;
  if (st.limit > 0) {
    const solver = makeSolver(puz);
    solved = solver.solve(grid, st);
  }
  globalWork += st.work;
  const out = solved || grid;
  const lines = [];
  for (let y = 0; y < puz.height; y++) {
    let s = '';
    for (let x = 0; x < puz.width; x++) s += out[y * puz.width + x] === FIL ? '#' : '.';
    lines.push(s);
  }
  mkdirSync(join(OUT, id), { recursive: true });
  writeFileSync(join(OUT, id, 'solution.txt'), lines.join('\n') + '\n');
}
