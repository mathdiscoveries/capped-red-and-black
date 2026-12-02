#!/usr/bin/env python3
"""Generate pure-kernel Lean 4 certificate modules for Proposition prop:pi(1).

Emits `CappedRedBlack/PiGrids/Pi{a}_{b}.lean` for each of the 6 non-Wilkins
grids at w = 1/4:
  - Multi-step Howard PI gain grids: 2/7 (G_112), 3/10 (G_60), 6/19 (G_76)
  - Exact single-step tie grids:     4/11 (G_88), 5/13 (G_416), 2/5 (G_640)

All arithmetic uses exact Python `fractions.Fraction` and integers (zero floats).
Every certificate identity is verified in Python before writing `.lean` files,
and re-verified inside Lean's kernel via `decide +kernel` using O(1)-per-pair
two-pointer list walks (`checkZipChunk` and `checkHowardChunk` in `GridMdp.lean`).

Usage:
  python3 /path/to/tools/gen_pi_cert.py --all
  python3 /path/to/tools/gen_pi_cert.py -c 2/7
"""

import argparse
from fractions import Fraction
import importlib
import math
import os
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
LEAN_DIR = os.path.dirname(HERE)
PI_GRIDS_DIR = os.path.join(LEAN_DIR, 'CappedRedBlack', 'PiGrids')

HEADER = """/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import CappedRedBlack.GridMdp

import Mathlib.Tactic
"""

# (a, b, mult, need_pi, bell_parts, onestep_parts, row_chunk_size)
GRID_SPECS = [
    (2, 7, 16, True, 2, 2, 120),
    (3, 10, 6, True, 1, 1, 120),
    (6, 19, 4, True, 1, 1, 120),
    (4, 11, 8, True, 2, 2, 120),
    (5, 13, 32, True, 16, 16, 20),
    (2, 5, 128, True, 32, 32, 20),
]


# ---------------------------------------------------------------- exact solver


def frac_div(x, y):
    if y == 0:
        raise ZeroDivisionError('Division by zero')
    return Fraction(x.numerator * y.denominator, x.denominator * y.numerator)


def solve_linear_fraction(mat, rhs):
    n = len(rhs)
    aug = [list(mat[i]) + [rhs[i]] for i in range(n)]
    for col in range(n):
        piv = None
        for r in range(col, n):
            if aug[r][col] != 0:
                piv = r
                break
        if piv is None:
            raise ValueError('Singular linear system')
        if piv != col:
            aug[col], aug[piv] = aug[piv], aug[col]
        pv = aug[col][col]
        for j in range(col, n + 1):
            aug[col][j] = frac_div(aug[col][j], pv)
        for r in range(n):
            if r != col and aug[r][col] != 0:
                fac = aug[r][col]
                for j in range(col, n + 1):
                    aug[r][j] -= fac * aug[col][j]
    return [aug[i][n] for i in range(n)]


def tarjan_scc(states, trans):
    """Iterative Tarjan SCC returning components in reverse topological order."""
    state_set = set(states)
    index_counter = 0
    index = {}
    lowlink = {}
    stack = []
    on_stack = set()
    sccs = []

    for start in states:
        if start in index:
            continue
        call_stack = [(start, 0)]
        while call_stack:
            v, ni = call_stack[-1]
            if ni == 0:
                index[v] = index_counter
                lowlink[v] = index_counter
                index_counter += 1
                stack.append(v)
                on_stack.add(v)
            nbrs = [u for u in trans[v] if u in state_set]
            if ni < len(nbrs):
                call_stack[-1] = (v, ni + 1)
                w = nbrs[ni]
                if w not in index:
                    call_stack.append((w, 0))
                elif w in on_stack:
                    if index[w] < lowlink[v]:
                        lowlink[v] = index[w]
            else:
                call_stack.pop()
                if lowlink[v] == index[v]:
                    comp = []
                    while True:
                        w = stack.pop()
                        on_stack.remove(w)
                        comp.append(w)
                        if w == v:
                            break
                    sccs.append(comp)
                if call_stack:
                    parent = call_stack[-1][0]
                    if lowlink[v] < lowlink[parent]:
                        lowlink[parent] = lowlink[v]
    return sccs


def eval_policy_grid(N, policy, w_frac):
    wb = Fraction(1, 1) - w_frac
    states = list(range(1, N))
    trans = {i: (min(N, i + policy[i]), i - policy[i]) for i in states}
    vals = [Fraction(0, 1)] * (N + 1)
    vals[N] = Fraction(1, 1)
    for comp in tarjan_scc(states, trans):
        idx = {st: r for r, st in enumerate(comp)}
        m = len(comp)
        mat = [[Fraction(0, 1)] * m for _ in range(m)]
        rhs = [Fraction(0, 1)] * m
        for r, st in enumerate(comp):
            mat[r][r] = Fraction(1, 1)
            for nxt, p_wt in zip(trans[st], (w_frac, wb)):
                if nxt in idx:
                    mat[r][idx[nxt]] -= p_wt
                else:
                    rhs[r] += p_wt * vals[nxt]
        sol = solve_linear_fraction(mat, rhs)
        for r, st in enumerate(comp):
            vals[st] = sol[r]
    return vals


def common_den(vec):
    d = 1
    for v in vec:
        d = d * v.denominator // math.gcd(d, v.denominator)
    return d, [int(v * d) for v in vec]


def run_howard_trace(a, b, mult, w_frac=Fraction(1, 4)):
    N = mult * b
    c = mult * a
    wb = Fraction(1, 1) - w_frac
    pol = [0] + [min(i, N - i, c) for i in range(1, N)] + [0]
    policies = []
    values = []
    diffs = []
    while True:
        v = eval_policy_grid(N, pol, w_frac)
        policies.append(list(pol))
        values.append(list(v))
        new_pol = list(pol)
        diff_i = None
        for i in range(1, N):
            best_val = v[i]
            best_s = pol[i]
            for s in range(1, min(i, c) + 1):
                val = w_frac * v[min(N, i + s)] + wb * v[i - s]
                if val > best_val:
                    best_val = val
                    best_s = s
            if best_s != pol[i]:
                new_pol[i] = best_s
                if diff_i is None:
                    diff_i = i
        if diff_i is None:
            break
        diffs.append(diff_i)
        pol = new_pol
    return N, c, policies, values, diffs


def verify_and_extract(a, b, mult, need_pi, verify_engine=None):
    w = Fraction(1, 4)
    N, c, policies, values, diffs = run_howard_trace(a, b, mult, w)
    q_frac = values[0]
    v_opt_frac = values[-1]
    pol_opt = policies[-1]

    if verify_engine is not None:
        rec = verify_engine.pi_summary(a, b, mult, w)
        assert rec['grid'] == N
        assert rec['iters'] == len(policies)
        assert rec['q_bold'] == q_frac
        assert rec['v_opt'] == v_opt_frac
        assert rec['policy'] == pol_opt

    dQ, Q = common_den(q_frac)
    dV, V = common_den(v_opt_frac)
    assert len(Q) == N + 1 and Q[0] == 0 and Q[N] == dQ
    assert len(V) == N + 1 and V[0] == 0 and V[N] == dV
    assert all(V[i] <= V[i + 1] for i in range(N)), f'{a}/{b}: V_opt not monotone'

    # Bold harmonic check
    for i in range(1, N):
        s = min(i, N - i, c)
        assert 4 * Q[i] == Q[i + s] + 3 * Q[i - s]

    # Optimal policy harmonic + Bellman check
    for i in range(1, N):
        assert 0 <= V[i] <= dV
        assert 1 <= pol_opt[i] <= min(i, c)
        assert 4 * V[i] == V[min(N, i + pol_opt[i])] + 3 * V[i - pol_opt[i]]
        for s in range(1, min(i, N - i, c) + 1):
            assert V[i + s] + 3 * V[i - s] <= 4 * V[i]

    # Best one-step excess
    best_e = Fraction(0, 1)
    e_wit = None
    for i in range(1, N):
        for s in range(1, min(i, N - i, c) + 1):
            ex = Fraction(1, 4) * q_frac[i + s] + Fraction(3, 4) * q_frac[i - s] - q_frac[i]
            if ex > best_e:
                best_e = ex
                e_wit = (i, s)
    assert best_e > 0 and e_wit is not None
    assert (4 * dQ) % best_e.denominator == 0
    scale = (4 * dQ) // best_e.denominator
    e_scaled = best_e.numerator * scale
    for i in range(1, N):
        for s in range(1, min(i, N - i, c) + 1):
            assert Q[i + s] + 3 * Q[i - s] <= 4 * Q[i] + e_scaled
    ei, es = e_wit
    assert Q[ei + es] + 3 * Q[ei - es] == 4 * Q[ei] + e_scaled

    # Grid gap
    best_g = Fraction(0, 1)
    g_wit = None
    for i in range(1, N):
        gap = v_opt_frac[i] - q_frac[i]
        if gap > best_g:
            best_g = gap
            g_wit = i
    assert best_g > 0 and g_wit is not None
    for i in range(1, N):
        assert best_g.denominator * (V[i] * dQ) <= (
            best_g.numerator * (dV * dQ) + best_g.denominator * (Q[i] * dV)
        )
    assert best_g.denominator * (V[g_wit] * dQ) == (
        best_g.numerator * (dV * dQ) + best_g.denominator * (Q[g_wit] * dV)
    )

    # Intermediate Howard steps (if need_pi)
    steps = []
    if need_pi:
        for k in range(len(policies)):
            dk, Vk = common_den(values[k])
            assert len(Vk) == N + 1 and Vk[0] == 0 and Vk[N] == dk
            for i in range(1, N):
                assert 0 <= Vk[i] <= dk
                assert 1 <= policies[k][i] <= min(i, c)
                assert 4 * Vk[i] == Vk[min(N, i + policies[k][i])] + 3 * Vk[i - policies[k][i]]
            steps.append((dk, Vk, policies[k]))
        for k in range(len(policies) - 1):
            dk, Vk, pk = steps[k]
            _, _, pk1 = steps[k + 1]
            for i in range(1, N):
                best_v = 4 * Vk[i]
                best_s = pk[i]
                for s in range(1, min(i, c) + 1):
                    val = Vk[min(N, i + s)] + 3 * Vk[i - s]
                    if val > best_v:
                        best_v = val
                        best_s = s
                assert best_s == pk1[i]
            di = diffs[k]
            assert 0 < di < N and pk1[di] != pk[di]

    return {
        'a': a,
        'b': b,
        'mult': mult,
        'N': N,
        'c': c,
        'dQ': dQ,
        'Q': Q,
        'dV': dV,
        'V': V,
        'pol_opt': pol_opt,
        'e': best_e,
        'scale': scale,
        'e_scaled': e_scaled,
        'e_wit': e_wit,
        'g': best_g,
        'g_wit': g_wit,
        'need_pi': need_pi,
        'n_iters': len(policies),
        'steps': steps,
        'diffs': diffs,
    }


# ---------------------------------------------------------------- Lean emitter


def format_nat_list(vals, per_line=8):
    lines = []
    for i in range(0, len(vals), per_line):
        chunk = ', '.join(str(x) for x in vals[i : i + per_line])
        lines.append('  ' + chunk)
    return '[\n' + ',\n'.join(lines) + '\n]'


def split_fixed_ranges(start, total, chunk_size):
    """Split [start, start + total) into contiguous (s, cnt) chunks of size <= chunk_size."""
    chunks = []
    cur = start
    rem = total
    while rem > 0:
        cnt = min(chunk_size, rem)
        chunks.append((cur, cnt))
        cur += cnt
        rem -= cnt
    return chunks


def split_weighted_ranges(N, c, parts, cap_only=False):
    """Split [1, N) into `parts` chunks with roughly equal sum of min(i, N - i, c) or min(i, c)."""
    rows = list(range(1, N))
    weights = [min(i, c) if cap_only else min(i, N - i, c) for i in rows]
    total = sum(weights)
    chunks = []
    k = 0
    acc = 0
    start = 1
    for i, wt in zip(rows, weights):
        acc += wt
        if acc * parts >= total * (k + 1) or i == N - 1:
            k += 1
            chunks.append((start, i + 1 - start))
            start = i + 1
    assert chunks[0][0] == 1
    assert chunks[-1][0] + chunks[-1][1] == N
    for idx in range(len(chunks) - 1):
        assert chunks[idx][0] + chunks[idx][1] == chunks[idx + 1][0]
    return chunks


def combine_forall_split(part_exprs):
    """Combine `∀ i, a ≤ i → i < b → P i` proofs with `forall_range_split`."""
    expr = part_exprs[0]
    for e in part_exprs[1:]:
        expr = f'forall_range_split ({expr}) ({e})'
    return expr


def emit_chunked_range_all(lines, prefix, pred_expr, N, chunk_size):
    chunks = split_fixed_ranges(1, N - 1, chunk_size)
    names = []
    for idx, (s, cnt) in enumerate(chunks, 1):
        nm = f'{prefix}_part{idx}'
        names.append(nm)
        lines.append(
            f'private theorem {nm} :\n'
            f'    (List.range\' {s} {cnt}).all ({pred_expr}) = true := by\n'
            f'  decide +kernel\n'
        )
    if len(names) == 1:
        lines.append(
            f'private theorem {prefix}_all :\n'
            f'    (List.range\' 1 {N - 1}).all ({pred_expr}) = true :=\n'
            f'  {names[0]}\n'
        )
    else:
        body = []
        level = [(nm, s, cnt) for nm, (s, cnt) in zip(names, chunks)]
        step_id = 0
        while len(level) > 1:
            nxt = []
            i = 0
            while i < len(level):
                if i + 1 < len(level):
                    (n1, s1, c1), (n2, s2, c2) = level[i], level[i + 1]
                    assert s1 + c1 == s2
                    if len(level) == 2:
                        body.append(f'  exact range\'_all_of_split_eq rfl rfl {n1} {n2}')
                        nxt.append((None, s1, c1 + c2))
                    else:
                        step_id += 1
                        mn = f'm{step_id}'
                        body.append(
                            f'  have {mn} : (List.range\' {s1} {c1 + c2}).all ({pred_expr}) = true :=\n'
                            f'    range\'_all_of_split_eq rfl rfl {n1} {n2}'
                        )
                        nxt.append((mn, s1, c1 + c2))
                    i += 2
                else:
                    nxt.append(level[i])
                    i += 1
            level = nxt
        lines.append(
            f'private theorem {prefix}_all :\n'
            f'    (List.range\' 1 {N - 1}).all ({pred_expr}) = true := by\n'
            + '\n'.join(body) + '\n'
        )


def emit_lean(data, bell_parts, onestep_parts, row_chunk_size):
    a, b, N, c = data['a'], data['b'], data['N'], data['c']
    dQ, Q = data['dQ'], data['Q']
    dV, V, pol_opt = data['dV'], data['V'], data['pol_opt']
    e_frac, scale, e_scaled = data['e'], data['scale'], data['e_scaled']
    ei, es = data['e_wit']
    g_frac, gi = data['g'], data['g_wit']
    need_pi = data['need_pi']
    n_iters = data['n_iters']
    tag = f'{a}_{b}'
    mod_ns = f'Pi{tag}'

    lines = [HEADER]
    kind = (
        f'{n_iters}-iteration Howard PI gain'
        if need_pi
        else 'exact single-step tie'
    )
    lines.append(
        f'/-!\n'
        f'# Pure-kernel PI grid certificate for `L = {a}/{b}` on `G_{{{N}}}` (`c = {c}`, {kind})\n\n'
        f'Generated by `tools/gen_pi_cert.py`. Every table identity and two-pointer scan is\n'
        f'checked in the Lean kernel by `decide +kernel` with zero `sorry` and zero `native_decide`.\n'
        f'-/\n\n'
        f'@[expose] public section\n\n'
        f'namespace CappedRedBlack.{mod_ns}\n'
    )

    # Data lists: Q, V_opt, pol_opt (plus intermediate steps for need_pi)
    lines.append(f'/-- Bold-play value numerators on `G_{{{N}}}` over `dQ = {dQ}`. -/')
    lines.append(f'private noncomputable def qList : List ℕ :=\n{format_nat_list(Q)}\n')
    lines.append(f'/-- Optimal value numerators on `G_{{{N}}}` over `dV = {dV}`. -/')
    lines.append(f'private noncomputable def vList : List ℕ :=\n{format_nat_list(V)}\n')
    lines.append(f'/-- Optimal stationary stake policy on `G_{{{N}}}`. -/')
    lines.append(f'private noncomputable def pList : List ℕ :=\n{format_nat_list(pol_opt, per_line=16)}\n')

    if need_pi:
        # Emit intermediate steps k = 1 .. m - 1 (step 0 is bold/qList, step m is pList/vList)
        m = n_iters - 1
        for k in range(1, m):
            dk, Vk, pk = data['steps'][k]
            lines.append(f'/-- Howard step {k} value numerators over `dV_{k} = {dk}`. -/')
            lines.append(f'private noncomputable def v{k}List : List ℕ :=\n{format_nat_list(Vk)}\n')
            lines.append(f'/-- Howard step {k} stationary policy. -/')
            lines.append(f'private noncomputable def p{k}List : List ℕ :=\n{format_nat_list(pk, per_line=16)}\n')

    # Lengths & endpoints
    lines.append(
        f'private theorem qList_len : qList.length = {N + 1} := by decide +kernel\n'
        f'private theorem qList_0 : qList.getD 0 0 = 0 := by decide +kernel\n'
        f'private theorem qList_N : qList.getD {N} 0 = {dQ} := by decide +kernel\n'
        f'private theorem vList_len : vList.length = {N + 1} := by decide +kernel\n'
        f'private theorem vList_0 : vList.getD 0 0 = 0 := by decide +kernel\n'
        f'private theorem vList_N : vList.getD {N} 0 = {dV} := by decide +kernel\n'
        f'private theorem vList_mono : checkMonoList vList = true := by decide +kernel\n'
    )

    if need_pi:
        m = n_iters - 1
        for k in range(1, m):
            dk, _, _ = data['steps'][k]
            lines.append(
                f'private theorem v{k}List_len : v{k}List.length = {N + 1} := by decide +kernel\n'
                f'private theorem v{k}List_0 : v{k}List.getD 0 0 = 0 := by decide +kernel\n'
                f'private theorem v{k}List_N : v{k}List.getD {N} 0 = {dk} := by decide +kernel\n'
            )

    # Bold-play harmonicity
    emit_chunked_range_all(
        lines,
        'bold',
        f'boldRowOK {N} {c} (fun i => qList.getD i 0)',
        N,
        row_chunk_size,
    )
    lines.append(
        f'private theorem bold_val_raw :\n'
        f'    ∀ i : ℕ, i ≤ {N} →\n'
        f'      boldValue ((({c} : ℕ) : ℝ) / (({N} : ℕ) : ℝ)) (1 / 4) ((i : ℝ) / (({N} : ℕ) : ℝ)) =\n'
        f'        ((qList.getD i 0 : ℕ) : ℝ) / (({dQ} : ℕ) : ℝ) :=\n'
        f'  boldValue_grid_eq_of_natCert (N := {N}) (c := {c}) (dQ := {dQ})\n'
        f'    (Q := fun i => qList.getD i 0) (by omega) (by omega) (by omega) qList_0 qList_N bold_all\n'
    )
    lines.append(
        f'private theorem bold_val :\n'
        f'    ∀ i : ℕ, i ≤ {N} →\n'
        f'      boldValue (({a} : ℝ) / ({b} : ℝ)) (1 / 4) ((i : ℝ) / (({N} : ℕ) : ℝ)) =\n'
        f'        ((qList.getD i 0 : ℕ) : ℝ) / (({dQ} : ℕ) : ℝ) := by\n'
        f'  have hL : (({c} : ℕ) : ℝ) / (({N} : ℕ) : ℝ) = ({a} : ℝ) / ({b} : ℝ) := by norm_num\n'
        f'  intro i hi\n'
        f'  rw [← hL]\n'
        f'  exact bold_val_raw i hi\n'
    )

    # Optimal policy harmonicity
    emit_chunked_range_all(
        lines,
        'pol_opt',
        f'policyRowOK {N} {c} {dV} (fun i => pList.getD i 0) (fun i => vList.getD i 0)',
        N,
        row_chunk_size,
    )

    # Bellman excessiveness chunks
    bell_chunks = split_weighted_ranges(N, c, bell_parts)
    bell_exprs = []
    for idx, (s, cnt) in enumerate(bell_chunks, 1):
        nm = f'bell_part{idx}'
        lines.append(
            f'private theorem {nm} :\n'
            f'    checkZipChunk {N} {c} 0 {s} {cnt} vList = true := by\n'
            f'  decide +kernel\n'
        )
        bell_exprs.append(f'checkZipChunk_sound vList_len (by omega) {nm}')
    lines.append(
        f'private theorem bell_all :\n'
        f'    ∀ i, 1 ≤ i → i < {N} → ∀ s, 1 ≤ s → s ≤ min i (min ({N} - i) {c}) →\n'
        f'      vList.getD (i + s) 0 + 3 * vList.getD (i - s) 0 ≤ 4 * vList.getD i 0 :=\n'
        f'  {combine_forall_split(bell_exprs)}\n'
    )

    lines.append(
        f'private theorem opt_cert :\n'
        f'    (∀ i, i ≤ {N} → gridPolicyValue (1 / 4) {N} (fun j => pList.getD j 0) i =\n'
        f'      ((vList.getD i 0 : ℕ) : ℝ) / (({dV} : ℕ) : ℝ)) ∧\n'
        f'    (∀ i, i ≤ {N} → gridOptValue (1 / 4) {N} {c} i =\n'
        f'      ((vList.getD i 0 : ℕ) : ℝ) / (({dV} : ℕ) : ℝ)) ∧\n'
        f'    (∀ i, 0 < i → i < {N} →\n'
        f'      howardImprove (1 / 4) {N} {c} (fun j => pList.getD j 0) i = pList.getD i 0) :=\n'
        f'  gridOptValue_eq_of_zipCert (by omega) (by omega) vList_len vList_0 vList_N\n'
        f'    vList_mono pol_opt_all bell_all\n'
    )

    # One-step excess chunks
    os_chunks = split_weighted_ranges(N, c, onestep_parts)
    os_exprs = []
    for idx, (s, cnt) in enumerate(os_chunks, 1):
        nm = f'onestep_part{idx}'
        lines.append(
            f'private theorem {nm} :\n'
            f'    checkZipChunk {N} {c} {e_scaled} {s} {cnt} qList = true := by\n'
            f'  decide +kernel\n'
        )
        os_exprs.append(f'checkZipChunk_sound qList_len (by omega) {nm}')
    lines.append(
        f'private theorem onestep_all :\n'
        f'    ∀ i, 1 ≤ i → i < {N} → ∀ s, 1 ≤ s → s ≤ min i (min ({N} - i) {c}) →\n'
        f'      qList.getD (i + s) 0 + 3 * qList.getD (i - s) 0 ≤\n'
        f'        4 * qList.getD i 0 + {e_frac.numerator} * {scale} := by\n'
        f'  have hsc : {e_frac.numerator} * {scale} = {e_scaled} := by decide\n'
        f'  rw [hsc]\n'
        f'  exact {combine_forall_split(os_exprs)}\n'
    )
    lines.append(
        f'private theorem excess_att :\n'
        f'    qList.getD ({ei} + {es}) 0 + 3 * qList.getD ({ei} - {es}) 0 =\n'
        f'      4 * qList.getD {ei} 0 + {e_frac.numerator} * {scale} := by\n'
        f'  decide +kernel\n'
    )

    # Grid gap chunks
    emit_chunked_range_all(
        lines,
        'gap',
        f'gapRowOK {dV} {dQ} {g_frac.numerator} {g_frac.denominator} '
        f'(fun i => vList.getD i 0) (fun i => qList.getD i 0)',
        N,
        row_chunk_size,
    )
    lines.append(
        f'private theorem gap_att :\n'
        f'    {g_frac.denominator} * (vList.getD {gi} 0 * {dQ}) =\n'
        f'      {g_frac.numerator} * ({dV} * {dQ}) + {g_frac.denominator} * (qList.getD {gi} 0 * {dV}) := by\n'
        f'  decide +kernel\n'
    )

    # Intermediate Howard sweeps for need_pi
    if need_pi:
        m = n_iters - 1

        def pol_expr(k):
            if k == 0:
                return f'(fun i => min i (min ({N} - i) {c}))'
            if k == m:
                return '(fun i => pList.getD i 0)'
            return f'(fun i => p{k}List.getD i 0)'

        def vlist_name(k):
            if k == 0:
                return 'qList'
            if k == m:
                return 'vList'
            return f'v{k}List'

        def dv_val(k):
            return data['steps'][k][0]

        # Intermediate policy harmonicities k = 1 .. m - 1
        for k in range(1, m):
            dk = dv_val(k)
            emit_chunked_range_all(
                lines,
                f'pol_{k}',
                f'policyRowOK {N} {c} {dk} {pol_expr(k)} (fun i => {vlist_name(k)}.getD i 0)',
                N,
                row_chunk_size,
            )

        # Sweep checks k = 0 .. m - 1 (chunked when onestep_parts > 2 so kernel stays fast)
        sweep_parts = onestep_parts if onestep_parts > 2 else 1
        sweep_chunks = split_weighted_ranges(N, c, sweep_parts, cap_only=True)
        for k in range(m):
            dk = dv_val(k)
            vl = vlist_name(k)
            di = data['diffs'][k]
            if len(sweep_chunks) == 1:
                lines.append(
                    f'private theorem sweep_{k} :\n'
                    f'    checkHowardChunk {N} {c} {dk} {pol_expr(k)} {pol_expr(k + 1)} 1 {N - 1} {vl} = true := by\n'
                    f'  decide +kernel\n'
                )
            else:
                for idx, (s_st, cnt) in enumerate(sweep_chunks, 1):
                    lines.append(
                        f'private theorem sweep_{k}_part{idx} :\n'
                        f'    checkHowardChunk {N} {c} {dk} {pol_expr(k)} {pol_expr(k + 1)} {s_st} {cnt} {vl} = true := by\n'
                        f'  decide +kernel\n'
                    )
            lines.append(
                f'private theorem diff_{k} :\n'
                f'    {pol_expr(k + 1)} {di} ≠ {pol_expr(k)} {di} := by\n'
                f'  decide +kernel\n'
            )

        # Chain of howardPolicy identifications
        lines.append(
            f'private theorem hv_0 :\n'
            f'    ∀ i, i ≤ {N} →\n'
            f'      gridPolicyValue (1 / 4) {N} (howardPolicy (1 / 4) {N} {c} 0) i =\n'
            f'        ((qList.getD i 0 : ℕ) : ℝ) / (({dQ} : ℕ) : ℝ) := by\n'
            f'  intro i hi\n'
            f'  change gridPolicyValue (1 / 4) {N} (fun j => min j (min ({N} - j) {c})) i = _\n'
            f'  rw [gridPolicyValue_bold_eq_boldValue ⟨by norm_num, by norm_num⟩ (by omega) (by omega) i hi]\n'
            f'  exact bold_val_raw i hi\n'
        )
        lines.append(
            f'private theorem hp_0 :\n'
            f'    ∀ i, 0 < i → i < {N} → howardPolicy (1 / 4) {N} {c} 0 i = {pol_expr(0)} i :=\n'
            f'  fun _ _ _ => rfl\n'
        )
        for k in range(m):
            dk = dv_val(k)
            vl = vlist_name(k)
            if len(sweep_chunks) == 1:
                hchk_line = (
                    f'  have hchk := checkHowardChunk_sound (by omega) {vl}_len {vl}_N\n'
                    f'    (by omega) (by omega) hval_eq sweep_{k}\n'
                )
            else:
                part_exprs = [
                    f'checkHowardChunk_sound (by omega) {vl}_len {vl}_N (by omega) (by omega) hval_eq sweep_{k}_part{idx}'
                    for idx in range(1, len(sweep_chunks) + 1)
                ]
                hchk_line = f'  have hchk := {combine_forall_split(part_exprs)}\n'
            lines.append(
                f'private theorem hp_{k + 1} :\n'
                f'    ∀ i, 0 < i → i < {N} → howardPolicy (1 / 4) {N} {c} {k + 1} i = {pol_expr(k + 1)} i := by\n'
                f'  have hval_eq : ∀ j, j ≤ {N} →\n'
                f'      gridPolicyValue (1 / 4) {N} {pol_expr(k)} j =\n'
                f'        (({vl}.getD j 0 : ℕ) : ℝ) / (({dk} : ℕ) : ℝ) := by\n'
                f'    intro j hj\n'
                f'    rw [← gridPolicyValue_congr hp_{k} j]\n'
                f'    exact hv_{k} j hj\n'
                f'{hchk_line}'
                f'  intro i hi0 hiN\n'
                f'  change howardImprove (1 / 4) {N} {c} (howardPolicy (1 / 4) {N} {c} {k}) i = _\n'
                f'  rw [howardImprove_congr hp_{k} i hi0 hiN]\n'
                f'  exact hchk i (by omega) (by omega)\n'
            )
            if k + 1 < m:
                dk1 = dv_val(k + 1)
                vl1 = vlist_name(k + 1)
                lines.append(
                    f'private theorem hv_{k + 1} :\n'
                    f'    ∀ i : ℕ, i ≤ {N} →\n'
                    f'      gridPolicyValue (1 / 4) {N} (howardPolicy (1 / 4) {N} {c} {k + 1}) i =\n'
                    f'        (({vl1}.getD i 0 : ℕ) : ℝ) / (({dk1} : ℕ) : ℝ) := by\n'
                    f'  have hcert := (gridPolicyValue_eq_of_natCert (N := {N}) (c := {c}) (dV := {dk1})\n'
                    f'    (pol := {pol_expr(k + 1)}) (V := fun i => {vl1}.getD i 0)\n'
                    f'    (by omega) (by omega) {vl1}_0 {vl1}_N pol_{k + 1}_all).2\n'
                    f'  intro i hi\n'
                    f'  rw [gridPolicyValue_congr hp_{k + 1} i]\n'
                    f'  exact hcert i hi\n'
                )
            else:
                lines.append(
                    f'private theorem hv_{m} :\n'
                    f'    ∀ i, i ≤ {N} →\n'
                    f'      gridPolicyValue (1 / 4) {N} (howardPolicy (1 / 4) {N} {c} {m}) i =\n'
                    f'        ((vList.getD i 0 : ℕ) : ℝ) / (({dV} : ℕ) : ℝ) := by\n'
                    f'  intro i hi\n'
                    f'  rw [gridPolicyValue_congr hp_{m} i]\n'
                    f'  exact opt_cert.1 i hi\n'
                )

    lines.append(f'end CappedRedBlack.{mod_ns}\n')
    lines.append('namespace CappedRedBlack\n')

    if need_pi:
        m = n_iters - 1
        diff_cases = []
        for k in range(m):
            di = data['diffs'][k]
            diff_cases.append(
                f'    · refine ⟨{di}, by omega, by omega, ?_⟩\n'
                f'      rw [{mod_ns}.hp_{k + 1} {di} (by omega) (by omega),\n'
                f'          {mod_ns}.hp_{k} {di} (by omega) (by omega)]\n'
                f'      exact {mod_ns}.diff_{k}'
            )
        diff_body = '\n'.join(diff_cases)
        lines.append(
            f'/-- Howard policy iteration for `L = {a}/{b}` on `G_{{{N}}}` (`c = {c}`, `w = 1/4`)\n'
            f'takes exactly `{n_iters}` iterations. -/\n'
            f'theorem pi_{tag}_howard : HowardIterations (1 / 4) {N} {c} {n_iters} := by\n'
            f'  refine ⟨{m}, rfl, ?_, ?_, ?_⟩\n'
            f'  · intro j hj\n'
            f'    interval_cases j\n'
            f'{diff_body}\n'
            f'  · intro i hi0 hiN\n'
            f'    change howardImprove (1 / 4) {N} {c} (howardPolicy (1 / 4) {N} {c} {m}) i =\n'
            f'      howardPolicy (1 / 4) {N} {c} {m} i\n'
            f'    rw [howardImprove_congr {mod_ns}.hp_{m} i hi0 hiN,\n'
            f'        {mod_ns}.hp_{m} i hi0 hiN]\n'
            f'    exact {mod_ns}.opt_cert.2.2 i hi0 hiN\n'
            f'  · intro i hi\n'
            f'    rw [{mod_ns}.hv_{m} i hi, {mod_ns}.opt_cert.2.1 i hi]\n'
        )

    lines.append(
        f'/-- Best one-step Bellman excess for `L = {a}/{b}` on `G_{{{N}}}` (`c = {c}`, `w = 1/4`). -/\n'
        f'theorem pi_{tag}_excess :\n'
        f'    IsBestOneStepExcess ({a} / {b}) (1 / 4) {N} {c} ({e_frac.numerator} / {e_frac.denominator}) := by\n'
        f'  have h := isBestOneStepExcess_of_zipCert\n'
        f'    (L := ({a} : ℝ) / ({b} : ℝ)) (N := {N}) (c := {c}) (dQ := {dQ})\n'
        f'    (eNum := {e_frac.numerator}) (eDen := {e_frac.denominator}) (scale := {scale})\n'
        f'    (iStar := {ei}) (sStar := {es}) (Q := fun i => {mod_ns}.qList.getD i 0)\n'
        f'    (by omega) (by omega) (by decide) {mod_ns}.bold_val {mod_ns}.onestep_all\n'
        f'    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) {mod_ns}.excess_att\n'
        f'  push_cast at h\n'
        f'  exact h\n'
    )

    lines.append(
        f'/-- Grid optimality gap for `L = {a}/{b}` on `G_{{{N}}}` (`c = {c}`, `w = 1/4`). -/\n'
        f'theorem pi_{tag}_gap :\n'
        f'    IsGridGap ({a} / {b}) (1 / 4) {N} {c} ({g_frac.numerator} / {g_frac.denominator}) := by\n'
        f'  have h := isGridGap_of_natCert\n'
        f'    (L := ({a} : ℝ) / ({b} : ℝ)) (N := {N}) (c := {c}) (dV := {dV}) (dQ := {dQ})\n'
        f'    (gNum := {g_frac.numerator}) (gDen := {g_frac.denominator}) (iStar := {gi})\n'
        f'    (V := fun i => {mod_ns}.vList.getD i 0) (Q := fun i => {mod_ns}.qList.getD i 0)\n'
        f'    (by omega) (by omega) (by omega) {mod_ns}.opt_cert.2.1 {mod_ns}.bold_val {mod_ns}.gap_all\n'
        f'    (by omega) (by omega) {mod_ns}.gap_att\n'
        f'  push_cast at h\n'
        f'  exact h\n'
    )

    lines.append(
        f'/-- Exact grid-gap attainment at `i* = {gi}` for `L = {a}/{b}` on `G_{{{N}}}` (`c = {c}`, `w = 1/4`). -/\n'
        f'theorem pi_{tag}_gap_att :\n'
        f'    gridOptValue (1 / 4) {N} {c} {gi} -\n'
        f'        boldValue ({a} / {b}) (1 / 4) (({gi} : ℝ) / (({N} : ℕ) : ℝ)) =\n'
        f'      {g_frac.numerator} / {g_frac.denominator} := by\n'
        f'  have hv := {mod_ns}.opt_cert.2.1 {gi} (by omega)\n'
        f'  have hb := {mod_ns}.bold_val {gi} (by omega)\n'
        f'  have hatt := {mod_ns}.gap_att\n'
        f'  generalize {mod_ns}.vList.getD {gi} 0 = v at hv hatt\n'
        f'  generalize {mod_ns}.qList.getD {gi} 0 = q at hb hatt\n'
        f'  push_cast at hv hb ⊢\n'
        f'  rw [hv, hb]\n'
        f'  have hR : ({g_frac.denominator} : ℝ) * ((v : ℝ) * ({dQ} : ℝ)) =\n'
        f'      ({g_frac.numerator} : ℝ) * (({dV} : ℝ) * ({dQ} : ℝ)) +\n'
        f'        ({g_frac.denominator} : ℝ) * ((q : ℝ) * ({dV} : ℝ)) := by\n'
        f'    exact_mod_cast hatt\n'
        f'  have hdVne : ({dV} : ℝ) ≠ 0 := by norm_num\n'
        f'  have hdQne : ({dQ} : ℝ) ≠ 0 := by norm_num\n'
        f'  have hgne : ({g_frac.denominator} : ℝ) ≠ 0 := by norm_num\n'
        f'  field_simp [hdVne, hdQne, hgne]\n'
        f'  linarith\n'
    )

    lines.append('end CappedRedBlack\n')
    return '\n'.join(lines)


def main():
    p = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    p.add_argument('-c', '--cap', help='Single cap a/b to generate (e.g. 2/7)')
    p.add_argument('--all', action='store_true', help='Generate all 6 PiGrids modules')
    p.add_argument('--engine', help='Optional path to directory containing crb_exact.py for cross-check')
    p.add_argument('--outdir', default=PI_GRIDS_DIR, help='Output directory for Pi*.lean files')
    args = p.parse_args()

    if not args.all and not args.cap:
        p.error('Specify --all or -c a/b')

    verify_engine = None
    if args.engine:
        sys.path.insert(0, args.engine)
        verify_engine = importlib.import_module('crb_exact')

    os.makedirs(args.outdir, exist_ok=True)
    selected = GRID_SPECS
    if args.cap:
        ca, cb = map(int, args.cap.split('/'))
        selected = [s for s in GRID_SPECS if s[0] == ca and s[1] == cb]
        if not selected:
            p.error(f'Unknown cap {args.cap}; expected one of {[f"{s[0]}/{s[1]}" for s in GRID_SPECS]}')

    for a, b, mult, need_pi, bell_parts, onestep_parts, row_chunk_size in selected:
        data = verify_and_extract(a, b, mult, need_pi, verify_engine=verify_engine)
        content = emit_lean(data, bell_parts, onestep_parts, row_chunk_size)
        out_path = os.path.join(args.outdir, f'Pi{a}_{b}.lean')
        with open(out_path, 'w') as fh:
            fh.write(content)
        e_f, g_f = data['e'], data['g']
        print(
            f'Wrote {out_path}: N={data["N"]} c={data["c"]} iters={data["n_iters"]} '
            f'dQ_bits={data["dQ"].bit_length()} dV_bits={data["dV"].bit_length()} '
            f'e={e_f.numerator}/{e_f.denominator} g={g_f.numerator}/{g_f.denominator} '
            f'size={len(content)}B'
        )


if __name__ == '__main__':
    main()
