#!/usr/bin/env python3
"""Emit a pure-kernel Lean certificate module for one obstructed cap.

For a cap L = a/b and a sub-bold witness (x, s), this computes, with exact
integer and Fraction arithmetic only (the Draft 3 engine ``crb_exact.py``):

* the closed bold-play orbit of {x, x + s, x - s}, sorted, as integer
  numerators over the common denominator M = 2^k b, with win / lose indices
  (index n is the absorbing fortune 0, index n + 1 the absorbing fortune 1)
  and a distance-to-absorption table;
* every state's value as a Z[w] numerator over one common denominator D
  (the lcm of the per-component Bareiss denominators);
* the excess numerator w P(x+s) + (1-w) P(x-s) - P(x) = w^e (1 - 2w) R(w);
* homogeneous Bernstein coefficients of R and D on [0, 1/2] at native
  degree (Lean list order: coefficient of (2w)^(d-j) (1-2w)^j at index j);
* the homogQuarter values of R and D and the exact excess at w = 1/4.

Every identity is re-checked here before anything is written; the Lean
module then re-checks them in the kernel by ``decide +kernel``.

Usage (runs from any directory):

  python3 ~/repos/mathdisc/.wts/lean-ap2-capped-spike/findings/\
capped-red-and-black/lean/tools/gen_cap.py -c 4/47
  python3 ~/repos/mathdisc/.wts/lean-ap2-capped-spike/findings/\
capped-red-and-black/lean/tools/gen_cap.py -t

``-t`` is the acceptance test: it regenerates L = 18/37 and compares it,
table by table, with the hand-built data in MersenneFamilies.lean.
"""

# Standard Library
import argparse
from collections import deque
from fractions import Fraction
import importlib
import json
import math
import os
import re
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
LEAN_DIR = os.path.dirname(HERE)
DEFAULT_ENGINE = os.path.expanduser(
    '~/repos/mathdisc/.wts/fv2-capped-red-and-black-d3/papers/'
    'capped-red-and-black/draft3')
WITNESS_18_37 = ('151543/303104', '147455/303104')

HEADER = """/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
"""


def load_engine(path):
    sys.path.insert(0, path)
    return importlib.import_module('crb_exact')


# ---------------------------------------------------------------- exact data


def poly_lcm(cx, p, q):
    g = cx.poly_gcd(p, q)
    return cx.poly_mul(p, cx.poly_div_exact(q, g))


def lin_mul(p, s):
    """p * (1 + s w), as the Lean zpolyMulLin."""
    if not p:
        return ()
    out = [0] * (len(p) + 1)
    for i, c in enumerate(p):
        out[i] += c
        out[i + 1] += s * c
    return tuple(out)


def trim(p):
    p = list(p)
    while p and p[-1] == 0:
        p.pop()
    return tuple(p)


def bern_lean(cx, p):
    """Lean-order Bernstein list: 2^d p(w) = sum_j b_j (2w)^(d-j) (1-2w)^j."""
    return list(reversed(cx.homogeneous_bernstein_coeffs(p)))


def bern_eval(bs):
    """Rebuild sum_j b_j 2^(d-j) w^(d-j) (1-2w)^j as an integer polynomial."""
    d = len(bs) - 1
    out = [0] * (d + 1)
    pw = (1,)
    for j, b in enumerate(bs):
        m = d - j
        for i, c in enumerate(pw):
            out[m + i] += b * (2 ** m) * c
        pw = lin_mul(pw, -2)
    return trim(out)


def homog_quarter(p):
    """Lean homogQuarter: (sum_i c_i 4^(len - i), len)."""
    n = len(p)
    return sum(c * 4 ** (n - i) for i, c in enumerate(p)), n


def eval_frac(p, w):
    return sum(Fraction(c) * w ** i for i, c in enumerate(p))


def orbit_graph(cap, seeds):
    states, trans = set(), {}
    queue = deque(pt for pt in seeds if 0 < pt < 1)
    states.update(queue)
    while queue:
        cur = queue.popleft()
        stake = min(cur, 1 - cur, cap)
        trans[cur] = (cur + stake, cur - stake)
        for nxt in trans[cur]:
            if 0 < nxt < 1 and nxt not in states:
                states.add(nxt)
                queue.append(nxt)
    return sorted(states), trans


def build(cx, a, b, x, s):
    cap = Fraction(a, b)
    if not (0 < s < min(x, 1 - x, cap)):
        raise SystemExit(f'{a}/{b}: stake {s} is not sub-bold at {x}')
    states, trans = orbit_graph(cap, [x, x + s, x - s])
    n = len(states)
    m_den = b
    for st in states:
        m_den = m_den * st.denominator // math.gcd(m_den, st.denominator)
    if m_den % b or (m_den // b) & (m_den // b - 1):
        raise SystemExit(f'{a}/{b}: common denominator {m_den} is not 2^k b')
    k = (m_den // b).bit_length() - 1
    idx = {st: i for i, st in enumerate(states)}

    def index_of(pt):
        if pt <= 0:
            return n
        if pt >= 1:
            return n + 1
        return idx[pt]

    node = [int(st * m_den) for st in states] + [0, m_den]
    win = [index_of(trans[st][0]) for st in states]
    lose = [index_of(trans[st][1]) for st in states]
    # Shortest number of bold steps to absorption.
    dist = [None] * n + [0, 0]
    changed = True
    while changed:
        changed = False
        for i in range(n):
            best = [dist[j] for j in (win[i], lose[i]) if dist[j] is not None]
            if best and (dist[i] is None or min(best) + 1 < dist[i]):
                dist[i] = min(best) + 1
                changed = True
    if any(d is None for d in dist):
        raise SystemExit(f'{a}/{b}: a state never reaches absorption')

    vals, n_engine = cx.solve_bold_symbolic(cap, [x, x + s, x - s])
    if n_engine != n or sorted(vals) != states:
        raise SystemExit(f'{a}/{b}: engine orbit differs from local orbit')
    den = (1,)
    for st in states:
        den = poly_lcm(cx, den, vals[st].den)
    if cx.poly_eval_frac(den, Fraction(1, 4)) < 0:
        den = cx.poly_neg(den)
    den = trim(den)
    poly = [trim(cx.poly_mul(vals[st].num,
                             cx.poly_div_exact(den, vals[st].den)))
            for st in states] + [(), den]

    # Harmonic identities P_i = w P_win + (1 - w) P_lose, exactly.
    for i in range(n):
        rhs = cx.poly_add(cx.poly_mul((0, 1), poly[win[i]]),
                          cx.poly_mul((1, -1), poly[lose[i]]))
        if trim(rhs) != poly[i]:
            raise SystemExit(f'{a}/{b}: harmonic identity fails at {i}')
    ix, ip, im = idx[x], idx[x + s], idx[x - s]
    exc = trim(cx.poly_sub(
        cx.poly_add(cx.poly_mul((0, 1), poly[ip]),
                    cx.poly_mul((1, -1), poly[im])), poly[ix]))
    core, ew, e12 = cx.strip_boundary_factors(exc)
    core = trim(core)
    if e12 != 1:
        raise SystemExit(f'{a}/{b}: (1 - 2w) exponent {e12}, template needs 1')
    if trim((0,) * ew + lin_mul(core, -2)) != exc:
        raise SystemExit(f'{a}/{b}: excess factorisation does not rebuild')
    bern_r, bern_d = bern_lean(cx, core), bern_lean(cx, den)
    for name, p, bs in (('R', core, bern_r), ('D', den, bern_d)):
        if min(bs) < 1:
            raise SystemExit(f'{a}/{b}: Bernstein list of {name} not positive')
        d = len(bs) - 1
        if bern_eval(bs) != trim(c * 2 ** d for c in p):
            raise SystemExit(f'{a}/{b}: Bernstein identity of {name} fails')
    q = Fraction(1, 4)
    excess_q = q ** ew * (1 - 2 * q) * eval_frac(core, q) / eval_frac(den, q)
    rf, _ = cx.bellman_excess_symbolic(cap, x, s)
    if excess_q != cx.rat_eval_frac(rf, q) or excess_q <= 0:
        raise SystemExit(f'{a}/{b}: excess at 1/4 disagrees with the engine')
    return {
        'a': a, 'b': b, 'k': k, 'M': m_den, 'n': n, 'x': x, 's': s,
        'node': node, 'win': win, 'lose': lose, 'dist': dist,
        'poly': poly, 'den': den, 'core': core, 'ew': ew,
        'ix': ix, 'ip': ip, 'im': im, 'bern_r': bern_r, 'bern_d': bern_d,
        'quarter_r': homog_quarter(core), 'quarter_d': homog_quarter(den),
        'excess_q': excess_q, 'cap_branch': cap <= x <= 1 - cap,
    }


# ---------------------------------------------------------------- Lean text


def lean_list(xs):
    return '[' + ', '.join(str(v) for v in xs) + ']'


def lean_int(v, ctor):
    """An integer literal; with ctor, the constructor form the kernel reads
    without unfolding OfNat / Neg instances."""
    if not ctor:
        return str(v)
    return f'.ofNat {v}' if v >= 0 else f'.negSucc {-v - 1}'


def lean_zlist(xs, ctor):
    return '[' + ', '.join(lean_int(v, ctor) for v in xs) + ']'


def lean_match(name, typ, rows, default):
    # Data is read only by kernel evaluation, so no code is generated for it.
    out = [f'noncomputable def {name} : ℕ → {typ}']
    out += [f'  | {i} => {v}' for i, v in rows]
    out.append(f'  | _ => {default}')
    return '\n'.join(out)


def real(q):
    return f'(({q.numerator} : ℝ) / {q.denominator})'


def emit(g, part, ctor=False, suffix=''):
    t = f"{g['a']}_{g['b']}{suffix}"
    n, M = g['n'], g['M']
    L = Fraction(g['a'], g['b'])
    x, s = g['x'], g['s']
    dR, dD = len(g['core']) - 1, len(g['den']) - 1
    o = f'orbit{t}'
    parts = [(lo, min(part, n - lo)) for lo in range(0, n, part)]
    data = []
    data.append(lean_match(f'node{t}', 'ℕ', enumerate(g['node']), 0))
    data.append(lean_match(f'winIdx{t}', 'ℕ', enumerate(g['win']), n))
    data.append(lean_match(f'loseIdx{t}', 'ℕ', enumerate(g['lose']), n))
    data.append(lean_match(f'dist{t}', 'ℕ', enumerate(g['dist'][:n]), 0))
    nc = 'noncomputable def'
    data.append(f'/-- Common denominator `D` (degree {dD}) of every orbit '
                f'value. -/\n{nc} polyD{t} : List ℤ := '
                f'{lean_zlist(g["den"], ctor)}')
    data.append(f'/-- Stripped excess numerator core `R` (degree {dR}). -/\n'
                f'{nc} polyR{t} : List ℤ := {lean_zlist(g["core"], ctor)}')
    data.append(f'{nc} bernR{t} : List ℕ := {lean_list(g["bern_r"])}')
    data.append(f'{nc} bernD{t} : List ℕ := {lean_list(g["bern_d"])}')
    # One small definition per state keeps each declaration's elaboration
    # far below the default heartbeat budget (a single table does not fit).
    data.append('/-- Value numerator of each orbit state over `D`. -/')
    data.append('\n'.join(f'{nc} poly{t}_s{i} : List ℤ := '
                          f'{lean_zlist(p, ctor)}'
                          for i, p in enumerate(g['poly'][:n])))
    rows = [(i, f'poly{t}_s{i}') for i in range(n)]
    rows += [(n, '[]'), (n + 1, f'polyD{t}')]
    data.append(lean_match(f'poly{t}', 'List ℤ', rows, '[]'))
    checks = [f"""{nc} {o} : OrbitCert where
  a := {g['a']}
  b := {g['b']}
  k := {g['k']}
  n := {n}
  node := node{t}
  win := winIdx{t}
  lose := loseIdx{t}
  dist := dist{t}
  poly := poly{t}
  polyD := polyD{t}""",
              f"""theorem {o}_graph : {o}.checkGraph = true := by
  decide +kernel"""]
    for j, (lo, ln) in enumerate(parts, 1):
        checks.append(f"""theorem {o}_harmonic_part{j} :
    (List.range' {lo} {ln}).all {o}.harmonicAt = true := by
  decide +kernel""")
    cases = ' ∨ '.join(f'({lo} ≤ i ∧ i < {lo + ln})' for lo, ln in parts)
    arms = '\n'.join(
        f'  · exact range\'_all_apply {o}_harmonic_part{j} '
        f'(by omega) (by omega)' for j in range(1, len(parts) + 1))
    pat = ' | '.join('h' for _ in parts)
    checks.append(f"""theorem {o}_harmonic : ∀ i < {o}.n, {o}.harmonicAt i = true := by
  intro i hi
  have hn : {o}.n = {n} := rfl
  rw [hn] at hi
  rcases (by omega : {cases}) with {pat}
{arms}""")
    checks.append(f"""theorem {o}_excess :
    zpolyEq ({o}.excessPoly {g['ix']} {g['ip']} {g['im']})
      (zpolyShift {g['ew']} (zpolyMulOneSub2W polyR{t})) = true := by
  decide +kernel""")
    checks.append(f"""theorem polyR{t}_bern : bernCert polyR{t} bernR{t} = true := by
  decide +kernel""")
    checks.append(f"""theorem polyD{t}_bern : bernCert polyD{t} bernD{t} = true := by
  decide +kernel""")
    qr, qd = g['quarter_r'], g['quarter_d']
    checks.append(f"""theorem polyR{t}_quarter : homogQuarter polyR{t} = ({qr[0]}, {qr[1]}) := by
  decide +kernel""")
    checks.append(f"""theorem polyD{t}_quarter : homogQuarter polyD{t} = ({qd[0]}, {qd[1]}) := by
  decide +kernel""")
    xs = [(g['ix'], x), (g['ip'], x + s), (g['im'], x - s)]
    pt = {i: f"(by rw [show {o}.node {i} = {g['node'][i]} from rfl, "
             f"show {o}.M = {M} from rfl]; norm_num)" for i, _ in xs}
    eq = Fraction(g['excess_q'])
    Ls, xr, sr = real(L), real(x), real(s)
    fortune = ''
    if g['cap_branch']:
        fortune = f"""
theorem fortune_{t}_mem :
    {xr} ∈ Set.Ioo {Ls} (1 - {Ls}) := by
  constructor <;> norm_num
"""
    heads = f"""/-- `A_{{{g['a']}/{g['b']}}} ⊆ S_{{{g['a']}/{g['b']}}}`: the cap is obstructed. -/
theorem coarseGrid_subset_{t} :
    CoarseGrid {g['b']} ⊆ ReachableOneSubL {Ls} := by
  have hmem : ({g['a']}, {g['b']}) ∈ nonSchweinsberg50 := by
    rw [mem_nonSchweinsberg50_iff, mem_nontrivialZone50_iff, mem_coprimePairsFinset50_iff]
    decide
  exact (nonSchweinsberg50_obstruction ({g['a']}, {g['b']}) hmem).1

/-- Schweinsberg's reachability criterion fails identically for `L = {g['a']}/{g['b']}`. -/
theorem no_schweinsberg_{t} :
    ∀ f : ℝ, ¬ IsSchweinsbergWitness {Ls} f :=
  no_schweinsberg_witness_of_coarseGrid_subset (a := {g['a']}) (b := {g['b']})
    (by omega) (by omega) coarseGrid_subset_{t}
{fortune}
theorem stake_{t}_lt_boldStake :
    {sr} < boldStake {Ls} {xr} := by
  unfold boldStake
  simp only [lt_min_iff]
  norm_num

theorem isValidStake_{t} :
    IsValidStake {Ls} {xr} {sr} := by
  unfold IsValidStake
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩

lemma polyR{t}_pos {{w : ℝ}} (hw : w ∈ Set.Ioo (0 : ℝ) (1 / 2)) :
    0 < zpolyEval polyR{t} w :=
  zpolyEval_pos_of_bernCert polyR{t}_bern hw

lemma polyD{t}_pos {{w : ℝ}} (hw : w ∈ Set.Ioo (0 : ℝ) (1 / 2)) :
    0 < zpolyEval polyD{t} w :=
  zpolyEval_pos_of_bernCert polyD{t}_bern hw

/-- Exact rational formula for the one-step Bellman excess of `L = {g['a']}/{g['b']}` at
`({x}, {s})`, for every `w ∈ (0, 1/2)` and every bold-harmonic `Q`. -/
theorem bellmanExcess_{t}_eq_rat {{w : ℝ}} (hw : w ∈ Set.Ioo (0 : ℝ) (1 / 2))
    {{Q : ℝ → ℝ}} (hQ : IsBoldHarmonic {Ls} w Q) :
    bellmanExcess w Q {xr} {sr} =
      w ^ {g['ew']} * (1 - 2 * w) * zpolyEval polyR{t} w / zpolyEval polyD{t} w :=
  {o}.excess_eq {o}_graph {o}_harmonic
    (ix := {g['ix']}) (ip := {g['ip']}) (im := {g['im']}) (by decide) (by decide) (by decide)
    {o}_excess
    (by rw [show {o}.a = {g['a']} from rfl, show {o}.b = {g['b']} from rfl]; norm_num)
    {pt[g['ix']]}
    {pt[g['ip']]}
    {pt[g['im']]}
    hw (polyD{t}_pos hw) hQ

/-- Exact Bellman excess at `w = 1/4`. -/
theorem bellmanExcess_{t}_at_quarter {{Q : ℝ → ℝ}}
    (hQ : IsBoldHarmonic {Ls} (1 / 4) Q) :
    bellmanExcess (1 / 4) Q {xr} {sr} =
      {eq.numerator} / {eq.denominator} := by
  have hw : (1 / 4 : ℝ) ∈ Set.Ioo (0 : ℝ) (1 / 2) := ⟨by norm_num, by norm_num⟩
  rw [bellmanExcess_{t}_eq_rat hw hQ, zpolyEval_quarter polyR{t}_quarter,
    zpolyEval_quarter polyD{t}_quarter]
  norm_num

/-- Strict positivity of the one-step Bellman excess for every `w ∈ (0, 1/2)` and every
bold-harmonic `Q`: the sub-bold stake `{s}` strictly beats bold play at `{x}`. -/
theorem bellmanExcess_{t}_pos {{w : ℝ}} (hw : w ∈ Set.Ioo (0 : ℝ) (1 / 2))
    {{Q : ℝ → ℝ}} (hQ : IsBoldHarmonic {Ls} w Q) :
    0 < bellmanExcess w Q {xr} {sr} := by
  rw [bellmanExcess_{t}_eq_rat hw hQ]
  have hw_pos : 0 < w := hw.1
  have hlin_pos : 0 < 1 - 2 * w := by linarith [hw.2]
  have hR_pos := polyR{t}_pos hw
  have hD_pos := polyD{t}_pos hw
  positivity

/-- Concrete witness instantiation: `boldValue ({g['a']}/{g['b']}) w` has strictly positive
one-step Bellman excess at `({x}, {s})` for every `w ∈ (0, 1/2)`. -/
theorem boldValue_{t}_bellmanExcess_pos {{w : ℝ}} (hw : w ∈ Set.Ioo (0 : ℝ) (1 / 2)) :
    0 < bellmanExcess w (boldValue {Ls} w) {xr} {sr} :=
  bellmanExcess_{t}_pos hw
    (isBoldHarmonic_boldValue _ (le_of_lt hw.1) (by linarith [hw.2]))"""
    doc = f"""/-!
# Obstructed cap `L = {g['a']}/{g['b']}`: sub-bold witness for every `w ∈ (0, 1/2)`

The fortune `x = {x}` and stake `s = {s}` (bold stake `{min(x, 1 - x, L)}`) give a
strictly positive one-step Bellman excess of the bold value for every `w ∈ (0, 1/2)`.

The closed bold-play orbit of `{{x, x + s, x - s}}` has {n} states `node i / {M}`
(`{M} = 2^{g['k']} · {g['b']}`). Each state's bold value is `poly i / D` with `D` of degree
{dD}; the excess numerator is `w^{g['ew']} (1 - 2w) R(w)` with `R` of degree {dR}. Both `R` and
`D` have strictly positive homogeneous Bernstein coefficients on `[0, 1/2]`. Every
identity is checked by kernel evaluation (`decide +kernel`); the bridge to the bold
value is the cap-independent `OrbitCert.excess_eq`.
-/"""
    body = [HEADER + 'module\n\npublic import CappedRedBlack.CapCert\n\n'
            'import Mathlib.Tactic\n', doc,
            '@[expose] public section', 'namespace CappedRedBlack',
            '/-! ## Orbit data -/']
    body += data
    body.append('/-! ## Kernel checks -/')
    body += checks
    body.append('/-! ## The headline -/')
    body.append(heads)
    body.append('end CappedRedBlack')
    return '\n\n'.join(body) + '\n'


# ---------------------------------------------------------------- 18/37 test


def parse_match(text, name):
    m = re.search(rf'^def {name} : ℕ → .*?\n((?:  \| .*\n)+)', text, re.M)
    out = {}
    for line in m.group(1).splitlines():
        key, val = line[4:].split(' => ', 1)
        if key != '_':
            out[int(key)] = val.strip()
    return out


def parse_list(text):
    return [int(v) for v in text.strip()[1:-1].split(',') if v.strip()]


def parse_def(text, name):
    m = re.search(rf'^def {name} : List ℕ := (\[.*\])$|'
                  rf'^def {name} : List ℤ := (\[.*\])$', text, re.M)
    return parse_list(m.group(1) or m.group(2))


def acceptance(cx):
    path = os.path.join(LEAN_DIR, 'CappedRedBlack', 'MersenneFamilies.lean')
    text = open(path, encoding='utf-8').read()
    g = build(cx, 18, 37, Fraction(WITNESS_18_37[0]),
              Fraction(WITNESS_18_37[1]))
    n = g['n']
    res = {}
    node = parse_match(text, 'node37')
    res['node37'] = [int(node[i]) for i in range(n + 2)] == g['node']
    win, lose = parse_match(text, 'winIdx37'), parse_match(text, 'loseIdx37')
    res['winIdx37'] = [int(win[i]) for i in range(n)] == g['win']
    res['loseIdx37'] = [int(lose[i]) for i in range(n)] == g['lose']
    dist = parse_match(text, 'dist37')
    res['dist37'] = [int(dist[i]) for i in range(n)] == g['dist'][:n]
    poly = parse_match(text, 'poly37')
    res['poly37'] = (all(tuple(parse_list(poly[i])) == g['poly'][i]
                         for i in range(n))
                     and poly[n] == '[]' and poly[n + 1] == 'polyD37')
    res['polyD37'] = tuple(parse_def(text, 'polyD37')) == g['den']
    res['polyR38'] = tuple(parse_def(text, 'polyR38')) == g['core']
    res['bernR38'] = parse_def(text, 'bernR38') == g['bern_r']
    res['bernD37'] = parse_def(text, 'bernD37') == g['bern_d']
    qr = re.search(r'homogQuarter polyR38 = \(4 \* (\d+), (\d+)\)', text)
    qd = re.search(r'homogQuarter polyD37 = \(4 \* (\d+), (\d+)\)', text)
    res['quarter'] = (g['quarter_r'] == (4 * int(qr.group(1)), int(qr.group(2)))
                      and g['quarter_d'] == (4 * int(qd.group(1)),
                                             int(qd.group(2))))
    ex = re.search(r'zpolyMulW \(poly37 (\d+)\)\) \(zpolyMulOneSubW \(poly37 '
                   r'(\d+)\)\)\)\s*\(poly37 (\d+)\)\)\s*\(zpolyShift (\d+)', text)
    res['excess_indices'] = (int(ex.group(1)), int(ex.group(2)),
                             int(ex.group(3)), int(ex.group(4))) == (
                                 g['ip'], g['im'], g['ix'], g['ew'])
    qv = re.search(r'=\s*(\d+) / (\d+) := by\n  have hw : \(1 / 4', text)
    res['excess_at_quarter'] = Fraction(int(qv.group(1)),
                                        int(qv.group(2))) == g['excess_q']
    return res


# ---------------------------------------------------------------- CLI


def init_parser():
    p = argparse.ArgumentParser(
        description='Emit the Lean certificate module of one obstructed cap.')
    p.add_argument('-c', '--cap', help='cap a/b, for example 4/47')
    p.add_argument('-x', '--fortune', help='witness fortune x (default: '
                   'the paper witness table)')
    p.add_argument('-s', '--stake', help='witness stake s (default: the '
                   'paper witness table)')
    p.add_argument('-e', '--engine', default=DEFAULT_ENGINE,
                   help='folder holding crb_exact.py')
    p.add_argument('-o', '--outfile', help='Lean output (default: '
                   'CappedRedBlack/Cap<a>_<b>.lean beside this tool)')
    p.add_argument('-p', '--part', type=int, default=20,
                   help='orbit states per harmonic kernel check')
    p.add_argument('-k', '--ctor', action='store_true',
                   help='write integers as Int.ofNat / Int.negSucc '
                   'constructors instead of numerals')
    p.add_argument('-u', '--suffix', default='',
                   help='suffix for the module and declaration names '
                   '(for side-by-side variants)')
    p.add_argument('-m', '--meta', help='write a JSON size summary here')
    p.add_argument('-t', '--test', action='store_true',
                   help='run the 18/37 acceptance test and exit')
    return p


def main(argv=None):
    args = init_parser().parse_args(argv)
    cx = load_engine(os.path.expanduser(args.engine))
    if args.test:
        res = acceptance(cx)
        for key, ok in res.items():
            print(f'{key:20s} {"match" if ok else "DIFFER"}')
        ok = all(res.values())
        print('18/37 acceptance:', 'PASS' if ok else 'FAIL')
        return 0 if ok else 1
    if not args.cap:
        raise SystemExit('give -c a/b or -t')
    a, b = map(int, args.cap.split('/'))
    wmap = cx.witness_map()
    x = Fraction(args.fortune) if args.fortune else wmap[args.cap][0]
    s = Fraction(args.stake) if args.stake else wmap[args.cap][1]
    g = build(cx, a, b, x, s)
    text = emit(g, args.part, args.ctor, args.suffix)
    out = args.outfile or os.path.join(LEAN_DIR, 'CappedRedBlack',
                                       f'Cap{a}_{b}{args.suffix}.lean')
    with open(out, 'w', encoding='utf-8') as fh:
        fh.write(text)
    bits = max(abs(c).bit_length() for p in g['poly'] for c in p)
    meta = {
        'cap': f'{a}/{b}', 'x': str(x), 's': str(s), 'states': g['n'],
        'M': g['M'], 'deg_D': len(g['den']) - 1,
        'deg_R': len(g['core']) - 1, 'ew': g['ew'],
        'max_deg_poly': max(len(p) for p in g['poly']) - 1,
        'max_bits_poly': bits,
        'max_bits_bern': max(v.bit_length()
                             for v in g['bern_r'] + g['bern_d']),
        'parts': -(-g['n'] // args.part),
        'lines': text.count('\n'), 'bytes': len(text.encode('utf-8')),
        'excess_at_quarter': str(g['excess_q']),
    }
    if args.meta:
        with open(args.meta, 'w', encoding='utf-8') as fh:
            json.dump(meta, fh, indent=1)
    print(json.dumps(meta))
    return 0


if __name__ == '__main__':
    sys.exit(main())
