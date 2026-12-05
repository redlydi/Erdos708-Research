#!/usr/bin/env python3
"""Exact finite checks of joint-load inequalities; NOT an asymptotic certificate.
All loads use integer units of 1/4. Output is reproducible JSON.
"""
from fractions import Fraction
from itertools import combinations, product
from pathlib import Path
import json

SCALE = 4

def f(x):
    return max(0, x - SCALE)

def delta(x, y):
    return f(x + y) - f(x)

def pair(x, y):
    return f(x + y) - f(x) - f(y)

def val(n, p):
    k = 0
    while n % p == 0:
        k += 1
        n //= p
    return k

def is_forest(edges):
    parent = list(range(4))
    def root(x):
        while parent[x] != x:
            x = parent[x]
        return x
    for a, b in edges:
        a, b = root(a), root(b)
        if a == b:
            return False
        parent[a] = b
    return True

def forest_penalty(xs, edges):
    return sum(map(f, xs)) + sum(pair(xs[i], xs[j]) for i, j in edges)

def rational(x):
    return str(Fraction(x, SCALE))

def main():
    counts = {}
    grid = range(9)
    c = 0
    for a, b, z in product(grid, repeat=3):
        assert delta(a, b + z) >= delta(a, b) + delta(a, z)
        assert delta(a + b, z) >= delta(a, z)
        c += 1
    counts['increment_superadditivity_and_monotonicity'] = c
    c = 0
    for a, b, w, v in product(grid, grid, range(1, 5), range(1, 5)):
        assert delta(a + w, b + v) - delta(a, b + v) - delta(a + w, b) + delta(a, b) >= 0
        assert pair(a + w, b + v) - pair(a, b + v) - pair(a + w, b) + pair(a, b) >= 0
        c += 1
    counts['mixed_differences'] = c
    E = list(combinations(range(4), 2))
    forests = [edges for k in range(4) for edges in combinations(E, k) if is_forest(edges)]
    c = 0
    for xs in product(grid, repeat=4):
        for edges in forests:
            assert f(sum(xs)) >= forest_penalty(xs, edges)
            c += 1
    counts['forests_on_four_vertices'] = len(forests)
    counts['forest_load_instances'] = c
    # Interval checks: both an anchored delta lower bound and forest transfer.
    # Base primes with weights 1/2,1,3/4,1/4; residual support 2,5,11.
    # The same prime may occur in base and residual; the sum is <=1.
    ps = [2, 3, 5, 7]
    ws = [2, 4, 3, 1]
    vs = {2: 1, 5: 1, 11: 1}
    anchors = {2: 4, 5: 3, 11: 15}
    edges = ((0, 1), (1, 2), (1, 3))
    def xs(n):
        return [w * val(n,p) for p,w in zip(ps,ws)]
    def base(n):
        return sum(xs(n))
    def residual(n):
        return sum(w * val(n,p) for p,w in vs.items())
    def anchored(n):
        return sum(w * val(n,p) for p,w in vs.items() if n % anchors[p] == 0)
    assert all(base(d) >= SCALE for d in anchors.values())
    M = 120
    J = range(1, M+1)
    anchor_J = sum(map(anchored, J))
    forest_J = sum(forest_penalty(xs(n), edges) for n in J)
    min_delta = None
    min_forest = None
    for shift in range(301):
        I = range(shift+1, shift+M+1)
        inc = sum(delta(base(n),residual(n)) for n in I)
        pen = sum(f(base(n)) for n in I)
        anchor_I = sum(map(anchored,I))
        forest_I = sum(forest_penalty(xs(n),edges) for n in I)
        assert inc >= anchor_I >= anchor_J
        assert pen >= forest_I >= forest_J
        min_delta = inc if min_delta is None else min(inc,min_delta)
        min_forest = pen if min_forest is None else min(pen,min_forest)
    counts['interval_shifts'] = 301
    tri = (SCALE,)*3
    lhs = f(sum(tri))
    rhs = sum(map(f,tri)) + sum(pair(tri[i],tri[j]) for i,j in combinations(range(3),2))
    assert lhs < rhs
    result = {
      'status':'finite exact checks only; analytic proofs are in the report',
      'scale': SCALE, 'checks': counts,
      'triangle_counterexample': {'loads': ['1','1','1'], 'hinge': rational(lhs), 'sum_of_pair_interactions':rational(rhs)},
      'interval_example': {'M':M, 'shift_range':[0,300],
        'base_prices':{str(p):rational(w) for p,w in zip(ps,ws)},
        'residual_prices':{str(p):rational(w) for p,w in vs.items()},
        'anchors':anchors, 'forest_edges':[[ps[i],ps[j]] for i,j in edges],
        'canonical_anchor_lower_bound':rational(anchor_J), 'minimum_target_increment':rational(min_delta),
        'canonical_forest_lower_bound':rational(forest_J), 'minimum_target_base_penalty':rational(min_forest)}
    }
    out = json.dumps(result, indent=2, sort_keys=True)
    (Path(__file__).resolve().parents[2] / 'results' / 'erdos708-joint-load-checks.json').write_text(out+'\n',encoding='utf-8')
    print(out)

if __name__ == '__main__':
    main()
