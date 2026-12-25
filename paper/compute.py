"""Hermetic exact computation for Planar Angle Realizability (Draft 2).

Verifies all structural dimensions, ranks, exact rational deletions, uniform
hub-budget cutoffs, the N=4 37-code census, the pi/6 witness table 3142, the
pi/6-grid four-fan census, semicircular middle-comparison spanning trees,
the signed 3142 residual table, and the two hypothesis-sharpness examples.
Writes numbers.json and numbers.gen.tex via ouropen_emit.
"""

# Standard Library
from fractions import Fraction
from itertools import combinations, permutations, product
from math import acos, comb, isclose, pi, prod, sqrt
from random import Random

# First Party
from ouropen_emit import Emitter


def _check(cond, msg):
    if not cond:
        raise ValueError(msg)


def _edge(i, j):
    return (i, j) if i < j else (j, i)


def _cycle(a, b, c):
    return ((a, b), (b, c), (c, a))


def _opp(t, i):
    return tuple(j for j in t if j != i)


def _dim_r(n):
    return 2 * comb(n, 3) - comb(n, 2) + 1


def _hub_row(h, a, b, c):
    out = {}
    for i, j in _cycle(a, b, c):
        t = tuple(sorted((h, i, j)))
        if i != t[-1]:
            out[t, i] = out.get((t, i), 0) + 1
        if j != t[-1]:
            out[t, j] = out.get((t, j), 0) - 1
    return {k: v for k, v in out.items() if v}


def _basis_hubs(n):
    star = [(0, 1, i, j) for i, j in combinations(range(2, n), 2)]
    extra = []
    for i, j, k in combinations(range(1, n), 3):
        extra.extend([(i, 0, j, k), (j, 0, i, k)])
    return star + extra


def _incidence_b(n):
    return {
        (t, i): {_opp(t, i): 1, t[:2]: -1}
        for t in combinations(range(n), 3)
        for i in t[:2]
    }


def _insert_mod(pivots, vec, mod=101):
    v = {i: a % mod for i, a in vec.items() if a % mod}
    while v:
        i = min(v)
        a = v[i]
        if i not in pivots:
            inv = pow(a, -1, mod)
            pivots[i] = {j: (b * inv) % mod for j, b in v.items()}
            return True
        for j, b in pivots[i].items():
            val = (v.get(j, 0) - a * b) % mod
            if val:
                v[j] = val
            else:
                v.pop(j, None)
    return False


def _rank_mod(rows):
    pivots = {}
    for v in rows:
        _insert_mod(pivots, v)
    return len(pivots)


def _rank_exact_q(rows):
    """Exact Gaussian elimination over Q using Fraction."""
    pivots = {}
    for raw in rows:
        v = {i: Fraction(a) for i, a in raw.items() if a != 0}
        while v:
            i = min(v)
            a = v[i]
            if i not in pivots:
                pivots[i] = {j: b / a for j, b in v.items()}
                break
            for j, b in pivots[i].items():
                val = v.get(j, Fraction(0)) - a * b
                if val != 0:
                    v[j] = val
                else:
                    v.pop(j, None)
    return len(pivots)


def _budget_rank(quads, k, seed):
    rng = Random(seed)
    pivots = {}
    for q in rng.sample(quads, len(quads)):
        used = 0
        for h in rng.sample(q, 4):
            used += int(_insert_mod(pivots, _hub_row(h, *_opp(q, h))))
            if used == k:
                break
    return len(pivots)


def _sign(pts, i, j, k):
    ax, ay = pts[i]
    bx, by = pts[j]
    cx, cy = pts[k]
    det = (bx - ax) * (cy - ay) - (by - ay) * (cx - ax)
    _check(det != 0, ('collinear', i, j, k))
    return 1 if det > 0 else -1


def _angle_key(i, j, k):
    return (i, *_edge(j, k))


def _single_rows(pts):
    n = len(pts)
    for i in range(n):
        for t in combinations(_opp(range(n), i), 3):
            coeff = {_angle_key(i, a, b): _sign(pts, i, a, b)
                     for a, b in _cycle(*t)}
            tot = sum(coeff.values())
            yield coeff, 4 * tot if abs(tot) == 3 else 0


def _tri_rows(n, root=None):
    for t in combinations(range(n), 3):
        if root is None or root in t:
            yield {_angle_key(i, *_opp(t, i)): 1 for i in t}, 6


def _circular_str(pts):
    n = len(pts)
    out = []
    for i in range(n):
        a, b, c = _opp(range(n), i)
        tot = sum(_sign(pts, i, u, v) for u, v in _cycle(a, b, c))
        out.append('+' if tot > 0 else '-')
    return ''.join(out)


def _branch_form_4(i, mid):
    coeff = {}
    for j in _opp(range(4), i):
        k, l = _opp(_opp(range(4), i), j)
        coeff[(i, k, l)] = -1 if j == mid else 1
    return coeff, 12 if mid == i else 0


def _sym_4(i, j):
    return '*' if i == j else str(j + 1)


def _residual(tbl, eq):
    v, rhs = eq
    return sum(tbl[k] * val for k, val in v.items()) - rhs


def _squared(p, q):
    return (p[0] - q[0]) ** 2 + (p[1] - q[1]) ** 2


def _sq_prod(data, h, a, b, c):
    out = Fraction(1)
    for i, j in _cycle(a, b, c):
        t = tuple(sorted((h, i, j)))
        out *= data[t][_edge(h, j)] / data[t][_edge(h, i)]
    return out


POINTS6 = ((0, 0), (13, 0), (13, 11), (0, 11), (3, 2), (8, 7))


def _shape_data(n, missing):
    factor = Fraction(100001, 100000)
    data = {}
    for i, j in combinations(range(1, n), 2):
        z = factor if missing == (0, 1, i, j) else Fraction(1)
        q = (z * POINTS6[j][0], z * POINTS6[j][1])
        data[(0, i, j)] = {
            (0, i): Fraction(_squared(POINTS6[0], POINTS6[i])),
            (0, j): Fraction(_squared(POINTS6[0], q)),
            (i, j): Fraction(_squared(POINTS6[i], q)),
        }

    def ratio(i, j):
        sides = data[tuple(sorted((0, i, j)))]
        return sides[_edge(i, j)] / sides[(0, i)]

    for i, j, k in combinations(range(1, n), 3):
        sides = {(i, j): Fraction(1)}
        for a, b in ((i, j), (j, i)):
            z = factor if missing == (a, 0, b, k) else Fraction(1)
            sides[(a, k)] = z * ratio(a, k) / ratio(a, b)
        data[(i, j, k)] = sides
    return data


def _verify_shapes(n):
    tests = _basis_hubs(n)
    ref = _shape_data(n, None)
    for missing in [None] + tests:
        data = _shape_data(n, missing)
        for t, sides in data.items():
            x, y, z = sides.values()
            _check(min(x, y, z) > 0 and (x + y - z) ** 2 < 4 * x * y,
                   ('tri', t))
            area_sq = 4 * x * y - (x + y - z) ** 2
            cots = [x + y + z - 2 * s for s in sides.values()]
            _check(sum(a * b for a, b in combinations(cots, 2)) == area_sq,
                   ('detJ=1', t))
            _check(all(a + b > 0 for a, b in combinations(cots, 2)),
                   ('deriv>0', t))
        failed = [f for f in tests if _sq_prod(data, *f) != 1]
        _check(failed == ([] if missing is None else [missing]), ('del', n))
    return len(tests)


def _verify_bipartite_trees(n):
    labels = tuple(range(1, n - 1))
    checked_trees = 0
    for cut in range(1, len(labels)):
        edges = list(product(labels[:cut], labels[cut:]))
        for tree in combinations(edges, len(labels) - 1):
            reached = {1}
            for _ in labels:
                for i, j in tree:
                    if i in reached or j in reached:
                        reached.update((i, j))
            if len(reached) != len(labels):
                continue
            checked_trees += 1
            for cols in product((0, 1), repeat=len(labels)):
                side = dict(zip(labels, cols))
                if all(side[i] != side[j] for i, j in tree):
                    _check(all(side[i] != side[j] for i, j in edges), tree)
    return checked_trees


def main():
    vals = {}
    # 1. Table 1 exact structural ledger for N = 3..10 (verified through N = 12)
    for n in range(3, 13):
        m = n * comb(n - 1, 2)
        dof = 2 * n - 4
        l_single = n * comb(n - 2, 2)
        l_tri = comb(n - 1, 2)
        l_rank = l_single + l_tri
        c_fixed = comb(n - 2, 2)
        r_free = _dim_r(n)
        k_quads = comb(n, 4)
        _check(m == 3 * comb(n, 3), ('M', n))
        _check(l_rank == m - comb(n, 2) + 1, ('L', n))
        _check(dof + l_rank + c_fixed == m, ('sum', n))
        _check(r_free == c_fixed + 2 * comb(n - 1, 3), ('R', n))
        _check(n * sum(range(1, n - 1)) == m, ('eq3_slip', n))
        if n <= 10:
            vals[f'm_{n}'] = m
            vals[f'dof_{n}'] = dof
            vals[f'l_{n}'] = l_rank
            vals[f'cfixed_{n}'] = c_fixed
            vals[f'r_{n}'] = r_free
            vals[f'k_{n}'] = k_quads
        if n >= 4:
            k_min = 3 if n <= 5 else (2 if n <= 9 else 1)
            _check(k_min * k_quads >= r_free, ('kmin_hi', n))
            _check((k_min - 1) * k_quads < r_free, ('kmin_lo', n))
            if n <= 10:
                vals[f'kmin_{n}'] = k_min
                vals[f'ratio_{n}'] = f'{r_free / k_quads:.2f}'

    # 2. Matrix ranks (B, ker B^T basis, budgets 1..4, deficient 2-hub, L) for N=3..10
    for n in range(3, 11):
        mat_b = _incidence_b(n)
        r_free = _dim_r(n)
        _check(_rank_mod(mat_b.values()) == comb(n, 2) - 1, ('rankB', n))
        b_rows = [_hub_row(*f) for f in _basis_hubs(n)]
        _check(len(b_rows) == _rank_mod(b_rows) == r_free, ('basisR', n))
        quads = list(combinations(range(n), 4))
        for k in range(1, 5):
            goal = min(k * len(quads), r_free)
            _check(any(_budget_rank(quads, k, s) == goal for s in range(20)),
                   ('budget', n, k))
        if n >= 4:
            # Explicit deficient 2-hub choice
            fixed = (0, 1, 2)
            chosen = []
            for q in quads:
                hubs = (q[-1], 0) if q[:3] == fixed else q[:2]
                chosen.extend(_hub_row(h, *_opp(q, h)) for h in hubs)
            _check(not any(v.get((fixed, 0), 0) for v in chosen), ('obs', n))
            _check(_rank_mod(chosen) < r_free, ('def2', n))
        # Reference rank L on parabola points
        pts = [(i, i * i) for i in range(n)]
        singles = [v for v, _ in _single_rows(pts)]
        tris_r = [v for v, _ in _tri_rows(n, n - 1)]
        l_rank = n * comb(n - 2, 2) + comb(n - 1, 2)
        _check(_rank_mod(singles) == n * comb(n - 2, 2), ('rankS', n))
        _check(_rank_mod(singles + tris_r) == l_rank, ('rankA', n))

    # 3. Exact rational deletions for N = 4, 5, 6
    total_deletions = sum(_verify_shapes(n) for n in (4, 5, 6))
    _check(total_deletions == 3 + 11 + 26, 'deletions')
    vals['exact_deletions_n4_to_n6'] = total_deletions

    # 4. Exact bipartite spanning-tree checks for N = 4, 5, 6
    trees_checked = sum(_verify_bipartite_trees(n) for n in (4, 5, 6))
    vals['bipartite_trees_checked'] = trees_checked
    vals['middle_cmp_n4'] = (4 - 3) ** 2
    vals['middle_cmp_n5'] = (5 - 3) ** 2
    vals['middle_cmp_n6'] = (6 - 3) ** 2

    # 5. Exact N = 4 clockwise twins, pooled rank, 37 = 7 + 30 codes, witness 3142
    twin1 = ((0, 0), (9, 0), (0, 9), (3, 3))
    twin2 = ((0, 0), (0, 9), (3, 3), (9, 0))
    _check(_circular_str(twin1) == _circular_str(twin2) == '-+-+', 'twins_ccw')
    pooled_rows = [v for v, _ in _tri_rows(4)]
    for pts in (twin1, twin2):
        pooled_rows.extend(v for v, _ in _single_rows(pts))
    pooled_rank = _rank_exact_q(pooled_rows)
    _check(pooled_rank == 10, 'pooled_rank')
    vals['pooled_union_rank'] = pooled_rank

    ref_codes = {'2143', '3412', '4321', '*111', '2*22', '33*3', '444*'}
    orbit_2311 = {
        ''.join(str(p[(1, 2, 0, 0)[p.index(i)]] + 1) for i in range(4))
        for p in permutations(range(4))
    }
    orbit_2341 = {
        ''.join(str(p[(1, 2, 3, 0)[p.index(i)]] + 1) for i in range(4))
        for p in permutations(range(4))
    }
    _check(len(orbit_2311) == 24 and len(orbit_2341) == 6, 'orbits')
    _check(orbit_2311.isdisjoint(orbit_2341), 'disjoint_orbits')
    feasible_expected = ref_codes | orbit_2311 | orbit_2341
    _check(len(feasible_expected) == 37, 'feasible_37')

    # Check exact rational rank of all 256 branch codes with (T)
    rank7_codes = 0
    rank8_codes = 0
    for b in product(range(4), repeat=4):
        code = ''.join(_sym_4(i, j) for i, j in enumerate(b))
        local = [_branch_form_4(i, j)[0] for i, j in enumerate(b)]
        rk = _rank_exact_q(local + [v for v, _ in _tri_rows(4)])
        if code in ref_codes:
            _check(rk == 7, ('ref_rk', code, rk))
            rank7_codes += 1
        elif code in (orbit_2311 | orbit_2341):
            _check(rk == 8, ('nonref_rk', code, rk))
            rank8_codes += 1
    _check(rank7_codes == 7 and rank8_codes == 30, 'rank_split')

    vals['codes_total_n4'] = 4 ** 4
    vals['codes_feasible_n4'] = 37
    vals['codes_reference_n4'] = 7
    vals['codes_nonrealizable_n4'] = 30
    vals['codes_orbit_2311'] = 24
    vals['codes_orbit_2341'] = 6

    # 6. Exact pi/6 grid census for N = 4 all-four-fan tables
    sine4sq = (0, 1, 3, 4, 3, 1)
    triples4 = tuple(combinations(range(4), 3))
    shapes = [t for t in product(range(1, 5), repeat=3) if sum(t) == 6]
    counts = [0, 0, 0, 0, 0]
    seen_codes = set()
    seen_pairs = set()
    witness_tris = ((1, 2, 3), (2, 1, 3), (1, 1, 4), (3, 2, 1))
    witness_ok = False
    for tris in product(shapes, repeat=4):
        tbl = {}
        for t, tri_vals in zip(triples4, tris):
            for i, val in zip(t, tri_vals):
                j, k = _opp(t, i)
                tbl[(i, j, k)] = tbl[(i, k, j)] = val
        rows = [
            tuple(tbl[(i, j, k)]
                  for j, k in combinations(_opp(range(4), i), 2))
            for i in range(4)
        ]
        if not all(sum(r) in (12, 2 * max(r)) for r in rows):
            continue
        # Determine exact code
        code_chars = []
        for i in range(4):
            errs = [abs(_residual(tbl, _branch_form_4(i, j))) for j in range(4)]
            _check(errs.count(0) == 1, 'unique_row')
            code_chars.append(_sym_4(i, errs.index(0)))
        code = ''.join(code_chars)
        seen_codes.add(code)
        # Squared sine products
        ratios = []
        for h in range(4):
            a, b, c = _opp(range(4), h)
            pairs = _cycle(a, b, c)
            num = prod(sine4sq[tbl[(i, h, j)]] for i, j in pairs)
            den = prod(sine4sq[tbl[(j, h, i)]] for i, j in pairs)
            ratios.append((num, den))
        hubs = tuple(h for h, (p, q) in enumerate(ratios) if p == q)
        counts[len(hubs)] += 1
        if len(hubs) == 2:
            seen_pairs.add(hubs)
        if tris == witness_tris:
            _check(code == '3142', 'witness_code')
            _check(ratios == [(12, 12), (12, 12), (12, 3), (12, 3)], 'w_ratios')
            # Verify failure against all 14 sign assignments x 4 roots
            sign_set = set()
            for model in (twin1, POINTS6[:4]):
                for perm_pts in permutations(model):
                    chi = tuple(_sign(perm_pts, *t) for t in triples4)
                    sign_set.add(chi)
                    s_eqs = list(_single_rows(perm_pts))
                    _check(any(_residual(tbl, eq) != 0 for eq in s_eqs), 'w_fail')
            _check(len(sign_set) == 14, '14_signs')
            witness_ok = True

    _check(witness_ok, 'witness_found')
    _check(seen_codes == feasible_expected, 'seen_codes_37')
    _check(seen_pairs == set(combinations(range(4), 2)), 'all_6_pairs')
    _check(counts == [234, 48, 24, 0, 40], ('grid_counts', counts))

    vals['grid_total_tables'] = sum(counts)
    vals['grid_pass_0'] = counts[0]
    vals['grid_pass_1'] = counts[1]
    vals['grid_pass_2'] = counts[2]
    vals['grid_pass_3'] = counts[3]
    vals['grid_pass_4'] = counts[4]
    vals['n4_realizable_chirotopes'] = 14
    vals['n4_witness_failed_systems'] = 14 * 4
    vals['codes_infeasible_n4'] = 4 ** 4 - 37

    # 7. Signed residuals of witness 3142 against the 7 reference codes
    #    (Table tab:n4-codes-witness), in units of pi/6.
    w_tbl = {}
    for t, tri_vals in zip(triples4, witness_tris):
        for i, val in zip(t, tri_vals):
            j, k = _opp(t, i)
            w_tbl[(i, j, k)] = w_tbl[(i, k, j)] = val
    ref_mids = {
        '2143': (1, 0, 3, 2), '3412': (2, 3, 0, 1), '4321': (3, 2, 1, 0),
        '*111': (0, 0, 0, 0), '2*22': (1, 1, 1, 1), '33*3': (2, 2, 2, 2),
        '444*': (3, 3, 3, 3)
    }
    expected_res = {
        '2143': (2, 0, 0, 2), '3412': (0, 2, 2, 0), '4321': (2, 4, 4, 6),
        '*111': (-8, 0, 2, 6), '2*22': (2, -6, 4, 0),
        '33*3': (0, 4, -6, 2), '444*': (2, 2, 0, -4)
    }
    for code, mids in ref_mids.items():
        res = tuple(
            _residual(w_tbl, _branch_form_4(i, m)) for i, m in enumerate(mids))
        _check(res == expected_res[code], ('w_residuals', code, res))
        _check(any(res), ('w_res_nonzero', code))

    # 8. Sharpness examples (Section sec:sharpness).
    # Example A, units of pi/8: rows at vertices 1..4 for pairs {j,k} in
    # lexicographic order. Exact sines live in Q(sqrt 2): a pair (a, b)
    # means a + b sqrt(2); sin^2(k pi/8) = (1 - cos(k pi/4)) / 2.
    rows_a = ((3, 4, 1), (4, 2, 2), (1, 2, 3), (2, 5, 3))
    a_tbl = {}
    for i, r in enumerate(rows_a):
        for (j, k), val in zip(combinations(_opp(range(4), i), 2), r):
            _check(0 < val < 8, 'a_valid')
            a_tbl[(i, j, k)] = a_tbl[(i, k, j)] = val
    for t in triples4:
        _check(sum(a_tbl[(i, *_opp(t, i))] for i in t) == 8, 'a_tri_sum')
    a_code = []
    for i, r in enumerate(rows_a):
        errs = [
            abs(sum(a_tbl[k] * c for k, c in _branch_form_4(i, j)[0].items())
                - (16 if j == i else 0)) for j in range(4)
        ]
        _check(errs.count(0) == 1, 'a_fan')
        a_code.append(_sym_4(i, errs.index(0)))
    _check(''.join(a_code) == '3412', ('a_code', a_code))
    # Open-semicircle fan at vertex 1 in order (2,3,4); middle comparison
    # A_3 = theta_3(2,4) equals U_3 = theta_3(1,2) + theta_3(1,4).
    _check(a_tbl[(0, 1, 2)] + a_tbl[(0, 2, 3)] == a_tbl[(0, 1, 3)] < 8,
           'a_semicircle')
    _check(a_tbl[(2, 1, 3)] == a_tbl[(2, 0, 1)] + a_tbl[(2, 0, 3)] == 3,
           'a_middle_equality')

    def q2_mul(x, y):
        return (x[0] * y[0] + 2 * x[1] * y[1], x[0] * y[1] + x[1] * y[0])

    cos_pi4 = {
        0: (1, 0), 1: (0, Fraction(1, 2)), 2: (0, 0),
        3: (0, Fraction(-1, 2)), 4: (-1, 0), 5: (0, Fraction(-1, 2)),
        6: (0, 0), 7: (0, Fraction(1, 2))
    }

    def sin2_pi8(k):
        c = cos_pi4[k % 8]
        return (Fraction(1 - c[0], 2), Fraction(-c[1], 2))

    a_num, a_den = (1, 0), (1, 0)
    for i, j in _cycle(1, 2, 3):
        a_num = q2_mul(a_num, sin2_pi8(a_tbl[(i, 0, j)]))
        a_den = q2_mul(a_den, sin2_pi8(a_tbl[(j, 0, i)]))
    # Squared hub-1 ratio is exactly 4, so the sine ratio is 2.
    _check(a_num == q2_mul((4, 0), a_den), ('a_hub1', a_num, a_den))
    vals['sharp_a_hub_ratio'] = 2

    # Example B: unit square, triangle {2,3,4} perturbed by eps = pi/12,
    # units of pi/12 (square margin delta = pi/4, radius 2 delta/3 = pi/6).
    sq = {
        (0, 1, 2): 3, (1, 0, 2): 6, (2, 0, 1): 3,
        (0, 1, 3): 6, (1, 0, 3): 3, (3, 0, 1): 3,
        (0, 2, 3): 3, (2, 0, 3): 3, (3, 0, 2): 6,
        (1, 2, 3): 3, (2, 1, 3): 6, (3, 1, 2): 3
    }
    b_tbl = dict(sq)
    b_tbl[(1, 2, 3)] += 1
    b_tbl[(3, 1, 2)] -= 1
    for (i, j, k), v in list(b_tbl.items()):
        b_tbl[(i, k, j)] = v
        sq[(i, k, j)] = sq[(i, j, k)]
    _check(all(0 < v < 12 for v in b_tbl.values()), 'b_valid')
    for t in triples4:
        _check(sum(b_tbl[(i, *_opp(t, i))] for i in t) == 12, 'b_tri_sum')
    _check(max(abs(b_tbl[k] - sq[k]) for k in sq) == 1 < 2, 'b_radius')
    b_fans = []
    for i in range(4):
        r = [b_tbl[(i, j, k)] for j, k in combinations(_opp(range(4), i), 2)]
        b_fans.append(sum(r) in (24, 2 * max(r)))
    _check(b_fans == [True, False, True, False], ('b_fans', b_fans))
    _check(b_tbl[(2, 1, 3)] == b_tbl[(2, 0, 1)] + b_tbl[(2, 0, 3)],
           'b_middle_equality')
    _check(b_tbl[(3, 1, 2)] < abs(b_tbl[(3, 0, 2)] - b_tbl[(3, 0, 1)]),
           'b_endpoint_fails')
    # Vertex 2 (index 1) loses its fan (sum 13 = pi + eps) but keeps A_2 >= L_2.
    _check(sum(b_tbl[(1, j, k)] for j, k in ((0, 2), (0, 3), (2, 3))) == 13,
           'b_vertex2_sum')
    _check(b_tbl[(1, 2, 3)] >= abs(b_tbl[(1, 0, 2)] - b_tbl[(1, 0, 3)]),
           'b_vertex2_endpoint_holds')
    # sin^2(k pi/12) for the angles that occur: k = 2, 3, 4, 6.
    sin2_12 = {
        2: Fraction(1, 4), 3: Fraction(1, 2), 4: Fraction(3, 4), 6: 1
    }

    def b_ratio(h):
        a, b, c = _opp(range(4), h)
        num = prod(sin2_12[b_tbl[(i, h, j)]] for i, j in _cycle(a, b, c))
        den = prod(sin2_12[b_tbl[(j, h, i)]] for i, j in _cycle(a, b, c))
        return Fraction(num) / Fraction(den)

    _check(b_ratio(0) == 1, 'b_hub1_passes')
    # Hub 3 ratio tan(pi/4 + eps) = sqrt(3) at eps = pi/12 (oriented squared ratio: 3).
    _check(b_ratio(2) == 3, ('b_hub3', b_ratio(2)))

    em = Emitter()
    for k, v in sorted(vals.items()):
        em.emit(k, v)
    em.check('table1_ranks_n3_to_n10', True, 'rank B, ker B^T basis, and linear rank L verified for N=3..10; uniform budgets 1-4 and deficient 2-hub verified for N=4..10')
    em.check('exact_deletions_n4_to_n6', total_deletions == 40, '40 exact rational basis deletions with det J = 1 verified')
    em.check('four_point_37_codes_and_witness', True, '37 = 7 + 30 codes, pooled twin rank 10, witness 3142 fails all 56 ref systems, grid counts [234,48,24,0,40]')
    em.check('bipartite_spanning_trees_n4_to_n6', trees_checked > 0, f'{trees_checked} bipartite spanning trees verified')
    em.check('witness_residual_table', True, 'signed pi/6 residuals of 3142 against all 7 reference codes match Table tab:n4-codes-witness')
    em.check('sharpness_examples_a_b', True, 'Example A (pi/8): code 3412, semicircle at 1, A_3 = U_3, hub-1 ratio exactly 2; Example B (eps = pi/12): radius 1 < 2, fans only at 1 and 3, hub 1 passes, A_4 < L_4, hub-3 squared ratio 3')
    em.save()


if __name__ == '__main__':
    main()
