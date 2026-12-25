"""Hermetic exact replay of the finite computations of the paper (Draft 4).

Inputs (declared under [compute] inputs in paper.toml, read from data/):
  data/Witnesses.lean     the Lean source of the bases the kernel checked;
  data/axioms.out         the committed #print axioms receipt of the library.
Nothing else is read.  Python standard library only, integers and fractions,
no floats.  Every check goes through Emitter.check, so the first failed check
raises and RECOMPUTE: PASS is never printed.  Run directly,

    python3 compute.py > compute.out

prints blocks 1-6, the Lean census and the Box 1 check; when the paper is
built, the same run also writes numbers.json through the Emitter of
ouropen_emit.py.
The loop bounds of block 3 and block 5 are declared input parameters
(note='input_param: ...'); every other emitted number is counted.
"""

# Standard Library
import contextlib
from fractions import Fraction
import hashlib
import io
from itertools import combinations
from math import comb
import pathlib
import re

# First Party
from ouropen_emit import Emitter

HERE = pathlib.Path(__file__).resolve().parent
WITNESSES = HERE / 'data' / 'Witnesses.lean'
AXIOMS = HERE / 'data' / 'axioms.out'

# Loop bounds of the illustrative checks (input parameters, not results).
PART_N_MAX = 30
G_A_MAX = 60
K1KK_K_MAX = 60
ORBIT_N_MAX = 20
DOUBLE_K_MAX = 10

STANDARD_AXIOMS = frozenset({'propext', 'Classical.choice', 'Quot.sound'})

# The claim ledger of Section 5: (claim id, main result?, Lean declaration).
# Every claim has a declaration; a claim without one would be certificate-only.
CLAIMS = (
    ('thm_values', True, 'paper_values'),
    ('thm_dual', True, 'paper_dual'),
    ('thm_lindual', True, 'paper_lindual'),
    ('thm_symmetry', True, 'paper_symmetry'),
    ('thm_twocodes', True, 'paper_two_codes'),
    ('prop_upper', False, 'paper_upper'),
    ('prop_small', False, 'paper_small'),
    ('lem_compression', False, 'paper_compression'),
    ('lem_zykov', False, 'paper_zykov'),
    ('lem_deletion', False, 'paper_deletion'),
    ('cor_lemma1', False, 'paper_cor_lemma1'),
    ('lem_complement', False, 'paper_complement'),
    ('lem_orbit', False, 'paper_orbit'),
    ('prop_forbidden', False, 'no_perm_with_forbidden_pow_n7'),
    ('prop_sevensym', False, 'paper_symmetric_seven'),
    ('prop_seventypes', False, 'paper_seven_types'),
    ('prop_weights', False, 'paper_weights'),
)

LINES = []


def say(text=''):
    LINES.append(text)
    print(text)


def m(n):
    """Edges of the balanced complete bipartite graph on n vertices."""
    return n * n // 4


def pairs(n):
    return list(combinations(range(n), 2))


def index(n):
    return {e: i for i, e in enumerate(pairs(n))}


def triangles(n):
    ix = index(n)
    return [1 << ix[a, b] | 1 << ix[a, c] | 1 << ix[b, c]
            for a, b, c in combinations(range(n), 3)]


def has_triangle(g, tri):
    return any(g & t == t for t in tri)


def mask(n, edges):
    ix = index(n)
    return sum(1 << ix[e] for e in edges)


def span(vectors):
    """All sums of the vectors, or None if they are dependent."""
    out = [0]
    seen = {0}
    for v in vectors:
        if v in seen:
            return None
        out += [x ^ v for x in out]
        seen = set(out)
    return out


def permute(n, perm, g):
    ix = index(n)
    out = 0
    for (a, b), i in ix.items():
        if g >> i & 1:
            x, y = sorted((perm[a], perm[b]))
            out |= 1 << ix[x, y]
    return out


def weights(space):
    out = {}
    for g in space:
        w = bin(g).count('1')
        out[w] = out.get(w, 0) + 1
    return dict(sorted(out.items()))


def lean_basis(text, name):
    """Edge lists of the basis `name` of Witnesses.lean."""
    found = re.search(
        r'def %s : Fin \d+ → GMask :=\s*!\[(.*?)\]\n\n?(?=def|lemma|theorem|/)'
        % name, text, flags=re.S)
    rows = re.findall(r'GMask\.ofEdges \[([^\]]*)\]', found.group(1))
    return [[tuple(map(int, e)) for e in re.findall(r'\((\d), (\d)\)', r)]
            for r in rows]


# ------------------------------------------------------------------ block 1
BASES = (('basis3', 3), ('basis4', 4), ('basis5', 5), ('basis6', 6),
         ('basis7_main', 7), ('basis7_z3', 7), ('basis7_c5', 7),
         ('basis7_c6', 7), ('basis8_c7', 8), ('basis8_t8', 8))


def block_values(e, text):
    say('[1] Codes of the Lean file: independent, dimension C(n,2) - '
        'floor(n^2/4), every nonzero member contains a triangle')
    codes = {}
    for name, n in BASES:
        rows = lean_basis(text, name)
        basis = [mask(n, r) for r in rows]
        space = span(basis)
        tri = triangles(n)
        e.check(name + '_independent', space is not None, name)
        e.check(name + '_dimension', len(basis) == comb(n, 2) - m(n), name)
        e.check(name + '_triangles',
                all(has_triangle(g, tri) for g in space if g), name)
        codes[name] = (rows, basis, space)
        say('    %-11s n=%d dim %2d = %2d - %2d  members %4d  triangles %2d'
            % (name, n, len(basis), comb(n, 2), m(n), len(space), len(tri)))
    for n in range(3, 9):
        top = 2 ** (comb(n, 2) - m(n))
        e.check('product_n%d' % n, top * 2 ** m(n) == 2 ** comb(n, 2))
        say('    n=%d: 2^(%d-%d) = %d; dual 2^%d = %d; product 2^%d'
            % (n, comb(n, 2), m(n), top, m(n), 2 ** m(n), comb(n, 2)))
    first = {}
    for name, n in BASES:
        first.setdefault(n, name)
    for n in range(3, 9):
        e.emit('dim%d' % n, len(codes[first[n]][1]),
               note='Dimension of the optimal linear triangle code, n=%d' % n)
    for n in (3, 4):
        e.emit('mk3_%d' % n, len(codes[first[n]][2]), auxiliary=True,
               note='Members of the optimal code (2^dim), n=%d' % n)
    for n in (5, 6, 7, 8):
        e.emit('mk3_%d' % n, len(codes[first[n]][2]),
               note='M_K3(n) = members of the optimal code, n=%d' % n)
    for n in (7, 8):
        e.emit('mc_%d' % n, len(codes[first[n]][2]),
               note='M_Codd(n) = M_K3(n) = 2^dim, n=%d' % n)
        # Only edges7 is quoted (Proposition 17); the rest are printed
        # for the record and marked auxiliary.
        e.emit('edges%d' % n, comb(n, 2), auxiliary=(n != 7),
               note='Pairs C(n,2), n=%d' % n)
        e.emit('m%d' % n, m(n), auxiliary=True,
               note='floor(n^2/4), n=%d' % n)
        e.emit('tri%d' % n, len(triangles(n)), auxiliary=True,
               note='Triangles of K_n, n=%d' % n)
    e.emit('nonzero7', len(codes['basis7_main'][2]) - 1,
           note='Nonzero members of the code of Box 1')
    e.emit('edges9', comb(9, 2), note='Pairs C(9,2) in open question (i)')
    e.emit('m9', m(9), note='floor(81/4) in open question (i)')
    e.emit('dim9', comb(9, 2) - m(9), note='Exponent of the bound at n=9')
    return codes


# ------------------------------------------------------------------ block 2
SYMMETRIES = (
    ('basis7_z3', 7, (1, 2, 0, 3, 5, 6, 4), 3, '(0 1 2)(4 5 6)'),
    ('basis7_c5', 7, (1, 2, 3, 4, 0, 5, 6), 5, '(0 1 2 3 4)'),
    ('basis7_c6', 7, (1, 2, 3, 4, 5, 0, 6), 6, '(0 1 2 3 4 5)'),
    ('basis8_c7', 8, (1, 2, 3, 4, 5, 6, 0, 7), 7, '(0 1 2 3 4 5 6)'),
    ('basis8_t8', 8, (1, 2, 3, 4, 5, 6, 0, 7), 7, '(0 1 2 3 4 5 6)'),
)


def block_symmetry(e, codes):
    say('[2] Invariance and weights')
    for name, n, perm, order, label in SYMMETRIES:
        _, basis, space = codes[name]
        members = set(space)
        e.check(name + '_invariant',
                all(permute(n, perm, g) in members for g in basis), label)
        p, k = list(perm), 1
        while p != list(range(n)):
            p, k = [perm[x] for x in p], k + 1
        e.check(name + '_order', k == order, label)
        say('    %-11s invariant under %s, order %d' % (name, label, k))
    for name in ('basis7_main', 'basis8_c7', 'basis8_t8'):
        say('    weights %-11s %s' % (name, ' '.join(
            '%d:%d' % kv for kv in weights(codes[name][2]).items())))
    wv = weights(codes['basis8_c7'][2])
    ww = weights(codes['basis8_t8'][2])
    top = comb(8, 2)
    e.check('weights_even', all(w % 2 == 0 for w in list(wv) + list(ww)))
    e.check('weights_symmetric',
            all(wv.get(w, 0) == wv.get(top - w, 0) for w in range(top + 1))
            and all(ww.get(w, 0) == ww.get(top - w, 0)
                    for w in range(top + 1)))
    for w in range(0, top + 1, 2):
        # V's distribution is the Lean statement prop:weights (printed
        # verbatim there); only its weight-4 count is quoted in prose.
        e.emit('w_v_%d' % w, wv.get(w, 0), auxiliary=(w != 4),
               note='Members of V (basis8_c7) of weight %d' % w)
    for w in range(0, top // 2 + 1, 2):
        # Only the weight-4 count of W is quoted (proof of Theorem 5).
        e.emit('w_w_%d' % w, ww.get(w, 0), auxiliary=(w != 4),
               note='Members of W (basis8_t8) of weight %d' % w)
    fano = []
    for i in range(7):
        a, b, c, d = i, (i + 1) % 7, (i + 5) % 7, (i + 3) % 7
        fano.append(mask(8, [tuple(sorted(x)) for x in
                             ((a, b), (a, c), (b, c), (d, 7))]))
    four = sorted(g for g in codes['basis8_c7'][2] if bin(g).count('1') == 4)
    e.check('fano_members', four == sorted(fano))
    lines = [frozenset((i, (i + 1) % 7, (i + 5) % 7)) for i in range(7)]
    e.check('fano_lines_meet_once',
            all(len(x & y) == 1 for x, y in combinations(lines, 2)))
    say('    the %d weight-4 members of basis8_c7 are the triangles '
        '{i,i+1,i+5} with the edge {i+3,7}' % len(four))
    say('    the %d triangles form a Fano plane: any two of the %d lines '
        'meet in 1 point' % (len(lines), len(lines)))
    full = (1 << top) - 1
    e.check('k8_in_both', all(full in set(codes[x][2])
                              for x in ('basis8_c7', 'basis8_t8')))
    say('    K_8 is in both codes; weight-4 members: %d and %d'
        % (wv.get(4, 0), ww.get(4, 0)))


# ------------------------------------------------------------------ block 3
def count_sets(n, edges):
    """I(G): edge subsets meeting every triangle of G in at most one edge."""
    edges = list(edges)
    eset = set(edges)
    ix = {x: i for i, x in enumerate(edges)}
    clash = [0] * len(edges)
    for a, b, c in combinations(range(n), 3):
        t = [(a, b), (a, c), (b, c)]
        if all(x in eset for x in t):
            for x, y in combinations(t, 2):
                clash[ix[x]] |= 1 << ix[y]
                clash[ix[y]] |= 1 << ix[x]
    memo = {}

    def go(free):
        if not free:
            return 1
        if free in memo:
            return memo[free]
        best, deg, rest = -1, -1, free
        while rest:
            low = rest & -rest
            i = low.bit_length() - 1
            d = bin(clash[i] & free).count('1')
            if d > deg:
                best, deg = i, d
            rest ^= low
        if deg == 0:
            out = 1 << bin(free).count('1')
        else:
            out = (go(free & ~(1 << best))
                   + go(free & ~(1 << best) & ~clash[best]))
        memo[free] = out
        return out
    return go((1 << len(edges)) - 1)


def partitions(n, top=None):
    top = n if top is None else top
    if n == 0:
        yield ()
        return
    for a in range(min(n, top), 0, -1):
        for rest in partitions(n - a, a):
            yield (a,) + rest


def multipartite(parts):
    side = [j for j, a in enumerate(parts) for _ in range(a)]
    return [x for x in pairs(len(side)) if side[x[0]] != side[x[1]]]


def block_dual(e):
    say('[3] The number I(G) of edge sets meeting each triangle at most once')
    for n in range(0, 7):
        ps = pairs(n)
        best, tops = 0, []
        for bits in range(1 << len(ps)):
            v = count_sets(n, [x for i, x in enumerate(ps) if bits >> i & 1])
            if v > best:
                best, tops = v, []
            if v == best:
                tops.append(bits)
        e.check('max_I_n%d' % n, best == 2 ** m(n))
        say('    n=%d: all %d labeled graphs, max I = %d = 2^%d, at %d of '
            'them' % (n, 1 << len(ps), best, m(n), len(tops)))
        if n >= 4:
            bal = {mask(n, multipartite_on(n, side))
                   for side in balanced_sides(n)}
            e.check('max_I_only_balanced_n%d' % n, set(tops) == bal)
            e.emit('bal%d' % n, len(tops),
                   note='Labeled graphs on %d vertices with I = 2^m(n), '
                   'exactly the balanced complete bipartite graphs' % n)
    for n in (7, 8):
        vals = [(count_sets(n, multipartite(p)), p) for p in partitions(n)]
        best = max(v for v, _ in vals)
        e.check('max_I_multipartite_n%d' % n, best == 2 ** m(n))
        e.emit('parts%d' % n, len(vals),
               note='Partitions of %d (complete multipartite graphs up to '
               'isomorphism)' % n)
        say('    n=%d: the complete multipartite graphs up to isomorphism '
            '(one for each of the %d partitions of n), max I = %d = 2^%d, '
            'at parts %s' % (n, len(vals), best, m(n), ' '.join(
                str(p).replace(' ', '') for v, p in vals if v == best)))
    k5 = count_sets(5, multipartite((1,) * 5))
    single, double = comb(5, 2), comb(5, 2) * comb(3, 2) // 2
    e.check('I_K5_matchings', k5 == 1 + single + double)
    e.check('I_K5_bound', k5 <= 2 ** m(5))
    e.emit('k5_single', single, note='Matchings of K_5 with one edge')
    e.emit('k5_double', double, note='Matchings of K_5 with two edges')
    e.emit('ik5', k5, note='I(K_5), the number of matchings of K_5')
    say('    I(K_5) = 1 + %d + %d = %d <= 2^%d = %d'
        % (single, double, k5, m(5), 2 ** m(5)))
    for k in range(1, 5):
        formula = 2 * (2 ** k + 1) ** k - 2 ** (k * k)
        e.check('I_K1kk_k%d' % k,
                formula == count_sets(2 * k + 1, multipartite((k, k, 1))))
        e.emit('k1kk_%d' % k, formula,
               note='I(K_{1,k,k}) for k=%d, formula and direct count' % k)
        say('    I(K_{1,%d,%d}) = 2(2^%d+1)^%d - 2^%d = %d <= 2^%d = %d'
            % (k, k, k, k, k * k, formula, m(2 * k + 1), 2 ** m(2 * k + 1)))
    bad = total = 0
    for n in range(1, PART_N_MAX + 1):
        k = n // 2
        for p in partitions(n):
            if len(p) < 3 or p == (1,) * 5 or (
                    len(p) == 3 and n == 2 * k + 1 and p == (k, k, 1)):
                continue
            total += 1
            bad += 1 + sum(2 ** a - 1 for a in p[1:]) > 2 ** k
    e.check('deletion_inequality', bad == 0)
    e.emit('deletion_parts', total,
           note='Partitions checked against the deletion inequality')
    e.emit('max_part_n', PART_N_MAX,
           note='input_param: largest n of the deletion-inequality check')
    say('    deletion bound 1 + sum_{j>=2}(2^{a_j}-1) <= 2^floor(n/2): all '
        '%d partitions of 1 <= n <= %d into at least 3 parts other than '
        '(1,1,1,1,1) and (k,k,1)' % (total, PART_N_MAX))
    g = [None] + [Fraction(2 ** a - 1, a) for a in range(1, G_A_MAX + 1)]
    checked = [a for a in range(1, G_A_MAX)
               if g[a + 1] / g[a] >= Fraction(a + 4, a + 3)]
    e.check('g_ratio', checked == list(range(1, G_A_MAX)))
    e.emit('max_g_n', G_A_MAX, auxiliary=True,
           note='input_param: g(a) tabulated for 1 <= a <= this bound')
    e.emit('max_g_a', max(checked),
           note='Largest a with g(a+1)/g(a) >= (a+4)/(a+3) checked')
    say('    g(a+1)/g(a) >= (a+4)/(a+3) for 1 <= a <= %d, g(a) = (2^a-1)/a'
        % max(checked))
    ks = [k for k in range(1, K1KK_K_MAX + 1)
          if 2 * (2 ** k + 1) ** k - 2 ** (k * k) <= 2 ** (k * k + k)]
    e.check('K1kk_bound', ks == list(range(1, K1KK_K_MAX + 1)))
    e.emit('max_k1kk_k', K1KK_K_MAX,
           note='input_param: largest k of the K_{1,k,k} inequality check')
    say('    2(2^k+1)^k - 2^(k^2) <= 2^(k^2+k) for 1 <= k <= %d' % max(ks))


def balanced_sides(n):
    for side in combinations(range(n), n // 2):
        yield side


def multipartite_on(n, side):
    side = set(side)
    return [x for x in pairs(n) if (x[0] in side) != (x[1] in side)]


# ------------------------------------------------------------------ block 4
def block_linear(e):
    say('[4] Linear spaces of triangle-free graphs of the largest dimension')
    for n in (3, 4, 5):
        d = comb(n, 2)
        tri = triangles(n)
        good = [not has_triangle(g, tri) for g in range(1 << d)]
        want = m(n)
        found = []

        def grow(basis, space, pivots, top):
            # rows in reduced echelon form, pivots strictly decreasing
            if len(basis) == want:
                found.append(space)
                return
            if top < want - len(basis):
                return
            for p in range(top - 1, -1, -1):
                low = [i for i in range(p) if i not in pivots]
                if any(b >> p & 1 for b in basis):
                    continue
                for bits in range(1 << len(low)):
                    v = 1 << p
                    for j, i in enumerate(low):
                        if bits >> j & 1:
                            v |= 1 << i
                    new = []
                    for x in space:
                        if not good[x ^ v]:
                            break
                        new.append(x ^ v)
                    else:
                        grow(basis + [v], space + new, pivots | {p}, p)

        grow([], [0], frozenset(), d)
        more = 0
        for space in found:
            inside = set(space)
            for v in range(1 << d):
                if v not in inside and all(good[x ^ v] for x in space):
                    more += 1
        e.check('lin_no_larger_n%d' % n, more == 0)
        bip = {mask(n, multipartite_on(n, side))
               for side in balanced_sides(n)}
        of_bip = 0
        for space in found:
            union = 0
            for x in space:
                union |= x
            of_bip += union in bip
        e.check('lin_bipartite_n%d' % n, len(bip) == of_bip)
        e.check('lin_unique_iff_n_ne_3_n%d' % n,
                (len(found) == of_bip) == (n != 3))
        e.emit('lin%d' % n, len(found),
               note='Linear triangle-free families of dimension m(n), n=%d'
               % n)
        e.emit('bip%d' % n, of_bip, auxiliary=True,
               note='Subgraph spaces of balanced complete bipartite graphs')
        say('    n=%d: largest dimension %d; spaces of that dimension %d; '
            'subgraph spaces of balanced complete bipartite graphs %d'
            % (n, want, len(found), of_bip))


# ------------------------------------------------------------------ block 5
def orbits(perm, edges):
    edges = set(edges)
    seen, count, closed = set(), 0, True
    for x in edges:
        if x in seen:
            continue
        count += 1
        while x not in seen:
            closed &= x in edges
            seen.add(x)
            x = tuple(sorted((perm[x[0]], perm[x[1]])))
    return count if closed else None


def cycles(n, cyc):
    perm = list(range(n))
    for c in cyc:
        for i, x in enumerate(c):
            perm[x] = c[(i + 1) % len(c)]
    return perm


def cross(n, side):
    side = set(side)
    return [x for x in pairs(n) if (x[0] in side) != (x[1] in side)]


def block_orbits(e):
    say('[5] Orbit counts of the symmetry obstructions')
    ok = True
    for n in range(6, ORBIT_N_MAX + 1):
        k = n // 2
        perm = cycles(n, [(0, 1, 2)])
        for s in range(3, n + 1):
            ok &= orbits(perm, cross(n, range(s))) == (s - 2) * (n - s)
        low = (k - 2) * (n - k)
        high = (k - 1) * (n - k - 1) if n % 2 == 0 else (k - 1) * k
        ok &= low < high
    e.check('three_cycle_orbits', ok)
    e.emit('orbit_n_max', ORBIT_N_MAX,
           note='input_param: largest n of the 3-cycle orbit check')
    say('    3-cycle, 6 <= n <= %d: (s-2)(n-s) orbits on the cross edges '
        'when a side of size s holds the cycle' % ORBIT_N_MAX)
    ok, tops = True, []
    for k in range(3, DOUBLE_K_MAX + 1):
        n = 2 * k + 1
        perm = cycles(n, [(0, 1), (2, 3)])
        same = orbits(perm, cross(n, range(k + 1)))
        rest = list(range(4, n))
        split = orbits(perm, cross(n, [0, 1] + rest[:k - 1]))
        ok &= same == k * k - k and split == k * k - k + 1
        tops.append(n)
    e.check('double_transposition_orbits', ok)
    e.emit('double_n_max', max(tops),
           note='Largest odd n = 2k+1 of the double-transposition check '
           '(k up to the input parameter DOUBLE_K_MAX)')
    say('    double transposition, n = 2k+1, 3 <= k <= %d: k^2-k orbits '
        '(same side), k^2-k+1 orbits (split)' % DOUBLE_K_MAX)


# ------------------------------------------------------------------ block 6
def cycle_type(perm):
    seen, out = set(), []
    for x in range(len(perm)):
        c = 0
        while x not in seen:
            seen.add(x)
            x = perm[x]
            c += 1
        if c:
            out.append(c)
    return tuple(sorted(out, reverse=True))


def block_seven(e):
    say('[6] Cycle types at n = 7')
    bad = {(2, 1, 1, 1, 1, 1), (3, 1, 1, 1, 1), (2, 2, 1, 1, 1)}
    types = list(partitions(7))
    left = []
    for t in types:
        cyc, at = [], 0
        for c in t:
            cyc.append(tuple(range(at, at + c)))
            at += c
        perm = cycles(7, cyc)
        p, seen = list(perm), set()
        for _ in range(12):
            seen.add(cycle_type(p))
            p = [perm[x] for x in p]
        if not seen & bad:
            left.append(t)
    e.check('types_left', left == [(7,), (6, 1), (5, 1, 1), (3, 3, 1),
                                   (2, 2, 2, 1), (1,) * 7])
    e.emit('cycle_types7', len(types), note='Cycle types of S_7')
    e.emit('types_left', len(left),
           note='Cycle types at n=7 with no forbidden power')
    say('    %d cycle types; with no power a transposition, a 3-cycle or a '
        'double transposition: %s' % (len(types), ' '.join(
            str(t).replace(' ', '') for t in left)))
    six = cycles(7, [(0, 1, 2, 3, 4, 5)])
    two = [six[x] for x in six]
    three = [six[x] for x in two]
    e.check('six_cycle_powers', cycle_type(two) == (3, 3, 1)
            and cycle_type(three) == (2, 2, 2, 1))
    # The 7-cycle: GF(2)[Z_7]-submodules of the space of graphs.
    ix = index(7)
    shift = cycles(7, [tuple(range(7))])
    step = [ix[tuple(sorted((shift[a], shift[b])))] for a, b in pairs(7)]
    npairs = len(step)

    def move(g, r=1):
        for _ in range(r):
            out = 0
            for i in range(npairs):
                if g >> i & 1:
                    out |= 1 << step[i]
            g = out
        return g

    def poly(g, exps):
        out = 0
        for r in exps:
            out ^= move(g, r)
        return out

    tri = triangles(7)
    classes = [mask(7, [x for x in pairs(7)
                        if min(x[1] - x[0], 7 - x[1] + x[0]) == d])
               for d in (1, 2, 3)]
    e.check('orbits_triangle_free',
            all(not has_triangle(c, tri) for c in classes))
    # x^7 - 1 = (x - 1)(x^3 + x + 1)(x^3 + x^2 + 1) over GF(2)
    comps = []
    for exps, cof in (((0, 1, 3), (0, 1, 2, 4)), ((0, 2, 3), (0, 2, 3, 4))):
        gens = [poly(1 << i, cof) for i in range(npairs)]
        e.check('annihilator_%s' % ''.join(map(str, exps)),
                all(poly(g, exps) == 0 for g in gens))
        space = {0}
        for g in gens:
            if g not in space:
                space |= {x ^ g for x in space}
        e.check('component_size', len(space) == 1 << (3 * 3))
        comps.append(sorted(space))
    subs, nlines, nplanes = [], set(), set()
    for space in comps:
        lines = set()
        for g in space:
            if g:
                a, b, c = g, move(g), move(g, 2)
                lines.add(frozenset((0, a, b, c, a ^ b, a ^ c, b ^ c,
                                     a ^ b ^ c)))
        planes = set()
        for x, y in combinations(sorted(map(sorted, lines)), 2):
            planes.add(frozenset(u ^ v for u in x for v in y))
        e.check('line_size', all(len(x) == 8 for x in lines))
        e.check('plane_size', all(len(x) == 64 for x in planes))
        nlines.add(len(lines))
        nplanes.add(len(planes))
        subs.append([[frozenset([0])], sorted(lines, key=sorted),
                     sorted(planes, key=sorted), [frozenset(space)]])
    # GF(8)^3 has (8^3 - 1)/(8 - 1) lines and as many planes.
    e.check('lines_planes', nlines == nplanes == {(8 ** 3 - 1) // (8 - 1)})
    tested = codes = batch = single = 0
    for a in range(4):
        for x in subs[0][a]:
            if any(not has_triangle(u, tri) for u in x if u):
                # x has a nonzero graph without a triangle, so every
                # submodule with first part x is excluded at once
                tested += len(subs[1][3 - a])
                batch += len(subs[1][3 - a])
                continue
            for y in subs[1][3 - a]:
                tested += 1
                single += 1
                codes += all(has_triangle(u ^ v, tri)
                             for u in x for v in y if u ^ v)
    # The case split of Proposition 17 after the reflection i -> -i, which
    # exchanges the two cubic summands: a plane in one summand and a line in
    # the other.  A plane or line is "free" if it holds a nonzero graph
    # without a triangle.
    def free(x):
        return any(not has_triangle(u, tri) for u in x if u)

    n_lines, n_planes = next(iter(nlines)), next(iter(nplanes))
    planes_free = sum(free(x) for x in subs[0][2])
    lines_free = sum(free(y) for y in subs[1][1])
    e.check('reflection_symmetric_counts',
            planes_free == sum(free(x) for x in subs[1][2])
            and lines_free == sum(free(y) for y in subs[0][1]))
    rest_planes = [x for x in subs[0][2] if not free(x)]
    rest_lines = [y for y in subs[1][1] if not free(y)]
    rest_pairs = 0
    for x in rest_planes:
        for y in rest_lines:
            rest_pairs += 1
            e.check('rest_pair_has_free_graph',
                    any(not has_triangle(u ^ v, tri)
                        for u in x for v in y if u ^ v))
    e.emit('sym_pairs', n_lines * n_planes,
           note='Plane and line pairs after the reflection')
    e.emit('planes_free', planes_free,
           note='Planes holding a nonzero triangle-free graph')
    e.emit('lines_free', lines_free,
           note='Lines holding a nonzero triangle-free graph')
    e.emit('rest_pairs', rest_pairs,
           note='Pairs of a remaining plane and a remaining line')
    say('    reflection: %d plane-line pairs; %d planes and %d lines hold a '
        'nonzero triangle-free graph; %d x %d = %d pairs remain, each '
        'checked' % (n_lines * n_planes, planes_free, lines_free,
                     len(rest_planes), len(rest_lines), rest_pairs))
    nl = nlines.pop()
    e.check('submodule_count', tested == 1 + nl * nl + nl * nl + 1)
    e.check('no_seven_cycle_code', codes == 0)
    e.check('exclusion_split', batch + single == tested)
    e.emit('lines8', nl, note='Lines of GF(8)^3')
    e.emit('planes8', nplanes.pop(), note='Planes of GF(8)^3')
    e.emit('submods', tested,
           note='Submodules of dimension 9 with no nonzero fixed vector')
    say('    7-cycle: %d submodules of dimension 9 with no nonzero fixed '
        'vector, %d of them triangle codes' % (tested, codes))
    say('    excluded with their first part: %d; tested graph by graph: %d'
        % (batch, single))


# ------------------------------------------------------------ Lean census
def block_census(e, text):
    say('[Lean] Declarations in the axiom receipt and the claim ledger')
    found = re.findall(
        r"^'([^']+)' (?:depends on axioms: \[([^\]]*)\]"
        r'|does not depend on any axioms)', text, flags=re.M)
    names = [name for name, _ in found]
    axioms = [{a.strip() for a in ax.split(',') if a.strip()}
              for _, ax in found]
    e.check('receipt_names_unique', len(set(names)) == len(names))
    e.check('receipt_standard_axioms',
            all(ax <= STANDARD_AXIOMS for ax in axioms))
    e.emit('lean_decl_total', len(names),
           note='Declarations in data/axioms.out')
    say('    %d declarations, each on a subset of '
        'propext, Classical.choice, Quot.sound' % len(names))
    present = {n.split('TriangleFreeCodeCap.', 1)[-1] for n in names}
    lean = [c for c in CLAIMS if c[2] is not None]
    e.check('claim_decls_in_receipt', all(c[2] in present for c in lean))
    main = [c for c in CLAIMS if c[1]]
    main_lean = [c for c in main if c[2] is not None]
    e.emit_ratio('main_lean_share', len(main_lean), len(main),
                 note='Main results proved in Lean')
    e.emit_ratio('all_lean_share', len(lean), len(CLAIMS),
                 note='Numbered claims proved in Lean')
    say('    claims: %d of %d main results in Lean; %d of %d claims in Lean; '
        '%d certificate only (%s)' % (
            len(main_lean), len(main), len(lean), len(CLAIMS),
            len(CLAIMS) - len(lean),
            ', '.join(c[0] for c in CLAIMS if c[2] is None)))


# ------------------------------------------------------ Box 1 and Table 1
def run_box():
    """The Section 1 Python box, verbatim and in order."""
    from itertools import combinations as C
    B = """01 04 14;02 05 06 26;03 06 12 13 14 24;03 05 13 14 15 16 23
25 26 34;03 05 06 13 15 26 35;05 13 16 36;04 06 14 15 16 23 45;04
05 06 13 14 15 23 24 25 46;03 13 15 24 25 26 56"""
    bit = {a + b: 1 << i for i, (a, b) in enumerate(C("0123456", 2))}
    tri = [bit[a+b] + bit[a+c] + bit[b+c] for a, b, c in C("0123456", 3)]
    span = {0}
    for g in B.split(";"):
        span.update({x ^ sum(bit[e] for e in g.split()) for x in span})
    print(len(span), all(any(x & t == t for t in tri) for x in span - {0}))
    return B


def codeword_rows(rows):
    return '\n'.join(
        r'\codeword{%s}' % ' '.join('%d%d' % x for x in r) for r in rows)


def block_box_and_table(e, codes):
    say('[Box 1, Table 1] The Section 1 Python box and the printed bases')
    buf = io.StringIO()
    with contextlib.redirect_stdout(buf):
        box_b = run_box()
    printed = buf.getvalue().strip()
    dim7 = len(codes['basis7_main'][1])
    e.check('box1_output', printed == '%d True' % (1 << dim7), printed)
    rows = [[(int(a), int(b)) for a, b in re.findall(r'\b(\d)(\d)\b', g)]
            for g in box_b.split(';')]
    e.check('box1_basis_is_basis7_main',
            [mask(7, r) for r in rows] == codes['basis7_main'][1])
    say('    Python box basis equals the Lean basis basis7_main (%d graphs)'
        % len(rows))
    say('    Python box prints: ' + printed)
    for name, n in (('basis7_main', 7), ('basis8_c7', 8), ('basis8_t8', 8)):
        lean_rows = codes[name][0]
        text = codeword_rows(lean_rows)
        back = [[(int(a), int(b)) for a, b in re.findall(r'\b(\d)(\d)\b', w)]
                for w in re.findall(r'\\codeword\{([^}]*)\}', text)]
        e.check('table_' + name, [mask(n, r) for r in back]
                == codes[name][1])
        e.emit_table(name, text)
        say('    Table 1 column %s: %d basis graphs printed from '
            'Witnesses.lean' % (name, len(back)))

    # Compact hex bitmask witnesses for Proposition 8 (n = 3..6)
    p8_parts = []
    for name, n in (('basis3', 3), ('basis4', 4), ('basis5', 5), ('basis6', 6)):
        masks_n = codes[name][1]
        hex_str = ', '.join('\\texttt{%x}' % g for g in masks_n)
        e.check('prop8_hex_' + name,
                [int(s, 16) for s in ['%x' % g for g in masks_n]] == masks_n)
        p8_parts.append('$n=%d$: %s' % (n, hex_str))
    e.emit_table('prop8_masks', '; '.join(p8_parts))

    # Minimal cyclic-translate hex seed masks for Proposition 16 (orders 3, 5, 6)
    p16_specs = (
        ('basis7_z3', 3, (1, 2, 0, 3, 5, 6, 4), (0x8380, 0x320a, 0x48047)),
        ('basis7_c5', 5, (1, 2, 3, 4, 0, 5, 6), (0x10a0b0, 0x1d21)),
        ('basis7_c6', 6, (1, 2, 3, 4, 5, 0, 6), (0x4299, 0x20024)),
    )
    p16_parts = []
    for name, order, perm, seeds in p16_specs:
        orb_gens = []
        for s in seeds:
            cur = s
            for _ in range(order):
                if cur not in orb_gens:
                    orb_gens.append(cur)
                cur = permute(7, perm, cur)
        # Reduce orb_gens over F_2 and verify span equals codes[name][2]
        sp = {0}
        for g in orb_gens:
            sp |= {x ^ g for x in sp}
        e.check('prop16_seeds_' + name, sp == set(codes[name][2]))
        hex_str = ', '.join('\\texttt{%x}' % s for s in seeds)
        p16_parts.append('order %d: %s' % (order, hex_str))
    e.emit_table('prop16_seeds', '; '.join(p16_parts))


def main():
    e = Emitter()
    wtext = WITNESSES.read_text(encoding='utf-8')
    atext = AXIOMS.read_text(encoding='utf-8')
    say('data/Witnesses.lean sha256 '
        + hashlib.sha256(wtext.encode('utf-8')).hexdigest())
    say('data/axioms.out sha256 '
        + hashlib.sha256(atext.encode('utf-8')).hexdigest())
    codes = block_values(e, wtext)
    block_symmetry(e, codes)
    block_dual(e)
    block_linear(e)
    block_orbits(e)
    block_seven(e)
    block_census(e, atext)
    block_box_and_table(e, codes)
    e.save()
    say('RECOMPUTE: PASS')


if __name__ == '__main__':
    main()
