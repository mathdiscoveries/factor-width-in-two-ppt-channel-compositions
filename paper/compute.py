"""Exact finite checks for the factor-width paper.

The proofs do not use this program. It checks the constants of the seed and
the bounds for its order m in integer arithmetic. It builds the six-track lift
of two small graphs and checks the order lemma and the lemmas on exponents for
all pairs of vertices. For small formulas it computes the least value Gamma
that decides whether the test matrix of the gap lemma is nonnegative on all
sparse vectors. All arithmetic is exact.
"""
# Standard Library
from fractions import Fraction
from itertools import product
import math

# First Party
from ouropen_emit import Emitter

NEAR = Fraction(4, 5)
GIRTH = 12 * 33


def constants():
    """The numbers used for the kernel of the seed."""
    a = NEAR
    assert (1 - a * a) / (1 + 17 * a * a + 18 * a) == Fraction(1, 73)
    assert 11 * a**34 < Fraction(1, 146)
    assert 4 * 17 < 9 * 9
    assert 2 * 198 == GIRTH


def order(n0):
    """The number of binary digits of the labels and the order m."""
    bits = (n0 - 1).bit_length()
    return bits, n0 + 9 * n0 * (3 * bits + 2)


def size_bounds():
    """Bounds for m from 17^198 < q <= q0 with an explicit prime q0."""
    k = 17 * 19657
    q0 = k * 2**791 + 1
    assert k < 2**791 and pow(3, (q0 - 1) // 2, q0) == q0 - 1  # Proth
    assert q0 > 17**198 and q0 % 68 == 1
    low = 17**198 + 1
    ends = []
    for q in (low, q0):
        ends.append(order(q * (q * q - 1) // 2))
    (b1, m1), (b2, m2) = ends
    unit = 10**733
    assert 252 * unit < m1 and m2 < 271 * unit
    return b1, b2


COMPLETE = (4, [(i, j) for i in range(4) for j in range(i + 1, 4)])
PETERSEN = (10, [(i, (i + 1) % 5) for i in range(5)]
            + [(i, i + 5) for i in range(5)]
            + [(5 + i, 5 + (i + 2) % 5) for i in range(5)])
TRIANGLE = (3, [(0, 1), (1, 2), (0, 2)])


class Lift:
    """The six-track lift of a graph with oriented edges (source, target)."""

    def __init__(self, n0, edges):
        bits = max(1, (n0 - 1).bit_length())
        size = range(len(edges))
        lists = [sorted(size, key=lambda e: edges[e][0])]
        for j in range(bits):
            lists.append(sorted(lists[-1], key=lambda e: edges[e][1] >> j & 1))
        steps = range(1, bits + 1)
        self.tracks = [
            [('r', v) for v in range(n0)],
            [('a', e, j) for j in range(1, bits + 2) for e in lists[j - 1]],
            *([('b', e, j) for j in steps for e in lists[j - 1]
               if edges[e][1] >> (j - 1) & 1 == b] for b in (0, 1)),
            [('c', e, j) for j in steps for e in lists[j]],
            [('f', e) for e in lists[bits]]]
        self.place = {u: (i, k) for i, t in enumerate(self.tracks)
                      for k, u in enumerate(t)}
        self.vertices = list(self.place)
        self.fibre = {u: u[1] if u[0] == 'r' else
                      edges[u[1]][1 if u[0] == 'f' else 0]
                      for u in self.vertices}
        self.strong, self.weak = [], []
        for e, (source, target) in enumerate(edges):
            path = [('r', source)]
            for j in steps:
                path += [('a', e, j), ('b', e, j), ('c', e, j)]
            path += [('a', e, bits + 1), ('f', e), ('r', target)]
            for u, v in zip(path, path[1:]):
                weak = u[0] == 'a' and v[0] == 'f'
                (self.weak if weak else self.strong).append((u, v))
        self.near = {u: set() for u in self.vertices}
        for u, v in self.strong + self.weak:
            self.near[u].add(v)
            self.near[v].add(u)

    def pairs(self):
        """All u < v on a track in different fibres."""
        for track in self.tracks:
            for k, v in enumerate(track):
                for u in track[:k]:
                    if self.fibre[u] != self.fibre[v]:
                        yield u, v

    def exponents(self):
        """The table h, after checking the lemmas on orders and exponents."""
        near, place = self.near, self.place
        assert all(place[u][0] != place[v][0] for u in near for v in near[u])
        forward = set()
        for u, v in self.pairs():
            assert not near[u] & near[v]
            for y, z in product(near[u], near[v]):
                assert place[y][0] != place[z][0] or place[y] < place[z]
            forward |= {(u, z) for z in near[v] | {v}}
        for u, z in forward:
            assert z != u and z not in near[u] and (z, u) not in forward

        def eta(u, z):
            return ((u, z) in forward) - ((z, u) in forward)

        h = {(u, v): min(eta(u, z) for z in near[v] | {v})
             for u in near for v in near if u != v}
        for (u, v), value in h.items():
            assert value <= eta(u, v) and value + h[v, u] <= 0
            assert v not in near[u] or value <= 0
        assert all(h[pair] == 1 for pair in self.pairs())
        return h


def solve(matrix, rhs):
    """Solve a positive definite rational system."""
    n = len(rhs)
    rows = [[Fraction(x) for x in row] + [Fraction(y)]
            for row, y in zip(matrix, rhs)]
    for c in range(n):
        rows[c] = [x / rows[c][c] for x in rows[c]]
        for r in range(n):
            if r != c:
                rows[r] = [x - rows[r][c] * y
                           for x, y in zip(rows[r], rows[c])]
    return [row[n] for row in rows]


def falsified(clauses):
    """The least number of clauses falsified by an assignment."""
    top = max(abs(x) for c in clauses for x in c)
    return min(sum(all((s[abs(x) - 1] > 0) != (x > 0) for x in c)
                   for c in clauses) for s in product((1, -1), repeat=top))


def gamma(clauses):
    """min over w of sum d_i (1 - |w_i|)^2 + sum l_c(w)^2, exactly.

    The two private indices of a clause are eliminated by hand: for signs
    t1, t2 their terms and the clause term have the minimum (r + t1 + t2)^2/3.
    """
    n = max(abs(x) for c in clauses for x in c) + 1
    rows = []
    weight = [0] * (n - 1) + [len(clauses)]
    for c in clauses:
        row = [0] * (n - 1) + [1]
        for x in c:
            row[abs(x) - 1] += 1 if x > 0 else -1
            weight[abs(x) - 1] += 1
        rows.append(row)
    matrix = [[sum(r[i] * r[j] for r in rows) + 3 * weight[i] * (i == j)
               for j in range(n)] for i in range(n)]
    inverse = list(zip(*(solve(matrix, [int(i == j) for i in range(n)])
                         for j in range(n))))
    scale = math.lcm(*(x.denominator for row in inverse for x in row))
    whole = [[int(x * scale) for x in row] for row in inverse]
    sums = {}
    for shift in product((-2, 0, 2), repeat=len(rows)):
        key = tuple(sum(s * r[i] for s, r in zip(shift, rows))
                    for i in range(n))
        square = sum(s * s for s in shift)
        sums[key] = min(square, sums.get(key, square))
    best = None
    for sign in product((1, -1), repeat=n):
        for key, square in sums.items():
            b = [3 * weight[i] * sign[i] - key[i] for i in range(n)]
            form = sum(b[i] * sum(x * y for x, y in zip(whole[i], b))
                       for i in range(n))
            value = scale * (3 * sum(weight) + square) - form
            best = value if best is None else min(best, value)
    return Fraction(best, 3 * scale)


CUBE = [tuple(s * i for s, i in zip(signs, (1, 2, 3)))
        for signs in product((1, -1), repeat=3)]
FORMULAS = (
    ('one clause', [(1, 2, 3)]),
    ('seven of the eight sign patterns', CUBE[:-1]),
    ('$x\\lor x\\lor x$ and its negation', [(1, 1, 1), (-1, -1, -1)]),
    ('$\\pm x\\lor\\pm x\\lor\\pm y$, equal signs at $x$',
     [(1, 1, 2), (1, 1, -2), (-1, -1, 2), (-1, -1, -2)]),
    ('$\\pm x\\lor\\pm y\\lor\\pm z$, all signs', CUBE))


def main():
    out = Emitter()
    constants()
    low, high = size_bounds()
    for key, value in (('mlow', '2.52'), ('mhigh', '2.71'), ('mexp', '735'),
                       ('bitslow', low), ('bitshigh', high)):
        out.emit(key, value)
    for key, graph in (('liftsmall', COMPLETE), ('liftlarge', PETERSEN)):
        lift = Lift(*graph)
        lift.exponents()
        out.emit(key, len(lift.vertices))
    rows = []
    for name, clauses in FORMULAS:
        size, bad, value = len(clauses), falsified(clauses), gamma(clauses)
        assert 12 * size + 1 < 256
        out.check(f'gap for {size} clauses',
                  value == 0 if bad == 0 else value >= Fraction(1, 80))
        if bad:
            rows.append(f'{name} & ${size}$ & ${bad}$ & ${value}$' + r'\\')
    out.emit_table('gamma', '\n'.join(rows))
    out.save()


if __name__ == '__main__':
    main()
