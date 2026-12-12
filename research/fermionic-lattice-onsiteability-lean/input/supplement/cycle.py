"""Exact sparse normalized bar-chain checks for spectator.md. No group enumeration."""

from collections import Counter
from itertools import combinations

unit = (0,) * 7
z = (0,) * 6 + (1,)
x, y = [
    [tuple(int(j == i) for j in range(7)) for i in range(k, k + 3)]
    for k in (0, 3)
]


def center(a, b):
    return a[6] + b[6] + sum(a[i] * b[i + 3] for i in range(3))


def mul(a, b):
    return tuple((a[j] + b[j]) % 4 for j in range(6)) + (center(a, b) % 2,)


def w(a, b):
    return (center(a, b) // 2) % 2


def omega(a, b):
    return (a[1] * b[2]) % 2


def add(*terms):
    result = Counter()
    for coeff, chain in terms:
        for word, value in chain.items():
            result[word] += coeff * value
    return {key: value for key, value in result.items() if value}


def bar(*word):
    return {} if unit in word else {word: 1}


def boundary(chain):
    out = []
    for word, coeff in chain.items():
        n = len(word)
        out.extend([(coeff, bar(*word[1:])), ((-1) ** n * coeff, bar(*word[:-1]))])
        for i in range(n - 1):
            merged = word[:i] + (mul(word[i], word[i + 1]),) + word[i + 2 :]
            out.append(((-1) ** (i + 1) * coeff, bar(*merged)))
    return add(*out)


def shuffle(A, B):
    out = []
    for a, ca in A.items():
        for b, cb in B.items():
            assert all(mul(u, v) == mul(v, u) for u in a for v in b)
            n = len(a) + len(b)
            for place in combinations(range(n), len(a)):
                sign = (-1) ** sum(j - i for i, j in enumerate(place))
                ia, ib = iter(a), iter(b)
                seq = tuple(next(ia) if j in place else next(ib) for j in range(n))
                out.append((ca * cb * sign, bar(*seq)))
    return add(*out)


L = [bar(*([z] * i)) for i in range(5)]
B = [
    add((1, bar(v, u)), (-1, bar(u, v)), (1, bar(z, mul(v, u))))
    for u, v in zip(x, y)
]
assert all(boundary(chain) == L[1] for chain in B)
T = add(
    (1, shuffle(B[0], L[2])),
    (-1, shuffle(B[0], B[1])),
    (-1, shuffle(B[0], B[2])),
    (1, shuffle(B[1], B[2])),
)
assert boundary(T) == L[3]
Z = add((1, L[4]), (-2, T))
C = add((2, B[0]), (-1, L[2]))
E = add((1, bar(x[1], x[2])), (-1, bar(x[2], x[1])))
Q = shuffle(C, E)
assert all(not boundary(chain) for chain in (C, E, Z, Q))


def pair(a, b, chain):
    value = sum(coeff * a(g, h) * b(k, l) for (g, h, k, l), coeff in chain.items())
    return value % 2


def formal(chain):
    # Coefficients modulo two. A formal variable b(g,h) satisfies b(g,h)^2=b(g,h).
    polynomial = Counter()
    for (g, h, k, l), coeff in chain.items():
        polynomial[frozenset([(g, h), (k, l)])] += coeff
        polynomial[frozenset([(k, l)])] += coeff * omega(g, h)
    return {key for key, value in polynomial.items() if value % 2}


if __name__ == "__main__":
    assert formal(Z) == formal(Q) == {frozenset([(z, z)])}
    assert [pair(w, w, chain) for chain in (Z, Q)] == [1, 0]
    print("Z, Q: exact integer 4-cycles, support sizes", len(Z), len(Q))
    print("w cup w: 1, 0.  b cup b + omega cup b: b(z,z), b(z,z) identically.")
