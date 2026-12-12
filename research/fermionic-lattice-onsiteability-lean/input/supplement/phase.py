"""Clifford and cochain spot checks for texture.md and spectator.md, with exact bits."""

from random import Random

from cycle import center, mul, omega, unit, w


def inverse(g):
    coords = tuple(-t % 4 for t in g[:6])
    return coords + (center(g, coords + (0,)) % 2,)


def sample(random):
    return tuple(random.randrange(4) for _ in range(6)) + (random.randrange(2),)


def act(g, field):
    gi = inverse(g)
    assert mul(gi, g) == mul(g, gi) == unit
    return [mul(gi, value) for value in field]


def check(n, repetitions, seed):
    random = Random(seed)
    cells = tuple(range(n * n))
    x = [i // n * n + (i + 1) % n for i in cells]
    y = [(i + n) % len(cells) for i in cells]
    xm = [x.index(i) for i in cells]
    ym = [y.index(i) for i in cells]
    xy = [x[y[i]] for i in cells]

    def gatefield(b):
        return tuple([w(b[i], mul(inverse(b[i]), b[j[i]])) for i in cells] for j in (x, y))

    def degrees(a, i):
        return a[0][i] ^ a[0][y[i]] ^ a[1][i] ^ a[1][x[i]]

    def clifford(a):
        # Normal form (-1)^sign times Majoranas in increasing index order.
        sign, mask = 0, 0
        for component, end, earlier in [(0, ym, y), (1, xm, xm)]:
            order = list(cells)
            random.shuffle(order)
            position = {j: i for i, j in enumerate(order)}
            for i in order:
                if not a[component][i]:
                    continue
                if position[earlier[i]] > position[i]:
                    sign ^= a[component][earlier[i]]
                for v in (i, end[i]):
                    sign ^= (mask >> (v + 1)).bit_count() & 1
                    mask ^= 1 << v
        assert all(((mask >> i) & 1) == degrees(a, i) for i in cells)
        return sign, mask

    def data(g, b, a):
        shifted = act(g, b)
        t = [w(g, c) for c in shifted]
        tau = [omega(g, c) for c in shifted]
        raw = []
        full = []
        for i in cells:
            px, qy = t[i] ^ t[x[i]], t[i] ^ t[y[i]]
            pq = px ^ t[y[i]] ^ t[xy[i]]
            d = ((a[0][i] ^ a[1][i]) & pq) ^ (px & qy)
            raw.append(d)
            full.append(d ^ (tau[i] & degrees(a, i)))
        return raw, full, t, tau

    def edge(g, h, b, corrected):
        bg, bgh = act(g, b), act(mul(g, h), b)
        ax, ay = gatefield(bgh)
        t = [w(h, c) for c in bgh]
        ex, ey = [], []
        coeff = corrected * omega(g, h)
        for i in cells:
            u = w(g, bg[i])
            ex.append((u & (t[i] ^ t[y[i]])) ^ (coeff & ay[i]))
            ey.append((u & (t[i] ^ t[x[i]])) ^ (coeff & ax[i]))
        return ex, ey

    def corner(g, h, k, b, corrected):
        prefactor = w(g, h) ^ (corrected & omega(g, h))
        return [prefactor & w(k, a) for a in act(mul(mul(g, h), k), b)]

    for _ in range(repetitions):
        g, h, k, l = [sample(random) for _ in range(4)]
        gh, hk, kl = mul(g, h), mul(h, k), mul(k, l)
        b = [sample(random) for _ in cells]
        bg = act(g, b)
        a, ag = gatefield(b), gatefield(bg)
        current, later, combined = data(g, b, a), data(h, bg, ag), data(gh, b, a)
        s, m = clifford(a)
        assert clifford(a) == (s, m)
        sg, mg = clifford(ag)
        assert mg == m
        assert (sum(current[0]) % 2) == (s ^ sg)
        twist = sum(current[3][i] * degrees(a, i) for i in cells) % 2
        assert (sum(current[1]) % 2) == (s ^ sg ^ twist)
        for corrected in (0, 1):
            p, q = edge(g, h, b, corrected)
            edge_terms = [
                edge(*args, corrected)
                for args in ((h, k, bg), (gh, k, b), (g, hk, b), (g, h, b))
            ]
            corner_terms = [
                corner(*args, corrected)
                for args in (
                    (h, k, l, bg), (gh, k, l, b), (g, hk, l, b),
                    (g, h, kl, b), (g, h, k, b),
                )
            ]
            c = corner_terms[-1]
            value = (w(g, h) ^ (corrected & omega(g, h))) & w(k, l)
            for i in cells:
                delta = current[corrected][i] ^ later[corrected][i] ^ combined[corrected][i]
                assert delta == p[i] ^ p[x[i]] ^ q[i] ^ q[y[i]]
                assert sum(e[0][i] for e in edge_terms) % 2 == c[i] ^ c[y[i]]
                assert sum(e[1][i] for e in edge_terms) % 2 == c[i] ^ c[x[i]]
                assert sum(term[i] for term in corner_terms) % 2 == value
    print(f"{n} by {n}, {repetitions} cases: Clifford sign and both descents passed")


if __name__ == "__main__":
    check(4, 32, 964)
    check(5, 32, 965)
    check(8, 32, 968)
