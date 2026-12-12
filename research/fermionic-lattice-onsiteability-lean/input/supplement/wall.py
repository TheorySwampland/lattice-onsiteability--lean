"""Small exact checks of the slot circuit and the wall permutation in wall.md."""

from collections import defaultdict
from itertools import product
from random import Random


def check(n, trials, seed):
    random = Random(seed)
    faces = list(product(range(n), repeat=2))

    def triangle(x, y, j):
        return (x % n, y % n, j)

    loop = {
        (x, y): (
            triangle(x, y, 0),
            triangle(x, y, 1),
            triangle(x - 1, y, 0),
            triangle(x - 1, y - 1, 1),
            triangle(x - 1, y - 1, 0),
            triangle(x, y - 1, 1),
        )
        for x, y in faces
    }
    sites = defaultdict(list)
    occupied = {}
    edge = {}
    for f, cycle in loop.items():
        for t, w in zip(cycle, cycle[1:] + cycle[:1]):
            sites[t].append(f)
            occupied[(t, f)] = (w, f)
            assert (t, w) not in edge
            edge[t, w] = f
    assert all(len(adjacent) == 3 for adjacent in sites.values())
    assert all((w, t) in edge for t, w in edge)
    selected = {t: (t, t[:2]) for t in sites}
    assert all(slot in occupied for slot in selected.values())
    identity = {t: t for t in sites}

    def wall(active):
        # Tails of outgoing wall arrows are a trivalent wall's vertices.
        arrows = {}
        for (t, w), f in edge.items():
            if f in active and edge[w, t] not in active:
                assert t not in arrows
                arrows[t] = (w, f)
        perm = {**identity, **{t: dest[0] for t, dest in arrows.items()}}
        assert set(perm.values()) == set(perm)
        pre = {slot: slot for slot in occupied}
        for t, (_, f) in arrows.items():
            i, j = selected[t], (t, f)
            pre[i], pre[j] = pre[j], pre[i]
        swap = {slot: slot for slot in occupied}
        for (t, w), f in edge.items():
            other = edge[w, t]
            if f in active and other in active:
                swap[t, f] = (w, other)
        middle = {}
        for slot in pre:
            point = swap[pre[slot]]
            middle[slot] = occupied[point] if point[1] in active else point
        post = {}
        for slot, image in middle.items():
            t = slot[0]
            goal = selected[perm[t]] if selected[t] == slot else slot
            assert image[0] == goal[0]
            post[image] = goal
        assert len(post) == len(set(post.values())) == len(occupied)
        return perm

    # A finite, simply contained set of dual faces on a larger torus.
    center = n // 2
    disk = {
        (x, y)
        for x, y in faces
        if (x - center) ** 2 + (y - center) ** 2 <= (center - 3) ** 2
    }
    # Integer coordinates scaled by three. Centroids avoid the horizontal axis.
    position = {
        (x, y, j): (3 * (x - center) + 2 - j, 3 * (y - center) + 1 + j)
        for x, y, j in sites
    }

    def crossing(t, v):
        a, b = position[t]
        c, d = position[v]
        determinant = a * d - b * c
        assert b * d > 0 or determinant != 0  # no segment through the center
        if b > 0 > d and determinant > 0:
            return 1
        if b < 0 < d and determinant < 0:
            return -1
        return 0

    def product_on_disk(active):
        left, right = wall(active & disk), wall(disk - active)
        return {t: left[right[t]] for t in sites}

    for i in range(trials):
        active = {f for f in faces if random.getrandbits(1)}
        if i < 2:
            active = set(faces) if i else set()
        f, g = wall(active), wall(set(faces) - active)
        assert all(g[f[t]] == t for t in sites)
        square = product_on_disk(active)
        # Signed crossings of the angle cut, counting counterclockwise as +1.
        count = sum(crossing(t, v) for t, v in square.items())
        assert count == 1
    print(f"{n} by {n}, {trials} cases: slot circuit, inverse, and unit flux passed")


if __name__ == "__main__":
    check(16, 60, 96)
    check(24, 40, 196)
