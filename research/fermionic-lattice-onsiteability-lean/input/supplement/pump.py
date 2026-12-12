"""Exact signed-slot check of the four layers in native.md on finite disks."""


def check(radius, cx, cy):
    # Center coordinates are specified in units of 1/5 of a grid step.
    def radial_squared(x, y):
        return (5 * x - cx) ** 2 + (5 * y - cy) ** 2

    span = range(-radius - 2, radius + 3)
    J = {(x, y) for x in span for y in span if radial_squared(x, y) <= (5 * radius) ** 2}
    # Each dictionary entry records the source slot, then its sign, at the output.
    src = {(x, y, i): ((x, y, i), 1) for x, y in J for i in (0, 1)}
    for dx, dy in ((0, 0), (1, 0), (1, 1), (0, 1)):
        used = set()
        for x, y in J:
            A, B = (x, y, 0), (x + dx, y + dy, 1)
            if B not in src:
                continue
            assert A not in used and B not in used
            used.update((A, B))
            first, s = src[A]
            second, t = src[B]
            src[A], src[B] = (second, -t), (first, s)

    flux = 0
    for (x, y, i), ((u, v, j), sign) in src.items():
        if radial_squared(x, y) < (5 * (radius - 3)) ** 2:
            assert (u, v, j, sign) == (x, y, i, 1)
        if (x, y) == (u, v):
            continue
        # Intersection number of source-to-target arrows with the negative x ray.
        a, b, c, d = 5 * u - cx, 5 * v - cy, 5 * x - cx, 5 * y - cy
        det = a * d - b * c
        assert b * d > 0 or det != 0
        flux += int(b > 0 > d and det > 0) - int(b < 0 < d and det < 0)
    assert flux == 1


if __name__ == "__main__":
    for radius in (9, 10, 19, 32):
        for cx, cy in ((0, 1), (1, 3), (4, 4), (-2, -1)):
            check(radius, cx, cy)
    print("16 disks: signed interior identity and unit boundary flux passed")
