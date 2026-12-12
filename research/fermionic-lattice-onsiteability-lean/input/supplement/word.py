"""Free-word checks of the ordered products in pentagon.md.

Only algebraic cancellations are checked. Locality, evenness, and the choice of left
factor are hypotheses of the paper argument, not properties of this word model.
"""


class Word(tuple):
    def __mul__(self, other):
        stack = list(self)
        for letter, sign in other:
            if stack and stack[-1] == (letter, -sign):
                stack.pop()
            else:
                stack.append((letter, sign))
        return Word(stack)

    def inv(self):
        return Word((letter, -sign) for letter, sign in reversed(self))

    def on(self, value):
        return self * value * self.inv()


def gen(name):
    return Word([(name, 1)])


def product(*factors):
    result = Word()
    for factor in factors:
        result *= factor
    return result


def u(g):
    return gen("U" + g)


def c(g, h):
    return gen("C" + g + "," + h)


def p(g, h):
    return gen("b" + g) * u(g).on(gen("b" + h))


def a(g, h, k):
    return c(g, h) * c(g + h, k) * (u(g).on(c(h, k)) * c(g, h + k)).inv()


def F(g, h, arg):
    return (c(g, h) * u(g + h)).on(arg)


def H(g, h, arg):
    return (u(g) * u(h)).on(arg)


def K(g, h, k, arg, gamma=a):
    return F(g, h, arg) * gamma(g, h, k) * H(g, h, arg).inv()


def verify_association():
    g, h, k, l = "ghkl"
    N = product(
        a(g, h, k),
        u(g).on(c(h, k)).on(a(g, h + k, l)),
        u(g).on(a(h, k, l)),
    )
    M = product(c(g, h).on(a(g + h, k, l)), K(g, h, k + l, c(k, l)))
    assert N == M
    target = c(g, h) * c(g + h, k) * c(g + h + k, l)
    source = H(g, h, c(k, l)) * u(g).on(c(h, k + l)) * c(g, h + k + l)
    assert N == target * source.inv()

    # In (10) the full relation for a(g,h,k) is needed on T.
    # The four other endpoint symbols stay independent.
    def endpoint(i, j, m):
        return a(i, j, m) if (i, j, m) == (g, h, k) else gen(f"Y{i},{j},{m}")

    def reduced(T):
        return (
            a(g, h, k)
            * u(g).on(c(h, k)).on(K(g, h + k, l, T, endpoint))
            * u(g).on(K(h, k, l, T, endpoint)),
            c(g, h).on(K(g + h, k, l, T, endpoint))
            * K(g, h, k + l, u(k).on(T) * c(k, l), endpoint),
        )

    T = gen("T")
    for actual, base in zip(reduced(T), reduced(Word())):
        assert actual == c(g, h).on(F(g + h, k, T)) * base * H(g, h, u(k).on(T)).inv()


def verify_truncation():
    g, h, k = "ghk"

    def cb(i, j):
        return p(i, j) * c(i, j) * gen("b" + i + j).inv()

    def ub(i):
        return gen("b" + i) * u(i)

    transported = cb(g, h) * cb(g + h, k) * (ub(g).on(cb(h, k)) * cb(g, h + k)).inv()
    assert transported == p(g, h).on(K(g, h, k, gen("b" + k)))
    X, Y, Z = map(gen, "XYZ")
    lhs = X * ub(g).on(Y) * cb(g, h) * gen("b" + g + h)
    assert lhs == X * gen("b" + g) * u(g).on(Y * gen("b" + h)) * c(g, h)
    gamma = gen("left")
    bk = gen("b" + k)
    gb = p(g, h).on(F(g, h, bk) * gamma * H(g, h, bk).inv())
    Kb = (cb(g, h) * ub(g + h)).on(Z) * gb * (ub(g) * ub(h)).on(Z).inv()
    assert Kb == p(g, h).on(F(g, h, Z * bk) * gamma * H(g, h, Z * bk).inv())


def verify_endpoint():
    # Equation (16) after the common prefix has been removed.
    # All letters here represent the left-hand factors specified in the proof.
    g, h, k = "ghk"
    Y, Z, gamma = map(gen, ("Y", "Z", "gamma"))

    def v(i):
        return gen("V" + i)

    def e(i, j):
        return gen("E" + i + "," + j)

    def t(i, j, arg):
        return v(i).on(arg) * e(i, j) * u(i).on(arg).inv()

    gp = product(
        e(g, h), c(g, h).on(e(g + h, k)), gamma,
        (v(g).on(e(h, k)) * t(g, h + k, c(h, k))).inv(),
    )
    Kp = (e(g, h) * c(g, h) * v(g + h)).on(Z) * gp * (v(g) * v(h)).on(Z).inv()
    Ko = F(g, h, Z) * gamma * H(g, h, Z).inv()
    left = v(g).on(Y).on(Kp * v(g).on(t(h, k, Z))) * t(g, h + k, Y * u(h).on(Z) * c(h, k))
    right = t(g, h, Y) * u(g).on(Y).on(c(g, h).on(t(g + h, k, Z)) * Ko)
    assert left == right


if __name__ == "__main__":
    verify_association()
    verify_truncation()
    verify_endpoint()
    print("Ordered word identities for pentagon (9)–(12), (15)–(16) passed")
