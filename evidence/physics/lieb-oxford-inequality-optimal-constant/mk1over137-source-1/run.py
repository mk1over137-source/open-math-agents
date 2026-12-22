"""Exact checks of the finite arithmetic behind the upper bound in README.md.

Python 3.12, standard library only, no floating point.  Every comparison is
between integers or fractions.  The analytic steps that turn these numbers
into a bound are proved in Lean (see README.md); this file does not prove them.
"""
from fractions import Fraction as F
from math import comb, isqrt
import json

CHECKS = []


def check(name, condition):
    if not condition:
        raise ArithmeticError("failed: " + name)
    CHECKS.append(name)


# ---- polynomials with rational coefficients, lowest degree first ----
def add(p, q):
    n = max(len(p), len(q))
    return [(p[i] if i < len(p) else 0) + (q[i] if i < len(q) else 0) for i in range(n)]


def scale(c, p):
    return [c*x for x in p]


def mul(p, q):
    out = [F(0)]*(len(p)+len(q)-1)
    for i, x in enumerate(p):
        for j, y in enumerate(q):
            out[i+j] += x*y
    return out


def power(p, n):
    out = [F(1)]
    for _ in range(n):
        out = mul(out, p)
    return out


def shift(p, n):
    return [F(0)]*n + list(p)


def primitive(p):
    return [F(0)] + [F(c)/(i+1) for i, c in enumerate(p)]


def value(p, x):
    return sum(c*x**i for i, c in enumerate(p))


def compose(p, q):
    out = [F(0)]
    for i, c in enumerate(p):
        out = add(out, scale(c, power(q, i)))
    return out


def bernstein_minimum(p):
    while p and p[-1] == 0:
        p = p[:-1]
    n = len(p)-1
    coefficients = [sum(p[i]*F(comb(l, i), comb(n, i)) for i in range(l+1)) for l in range(n+1)]
    return n, min(coefficients)


# ---- constants of the argument ----
TAU = F(4, 7)
ETA = (7*TAU**3-3*TAU**7)/4
KAPPA = F('0.78')
WEIGHT = 64000
GAP = F(6095, 10**10)


def V(b):
    return F(105)*F(b)**4/(4*ETA)


# 1. Variance comparison: a polynomial inequality on [0, 1].
def layer():
    lam, eps = F(4, 25), F(29, 100)
    # Everything in terms of y with s = y^3.
    f_y = [F(0), F(3, 2), F(0), F(-1, 2)]                  # integral of f
    M_y = [F(0)]*4 + [F(9, 8)] + [F(0)] + [F(-1, 4)]       # integral of that
    s_y = [F(0), F(0), F(0), F(1)]
    # M(s) = 9/8 s^(4/3) - 1/4 s^2
    check("primitive of the charge weight", value(M_y, F(1)) == F(7, 8))
    A1 = scale(2, mul(f_y, add(add([F(1, 8)], scale(-1, s_y)), M_y)))
    A2 = scale(2, mul(add([F(1)], scale(-1, f_y)), M_y))
    K = add(scale(1-eps, A1), scale(eps, A2))
    # Integral of K(s) s^(2/3) ds = integral of 3 y^4 K dy.
    cost = primitive(scale(3, shift(K, 4)))
    tail = scale(F(3, 4)*lam, shift(A1, 5))

    # For z <= tau: m = z on the whole range of a.  Multiply a^-3 out exactly.
    def moment(k, lo, hi):
        return (hi**(k+1)-lo**(k+1))/F(k+1)
    c0 = moment(0, TAU, F(1))-moment(4, TAU, F(1))
    c3 = moment(-3, TAU, F(1))-moment(1, TAU, F(1))
    gain = add(shift([F(3, 4)*c0], 6), shift([F(-1, 2)*c3], 9))
    low = add(gain, scale(-1, add(cost, tail)))
    check("divisible by z^6", all(c == 0 for c in low[:6]))
    n, least = bernstein_minimum(compose(low[6:], [F(0), TAU]))
    check("layer inequality on [0, 4/7]", (n, least) == (8, F(13137, 5378240)))

    # For z >= tau: m = a up to z and m = z beyond.
    inner = primitive(shift([F(1), F(0), F(0), F(0), F(-1)], 6))
    first = scale(F(1, 4), add(inner, [-value(inner, TAU)]))
    zero = add([F(4, 5)], [F(0), F(-1), F(0), F(0), F(0), F(1, 5)])
    # integral from z to 1 of (a^-3 - a) da = z^-2/2 + z^2/2 - 1
    second = scale(F(3, 4), shift(zero, 6))
    third = scale(F(-1, 2), add(shift([F(1, 2)], 7), add(shift([F(1, 2)], 11), shift([F(-1)], 9))))
    high = add(add(first, add(second, third)), scale(-1, add(cost, tail)))
    check("the two pieces agree at 4/7", value(high, TAU) == value(low, TAU))
    n, least = bernstein_minimum(compose(high, [TAU, 1-TAU]))
    check("layer inequality on [4/7, 1]",
          (n, least) == (14, F(10470966581, 696019013536000)))


# 2. Fraction of a simplex covered by balls, from a rational quartic.
def simplex():
    a, b = F(21, 100), F(13, 36)
    ra, rb = F(11, 10), F(7, 6)
    check("rational square roots", ra**2 == 1+a and rb**2 == 1+b)
    # Hermite interpolation of (1+x)^(-3/2) at 0, a, a, b, b.
    nodes = [F(0), a, a, b, b]
    val = {F(0): F(1), a: ra**-3, b: rb**-3}
    der = {a: -F(3, 2)*ra**-5, b: -F(3, 2)*rb**-5}
    table = [val[x] for x in nodes]
    newton = [table[0]]
    for k in range(1, 5):
        table = [der[nodes[i]] if nodes[i+k] == nodes[i]
                 else (table[i+1]-table[i])/(nodes[i+k]-nodes[i])
                 for i in range(5-k)]
        newton.append(table[0])
    P, basis = [F(0)], [F(1)]
    for c, x in zip(newton, nodes):
        P = add(P, scale(c, basis))
        basis = mul(basis, [-x, F(1)])
    check("interpolation", all(value(P, x) == val[x] for x in (F(0), a, b)))
    mean = sum(c*F(1, k+1)*sum(F(comb(k, l), 3**(k-l)*6**l*(2*l+1)) for l in range(k+1))
               for k, c in enumerate(P))
    check("mean of the quartic", mean == F(715340388831268199953, 917492768547137742960))
    check("packing fraction below 0.78", mean < KAPPA)


# 3. Lower sum for the mass missed by truncation, on a 96 by 96 grid.
def grid():
    B, n = F(17, 5), 96
    a0, t0 = F(9, 50), 2/B
    unit, root = 10**15, 10**12
    da, dt = (TAU-a0)/n, (1-t0)/n
    base = linear = 0
    for i in range(n):
        a, b = a0+i*da, a0+(i+1)*da
        H = 3/(4*a**3)
        check_root = 10**24*B/a**3
        r = F(1+isqrt(check_root.numerator//check_root.denominator), root)
        if not (r*r >= B/a**3 and H > 1):
            raise ArithmeticError("grid constants")
        for j in range(n):
            t, T = t0+j*dt, t0+(j+1)*dt
            u, v = (B-b)*t, b*t
            if u-v >= 2:
                overlap = F(1)
            else:
                if u+v < 2:
                    raise ArithmeticError("grid range")
                overlap = (u+v-2)**2*(4+4*(u+v)-3*(u-v)**2)/(32*v**3)
            q = (T-t)*(b-a)*(1-b**4)*overlap/(2*T**5*(B-a)**3)
            G, M = 1-T**3, T*T*r
            l = max(G-F('0.24')*M, F(0))/H
            x, y = unit*q*l*(2*G-H*l), unit*2*q*l*M
            base += x.numerator//x.denominator
            linear += -((-y.numerator)//y.denominator)
    check("grid sums", (base, linear) == (15260826731, 53903994420))
    check("grid bound", F(base, unit) >= F('15.25e-6') and F(linear, unit) <= F('54e-6'))
    # 0.008+4.4 z^2+(9/4)(0.976-3.456 z)(1/3-0.366 z)-1/3 is a positive quadratic.
    c0 = F('0.008')+F(9, 4)*F('0.976')/3-F(1, 3)
    c1 = -F(9, 4)*(F('0.976')*F('0.366')+F('3.456')/3)
    c2 = F('4.4')+F(9, 4)*F('3.456')*F('0.366')
    check("grid weight times 64000", F('15.25e-6')*WEIGHT == F('0.976')
          and F('54e-6')*WEIGHT == F('3.456'))
    check("tail inequality", c2 > 0 and c1*c1 < 4*c0*c2)


# 4. The two tangents and the final comparison.
def assembly():
    T = F('38.3')
    a0 = KAPPA**2/(12*T)
    A = F('4.4')*V('3.4')+2*V('2.5')
    check("eta", ETA == F(256624, 823543))
    check("oscillation cost", A+T*V('1.25') == F(21019443061323357, 328478720000))
    check("oscillation cost below 64000", A+T*V('1.25') < WEIGHT)
    # (T x - kappa/2)^2 >= 0 with x^2 = 3p, and an expansion with u = b - delta.
    check("tangent to the square root", 4*(T/3)*a0 == (KAPPA/3)**2)
    square = mul(power([F(-1), F(30)], 2), add(power([F(1), F(30)], 2), [F(2)]))
    quartic = [F('0.025'), F(-1), F(0), F(0), WEIGHT*F(27, 256)]
    slack = add(quartic, scale(F(-1, 120), square))
    check("tangent to the fourth root", all(c >= 0 for c in slack))
    left = (1-KAPPA)/3-F('0.025')-a0-F('0.008')-WEIGHT*GAP
    check("final comparison", left == F(113, 71812500) and left > 0)


# 5. Decimal endpoint, using Machin's formula for an upper bound on pi.
def endpoint():
    def arctan(n, terms):
        return sum(F((-1)**k, (2*k+1)*n**(2*k+1)) for k in range(terms))
    # An odd number of terms overestimates, an even number underestimates.
    pi_high = 16*arctan(5, 21)-4*arctan(239, 6)
    pi_low = 16*arctan(5, 20)-4*arctan(239, 7)
    check("pi", pi_low < pi_high < pi_low+F(1, 10**20))
    cube = (F(9, 10)-GAP)**3*4*pi_high/3
    text = "1.450791776106"
    check("endpoint above the constant", cube < F(text)**3)
    check("endpoint is tight", (F(9, 10)-GAP)**3*4*pi_low/3 > (F(text)-F(1, 10**12))**3)
    return text


if __name__ == "__main__":
    layer()
    simplex()
    grid()
    assembly()
    upper = endpoint()
    print(len(CHECKS), "exact checks passed")
    print(json.dumps({"interval": ["1.4442", upper]}))
