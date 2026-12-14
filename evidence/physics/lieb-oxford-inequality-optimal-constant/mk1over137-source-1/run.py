"""Exact rational checks for the upper bound in README.md. Python 3.12, no dependencies."""
from fractions import Fraction as F
import json


def check(condition):
    if not condition:
        raise ArithmeticError("The certificate did not verify")


def oscillation_loss(b, B, e, t0):
    # Neumann boundary correction, after rescaling r(y) to one.
    check(0 < t0 < e < 1 and B > b + e/4)
    theta = (b/B)**2
    C = 4*theta/B * (1/(1-theta) + 1)

    def cost(t):
        return 8*(1+t)**3 + 3*t*(1+t)**2*C/4

    w0 = (1-t0)**3
    # Above the cutoff the entire weight may be lost.
    peak = cost(e)*w0/e**3
    # Below it both numerator factors are nonnegative and increasing.
    for j in range(130, 800):
        left, right = F(j, 10000), F(j+1, 10000)
        if j == 130:
            check(left == t0)
        peak = max(peak, cost(right)*(w0-(1-right)**3)/left**3)
    check(right == e)
    # Three log((1+e)/(1-e)) <= 6e/(1-e).
    return B**3 * (1+6*e/(1-e)) * peak


def packing_ratio(a):
    # Small separation: a ball shifted towards the observation point.
    L = F('1.42')
    radius = F('0.20')
    start, end = F('0.71'), F('0.94')
    check(start+radius < 1 and 2+2*radius < 1+L)
    # Intermediate separation: at least half the lens fits.
    check(3-2*start**2 <= L**2)
    half = 4*(1+end)/((2+end)*(1-end))
    # Close to touching: all of the lens fits.
    check(0 < start < end < a < 1)
    check(2-end**2 < F('1.06')**2 and 1-end**2 < F('0.35')**2)
    check(F('1.06') + F('0.35') < L)
    full = 1/(a*(2+a)*(1-a))
    return L, max(radius**-3, half, full)


def normalized_gap():
    z, a = F('0.986'), F('0.9974')
    t0, e = F('0.013'), F('0.08')
    b, B = F('2.415'), F('2.51')
    tau = F('0.0012')
    ell, u = 1-e, z**3
    check(F('0.975') <= z <= F('0.993'))
    d2 = 2*a*a
    d_hi = F('1.411')
    k0, k1 = F('1.12256'), F('1.13')
    check(1 < ell**2*d2 and d2 < d_hi**2)
    check(k0**2 < 4*d2**3/25 < k1**2)
    check(1+d_hi < b and 1+(1+e)/ell < b)
    beta = F(1, 5)
    check((1-k0*ell**3)/3 <= beta)
    check((k1-1)/3 + 1/(5*ell**2*d2) <= beta)
    T = 4*beta*(1+d_hi/ell)**3/(ell*k0)
    loss = oscillation_loss(b, B, e, t0)

    # Single-charge inequalities from the averaging functional.
    M = F(9, 20)*(8*z**6/6 - 15*z**7/7 + 10*z**9/9 - 3*z**11/11)
    check(M > 0)
    G = 6*z*z/M
    h = (1-u)/3
    s = u+h
    check(0 < u < s < 1)
    P = 12/(z*z*h*(1-s)**2)
    Q = (1+2*(1-s)/3)/(z*z)

    # Pair counting and double occupancy.
    L, ratio = packing_ratio(a)
    g = (1-z)**2*(2+z)/2
    m = F('0.96')
    check(0 < m and m*m <= (1+ell*ell)/2)
    pair = 6*L**3*ratio/(ell**7*m**3*g**2*k0*u)

    p = (1-t0)**3-1/(k0*u)-tau
    check(p > 0)
    H = G*(loss+T*T/(4*tau)) + p*P
    delta = p*Q/max(200*H, pair)
    check(0 < delta < F(9, 10))
    return delta


def atan_sum(n, count):
    return sum(F((-1)**j, (2*j+1)*n**(2*j+1)) for j in range(count))


def upper():
    # Alternating-series bounds and Machin's formula.
    pi_hi = 16*atan_sum(5, 35) - 4*atan_sum(239, 12)
    gap = normalized_gap()
    check(gap > F(6, 10**13))
    cube = (F(9, 10)-gap)**3 * 4*pi_hi/3
    scale = 10**25
    low, high = scale, 2*scale
    check(1 < cube < 8)
    while high-low > 1:
        middle = (low+high)//2
        if F(middle, scale)**3 >= cube:
            high = middle
        else:
            low = middle
    check(F(low, scale)**3 < cube <= F(high, scale)**3)
    check(F(high, scale) < F('1.4507927586147408363680387457281511568029'))
    return f"{high//scale}.{high%scale:025d}"


if __name__ == "__main__":
    print(json.dumps({"interval": ["1.4442", upper()]}))
