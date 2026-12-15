"""Independent exact checks of the Bell construction, using only Python 3.

For six examples, build actual two-qubit measurement effects. Evaluate the
full quantum table and solve for a classical mixture for EVERY single-setting
deletion. Verify each resulting probability, including the zero outcomes.
This finite check complements the general argument in Bell-settings.pdf.

The starting inequalities are (68) and (88) of arXiv:2611.37893.
"""
from fractions import Fraction as Q
from itertools import product


def check(test, message):
    if not test:
        raise ArithmeticError(message)


# All matrices are real symmetric with integer entries scaled by 10.
# Each tuple (a,b,c) represents [[a,b],[b,c]]/10.
I, ZERO = (10, 0, 10), (0, 0, 0)
Z0, X0 = (10, 0, 0), (5, 5, 5)
PLUS, MINUS = (8, 4, 2), (8, -4, 2)


def complement(effect):
    return tuple(a - b for a, b in zip(I, effect))


def projectors(effects):
    for a, b, c in effects:
        check((a*a + b*b, a*b + b*c, b*b + c*c) ==
              (10*a, 10*b, 10*c), "Effect is not a projector")
    check(tuple(map(sum, zip(*effects))) == I, "POVM not normalized")
    return effects


def joint(M, N):
    # <Phi+|M tensor N|Phi+> = trace(M^T N)/2.
    a, b, c = M
    d, e, f = N
    return Q(a*d + 2*b*e + c*f, 200)


def bell_data(X, A, strings):
    # Each coefficient is a constant plus a list of (x, a, weight)
    # for terms weight * [s_x = a]. Here x and a are zero-based.
    if X == 2:
        g = (1, [(0, i, A-2) for i in range(1, A)]
             + [(1, j, -1) for j in range(1, A)])
        coeffs, bob = [], []
        for i, j in product(range(1, A), repeat=2):
            coeffs.append((0, [(0, i, -1), (1, j, 1)]))
            bob.append(complement(MINUS) if i == j == 1 else I if i == 1 else ZERO)
        coeffs.append((-1, [(x, a, 1) for x in (0, 1) for a in range(1, A)]))
        bob.append(PLUS)
        return g, coeffs, bob

    lines = [{x: int(x == (i-1) % X) for x in range(X) if x != i}
             for i in range(X)]
    cells = lines.copy()
    for s in strings:
        hits = sum(all(s[x] == a for x, a in line.items()) for line in lines)
        check(hits <= 1, "Lines intersect")
        if not hits:
            cells.append(dict(enumerate(s)))
    coeffs = [(len(C)-1, [(x, a, -1) for x, a in C.items()]) for C in cells]
    bob = [ZERO] * len(cells)
    bob[1], bob[2] = I, MINUS
    bob[cells.index(dict.fromkeys(range(X), 0))] = PLUS
    return (1, []), coeffs, bob


def subtract_scaled(target, source, factor):
    for k, v in source.items():
        value = target.get(k, 0) - factor*v
        if value:
            target[k] = value
        else:
            target.pop(k, None)


def expand(columns, target, D):
    """Sparse exact elimination, retaining the change of basis."""
    pivots = {}
    for i, col in enumerate(columns):
        v, w = dict.fromkeys(col, 1), {i: 1}
        while v:
            j = min(v)
            if j not in pivots:
                if v[j] != 1:
                    c = Q(1, v[j])
                    v = {k: c*a for k, a in v.items()}
                    w = {k: c*a for k, a in w.items()}
                pivots[j] = v, w
                break
            basis, rep = pivots[j]
            c = v[j]
            subtract_scaled(v, basis, c)
            subtract_scaled(w, rep, c)
        if len(pivots) == D:
            break
    check(len(pivots) == D, "Restricted strategies do not span")
    v = {j: t for j, t in enumerate(target) if t}
    w = {}
    while v:
        j = min(v)
        basis, rep = pivots[j]
        c = v[j]
        subtract_scaled(v, basis, c)
        subtract_scaled(w, rep, -c)
    check(sum(w.values()) == 1, "Expansion is not affine")
    return w


def run(X, A):
    strings = list(product(range(A), repeat=X))
    g, coeffs, bob = bell_data(X, A, strings)
    K = A**X - X*(A-1)
    check(len(coeffs) == K == len(bob), "Wrong setting count")
    D = K * (1 + X*(A-1))
    T = []
    for s in strings:
        def value(coeff):
            base, terms = coeff
            return base + sum(weight for x, a, weight in terms if s[x] == a)
        vals = [value(c) for c in coeffs]
        check(value(g) + sum(min(0, v) for v in vals) == 0, "Local bound failed")
        b = tuple(int(v < 0) for v in vals)
        T.append((s, b))
        for y, v in enumerate(vals):
            if v == 0:
                T.append((s, b[:y] + (1,) + b[y+1:]))
    M = len(T)
    check(len(set(T)) == M <= A**X*(K+1), "Bad saturated list")

    alice = [projectors([P, complement(P)] + [ZERO]*(A-2))
             for P in [Z0, X0] + [I]*(X-2)]
    bob = [projectors([complement(P), P]) for P in bob]
    events = list(product(range(X), range(K), range(A), range(2)))
    quantum = {(x, y, a, b): joint(alice[x][a], bob[y][b])
               for x, y, a, b in events}
    check(min(quantum.values()) >= 0, "Negative quantum entry")
    for x, y in product(range(X), range(K)):
        check(sum(quantum[x, y, a, b] for a in range(A) for b in range(2)) == 1,
              "Quantum probabilities do not sum to one")

    def bell(table):
        total = g[0] + sum(w * (table[x, 0, a, 0] + table[x, 0, a, 1])
                           for x, a, w in g[1])
        for y, (constant, terms) in enumerate(coeffs):
            total += constant*sum(table[0, y, a, 1] for a in range(A))
            total += sum(w * table[x, y, a, 1] for x, a, w in terms)
        return total

    check(bell(quantum) == Q(-1, 5), "Wrong quantum value")

    # The solver uses the entire probability table rather than reduced
    # nonsignalling coordinates. The rank test is followed by an explicit
    # reconstruction of each event in the full deletion table.
    supports = [[(x, y, s[x], b[y]) for x in range(X) for y in range(K)]
                for s, b in T]
    expansions = []
    for d in range(K):
        retained = [event for event in events if event[1] != d]
        index = {key: j for j, key in enumerate(retained)}
        cols = ([index[k] for k in support if k[1] != d] for support in supports)
        expansions.append(expand(cols, [quantum[k] for k in retained], D))

    # Use the same common weights as Bell.weights in the Lean proof.
    r = [sum(abs(rep.get(i, 0)) for rep in expansions) for i in range(M)]
    eta = Q(1) / (1 + sum(r))
    mixed = {k: eta * quantum[k] for k in events}
    for coeff, support in zip(r, supports):
        for key in support:
            mixed[key] += eta * coeff
    for x, y in product(range(X), range(K)):
        check(sum(mixed[x, y, a, b] for a in range(A) for b in range(2)) == 1,
              "Mixture probabilities do not sum to one")
    check(bell(mixed) == -eta/5 < 0, "Mixture fails nonlocality test")
    for d, rep in enumerate(expansions):
        weights = [eta * (r[i] + rep.get(i, 0)) for i in range(M)]
        check(min(weights) >= 0 and sum(weights) == 1, "Invalid local weights")
        classical = dict.fromkeys(events, 0)
        for w, support in zip(weights, supports):
            for key in support:
                classical[key] += w
        check(all(classical[k] == mixed[k] for k in events if k[1] != d),
              "Local model failed on a retained probability")
    print(f"X={X} A={A} K={K} M={M} D={D} eta={eta} "
          f"F={bell(mixed)} all {K} deletions local")


if __name__ == "__main__":
    for size in [(2, 2), (2, 3), (2, 4), (3, 2), (4, 2), (3, 3)]:
        run(*size)
