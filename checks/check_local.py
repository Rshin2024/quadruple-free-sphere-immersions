"""Independent C6–C7 endpoint check. Run with Python 3.9+ (standard library)."""
from dataclasses import dataclass
from itertools import permutations, product
from math import prod

D, RHO, DELTA = 39998, 60000, 600
AXES, SIGNS = range(3), (-1, 1)


@dataclass(frozen=True)
class Q:
    """a + b sqrt(D), with integer coefficients."""
    a: int
    b: int = 0

    def __add__(self, y):
        return Q(self.a + y.a, self.b + y.b)

    def __sub__(self, y):
        return Q(self.a - y.a, self.b - y.b)

    def __mul__(self, y):
        return Q(self.a*y.a + D*self.b*y.b, self.a*y.b + self.b*y.a)

    def sign(self):
        if self == Q(0):
            raise ArithmeticError("degenerate determinant or fourth incidence")
        dominant = self.a if self.a**2 > D*self.b**2 else self.b
        return 1 if dominant > 0 else -1


def dot(u, v):
    return sum((a*b for a, b in zip(u, v)), Q(0))


def contribution(order, omit, normals, values):
    """Check the three incidences and orient the triple even if it is excluded."""
    if any(values[h] != Q(0) for h in order):
        raise ArithmeticError("point misses an incident sheet")
    (a,b,c), (d,e,f), (g,h,i) = (normals[l] for l in order)
    det = a*(e*i - f*h) - b*(d*i - f*g) + c*(d*h - e*g)
    return det.sign() * (values[omit].sign() > 0)


def differences(v, eps, sigma, p):
    # Outer coordinates in units of sqrt(3)b. The terminal origin uses
    # the fourth plane's side by the ray test. Outer labels never move.
    signs = eps + (sigma,)
    planes = [tuple(Q(eps[l] if h == l else 0) for h in AXES) for l in AXES]
    planes.append(tuple(Q(-sigma*a) for a in v))

    # Inner coordinates relative to P. Disk l owns physical direction p[l].
    centers = [tuple(Q(-RHO if h == p[l] else 0) for h in AXES) for l in AXES]
    centers.append((Q(0),)*3)
    radii = (RHO, RHO, RHO, DELTA)

    for omit in range(4):
        if omit == 3:
            order = (0, 1, 2)
            points = [(Q(0),)*3, (Q(-2*RHO//3),)*3]
        else:
            order = ((omit+1) % 3, (omit+2) % 3, 3)
            points = [tuple(Q(0, 3*s) if h == p[omit] else Q(-3)
                            for h in AXES) for s in SIGNS]

        change = 0
        for t in (-1, 1):  # terminal minus initial
            x = tuple(Q(t*v[h] if h == omit else 0) for h in AXES)
            values = [dot(n, x) for n in planes]
            values[3] += Q(t*sigma)
            change += t * contribution(order, omit, planes, values)

        for x in points:
            normals, values = [], []
            for center, r, s in zip(centers, radii, signs):
                radial = tuple(a-b for a, b in zip(x, center))
                normals.append(tuple(Q(s)*a for a in radial))
                values.append(Q(s)*(dot(radial, radial) - Q(r*r)))
            change += contribution(order, omit, normals, values)
        yield omit, change


def main():
    triples = list(product(SIGNS, repeat=3))
    cases = tests = 0
    for v, eps, sigma, p in product(triples, triples, SIGNS, permutations(AXES)):
        if any(eps[l] != eps[p[l]] for l in AXES):
            continue
        cases += 1
        parity = (-1)**sum(p[i] > p[j] for i in AXES for j in range(i+1, 3))
        kappa = prod(eps)
        for omit, change in differences(v, eps, sigma, p):
            expected = (1-parity if omit == 3 else parity-1)*sigma*kappa
            if change != expected:
                raise AssertionError((v, eps, sigma, p, omit+1, change, expected))
            tests += 1
    if (cases, tests) != (384, 1536):
        raise AssertionError((cases, tests))
    print(f"C6/C7: {cases} cases, {tests} signed-count tests passed.")


if __name__ == "__main__":
    main()
