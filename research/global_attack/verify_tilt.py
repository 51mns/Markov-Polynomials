"""Exact checks of the subset law, complementation and transition-layer obstruction."""
from fractions import Fraction
from itertools import combinations
from math import comb, gcd
from verify_strip import numerators


def subset_law(d, a, m, record_layers=False):
    # Upper mechanical word, indexed 0 through d-1.
    eps = [((j+1)*a+d-1)//d - (j*a+d-1)//d for j in range(d)]
    g = [0]*(2*m+1)
    layers = {}
    for sites in combinations(range(d), m):
        subset = set(sites)
        adjacent = sum(j+1 in subset for j in sites)
        endpoints = int(0 in subset) + int(d-1 in subset)
        coins = 2*adjacent + endpoints
        q = a*m//d + m - int(d-1 in subset) - adjacent - sum(eps[j] for j in sites)
        transitions = 2*m-coins
        assert q >= 0 and q+coins <= 2*m
        layer = layers.setdefault(transitions, [0]*len(g)) if record_layers else None
        for i in range(coins+1):
            term = (2**transitions)*comb(coins, i)
            g[q+i] += term
            if layer is not None:
                layer[q+i] += term
    return g, layers


def check():
    total = 0
    for d in range(2, 13):
        for a in range(1, d):
            if gcd(a, d) != 1:
                continue
            polys = numerators(d, a)
            for m in range(1, d):
                g, _ = subset_law(d, a, m)
                assert g == polys[a*m % d]
                assert sum(g) == 4**m*comb(d, m)
                for t in (Fraction(99, 100), Fraction(1), Fraction(100, 99)):
                    mass = [v*t**j for j,v in enumerate(g)]
                    norm = sum(mass)
                    mean = sum(j*v for j,v in enumerate(mass))/norm
                    var = sum((j-mean)**2*v for j,v in enumerate(mass))/norm
                    assert var <= 10*m
                    if t == 1:
                        assert mean == m-Fraction(a*m % d, d)
                        assert var == (Fraction(m*(m-1), 2*(d-1))
                                       + Fraction(m*(d-m)*a*(d-a), d*d*(d-1)))
                    if m <= d//2:
                        other = polys[-a*m % d]
                        lhs = sum(v*t**j for j,v in enumerate(other))
                        rhs = t**(2*m-1)*(1+t)**(2*(d-2*m))*sum(v/t**j for j,v in enumerate(g))
                        assert lhs == rhs
                total += 1
    _, layers = subset_law(13, 6, 5, True)
    f, g = layers[1], layers[10]
    assert f[:10] == [4*comb(9,j) for j in range(10)]
    assert g[2:8] == [1024*j for j in range(1,7)]
    assert 2*f[6]*g[6]-f[5]*g[7]-f[7]*g[5] == -245760
    print(f"Subset law, normalization and tilted moments: {total} residue sections at 3 rational tilts; complement checked.")
    print("Exact cross-layer minor for D=13, A=6, m=5, p=1 and 10: -245760.")


if __name__ == "__main__":
    check()
