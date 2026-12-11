"""Check general-phase Laurent matrix corrections in the first interface window."""

from collections import defaultdict
from math import gcd

I = ({(0, 0): 1}, {}, {}, {(0, 0): 1})


def shift(poly, i=0, h=0, scale=1, cutoff=0):
    return {(p+i, e+h): value*scale for (p, e), value in poly.items()
            if value*scale and (not cutoff or e+h < cutoff)}


def multiply(a, b, cutoff):
    result = []
    for i, j in ((0, 0), (0, 1), (1, 0), (1, 1)):
        cell = defaultdict(int)
        for k in (0, 1):
            for (p, e), x in a[2*i+k].items():
                for (q, f), y in b[2*k+j].items():
                    if e+f < cutoff:
                        cell[p+q, e+f] += x*y
        result.append({key: value for key, value in cell.items() if value})
    return tuple(result)


def shear(lower, poly):
    return (I[0], {}, poly, I[3]) if lower else (I[0], poly, {}, I[3])


def finite_block(l, u, q, d, cutoff):
    block = shear(True, l)
    for j in range(q):
        lower, upper = {}, {}
        for step in (j, j+1):
            lower.update(shift(l, step, d*step, cutoff=cutoff))
        for step in (q-j-1, q-j):
            upper.update(shift(u, step, d*step, cutoff=cutoff))
        for factor in (shear(False, upper), shear(True, lower)):
            block = multiply(block, factor, cutoff)
    return multiply(block, shear(False, u), cutoff)


def plus_terms(matrix, terms):
    result = [defaultdict(int, cell) for cell in matrix]
    for index, polynomial in terms:
        for key, value in polynomial.items():
            result[index][key] += value
    return tuple({key: value for key, value in cell.items() if value} for cell in result)


def verify():
    blocks = wrapping = 0
    for d in range(2, 10):
        for a0 in range(1, d):
            if gcd(a0, d) != 1:
                continue
            for q0 in range(1, 4):
                a = q0*d+a0
                cutoff = a+d
                r = [d]+[-j*a0 % d for j in range(1,d)]+[0]
                start = 0
                for j in range(d):
                    q = (a+r[j+1]-r[j])//d
                    assert q == q0+int(0 < r[j] < a0)
                    l = {(start+1, r[j]): 1}
                    u = {(-start-q, d-r[j+1]): 1}
                    true = finite_block(l, u, q, d, cutoff)

                    def geometric(poly):
                        result = {}
                        for step in range(q+3):
                            result.update(shift(poly, step, d*step, 2, cutoff))
                        return result

                    predicted = multiply(shear(True, geometric(l)), shear(False, geometric(u)), cutoff)
                    tail = lambda p: shift(p, q, q*d, -1, cutoff)
                    off = lambda p: shift(p, 0, a, 2*q-1, cutoff)
                    pair = { (i+k, h+f): c*v for (i,h),c in l.items() for (k,f),v in u.items() }
                    wrap = shift(pair, 0, a, 4*(q-1), cutoff)
                    predicted = plus_terms(predicted, (
                        (0, {(0, a): q}), (3, {(0, a): -q}), (3, wrap),
                        (1, off(u)), (2, off(l)), (1, tail(u)), (2, tail(l)),
                    ))
                    assert true == predicted, (a, d, j, q)
                    blocks += 1
                    wrapping += bool(wrap)
                    start += q
                assert start == a-1
    print(f"First-interface Laurent matrix identity: {blocks} exact blocks, including {wrapping} wrap terms.")


if __name__ == "__main__":
    verify()
