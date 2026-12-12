"""Small exact checks for equations (1)-(8). No asymptotic inference."""
from collections import Counter
from itertools import product
from math import gcd

def ceildiv(a,b):
    return (a+b-1)//b

def word(a,b):
    return ''.join('A'*(ceildiv(b*h,a)-ceildiv(b*(h-1),a))+'D'
                   for h in range(1,a+1))

def paths(H):
    # Coefficient indices in this function are (i,k), with v set to one.
    out = Counter()
    for s in product((0,1), repeat=len(H)+1):
        marks = []
        for j,letter in enumerate(H):
            h = int(letter=='A')
            if s[j]==s[j+1]==h:
                marks.append(h)
        for flags in product((0,1), repeat=len(marks)):
            out[sum(s)-sum(h*b for h,b in zip(marks,flags)),sum(flags)] += 1
    return out

def matmul(U,V):
    return tuple(tuple(sum(U[i][k]*V[k][j] for k in range(2)) for j in range(2))
                 for i in range(2))

def transfer(W,u,v,w):
    M = ((1,0),(0,1))
    for c in W:
        M = matmul(M, ((v,u),(v,u+w)) if c=='A' else ((v+w,u),(v,u)))
    return M

def check():
    n = 0
    for b in range(2,9):
        for a in range(1,b):
            if gcd(a,b)!=1:
                continue
            W = word(a,b)
            assert W[0]=='A' and W[-1]=='D' and len(W)==a+b
            H = W[1:-1]
            C = paths(H)
            public = {(i,a+b-1-i-k):count for (i,k),count in C.items()}
            assert len(public)==len(C)
            assert set(public)=={(i,j) for i in range(a+b) for j in range(a+b-i)
                                  if b*i+a*j>=a*b}
            for u,v,w in [(1,1,1),(2,3,5),(5,2,7),(7,11,3)]:
                val = sum(count*u**i*v**j*w**(a+b-1-i-j)
                          for (i,j),count in public.items())
                assert u*val==transfer(W,u,v,w)[0][1]
            if (a,b)==(2,5):
                print("2/5:", W, "P(1,1,1) =",sum(C.values()),
                      "terms =",len(C), "A(2,2) =",public[(2,2)])
            n += 1
    M = transfer("AAD",1,1,1)
    assert M == ((7,5),(11,8))
    assert M[0][0]*M[1][1]-M[0][1]*M[1][0]==1
    print(n,"reduced slopes, four evaluations each and the period test passed.")

if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("run without -O")
    check()
