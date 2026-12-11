from fractions import Fraction as F
from math import comb,factorial

# Convolution basis T_(k,r)=(x-k)_+^(r-1)/(r-1)!; r=0 is a point mass.
def one(d):
    if d==0: return {(0,0):F(1)}
    p={d-1+j:F((-1)**j*comb(d,j),factorial(d-1)*factorial(d)) for j in range(d+1)}
    out={(0,j+1):v*factorial(j) for j,v in p.items()}
    for r in range(2*d):
        v=sum(v*comb(j,r) for j,v in p.items() if j>=r)
        if v: out[1,r+1]=-v*factorial(r)
    return out

def plus(a,b):
    a=a.copy()
    for p,c in b.items(): a[p]=a.get(p,F(0))+c
    return {p:c for p,c in a.items() if c}

def conv(a,b):
    c={}
    for (i,r),u in a.items():
        for (j,s),v in b.items(): c[i+j,r+s]=c.get((i+j,r+s),F(0))+u*v
    return {p:v for p,v in c.items() if v}

def density(a,imax):
    rows=[{(0,0):F(1)}]+[{} for _ in range(imax)]
    units=[one(d) for d in range(imax+1)]
    for _ in range(a):
        out=[]
        for i in range(imax+1):
            val={}
            for j in range(i+1): val=plus(val,conv(rows[j],units[i-j]))
            out.append(val)
        rows=out
    return rows

def value(poly,x,deriv=0):
    ans=F(0)
    for (k,r),v in poly.items():
        if x>k and r>deriv:
            ans+=v*(x-k)**(r-1-deriv)/factorial(r-1-deriv)
    return ans

if __name__=='__main__':
    checked_curvature=checked_vertical=0
    for a in range(1,13):
        rows=density(a,12)
        for i in range(1,12):
            for j in range(1,min(a,i)*40):
                x=F(j,40)
                h,d,dd=[value(rows[i],x,k) for k in range(3)]
                if h<=0: continue
                checked_curvature+=1
                if d*d-h*dd<0:
                    print('NEG CURV',a,i,x,h,d,dd,flush=True); raise SystemExit
                prev,nxt=[value(rows[z],x) for z in [i-1,i+1]]
                if i>1: checked_vertical+=1
                if i>1 and h*h-prev*nxt<0:
                    print('NEG I',a,i,x,h,prev,nxt,flush=True); raise SystemExit
        print('PASS',a,flush=True)
    print(f'Exact rational spline diagnostics: {checked_curvature} curvature and {checked_vertical} occupancy comparisons passed.')
