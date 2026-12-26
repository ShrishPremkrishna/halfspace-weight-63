"""Independent exact replay, Python 3.10+. Do not use -O. No external dependencies."""
import json
from math import comb, factorial, isqrt
from fractions import Fraction as F
from pathlib import Path

Q = 10**6      # coordinate and score denominator
B = 10**9      # cosine weights
P = 10**12     # enclosure scale
R = 10**10     # parameter in two-block estimate
PI0, PI1 = 3141592653589, 3141592653590  # divided by P
W = F(63, 100)
S, T = 1180000, 1840000
A, GRID, EPS = 5, 320, 25000   # arguments pi*j/A, mesh 1/GRID, additive EPS/B
D = 64

def up(n,d):
    return -(-n//d)

def taylor(a,b,n):
    # Integer bounds, a/b in [0,1]. Even n is upper, odd n is lower.
    lo, hi, den = (PI0*a)**2, (PI1*a)**2, (P*b)**2
    value = P
    for i in range(1,n+1):
        z = P*(hi if i%2 == n%2 else lo)**i * (-1)**i
        q = den**i * factorial(2*i)
        value += z//q if n%2 else up(z,q)
    return value

def check_weights(rows):
    m = A*GRID
    table = [P-taylor(i,m,9) for i in range(m+1)]
    for row in rows:
        assert row and min(row)>=0 and 2*sum(row)<=A*B
        assert len(row)<=A*8
        # Upper bound on the absolute second derivative
        square = sum(j*j*c for j,c in enumerate(row,1))
        margin = EPS*P - up(square*PI1**2,8*GRID**2*A**2*P)
        for i in range(m+1):
            val = sum(c*table[abs((j*i+m)%(2*m)-m)] for j,c in enumerate(row,1))
            assert GRID*(val-margin)<=i*B*P, (i,val,margin)

def score(h,k,e):
    d = 4*h+k
    if not h:
        p = F(comb(k,k//2),2**k)
        return k*p,p*p*(1-F(1,(k-1)**2))/2
    # M, U, P0, J are computed as counts on the two cubes.
    M = U = P0 = J = 0
    for i in range(h+1):
        s = 2*i-h
        for j in range(k+1):
            b = comb(h,i)*comb(k,j)
            v = 2*s+2*j-k
            M += abs(v)*b
            U += (s if v>0 else -s if v<0 else 0)*b
            if v==0:
                P0 += b
                J += abs(s)*b
    den = 2**(h+k)
    M,U,P0,J = [F(t,den) for t in (M,U,P0,J)]
    if not e:
        assert J**2*d*d>=2*(d*U-2*h*M)**2
        return M,F(0)
    if e==-1:
        assert h==1 and k>=4
        m2=(1-F(1,(k-1)**2))/2
        a2=J**2*d*m2/k
        c2=P0**2*m2*F(k-2,k)**2
        b2=(d*U-2*M)**2/(d*k)
        assert a2>c2 and a2-c2>=b2
        return M,c2*(1-b2/(a2-c2))
    if e==-2:
        assert h==2 and k>=4
        m2=(1-F(1,(k-1)**2))/2
        r=J-abs(U-4*M/d)
        assert r>=0
        return M,min(m2*F(comb(k,k//2),2**(k+1))**2,r**2*d/(2*k))
    E = F(e,R)
    assert 0<E<=P0**2/2
    assert E<=((k*P0-2*J)/(2*k-2))**2
    if h>1:
        assert E<=((h*P0-J)/(2*h-2))**2
    a2 = J**2*d/(2*h*k)
    b2 = (d*U-2*h*M)**2/(d*h*k)
    assert a2>E and a2-E>=b2
    return M,E*(1-b2/(a2-E))

def check_scores(rows):
    caps = {(0,2):S,(0,4):T,(2,2):S+T}
    for h,k,c,e in rows:
        d = 4*h+k
        assert h>=0 and k>=2 and k%2==0 and 0<c and c*c<=Q*Q*d
        M,Y2 = score(h,k,e)
        # The test direction has projection c/(Q sqrt(d)).
        x = M*c/(Q*d)
        y2 = Y2*(1-F(c*c,Q*Q*d))
        gap = W-x*x-y2
        assert gap<=0 or gap**2<=4*x*x*y2, (h,k,c,e)
        caps[h,k] = c
    for h in range(1,D//4+1):
        if (0,h) in caps:
            caps[h,0] = 2*caps[0,h]
    return caps

def gaussian(a,b):
    # P times an upper bound on exp(-pi^2 a/(2 b)).
    assert a>=0 and b>0
    u = 2**20*2*P**2*b
    v = up(P*u,u+PI0**2*a)
    for _ in range(20):
        v = up(v*v,P)
    return v

def shells(caps):
    # Distances scaled by Q*A^2. Allow radius two by default.
    table = {}
    for j in range(1,8*A+1):
        cost = Q*min(4*A*A,(8*A-j)**2)
        candidates=[]
        for h in range(D//4+1):
            for k in range(0 if h else 2,D+1-4*h,2):
                c = caps.get((h,k),1+isqrt(Q*Q*(4*h+k)))
                d = 4*h+k
                val=max(0,Q*(j*j+d*A*A)-2*j*A*c)
                if d<=24:
                    candidates.append((val,h,h+k,d))
                else:
                    cost=min(cost,val)
            table[j,h] = cost,[opt for opt in candidates if opt[0]<cost]
    return table

def verify(data):
    for section in ('weights','scores','tree'):
        assert type(data[section]) is list
        for line in data[section]:
            if section=='tree' and line is None:
                continue
            assert type(line) is list and all(type(v) is int for v in line)
    rows = data['weights']
    check_weights(rows)
    caps = check_scores(data['scores'])
    shell = shells(caps)
    tree = data['tree']
    pos = 0
    stats = [0]*(3+len(rows))
    def visit(lo,hi,t,depth):
        nonlocal pos
        stats[0]=max(stats[0],depth)
        stats[1]=max(stats[1],len(lo))
        node = tree[pos]
        pos+=1
        n=len(lo)
        if node is not None:
            i,m=node
            if i==-1:
                assert 0<m<t
                visit(lo,hi,m,depth+1)
                visit(lo+[m],hi+[t],t,depth+1)
            else:
                assert 0<=i<n and lo[i]<m<hi[i]
                visit(lo,hi[:i]+[min(v,m) for v in hi[i:]],min(t,m),depth+1)
                visit([max(v,m) for v in lo[:i+1]]+lo[i+1:],hi,t,depth+1)
            return
        L=Q**2-sum(x*x for x in lo)
        if any(x>y for x,y in zip(lo,hi)) or L<0 or sum(lo[:2])>S or sum(lo[:4])>T:
            stats[2]+=1
            return
        V=max(0,Q**2-sum(x*x for x in hi))
        limit=hi[0] if n else t
        m=A*Q
        bounds=[]
        for j in range(1,max(map(len,rows))+1):
            if 2*j*limit<=m:
                p=gaussian(j*j*L,m*m)
                for x in lo:
                    p=up(p*taylor(j*x,m,6),P)
            else:
                dist=max(0,min(j*t,m-j*t))
                p=gaussian(dist**2*V,(m*t)**2)
                for x,y in zip(lo,hi):
                    r=j*x%m
                    dist=max(0,min(r,m-r-j*(y-x)))
                    p=up(p*taylor(dist,m,6),P)
                if 2*j*limit<5*m:
                    h=D//4 if 2*j*t>=3*m else min(D//4,sum(2*j*x>=3*m for x in hi))
                    cost,options=shell[j,h]
                    def upper(i):
                        return sum(hi[:i])+max(0,i-n)*t
                    for val,i,r,d in options:
                        term=Q*(j*j+d*A*A)-2*j*A*(upper(i)+upper(r))
                        cost=min(cost,max(val,term))
                    s=gaussian(cost,Q*A*A)
                    if not lo or 2*j*lo[0]<=m:
                        s=max(s,gaussian(j*j,A*A))
                    p=min(p,s)
            bounds.append(P-p)
        totals=[sum(x*y for x,y in zip(row,bounds))-P*EPS for row in rows]
        best=max(totals)
        assert best>=0 and best**2*W.denominator>=W.numerator*(P*B)**2,(pos,lo,hi,t,best)
        stats[3+totals.index(best)]+=1
    visit([],[],800000,0)
    assert pos==len(tree)
    print('verified',W,'nodes',pos,'depth, exposed, simple, cosine leaves',stats)

if __name__=='__main__':
    if not __debug__:
        raise RuntimeError('assertions required')
    verify(json.loads(Path(__file__).with_name('global_630.json').read_text()))
