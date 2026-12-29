"""Independent finite checks. Standard library, Python 3.10 or newer."""
from array import array
from math import factorial, isqrt
from itertools import product

def prime(p):
    return p>1 and all(p%j for j in range(2,isqrt(p)+1))

def qualifies(p):
    return prime(p) and p%4==1 and any((2*x**4+1)%p==0 for x in range(p))

def root_checks():
    assert qualifies(73) and not qualifies(29) and not qualifies(9)
    assert (2*67**4+1)%233==0 and (2*66**4+1)%233!=0
    assert [p for p in range(2,234) if qualifies(p)]==[73,89,113,233]
    assert [p for p in (29,73,89,97,113,137) if qualifies(p)]==[73,89,113]
    # Build the Gaussian integer in the proof by complex-pair multiplication.
    def mul(x,y):
        a,b=x; c,d=y
        return a*c-b*d,a*d+b*c
    for N in range(4):
        b=factorial(N+7)
        z=(3*b,1)
        u,v=mul(mul(z,z),mul(z,z))
        A,B=54*b**4-36*b*b+1,72*b**3-8*b
        assert (2*u+1,2*v)==(3*A,3*B)
        M=A*A+B*B
        assert M%b==1 and M>1
        ps=[k for k in range(2,50000) if M%k==0 and prime(k)]
        for p in ps:
            assert p>N+7 and p%4==1 and B%p!=0
            i=-A*pow(B,-1,p)%p
            assert (i*i+1)%p==0 and (2*(3*b+i)**4+1)%p==0
        if N==0: assert 113 in ps and 7 not in ps
        print('norm sample',N,'prime divisors below 50000',ps)
    print('root criteria and controls passed',flush=True)

def thin(rows):
    # A repeated two-hop endpoint other than the source gives a four-cycle.
    masks=[]
    for row in rows:
        bits=bytearray((len(rows)+7)//8)
        for i in row: bits[i//8]|=1<<(i%8)
        mask=int.from_bytes(bits,'little')
        assert mask.bit_count()==len(row)
        masks.append(mask)
    for row in rows:
        if not row: continue
        cover=0
        paths=0
        for i in row:
            cover|=masks[i]
            paths+=len(rows[i])-1
        if cover.bit_count()!=paths+1: return False
    return True

def graph(p):
    assert qualifies(p)
    i=next(x for x in range(p) if (x*x+1)%p==0)
    a=next(x for x in range(p) if (2*x**4+1)%p==0)
    r=a*a%p
    h=pow(2,-1,p); j=i*h%p; u=(h+j)%p
    keep={0}|{(s+t*r)%p for s,t in product([-1,1],repeat=2)}
    extra={s*x%p for s in (1,-1) for x in [1,2,2*r]}
    squares={x*x%p for x in range(1,p)}
    assert len(keep)==5 and len(extra)==6
    # Homogeneous representatives with FIRST nonzero coordinate normalised.
    plane=[(1,b,c) for b in range(p) for c in range(p)]+[(0,1,c) for c in range(p)]+[(0,0,1)]
    live=[]
    for x,y,z in plane:
        norm=(x*x-2*y*z)%p
        if (x,y,z)==(1,0,0): continue
        if not x and ((y+h*z)%p==0 or (y+j*z)%p==0): continue
        if (y-h*z)%p==0:
            if x*pow(z,-1,p)%p not in keep: continue
            assert norm in squares
        if (y-j*z)%p==0:
            if norm not in squares or x*pow(z*u,-1,p)%p in extra: continue
        live.append((x,y,z))
    idx={P:k for k,P in enumerate(live)}
    offset=(p+7)//2
    n=p*p-p-offset
    N=len(live)
    assert N==n+p-1 and len(plane)-N==(3*p+11)//2
    assert (p+1)*(p-1)>N and (N+1)*p%2==1 and N*p%2==0
    # Solve x*x' - y*z' - z*y' = 0 independently in this chart.
    rows=[]
    for P in live:
        x,y,z=P
        if y:
            inv=pow(y,-1,p)
            line=[(1,b,(x-z*b)*inv%p) for b in range(p)]+[(0,1,-z*inv%p)]
        elif z:
            b=x*pow(z,-1,p)%p
            line=[(1,b,c) for c in range(p)]+[(0,0,1)]
        else:
            line=[(0,1,c) for c in range(p)]+[(0,0,1)]
        assert len(line)==p+1
        rows.append(array('H',(idx[Q] for Q in line if Q!=P and Q in idx)))
    assert min(map(len,rows))==p-1
    assert max(N-1-len(row) for row in rows)==n-1  # One fewer leaf fails.
    if p==73:
        # Compare every row with direct pair testing.
        for k,(x,y,z) in enumerate(live):
            assert set(rows[k])=={l for l,(d,e,f) in enumerate(live) if k!=l and (x*d-y*f-z*e)%p==0}
    assert thin(rows)
    print('p',p,'a',a,'n',n,'R target',N+1,'vertices',N,'min degree',min(map(len,rows)),'all rows C4-free',flush=True)

if __name__=='__main__':
    assert __debug__
    root_checks()
    assert thin([[1,2],[0,2],[0,1]])
    assert not thin([[1,3],[0,2],[1,3],[0,2]])
    assert not thin([[j for j in range(4) if j!=i] for i in range(4)])
    for p in (73,89,113,233): graph(p)
    print('PASS')
