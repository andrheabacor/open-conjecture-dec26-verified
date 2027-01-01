from math import prod, gcd, isqrt
from pathlib import Path
from fractions import Fraction
from sympy import factorint

K=13251004376149173877215157354043875

def compute(n,verbose=False):
    assert n>0
    f={int(p):int(e) for p,e in factorint(n).items()}
    assert prod(p**e for p,e in f.items()) == n
    assert all(p>1 and all(p%i for i in range(2,isqrt(p)+1)) for p in f)
    ds=[1]
    for p,e in f.items():
        ds=[d*p**r for r in range(e+1) for d in ds]
    assert len(set(ds))==len(ds) and all(n%d==0 for d in ds)
    s,t=sum(ds),len(ds)
    a,b=s,n
    while b:
        a,b=b,a%b
    assert a==gcd(n,s)
    q=Fraction(s,n)
    assert (q.numerator,q.denominator)==(s//a,n//a)
    assert (s<=t*a)==(q.numerator<=t)
    if verbose:
        print('n',n,'factors',f,'sum',s,'count',t,'gcd',a,'ratio',q)
    return s,t,a,q.numerator,q.denominator

def member(k):
    if k<=0 or k%2!=1: return False
    s,t,a,u,v=compute(2*k)
    return u<=t
assert compute(6)==(12,4,6,2,1) and member(3) and member(117)
assert compute(2)==(3,2,1,3,2) and not member(1) and not member(5)
assert not member(0) and not member(14) and compute(28)==(56,6,28,2,1)
assert compute(3)[3]>compute(3)[1]
assert compute(1)[3]<=compute(1)[1]
rows=[tuple(map(int,l.split())) for l in Path(__file__).with_name("bfile.txt").read_text().splitlines() if l.strip() and not l.startswith('#')]
assert [i for i,k in rows]==list(range(1,178))
assert all(member(k) and k%3==0 and k<10**12 for i,k in rows)
print('all 177 published terms passed, equality cases', [k for i,k in rows if (v:=compute(2*k))[1]==v[3]][:5])
assert [k for k in range(1,1500) if member(k)]==[k for i,k in rows if k<1500]
print('positive, negative, parity, k vs 2k, prefix controls passed')
print('k mod 2, mod 3',K%2,K%3)
z=compute(2*K,True)
assert z==(82345899490555513538124633282048000,580608,496394552291639621540585414750,165888,53389)
assert K%2==K%3==1 and z[3]<z[1] and member(K)
print('counterexample verified')

