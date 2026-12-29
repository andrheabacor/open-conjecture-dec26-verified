"""Finite adversarial audit. Input files are the OEIS export and the Lean probe output."""
from pathlib import Path
from itertools import count
from bisect import bisect_right
from fractions import Fraction
from functools import cache

here=Path(__file__).resolve().parent
def ds(x): return sum(map(int,str(x)))
def stream(s):
    # Generate decimal strings in length-lex order, skipping impossible prefixes.
    def visit(slots,left,acc):
        if not slots:
            if left==0: yield acc
            return
        for digit in range(max(int(acc==0),left-9*(slots-1)),min(9,left)+1):
            yield from visit(slots-1,left-digit,10*acc+digit)
    for width in count(1):
        if 9*width>=s: yield from visit(width,s,0)

def greedy(nmax):
    a={}; used={}; remote={}
    for n in range(1,nmax+1):
        forced=n in used
        for y in (stream(n) if forced else count(1)):
            if y in used: continue
            # The new equation y=ds(a(y)) can be checked when y<=n.
            if y<=n and ds(y if y==n else a[y])!=y:continue
            if forced:assert ds(y)==n
            a[n]=y
            used[y]=n
            if forced:remote[y]=n
            break
    assert len(used)==nmax
    for x in used:
        if x<=nmax:assert ds(a[x])==x
    return a,used,remote

N=3200
a,used,remote=greedy(N)
R=sorted(remote)
data=[int(i) for line in (here/'A167152.seq').read_text().splitlines() if line[:2] in ('%S','%T','%U') for i in line.split()[2].split(',') if i]
assert data==[a[i] for i in range(1,len(data)+1)]
print('OEIS terms',len(data),'last term',data[-1])
assert a[9]==9 and a[11]==29 and a[18]==19 and a[28]==30 and 28 not in used
print('Greedy controls:',[(x,used.get(x,0)) for x in (0,9,10,11,19,28,29,30,39,49,99)])
assert 29-1!=used[29] and 19 not in remote and 29 in remote and 29-1 not in used
assert (a[18]%10==9 and 18 not in used) and (a[28]%10!=9 and 28%10==8)
# A different representation of the digit sum, checking actual calculated values.
def bound(x):
    digits=str(x+1)
    return 9*(len(digits)-1)+int(digits[0])-1
@cache
def rank(x):
    terms=[]
    while x>=10:
        terms.append(x-9)
        x=bound(x)
    return int(sum((Fraction(t,2**i) for i,t in enumerate(terms,1)),Fraction()))
def j(x): return rank(x)>rank(x-1)
def b(x):
    t=bound(x)
    return j(t) and (t%9+1)*10**(t//9)==x+1
def inverse(x):
    if x<10:return x
    if b(x):return bound(x)
    if not j(x):return 0
    return x-1-int(j(x-1))
def selected(x):return x==9 or (x>=10 and (j(x) or (x%10==8 and not b(x+1))))
# Independently compute large-value expectations by removing remote outputs.
# If 9*digits(x+2)<=N, any forced value <=x+2 has an index within the prefix.
def expected(x):
    assert 9*len(str(x+2))<=N
    if x<10:return (x,0,False,False,x==9)
    exclusions=bisect_right(R,x)
    pos=x-9-exclusions
    forced=x in remote
    hit=forced or pos%2==0
    prev=x-1-int(x-1 in remote)
    nxt=x+1+int(x+1 in remote)
    inv=remote[x] if forced else (prev if hit else 0)
    return inv,exclusions+pos//2,hit,forced,hit or nxt%10==9

observed={}
cum=0
for x in range(N+1):
    hit=x in used and used[x]<x
    cum+=int(hit)
    direct=(used.get(x,0),cum,hit,x in remote,x>0 and a[x]%10==9)
    assert direct==expected(x),(x,direct,expected(x))
    observed[x]=direct
probe=set(); sums=set()
for line in (here/'probe.log').read_text(encoding='utf8').splitlines():
    if line.startswith('sum '):
        _,s,t=line.split()
        assert int(t)==observed[int(s)][1]
        sums.add(int(s))
        continue
    v,iv,rk,jv,bv,sv=line.split(); x=int(v)
    actual=(int(iv),int(rk),jv=='true',bv=='true',sv=='true')
    formula=(inverse(x),rank(x),j(x),b(x),selected(x))
    assert actual==formula==observed.get(x,expected(x)),(x,actual,formula,expected(x))
    probe.add(x)
assert set(range(N+1))<=probe and sums==set(range(100))
print('Lean probes matching greedy on [0,3200], distinct larger probes',len(probe)-N-1,'full floor sums',len(sums))
assert all(i==inverse(y) for i,y in a.items())
print('all emitted values inverted',N)
for x in range(3201,50001):
    assert (inverse(x),rank(x),j(x),b(x),selected(x))==expected(x),x
print('remote deletion vs digit formula through 50000')
def counts(m):return [sum(a[x]%10==9 for x in range(k*m,(k+10)*m)) for k in (100,300)]
print('direct interval controls',[(m,counts(m)) for m in (1,2,10)])
assert sorted(counts(1))==[5,6] and counts(2)==[10,10]
for e in (8,18,38,98,198,308):
    m=10**e;vals=[]
    for k in (100,300):
        s=k*m; t=s+10*m
        assert bisect_right(R,t)==bisect_right(R,s-1)
        assert 9*len(str(t+2))<=N
        # With no exclusions the slots alternate, hence the final-digit
        # condition repeats every ten. Also check both interval boundaries.
        block=[expected(s+i)[4] for i in range(10)]
        assert block==[expected(t-10+i)[4] for i in range(10)]
        assert all(h in probe for h in [s-1,s,s+9,t-1,t,t+9])
        vals.append(sum(block))
    assert sorted(vals)==[5,6]
    print('exponent',e,'selected per ten in two bands',vals)
print('PASS')
