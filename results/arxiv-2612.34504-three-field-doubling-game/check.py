"""Independent checks. Run with Python 3.10+ and the path to D30X2.lean."""
from collections import defaultdict, deque, Counter
from functools import lru_cache
from itertools import permutations, combinations
from math import gcd, comb
from pathlib import Path
import ast, re, sys, hashlib

text=Path(sys.argv[1]).read_bytes()
assert hashlib.sha256(text).hexdigest()=='a6ba8dc93bc809f949a522a4355f5306c6188fcad5997bf35dc0513c2419b913'
rows={int(n):ast.literal_eval(data) for n,data in re.findall(
    r'private def p(\d+) : List Row := (\[[^]]*\])', text.decode('utf8'))}
assert set(rows)==set(range(12))
@lru_cache(None)
def table(s):
    t=(1<<max(s-9,0))-1
    return {tuple(x+y*t for x,y in row) for row in rows[min(s,9)]}
print('lengths',list(map(len,(rows[n] for n in range(12)))),flush=True)
for s in range(12):
    assert len(table(s))==len(rows[s])
    for row in rows[s]:
        assert all(x>0 and y>=0 for x,y in row)
        (a,u),(b,v),(c,w)=row
        assert a<=b and u<=v and a+b+c==3<<s
        assert u+v+w==(3<<s if s>=9 else 0)
        assert (s==0 and (a,b,c)==(1,1,1)) or (s>0 and a%2==b%2==1 and c%2==0)
        assert all(y%2==0 for x,y in row)
    if s>=6: assert len(rows[s])==29
    if s>=10: assert [tuple((b+m,2*m) for b,m in p) for p in rows[s-1]]==rows[s]
for p,q in combinations(rows[9],2):
    # At least one coordinate stays strictly separated on the whole half-line.
    assert any((x<a and y<=b) or (x>a and y>=b) for (x,y),(a,b) in zip(p,q))

# Original labelled fields, donor i, receiver j. No parity or reductions.
IJ=list(permutations(range(3),2))
def moves(p,loose=False):
    if p[0]==p[1]==p[2]: return
    for i,j in IJ:
        if p[j]>0 and (p[i]>p[j] or (loose and p[i]==p[j])):
            q=list(p)
            q[i]-=p[j]
            q[j]+=p[j]
            yield tuple(q)
def graph(n,loose=False):
    low=int(not loose)
    parents=defaultdict(list)
    degree={}
    for x in range(low,n-2*low+1):
        for y in range(low,n-x-low+1):
            p=(x,y,n-x-y)
            m=list(moves(p,loose))
            degree[p]=len(m)
            for q in m: parents[q].append(p)
    assert len(degree)==comb(n-3*low+2,2)
    result={}
    todo=deque()
    if n%3==0:
        t=(n//3,)*3
        result[t]='L'
        todo.append(t)
    reach=set(todo)
    while todo:
        q=todo.popleft()
        for p in parents[q]:
            if p in result: continue
            degree[p]-=1
            if result[q]=='L' or not degree[p]:
                result[p]='W' if result[q]=='L' else 'L'
                todo.append(p)
    todo=deque(reach)
    while todo:
        for p in parents[todo.popleft()]:
            if p not in reach:
                reach.add(p)
                todo.append(p)
    return {p:result.get(p,'D') for p in degree},reach

def normal(p):
    g=gcd(*p)
    if sum(p)%(3*g): return None
    m=sum(p)//(3*g)
    if m&(m-1): return None
    return m.bit_length()-1,tuple(sorted((v//g for v in p),key=lambda x:(x%2==0,x)))
def reduced(s,p):
    a,b,c=p
    if a==c: return
    for i,j in ((a,b),(b,a)):
        yield (s,(*sorted((i,abs(j-c))),2*min(j,c)))
    if a<b:
        d=(b-a)//2
        x,y=(d,c//2) if d%2 else (c//2,d)
        yield (s-1,(*sorted((a,x)),y))
def predict(r):
    if r is None: return 'D'
    s,p=r
    if p in table(s): return 'L'
    if any(q in table(j) for j,q in reduced(s,p)): return 'W'
    return 'D'

# Check counts separately. Strip the odd part of n/3 from the fields.
# The sole remaining odd obstruction is a common factor of three.
def size(n):
    if n%3: return 0,0
    h=(n//3)&-(n//3)
    states=comb(3*h-1,2)-comb(h-1,2)
    # For a specified equal pair choose a repeated count not divisible by 3.
    ties=(3*h-1)//2-(3*h-1)//6
    return states,3*(states-ties)
assert size(6)==(10,24) and size(7)==(0,0)
totals=list(range(3,101))+[120,144,192,216,288,384]
num=edges=fair=0
counts=Counter()
for n in totals:
    results,reach=graph(n)
    start=edges
    assert len(reach)==size(n)[0]
    for p,out in results.items():
        num+=1
        counts[out]+=1
        r=normal(p)
        assert (r is not None)==(p in reach),(p,r)
        assert predict(r)==out,(p,out,r)
        if r is not None:
            fair+=1
            actual=Counter(normal(q) for q in moves(p))
            assert actual==Counter(reduced(*r)),p
            edges+=sum(actual.values())
        if out=='D':
            assert any(results[q]=='D' for q in moves(p)) and all(results[q]!='L' for q in moves(p))
    assert edges-start==size(n)[1]
    if n in (3,6,12,24,30,48,192,384): print(n,Counter(results.values()),len(reach),flush=True)
assert num==comb(100,3)+sum(comb(n-1,2) for n in totals if n>100)
assert fair==sum(size(n)[0] for n in totals)
assert edges==sum(size(n)[1] for n in totals)
print('labelled',num,counts,'equal-reachable',fair,'edges checked',edges,flush=True)

# Independent sparse attractor on unscaled *labelled* positions. Enumerate all
# incoming arcs by undoing a possible doubled receiver. A forced loss with
# nonempty move set must be a parent of a win. Unseen boards therefore draw.
def parents(q):
    for i,j in IJ:
        if q[j]%2==0:
            p=list(q)
            p[j]//=2
            p[i]+=p[j]
            yield tuple(p)
def sparse(n):
    todo=deque([(n,n,n)])
    losses=set(todo)
    wins=set()
    while todo:
        q=todo.popleft()
        for p in parents(q):
            if p in wins: continue
            wins.add(p)
            for a in parents(p):
                if a not in losses and all(b in wins for b in moves(a)):
                    losses.add(a)
                    todo.append(a)
    assert not wins & losses
    return losses,wins
for s in [*range(14),18,30,60]:
    n=1<<s
    ls,ws=sparse(n)
    expect={p for j in range(s+1) for q in table(j)
            for p in permutations(tuple(x<<(s-j) for x in q))}
    assert ls==expect,(s,ls^expect)
    assert all(predict(normal(w))=='W' for w in ws)
    assert all(predict(normal(z))=='L' for z in ls)
    if s in (0,1,2,9,10,11,13,18,30,60): print('sparse s',s,len(ls),len(ws),flush=True)

assert graph(3)[0][1,1,1]=='L'
assert graph(6)[0][1,1,4]=='L' and graph(6)[0][1,2,3]=='W'
assert graph(24)[0][1,4,19]=='D' and (1,4,19) in graph(24)[1]
assert graph(12)[0][3,3,6]=='D' and normal((3,3,6)) is None
assert graph(30)[0][5,5,20]=='L' and graph(30)[0][5,10,15]=='W'
assert graph(4)[0][1,1,2]=='D'
assert graph(6,True)[0][1,1,4]=='D' and graph(6,True)[0][1,2,3]=='W'
assert (0,2,4) in set(moves((1,1,4),True))-set(moves((1,1,4)))
assert normal((3,3,12))==(1,(1,1,4))
# Original school board and a non-winning way of starting.
assert graph(12)[0][2,3,7]=='W' and graph(12,True)[0][2,3,7]=='D'
assert (4,3,5) in set(moves((2,3,7))) and graph(12)[0][4,3,5]=='L'
assert (2,6,4) in set(moves((2,3,7))) and graph(12)[0][2,6,4]=='W'
# A real level need not have gcd one. Here a spurious odd factor precludes equality.
assert sum((3,3,6))==3*2**2 and predict((2,(3,3,6)))=='D'
assert normal((3,3,6)) is None and sum(x//3 for x in (3,3,6))%3!=0
# Reject a wrong assignment of even and odd coordinates after the last drop.
assert list(reduced(1,(1,3,2)))[-1]==(0,(1,1,1))
assert (1,(1,3,2)) in set(reduced(2,(1,5,6)))
assert (1,(1,2,3)) not in set(reduced(2,(1,5,6)))
# Deleted-row control.
table(1).remove((1,1,4))
assert predict(normal((1,1,4)))!=graph(6)[0][1,1,4]
table(1).add((1,1,4))
assert predict(normal((1,1,4)))==graph(6)[0][1,1,4]
print('all checks and controls passed')
