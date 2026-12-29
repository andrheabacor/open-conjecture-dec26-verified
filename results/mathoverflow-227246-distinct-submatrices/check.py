from itertools import product, combinations
from math import comb
from random import Random
def distinct(a,k):
    m=len(a)
    q=list(combinations(range(m),k))
    return len({bytes(a[i][j] for i in r for j in c) for r in q for c in q})==comb(m,k)**2
def rk(a):
    # Exact, fraction-free row operations
    b=list(map(list,a)); p=0
    for j in range(len(b)):
        h=next((i for i in range(p,len(b)) if b[i][j]),None)
        if h is None:continue
        b[p],b[h]=b[h],b[p]
        for i in range(p+1,len(b)):
            if b[i][j]: b[i]=[b[p][j]*u-b[i][j]*v for u,v in zip(b[i],b[p])]
        p+=1
    return p
def flip(a,s):return [[v ^ (i==j and i<s) for j,v in enumerate(row)] for i,row in enumerate(a)]
def check(a):
    ranks=[rk(flip(a,s)) for s in range(len(a)+1)]
    assert ranks[0]+ranks[-1]>=len(a)
    assert all(abs(x-y)<=1 for x,y in zip(ranks,ranks[1:]))
    assert set(range(ranks[0],len(a)-ranks[0]+1))<=set(ranks)
    return ranks
assert rk([[1,1,0],[1,0,1],[0,1,1]])==3 # distinguishes real from binary field
assert rk([[1,1],[1,1]])==1 and rk([[0,0],[0,0]])==0
assert check([[1,0],[0,1]])==[2,1,0] # a decrease is possible
assert not distinct([[0,0,0]]*3,2) and distinct([[0,0,0]]*3,4)
for m,k in [(1,1),(2,1),(3,2),(4,2)]:
    count=0
    for z in product([0,1],repeat=m*m):
        a=[z[i:i+m] for i in range(0,m*m,m)]
        if m<=3: check(a)
        if distinct(a,k):
            assert m<2*k and all(distinct(a,r) for r in range(k,m+1))
            if not count:print('witness',a)
            count+=1
    print(m,k,count)
    assert bool(count)==(m<2*k) # these four test cases only
rng=Random(227246)
def build(u,v,g):
    return [[(1+u[i][b]*v[j][a])//2 for j,b in enumerate(g)] for i,a in enumerate(g)]
for t,m in [(1,5),(2,11),(3,21)]:
    g=[i%t for i in range(m)]
    def signs():return [[rng.choice([-1,1]) for _ in range(t)] for _ in range(m)]
    for _ in range(30):
        a=build(signs(),signs(),g);r=check(a)
        assert r[0]<=t*t+1 and t*t+1 in r
# Four selected equations, disjoint row endpoints, two different column classes;
# same columns occur on both sides in different positions. Exhaust the hidden signs.
g=[0,1,0,1,0];m=5
for s in range(6):
    for _ in range(20):
        u,v=signs(),signs()
        hits=0
        for x,y,z,w in product([-1,1],repeat=4):
            u[0]=[x,y];u[2]=[z,w]
            a=flip(build(u,v,g),s)
            hits+=all(a[i][j]==a[i+1][j+1] for i in (0,2) for j in (0,1))
        assert hits==1
# Invalid shortcut: repeating a class for two columns can leave only one fair bit.
u=[[1,1] for _ in g];v=[[1,1] for _ in g]
assert sum(all(build([[x,1]]+u[1:],v,g)[0][j]==1 for j in (0,2)) for x in [-1,1])==1
print('PASS: ranks, prefix coverage, conditional exposures and controls')
