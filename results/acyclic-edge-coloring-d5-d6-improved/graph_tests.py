"""Independent tests of the graph definitions, the exchange and numerical comparisons."""
from itertools import combinations, product
from collections import Counter,defaultdict
from fractions import Fraction
from math import ceil
assert __debug__

def verify(E,C,k):
    # Colours are supplied as a list of edge / colour pairs, so test partition explicitly.
    if Counter(e for e,c in C)!=Counter(list(E)) or any(c not in range(k) for e,c in C):return False
    incident=set()
    for (x,y),c in C:
        if x==y or (x,c) in incident or (y,c) in incident:return False
        incident.update(((x,c),(y,c)))
    for a,b in combinations(set(c for _,c in C),2):
        # A two-colour cycle survives deletion of all vertices of degree one.
        nbr=defaultdict(set)
        for (x,y),c in C:
            if c==a or c==b:
                nbr[x].add(y)
                nbr[y].add(x)
        queue=[v for v in nbr if len(nbr[v])==1]
        while queue:
            v=queue.pop()
            for u in nbr[v]:
                nbr[u].remove(v)
                if len(nbr[u])==1:queue.append(u)
            nbr[v].clear()
        if any(nbr.values()):return False
    return True

def graph(edges):
    return {tuple(sorted((a,b))):c for a,b,c in edges}

def good(G,k):return verify(set(G),list(G.items()),k)
def degree(G):return max(Counter(v for e in G for v in e).values(),default=0)

square=[(0,1),(1,2),(2,3),(0,3)]
ok=list(zip(square,[0,1,2,1]))
assert verify(square,ok,3)
assert not verify(square,ok[:-1],3)
assert not verify(square,ok+[ok[0]],3)
assert not verify(square,ok,2)
assert not verify(square,list(zip(square,[0,1,0,1])),3)
assert not verify(square,list(zip(square,[0,0,1,2])),3)
assert good({},0) and degree({})==0
assert good(graph([(1,2,0),(3,4,0)]),1)

def paired(r):
    # Block with opposite endpoints at the two roots, one length-four path per colour pair.
    d=r-1
    fresh=iter(range(100,10000))
    E=[]
    for u in range(0,r-1,2):
        for i in range(d):
            E.append((u,10*u+i+10,i))
            E.append((u+1,10*u+i+20,i+d))
        for i,j in product(range(d),repeat=2):
            m=next(fresh)
            E.extend(((10*u+i+10,m,d+j),(m,10*u+j+20,i)))
    if r%2:E.extend((r-1,next(fresh),i) for i in range(d))
    return graph(E)

def fill(G,r,k):
    # Backtrack over all possible distinct spoke colours, checking the graph itself after each step.
    # In a valid old colouring, every new forbidden cycle must run through the new vertex.
    rows=[{c for e,c in G.items() if i in e} for i in range(r)]
    compat={}
    for i,j in combinations(range(r),2):
        for a,b in product(set(range(k))-rows[i],set(range(k))-rows[j]):
            if a!=b:compat[i,a,j,b]=good(G|{(-1,i):a,(-1,j):b},k)
    def dfs(A):
        j=len(A)
        if j==r:return A
        for b in set(range(k))-rows[j]-set(A):
            if all(compat[i,a,j,b] for i,a in enumerate(A)):
                out=dfs(A+[b])
                if out is not None:return out
        return None
    sol=dfs([])
    if sol is not None:assert good(G|{(-1,i):c for i,c in enumerate(sol)},k)
    return sol
def energy(G,r):
    return sum(n*n for n in Counter(c for i in range(r) for e,c in G.items() if i in e).values())

for r,k in [(5,9),(6,12)]:
    # Dense positives and negatives at the degree cap. Restrict a cyclic order-seven Latin square.
    K=lambda m:graph((i,r+j,(i+j)%m) for i,j in product(range(r),repeat=2))
    assert degree(K(7))==r and good(K(7),k) and not good(K(r),k)
    G=paired(r)
    assert degree(G)==r==degree(G|{(-1,i):0 for i in range(r)}) and good(G,k)
    assert fill(G,r,k) is None
    extra=fill(G,r,k+1)
    assert extra is not None
    d=r-1
    H=G|{(0,10):2*d}
    assert good(H,k) and energy(H,r)<energy(G,r)
    fixed=fill(H,r,k)
    assert fixed is not None
    assert not good(G|{(-1,i):c for i,c in enumerate(fixed)},k)
    print('r, k, one extra, exchange, energies',r,k,extra,fixed,energy(G,r),energy(H,r))

def kls(r):return ceil(Fraction(3142,1000)*(r-1))+1
assert [kls(x) for x in (5,6)]==[14,17]
assert all(kls(x)==(3142*(x-1)+999)//1000+1 for x in (5,6))
assert [kls(x) for x in (5,6)]!=[13,16]
assert [2*x-1 for x in (5,6)]==[9,11] and [2*x-1 for x in (5,6)]!=[9,12]
assert [x+2 for x in (5,6)]==[7,8] and [x+2 for x in (5,6)]!=[9,12]
assert [ceil(Fraction(x+1,2)*x)+1 for x in (5,6)]==[16,22]
assert [x*(x+1)//2+1 for x in (5,6)]!=[9,12]
assert [4*(x-1) for x in (5,6)]==[16,20] and [4*(x-1) for x in (5,6)]!=[9,12]
assert [ceil(Fraction(3048,1000)*(x-1))+1 for x in (5,6)]==[14,17]
assert [ceil(Fraction(3048,1000)*(x-1))+1 for x in (5,6)]!=[9,12]
print('graph and arithmetic controls passed')
