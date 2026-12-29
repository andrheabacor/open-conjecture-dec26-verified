"""Independent checks for doubled incidence graphs. Standard library only."""
from itertools import product, combinations
from collections import Counter
from functools import lru_cache
from math import factorial, comb
from random import Random

def edge(a,b):
    return min(a,b),max(a,b)

def incidence(m,P,sets):
    # Deliberately number the links BEFORE the twins in this graph representation.
    vertices = list(range(m+len(P)+2*len(sets)))
    edges = {edge(m+i,p) for i,j in enumerate(P) for p in {i,j}}
    for i,s in enumerate(sets):
        for p in s:
            for u in range(m+len(P)+2*i,m+len(P)+2*i+2):
                edges.add(edge(p,u))
    return vertices,edges

def valid(paths,E,budget):
    return (paths is not None and len(paths)<=budget
        and all(len(p)==len(set(p)) and len(p)>1 for p in paths)
        and Counter(edge(a,b) for p in paths for a,b in zip(p,p[1:]))==Counter(E))

def exact(V,E,limit):
    # Enumerate all simple paths, then find a disjoint exact cover of the edge set.
    adj=[[] for v in V]
    for i,(u,v) in enumerate(sorted(E)):
        adj[u].append((v,1<<i))
        adj[v].append((u,1<<i))
    candidates={}
    def extend(p,mask):
        if p[-1]>p[0]: candidates[mask]=p
        for v,bit in adj[p[-1]]:
            if v not in p: extend(p+(v,),mask|bit)
    for v in V: extend((v,),0)
    choices=[[] for _ in E]
    for mask in sorted(candidates,key=int.bit_count,reverse=True):
        for i,ls in enumerate(choices):
            if mask>>i&1: ls.append(mask)
    @lru_cache(None)
    def cover(left,k):
        if left==0: return ()
        if k==0: return None
        if k==1: return (candidates[left],) if left in candidates else None
        i=min((i for i in range(len(choices)) if left>>i&1),key=lambda i:len(choices[i]))
        for mask in choices[i]:
            if mask & left == mask:
                rest=cover(left^mask,k-1)
                if rest is not None: return (candidates[mask],)+rest
        return None
    return cover((1<<len(E))-1,limit)

def forest(m,P,sets):
    n=len(P)
    return (n<=m and all(i<=j<m for i,j in enumerate(P)) and
        all(s<=set(range(m)) and len(s & set(range(n,m)))<=1 for s in sets))

def slots(bits,b):
    return (b in (0,1) and (b==1 or not bits or not bits[0]) and
        all(sum(bits[i:i+2])<=1 for i in range(1-b,len(bits),2)))

def construct(m,P,sets,marked):
    # Build a directed graph, check local slots, then splice by matching
    # outgoing arcs to earlier unused incoming arcs at each vertex.
    V,E=incidence(m,P,sets)
    n=len(P)
    assert set(marked)<=set(range(n,m)) and len(marked)*2>=m-n
    assert all(i<=p<m for i,p in enumerate(P))
    rank=list(range(m))+list(range(m+2*len(sets),len(V)))+list(range(m,m+2*len(sets)))
    arcs=[]
    charged=set(range(m))-set(marked)
    for i,j in enumerate(P):
        arcs.append((i,m+i))
        if i!=j: arcs.append((m+i,j))
    for t,s in enumerate(sets):
        S=sorted(s)
        phases={i%2 for i,a in enumerate(S) if a in marked}
        assert len(phases)<=1
        phase=next(iter(phases),t%2)
        first=m+n+2*t
        if S: charged.add(first+phase)
        for i,a in enumerate(S):
            bit=(i+phase)%2
            arcs.extend([(first+bit,a),(a,first+1-bit)])
    assert len(charged)<=len(V)//2
    if set(marked)==set(range(n,m)): assert len(charged)<=n+len(sets)
    assert Counter(edge(*a) for a in arcs)==Counter(E)
    next_arc={}
    inc=[[] for _ in V]
    for a,b in arcs:
        inc[a].append((rank[b],True,(a,b)))
        inc[b].append((rank[a],False,(a,b)))
    for v in V:
        row=sorted(inc[v])
        assert slots([d for _,d,_ in row],int(v in charged))
        pending=[]
        for _,out,e in row:
            if not out: pending.append(e)
            elif pending: next_arc[pending.pop()]=e
    paths=[]
    for a,b in set(arcs)-set(next_arc.values()):
        path=[a,b]
        while (a,b) in next_arc:
            a,b=next_arc[a,b]
            assert b not in path
            path.append(b)
        paths.append(path)
    assert valid(paths,E,len(charged))

def altwindow(rows):
    cells=[(i,j) for i,row in enumerate(rows) for j,x in enumerate(row) if x=='1']
    lines=[[c for c in cells if c[d]==x] for d in (0,1) for x in sorted({c[d] for c in cells})]
    for values in product((0,1),repeat=len(cells)):
        signs=dict(zip(cells,values))
        if all(all(signs[a]!=signs[b] for a,b in zip(line,line[1:])) for line in lines):return True
    return False

def controls():
    V,E=incidence(2,(),[{0,1}])
    assert not forest(2,(),[{0,1}]) and exact(V,E,1) is None
    cover=exact(V,E,2)
    assert valid(cover,E,2) and not valid(cover,E,1)
    assert not valid(cover[:1],E,2) and not valid(cover+cover,E,4)
    assert not valid([[0,2,1,3,0]],E,1)
    assert forest(2,[1],[{0,1}]) and not forest(2,[1,0],[{0,1}])
    assert exact([0,1,2],{(0,1),(0,2),(1,2)},1) is None
    assert slots([1,0,0,1],1) and not slots([1,1],1) and not slots([1],0)
    assert altwindow(['111','111']) and not altwindow(['101','111'])
    # Check the parity-completion and forbidden pattern probabilities by enumeration.
    for m in range(4,9):
        even=[v for v in product((0,1),repeat=m) if sum(v)%2==0]
        q=3*((m-1)//3)
        freq=Counter(v[:q] for v in even)
        assert len(freq)==2**q and set(freq.values())=={2**(m-q-1)}
        assert 64*sum(x[:3]==(1,0,1) and y[:3]==(1,1,1) for x in even for y in even)==len(even)**2
    print('Controls passed, including C4 with the root condition dropped and sign-window parity.')

def small():
    cases=expected=trees=0
    for m in range(4):
        for n in range(m+1):
            subsets=[set(c) for j in range(m+1) for c in combinations(range(m),j)]
            for k in range(3):
                expected+=factorial(m)//factorial(m-n)*((1+m-n)*2**n)**k
                for P in product(*(range(i,m) for i in range(n))):
                    for sets in product(subsets,repeat=k):
                        if not forest(m,P,sets):continue
                        V,E=incidence(m,P,sets)
                        assert n+k<=len(V)//2
                        witness=exact(V,E,n+k)
                        assert valid(witness,E,n+k),(m,P,sets)
                        construct(m,P,sets,set(range(n,m)))
                        cases+=1
                        trees+=int(n+1==m and all(i<j for i,j in enumerate(P)))
    assert cases==expected
    assert trees==sum(factorial(m-1)*sum(2**(m*k) for k in range(3)) for m in range(1,4))
    print('Exact covers and slot constructions:',cases,'including strict trees:',trees)

def sample():
    rng=Random(3012)
    for j in range(500):
        m=rng.randint(2,35)
        n=m-1 if j%2==0 else rng.randrange(m+1)
        P=[rng.randrange(i+int(j%2==0),m) for i in range(n)]
        marks=set(rng.sample(range(n,m),(m-n+1)//2))
        sets=[]
        for t in range(rng.randrange(28)):
            S=set()
            phase=rng.randrange(2)
            for i in range(m):
                if (i not in marks or len(S)%2==phase) and rng.randrange(2): S.add(i)
            sets.append(S)
        construct(m,P,sets,marks)
    print('500 seeded slot and decomposition checks passed.')
if __name__=='__main__':
    controls()
    small()
    sample()
