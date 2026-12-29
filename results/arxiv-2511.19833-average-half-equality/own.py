# Auditor's check from the definitions. Vectorised; no code shared with the author.
import numpy as np, itertools, random, sys
def excess_all(n, cols):
    # cols[v]: array of out-masks. returns excess, member count
    e=np.zeros(len(cols[0]),dtype=np.int64); c=e.copy()
    for S in range(1<<n):
        ok=np.ones(len(cols[0]),bool)
        for v in range(n):
            if S>>v&1: ok&=(cols[v]&S)!=0
        e+=ok*(2*S.bit_count()-n); c+=ok
    return e,c
def cycles(N):  # disjoint union of directed cycles: follow arcs literally
    n=len(N); seen=set()
    for s in range(n):
        if s in seen: continue
        x=s
        while True:
            if N[x].bit_count()!=1: return False
            if x in seen: return False
            seen.add(x); x=N[x].bit_length()-1
            if x==s: break
    return True
def weak(N):
    n=len(N); p=list(range(n))
    def f(a):
        while p[a]!=a: a=p[a]
        return a
    for v in range(n):
        for u in range(n):
            if N[v]>>u&1: p[f(u)]=f(v)
    return len({f(a) for a in range(n)})==1
def run(n,rows,tag):
    rows=np.array(rows,dtype=np.int64); e,c=excess_all(n,rows.T)
    st=dict(total=len(rows),neg=int((e<0).sum()),eqmis=0,conn=0,gapfail=0,tight=0,strict_fail=0)
    for N,x in zip(rows.tolist(),e.tolist()):
        if x==0 or x<n:   # only these can violate or attain
            cy=cycles(N); st['eqmis']+=(x==0)!=cy
            if not cy and weak(N):
                st['gapfail']+=x<n-2; st['tight']+=x==n-2; st['strict_fail']+=x<n-1
    # permutations must have excess 0 (other direction), all of them
    for N in itertools.permutations(range(n)):
        if all(N[i]!=i for i in range(n)):
            ee,_=excess_all(n,[np.array([1<<N[i]]) for i in range(n)]); assert ee[0]==0
    print(tag,n,st,flush=True)
for n in (2,3,4,5):
    ch=[[m for m in range(1,1<<n) if not m>>v&1] for v in range(n)]
    run(n,list(itertools.product(*ch)),"ALL digraphs")
for n in (6,7):
    run(n,list(itertools.product(*[[1<<u for u in range(n) if u!=v] for v in range(n)])),"ALL functional")
random.seed(29)
for n,k in ((6,40000),(7,20000),(8,8000),(9,3000)):
    R=[]
    for _ in range(k):
        q=random.choice([0,.05,.1,.2]);r=[]
        for v in range(n):
            m=1<<random.choice([u for u in range(n) if u!=v])
            for u in range(n):
                if u!=v and random.random()<q: m|=1<<u
            r.append(m)
        R.append(r)
    run(n,R,"random sparse")
for n in range(3,14):
    e,_=excess_all(n,[np.array([m]) for m in [2]+[1<<(i-1) for i in range(1,n)]]); assert e[0]==n-2
print("tail family: excess = n-2 for n=3..13")
# controls
e,_=excess_all(2,[np.array([1]),np.array([1])]); print("loop control excess",e[0],"cycles?",cycles([1,1]))
N=[2,1,2]+[1<<(3+(i+1)%4) for i in range(4)]; e,_=excess_all(7,[np.array([m]) for m in N]); print("disconnected control excess",e[0],"< n-2 = 5, weak:",weak(N))
N=[2,4,1,3]; e,_=excess_all(4,[np.array([m]) for m in N]); print("planted non-cycle excess",e[0],"cycles?",cycles(N))
# undirected graphs, n<=6
for n in range(2,7):
    P=list(itertools.combinations(range(n),2)); R=[]
    for m in range(1,1<<len(P)):
        r=[0]*n
        for i,(a,b) in enumerate(P):
            if m>>i&1: r[a]|=1<<b; r[b]|=1<<a
        if 0 not in r: R.append(r)
    A=np.array(R,dtype=np.int64); e,_=excess_all(n,A.T)
    mis=sum((x==0)!=all(v.bit_count()==1 for v in r) for r,x in zip(R,e.tolist()))
    g=min([x for r,x in zip(R,e.tolist()) if weak(r) and n>=3],default=None)
    print("graphs",n,len(R),"matching mismatches",mis,"min connected excess",g)
