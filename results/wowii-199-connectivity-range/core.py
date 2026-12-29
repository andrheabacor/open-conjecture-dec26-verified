"""Independent helpers, written from the definitions. Graph = list of int bitmasks."""
import random
from functools import lru_cache
def bits(x):
    while x:
        b=x&-x; yield b.bit_length()-1; x^=b
def comp(A,S):
    """is the graph induced on bitmask S connected (nonempty)?"""
    if not S: return False
    r=S&-S; f=r
    while f:
        n=0
        for v in bits(f): n|=A[v]
        f=n&S&~r; r|=f
    return r==S
def kappa_def(A):
    """vertex connectivity straight from the definition used in the Lean file"""
    from itertools import combinations
    n=len(A); full=(1<<n)-1
    if n<=1: return 0
    for k in range(n):
        if k==n-1: return k
        for c in combinations(range(n),k):
            S=full
            for v in c: S&=~(1<<v)
            if not comp(A,S): return k
def tree_def(A):
    """largest induced tree by brute force over all subsets"""
    n=len(A); best=0
    for S in range(1,1<<n):
        s=bin(S).count('1')
        if s<=best: continue
        e=sum(bin(A[v]&S).count('1') for v in bits(S))//2
        if e==s-1 and comp(A,S): best=s
    return best
def hampath_dp(A):
    n=len(A); full=(1<<n)-1
    R=[0]*(1<<n)
    for v in range(n): R[1<<v]=1<<v
    for S in range(1,1<<n):
        for v in bits(R[S]):
            for w in bits(A[v]&~S): R[S|1<<w]|=1<<w
    return R[full]!=0
def mis(A,S):
    """independence number of the induced graph on S"""
    if not S: return 0
    # degree <=1 vertices can be taken; else branch on max degree
    best=None;bd=-1
    for v in bits(S):
        d=bin(A[v]&S).count('1')
        if d<=1: return 1+mis(A,S&~A[v]&~(1<<v))
        if d>bd: bd=d;best=v
    v=best
    return max(1+mis(A,S&~A[v]&~(1<<v)),mis(A,S&~(1<<v)))
def star(A): return max(mis(A,a) for a in A)
def kconn(A,k):
    """k-connected? unit vertex-capacity flows between all needed pairs (Even's scheme), own code"""
    n=len(A)
    if n<=k: return False
    def flow(s,t,need):
        # vertex-disjoint s-t paths, s,t nonadjacent; augmenting on split graph
        nxt={};prv={}   # path successor / predecessor of internal vertices
        starts=set();cnt=0
        while cnt<need:
            # BFS states (v,side): side 0 = 'in', 1 = 'out'
            par={(s,1):None};q=[(s,1)];end=None
            while q and end is None:
                nq=[]
                for st in q:
                    v,side=st
                    if side==1:
                        for w in bits(A[v]):
                            if w==s: continue
                            if v==s and w in starts: continue
                            if v!=s and nxt.get(v)==w: continue
                            if w==t: par[(t,0)]=st;end=1;break
                            if (w,0) not in par: par[(w,0)]=st;nq.append((w,0))
                        if end: break
                        if v!=s and v in nxt and (v,0) not in par: par[(v,0)]=st;nq.append((v,0))
                    else:
                        if v in nxt:   # used: may only go back along the path edge
                            p=prv[v]
                            if p!=s and (p,1) not in par: par[(p,1)]=st;nq.append((p,1))
                        elif (v,1) not in par: par[(v,1)]=st;nq.append((v,1))
                q=nq
            if end is None: return cnt
            # rebuild edge set
            E=set((s,w) for w in starts)|set((v,w) for v,w in nxt.items())
            st=(t,0)
            while par[st] is not None:
                p=par[st]
                if p[1]==1 and st[1]==0 and p[0]!=st[0]: E.add((p[0],st[0]))
                elif p[1]==0 and st[1]==1 and p[0]!=st[0]: E.discard((st[0],p[0]))
                st=p
            starts={w for v,w in E if v==s}; nxt={v:w for v,w in E if v!=s}; prv={w:v for v,w in E if w!=t}
            cnt+=1
        return cnt
    for i in range(k):
        for j in range(n):
            if j!=i and not A[i]>>j&1 and flow(i,j,k)<k: return False
    return True   # any separator of size <k misses one of the first k vertices
def hampath_find(A,rng,tries=400):
    n=len(A)
    for _ in range(tries):
        p=[rng.randrange(n)];used=1<<p[0]
        for step in range(60*n):
            c=[w for w in bits(A[p[-1]]&~used)]
            if c:
                w=min(c,key=lambda x:(bin(A[x]&~used).count('1'),rng.random())) if rng.random()<.7 else rng.choice(c)
                p.append(w);used|=1<<w
                if len(p)==n: return p
            else:
                if rng.random()<.3: p.reverse(); 
                piv=[i for i in range(len(p)-2) if A[p[-1]]>>p[i]&1]
                if piv:
                    i=rng.choice(piv); p[i+1:]=p[i+1:][::-1]
    return None
def okpath(A,p): return len(set(p))==len(A)==len(p) and all(A[a]>>b&1 for a,b in zip(p,p[1:]))
def mk(n,E):
    A=[0]*n
    for a,b in E: A[a]|=1<<b;A[b]|=1<<a
    return A
