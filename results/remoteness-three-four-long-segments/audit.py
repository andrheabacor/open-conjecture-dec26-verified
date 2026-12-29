from itertools import permutations,combinations
from collections import Counter
from random import Random
from functools import lru_cache
T=Counter()
def spine(connectors,groups):
    E=[(i,i+1,w) for i,w in enumerate(connectors)]
    n=len(groups)
    for i,G in enumerate(groups):
        for w in G:
            E.append((i,n,w));n+=1
    return E
def measure(E,full=False):
    # Expand each segment, then do unit-edge BFS. Cross-check by the edge reroot identity.
    n=sum(w for _,_,w in E)+1
    g=[[] for _ in range(n)]
    label=len(E)+1
    for x,y,w in E:
        for j in range(w):
            z=y if j+1==w else label
            label+=z!=y
            g[x].append(z);g[z].append(x);x=z
    assert label==n and all(len(v)!=2 for v in g[:len(E)+1])
    order=[0];parent=[-1]*n;dist=[0]*n
    for i in order:
        for u in g[i]:
            if u!=parent[i]:
                order.append(u);parent[u]=i;dist[u]=dist[i]+1
    assert len(order)==n
    sizes=[1]*n;cost=[sum(dist)]*n
    for i in order[:0:-1]:sizes[parent[i]]+=sizes[i]
    for i in order[1:]:cost[i]=cost[parent[i]]+n-2*sizes[i]
    leaves=[x for x in order if len(g[x])==1]
    assert max(cost[i] for i in leaves)==max(cost)
    for r in (order if full else leaves):
        q=[r];d=[-1]*n;d[r]=0
        for x in q:
            for y in g[x]:
                if d[y]<0:d[y]=d[x]+1;q.append(y)
        assert sum(d)==cost[r]
    return cost
def controls(E,sign):
    D=sorted(w for _,_,w in E)
    Q=sum(w*(w+1)//2 for w in D);N=sum(D)
    f=lambda x:x*(N-x)
    def check(F,es):
        value=max(measure(es))
        assert value==F+Q
        return value
    best=check(f(max(D)),spine([], [D]))
    for p,w in enumerate(D):
        R=D[:p]+D[p+1:]
        for t in range(2,len(R)-1):
            for I in combinations(range(len(R)),t):
                if 0 not in I:continue
                A=[u for i,u in enumerate(R) if i in I];B=[u for i,u in enumerate(R) if i not in I]
                best=min(best,check(max(f(max(A))+w*sum(B),f(max(B))+w*sum(A)),spine([w],[A,B])))
    orig=max(measure(E,True))
    assert sign*(orig-best)>0
    print('control',D,'optimum <=2',best,'given three',orig,flush=True)
    return best,orig
def trial(E,verbose=False):
    D=sorted(w for _,_,w in E);h,L=D[0],D[-1];N=sum(D);Q=sum(w*(w+1)//2 for w in D)
    m=sum(w>h for w in D);assert m in (3,4)
    f=lambda a:a*(N-a)
    costs=measure(E)
    g=[{} for _ in range(len(E)+1)]
    for a,b,w in E:g[a][b]=g[b][a]=w
    assert sum(len(z)>2 for z in g)>=3
    T[m,'tree']+=1
    for x,y,W in E:
        if W!=L:continue
        if min(len(g[x]),len(g[y]))==1:
            r=x if len(g[x])==1 else y
            assert costs[r]>f(L)+Q
            T[m,'pendant']+=1;continue
        def side(root,other):
            cuts={}
            def rec(u,v,anc):
                d=sum(rec(v,z,anc+[v]) for z in g[v] if z!=u)
                cuts[v]=(g[v][u],d,anc+[v])
                return g[v][u]+d
            M=sum(rec(root,z,[]) for z in g[root] if z!=other)
            mark=max(cuts,key=lambda v:(cuts[v][0],cuts[v][1]==0))
            a,da,_=cuts[mark]
            leaf=next(v for v,(w,d,path) in cuts.items() if d==0 and mark in path)
            path=cuts[leaf][2]
            R=sorted((w for v,(w,d,_) in cuts.items() if v!=mark),reverse=True)
            b=R[0];e=R[1] if len(R)>1 and R[1]>h else 0
            assert (m==4 or not e) and (not e or h<e<=b)
            k=len(R)-1-bool(e)
            assert M==a+b+e+k*h and R==[b]+([e] if e else [])+[h]*k
            assert h<=b<=a<=L and 0<=da<=M-a
            table=[(w,d,v in path) for v,(w,d,_) in cuts.items() if v!=mark]
            def valid(A):
                return (da==0 and all(not hit for w,d,hit in A)) or (a>h and any(hit and not d for w,d,hit in A))
            def scores(A):
                return a*(N-a-da)+sum(w*(N-w-d if hit else d) for w,d,hit in A),a*da+sum(w*d for w,d,hit in A)
            raw=scores(table)
            if not valid(table):
                assert not da and len(path)>1
                T[m,'bad raw path']+=1
                old=table
                table=[(w,min(d,N-w-d) if hit else d,False) for w,d,hit in table]
                if verbose:print('repair',E,'mark',a,'old',old,'new',table,flush=True)
            assert valid(table) and all(h<=w<=L and 0<=d<=N-w for w,d,_ in table)
            rep=scores(table)
            assert rep[0]<=raw[0] and rep[1]<=raw[1]
            if rep!=raw:T[m,'strict decrease']+=1
            return [a]+R,M,leaf,raw,rep,k
        I=side(x,y);J=side(y,x)
        assert I[1]+J[1]+L==N and I[4][1]+J[4][1]>0
        choices=[('star',D,[],f(L))]
        assert I[0][1]==h or J[0][1]==h
        C=0
        for U,V in ((I,J),(J,I)):
            S,M,leaf,raw,rep,k=U;B=V[0]
            assert raw[0]+L*V[1]+V[3][1]+Q==costs[leaf]
            C=max(C,rep[0]+L*V[1]+V[4][1])
            if m==3:assert S[0]==h or B[1]==h
            def add(kind,A,B):
                assert min(len(A),len(B))>=2 and sorted(A+B+[L])==D
                choices.append((kind,A,B,max(f(max(A))+L*sum(B),f(max(B))+L*sum(A))))
            add('flat',S,B)
            if B[1]==h:
                for r in range(1,V[-1]+1):add('shift',S+[h]*r,B[:-r])
            if m==4 and S[1]==h:
                for r in range(2,k+2):add('group',[h]*r,B+S[:-r])
        assert C+Q<=max(costs)
        viable=[z for z in choices if z[-1]<C];assert viable
        kind,A,B,val=min(viable,key=lambda z:['star','flat','shift','group'].index(z[0]))
        T[m,kind]+=1
        F=spine([L],[A,B]) if B else spine([],[A])
        assert max(measure(F))==Q+val<C+Q
for a in (1,2):
    E=spine([5,1],[[3,1],[a],[4,1]])
    controls(E,1);trial(E,True)
assert controls(spine([336,193],[[10,10],[27],[1,1,1]]),-1)==(157046,157045)
for m in (3,4):
    for P in permutations(range(7),m):
        weights=[1]*7
        for i,p in enumerate(P):weights[p]=i+2
        trial(spine(weights[:2],[weights[2:4],weights[4:5],weights[5:]]))
    rng=Random(130+m)
    for rep in range(500):
        h=rng.randint(1,3);q=rng.randint(3,6)
        groups=[[h]*rng.randint(2,6) for _ in range(q)]
        c=[h]*(q-1)
        slots=[(c,i) for i in range(len(c))]+[(G,i) for G in groups for i in range(len(G))]
        for A,i in rng.sample(slots,m): A[i]=rng.randint(h+1,h+5)
        trial(spine(c,groups))
    assert T[m,'bad raw path']>0 and T[m,'strict decrease']>0
print(T,flush=True)

# Force the two largest lengths onto internal edges. Take an opposite
# bouquet with one or two long pendants, varying its spare unit lengths.
for m in (3,4):
    rng=Random(2718+m)
    seen=set()
    needed={'shift'} if m==3 else {'group','shift'}
    for rep in range(3500):
        L,p,q,r=sorted([rng.randint(2,60) for i in range(4)],reverse=True)
        left=[q]+[1]*rng.randint(2,11)
        middle=[1]*rng.randint(1,6)
        right=[1]*rng.randint(3,16)
        if m==4:
            (left if rep%2 else middle).append(r)
        if m==4 and rep==0:
            L,p,left,middle,right=44,25,[2]+[1]*9,[2]+[1]*4,[1]*9
        E=spine([L,p],[left,middle,right])
        old=T.copy()
        trial(E)
        for kind in needed-seen:
            if T[m,kind]>old[m,kind]:
                print(m,kind,'witness',L,p,left,middle,right,flush=True)
                seen.add(kind)
        if seen==needed:break
    print('targeted',m,seen,flush=True)
    assert seen==needed
print(T,flush=True)
