"""Checks for PmP04bFix.lean. Usage: python check_graphs.py PmP04bFix.lean
The port table `inn` is read from the Lean file; everything else is written again in Python.
Parts: the graphs, the connectivity test and its controls, the two finite steps, the arithmetic."""
import random,itertools,sys
from collections import deque
random.seed(11)
# Lean: inn / Dang read off below, table filled from file text
import re
src=open(sys.argv[1],encoding='utf8').read()
m=re.search(r'def inn .*?:=\s*(.*?)\n\n',src,re.S).group(1); print('inn table:',m)
nums=[tuple(map(int,x)) for x in re.findall(r'\((\d), (\d)\)',m)]; assert len(nums)==27,len(nums)
inn={(v,q):nums[3*v+q] for v in range(9) for q in range(3)}
D={(4,2),(6,2),(7,2)}
for p in inn:
    if p not in D: assert inn[inn[p]]==p and inn[p][0]!=p[0] and inn[p] not in D
# identify with Petersen: add vertex 9 to the dangling ports, check 3-regular girth 5 on 10 vertices (unique = Petersen)
def petadj():
    a={v:set() for v in range(10)}
    for (v,q),(w,r) in inn.items():
        if (v,q) not in D: a[v].add(w)
    for v,_ in D: a[v].add(9);a[9].add(v)
    return a
def girth(a):
    b=99
    for r in a:
        d={r:0};par={r:None};Q=deque([r])
        while Q:
            u=Q.popleft()
            for w in a[u]:
                if w not in d: d[w]=d[u]+1;par[w]=u;Q.append(w)
                elif par[u]!=w: b=min(b,d[u]+d[w]+1)
    return b
A=petadj(); assert all(len(A[v])==3 for v in A) and girth(A)==5; print('skeleton copy + vertex: cubic, 10 vertices, girth 5 -> Petersen')
K=92
def mate(i,v,q):
    if (v,q)==(4,2): return ((i+1)%K,6,2)
    if (v,q)==(6,2): return ((i-1)%K,4,2)
    if (v,q)==(7,2): return ((i+46)%K,7,2)
    w,r=inn[v,q]; return (i,w,r)
def bmate(i,v,w,q):
    if w==3: return (i,v,q,0)
    if w==4: return (i,v,q,1)
    if q==2:
        a,b,r=mate(i,v,w); return (a,b,r,2)
    return (i,v,3 if q==0 else 4,w)
def lad(tag,r):
    E=[((tag,j,0),(tag,j,1)) for j in range(r)]
    for j in range(r):
        for b in (0,1): E.append(((tag,j-1,b) if j else (tag,'o'),(tag,j,b)))
    return E,[(tag,'o'),(tag,r-1,0),(tag,r-1,1)]
def build(s):
    E=[]
    for i in range(K):
        for v in range(9):
            for w in range(5):
                c=(i,v,w); x=s-46 if v==0 and w==0 and i<45 else 0
                for q in range(3):
                    m=bmate(i,v,w,q); assert bmate(*m)==(i,v,w,q) and m[:3]!=c
                    if (c,q)<(m[:3],m[3]): E.append((('p',c,q),('p',m[:3],m[3])))
                for b in (0,1):
                    h=s-4-(x if b else 0); r=max(h//3,1); L,at=lad((c,b),r); assert len(L)==h; E+=L
                    for q in range(3): E.append((('p',c,q),at[q]))
    return E
def info(E,force3=True):
    ids={};G=[]
    es=set()
    for a,b in E:
        a=ids.setdefault(a,len(ids));b=ids.setdefault(b,len(ids))
        if a==b or (min(a,b),max(a,b)) in es: return 'not simple'
        es.add((min(a,b),max(a,b)));G.append((a,b))
    n=len(ids);adj=[[] for _ in range(n)]
    for i,(a,b) in enumerate(G): adj[a].append((b,i));adj[b].append((a,i))
    if force3 and any(len(x)!=3 for x in adj): return 'not cubic'
    # 3-edge-connected: spanning tree, random 96-bit label for chords, tree edge = xor of covering chords; cut of size 1/2 <=> label 0 / equal labels
    par=[-2]*n;pe=[-1]*n;par[0]=-1;o=[0]
    for u in o:
        for w,i in adj[u]:
            if par[w]==-2: par[w]=u;pe[w]=i;o.append(w)
    if len(o)<n: return 'disconnected'
    t=set(pe);lab=[0]*len(G);acc=[0]*n
    for i,(a,b) in enumerate(G):
        if i not in t: r=random.getrandbits(96);lab[i]=r;acc[a]^=r;acc[b]^=r
    for u in reversed(o[1:]): lab[pe[u]]=acc[u];acc[par[u]]^=acc[u]
    if 0 in lab: return 'bridge'
    if len(set(lab))<len(lab): return '2-cut'
    return 'ok'
for s in (46,49,52,55,58,61,67,82):
    E=build(s);r=info(E);print(s,len(E),len(E)==8235*s,r,flush=True);assert r=='ok' and len(E)==8235*s
E=build(46)
# controls
i=E.index(next(e for e in E if e[0][0]=='p' and e[1][0]=='p')); assert info(E[:i]+E[i+1:],False) =='2-cut'
print('control, one skeleton edge deleted: 2-cut reported')
# second control: compare with deleting all pairs of edges on small random cubic graphs
def br(E):  # brute: delete all pairs
    V={v for e in E for v in e}
    def con(F):
        a={v:[] for v in V}
        for x,y in F:a[x].append(y);a[y].append(x)
        seen={next(iter(V))};st=list(seen)
        while st:
            for w in a[st.pop()]:
                if w not in seen: seen.add(w);st.append(w)
        return len(seen)==len(V)
    return all(con([e for k,e in enumerate(E) if k not in d]) for d in itertools.combinations(range(len(E)),2))
yes=no=0
while yes<60 or no<60:
    n=random.choice((6,8,10)); st=[v for v in range(n) for _ in range(3)];random.shuffle(st)
    F=[tuple(sorted(st[2*k:2*k+2])) for k in range(3*n//2)]
    r=info(F)
    if r in('not simple','not cubic'):continue
    b=br(F);assert (r=='ok')==b;yes+=b;no+=not b
print('connectivity test vs deleting all pairs:',yes,'yes',no,'no')
# K23 step
def k23(ok):
    out=set()
    for m in range(512):
        I=[[m>>(3*h+j)&1 for j in range(3)] for h in range(2)];o=[m>>(6+j)&1 for j in range(3)]
        dg=[sum(I[0]),sum(I[1])]+[I[0][j]+I[1][j]+o[j] for j in range(3)]
        if all(d in ok for d in dg): out.add(sum(o))
    return out
print('K23, all degrees 0/2: outer edges',k23({0,2}),' control, degrees 0..3 allowed:',k23({0,1,2,3})); assert k23({0,2})=={0,2} and k23({0,1,2,3})=={0,1,2,3}
# Petersen step: every F with degree 2 at 0..8 has a component inside the copy, not leaving
def comps(A):
    Ed=[(a,b) for a in A for b in A[a] if a<b];sz=[];bad=0
    for m in range(1<<len(Ed)):
        F=[e for k,e in enumerate(Ed) if m>>k&1];d=[0]*10
        for a,b in F:d[a]+=1;d[b]+=1
        if any(d[v]!=2 for v in range(9)):continue
        P={v:{v} for v in range(10)}
        for a,b in F:
            if P[a] is not P[b]:
                u=P[a]|P[b]
                for v in u:P[v]=u
        c={frozenset(P[v]) for v in range(9) if 9 not in P[v]}
        if c: sz+=[len(x) for x in c]
        else: bad+=1
    return bad,sorted(set(sz))
print('Petersen: (no closed set, sizes)',comps(A));assert comps(A)==(0,[5,9])
# degree of 9 may be 0,2 (or other parity) all covered. control: Petersen replaced by Hamiltonian cubic graph
H={v:{(v+1)%10,(v-1)%10,(v+5)%10} for v in range(10)};print('control Hamiltonian:',comps(H));assert comps(H)[0]>0
# arithmetic, all s = 1 mod 3
def closed_ok(s):
    for n in (1,5,9):
        for x in (0,s-46):
            for t in range(6*n,9*n+1):
                if (n*5*(2*s-2)-x+t)%s==0:return False
    return True
def total(s): # edges: sum side + skeleton edges
    return 4140*(2*s-2)-45*(s-46)+4140*3//2
for s in range(46,5001,3): assert closed_ok(s) and total(s)==8235*s and s-4>=3 and (s-4)%3==0 and (s-4-(s-46))==42
assert 4*4140-2*8235==90<92
low=[s for s in range(7,46,3) if closed_ok(s)];assert low==[]
print('arithmetic holds for all s = 1 mod 3 from 46 to 4999; s = 1 mod 3 from 7 to 43 that pass:',low)
