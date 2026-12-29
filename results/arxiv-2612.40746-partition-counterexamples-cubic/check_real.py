"""Independent check of the new cubic graphs (s = 1 mod 3), written from the description of the construction.
Every graph is split along its 3-edge cuts: a 3-edge cut with both contracted graphs 3-edge-connected gives a
3-edge-connected graph. The pieces are tested by deleting edges, without random labels."""
import itertools,sys
def bridges(n,E):
    adj=[[] for _ in range(n)]
    for i,(a,b) in enumerate(E): adj[a].append((b,i));adj[b].append((a,i))
    num=[-1]*n;low=[0]*n;num[0]=0;c=1;br=0;st=[(0,-1,iter(adj[0]))]
    while st:
        u,pe,it=st[-1];go=False
        for w,i in it:
            if i==pe: continue
            if num[w]<0:
                num[w]=low[w]=c;c+=1;st.append((w,i,iter(adj[w])));go=True;break
            low[u]=min(low[u],num[w])
        if go: continue
        st.pop()
        if st:
            p=st[-1][0];low[p]=min(low[p],low[u]);br+=low[u]>num[p]
    return c==n,br
def three_ec(n,E):
    if bridges(n,E)!=(True,0): return False
    return all(bridges(n,E[:i]+E[i+1:])==(True,0) for i in range(len(E)))
def index(E):
    d={};F=[(d.setdefault(a,len(d)),d.setdefault(b,len(d))) for a,b in E];return len(d),F
# controls for three_ec against min cut over all vertex subsets
def cut(n,E): return min(sum((m>>a&1)!=(m>>b&1) for a,b in E) for m in range(1,1<<(n-1)))
K4=[(a,b) for a in range(4) for b in range(a)]
prism=[(0,1),(1,2),(2,0),(3,4),(4,5),(5,3),(0,3),(1,4),(2,5)]
two=[(0,1),(0,2),(1,2),(1,3),(2,3)][:0]+[(0,1),(1,2),(2,3),(3,0),(0,2),(1,4),(4,5),(5,6),(6,7),(7,4),(5,7),(6,3)]
for g,n,want in((K4,4,True),(prism,6,True),(two,8,False)):
    assert three_ec(n,g)==want==(cut(n,g)>=3),(g,three_ec(n,g),cut(n,g))
print('controls: K4, prism 3-edge-connected; two K4-minus-edge joined by 2 edges: not')
# Petersen graph as Kneser graph, not read from the Lean file
P=[frozenset(x) for x in itertools.combinations(range(5),2)]
r=P[0];rest=P[1:];inner=[(u,v) for u,v in itertools.combinations(rest,2) if not u&v];dang=[u for u in rest if not u&r]
assert len(inner)==12 and len(dang)==3
def skeleton(dang=dang):
    S=[]
    for i in range(92):
        S+=[((i,u),(i,v)) for u,v in inner]
        S.append(((i,dang[0]),((i+1)%92,dang[1])))
        if i<46: S.append(((i,dang[2]),(i+46,dang[2])))
    # replace every vertex by K_{2,3}
    use={};B=[]
    for a,b in S:
        x=use.get(a,0);use[a]=x+1;y=use.get(b,0);use[b]=y+1;B.append(((a,x),(b,y)))
    for a in use:
        assert use[a]==3
        B+=[((a,j),(a,h)) for j in range(3) for h in(3,4)]
    return B
SK=skeleton();n,F=index(SK);assert n==4140 and len(F)==6210
def ladder(h,t):
    assert h%3==0 and h>=3;E=[]
    for j in range(h//3):
        for b in(0,1): E.append(((t,j-1,b) if j else(t,'o'),(t,j,b)))
        E.append(((t,j,0),(t,j,1)))
    return E,[(t,'o'),(t,h//3-1,0),(t,h//3-1,1)]
def gadget(h1,h2):
    E=[]
    for t,h in((0,h1),(1,h2)):
        L,at=ladder(h,t);E+=L+[(('p',q),at[q]) for q in range(3)]
    return E
def deg3(n,E):
    d=[0]*n
    for a,b in E:d[a]+=1;d[b]+=1
    return set(d)=={3}
for s in(46,49,52,55,58,61,64):
    tot=len(SK)
    for h2,k in((s-4,4140-45),(42,45)):
        G=gadget(s-4,h2);tot+=k*len(G)
        assert len({frozenset(e) for e in G})==len(G)
        m,H=index(G+[(('p',q),'out') for q in range(3)]);assert deg3(m,H) and three_ec(m,H),(s,h2)
    assert tot==8235*s;print(s,'edges',tot,'= 8235 s; both gadgets cubic, simple, 3-edge-connected after contracting the outside',flush=True)
# control: a gadget with a rung missing is not
G=gadget(42,42);G.remove(((0,0,0),(0,0,1)));m,H=index(G+[(('p',q),'out') for q in range(3)]);assert not three_ec(m,H);print('control: rung deleted -> fails')
assert deg3(n,F) and three_ec(n,F);print('skeleton: 4140 vertices, cubic, 3-edge-connected',flush=True)
