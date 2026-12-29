# deep nesting of non-hard 3-edge cuts (theorem 2), 3-cuts found by deleting two edges and looking for bridges
import random,sys
sys.argv=['x','0']; sys.setrecursionlimit(100000)
src=open(__import__('os').path.dirname(__file__)+'/audit_check.py',encoding='utf8').read().split('# --- controls')[0]
exec(src)
def three_cuts(n,E):
    adj=[[] for _ in range(n)]
    for i,(a,b) in enumerate(E): adj[a].append((b,i)); adj[b].append((a,i))
    out=set()
    for i,j in combinations(range(len(E)),2):
        num=[-1]*n; low=[0]*n; sub=[0]*n; t=[0]
        def dfs(v,pe):
            num[v]=low[v]=t[0]; t[0]+=1; sub[v]=1<<v
            for w,k in adj[v]:
                if k in (i,j,pe): continue
                if num[w]>=0: low[v]=min(low[v],num[w])
                else:
                    dfs(w,k); sub[v]|=sub[w]; low[v]=min(low[v],low[w])
                    if low[w]>num[v]: out.add(sub[w]); out.add(((1<<n)-1)^sub[w])
        dfs(0,-1)
        if t[0]<n: return None
    return out
def inner(E,K): return sum(1 for a,b in E if K>>a&1 and K>>b&1)
def depth(S):
    S=sorted(S,key=lambda k:bin(k).count('1')); d={}
    for k in S: d[k]=1+max([d[x] for x in d if x!=k and x&k==x]+[0])
    return max(d.values(),default=0)
# control: agrees with direct enumeration of all subsets
for _ in range(40):
    g=random.choice([K4,W5,K33,CU,rnd(7,1)])
    h=glue(g,random.choice([K4,W5,K33,CU])) or g
    ok,S=scan(*h); T=three_cuts(*h)
    assert (T is not None)==ok
    if ok: assert {m for m,_,s in S}=={k for k in T if bin(k).count('1')>=2 and inner(h[1],k)>=0 and sum((k>>a^k>>b)&1 for a,b in h[1])==3}
print('cut finder agrees with full enumeration on 40 graphs')
found={}
import time; t=time.time()
while time.time()-t<100:
    g=random.choice([CU,W5,K33,K4])
    while len(g[1])<75:
        h=glue(g,random.choice([CU,CU,W5,K33,K4,rnd(random.randint(5,8),1),rnd(6,0)]))
        if not h: break
        S=three_cuts(*h)
        if S is None: continue   # not 3-edge-connected
        nt=[k for k in S if 2<=bin(k).count('1')<=h[0]-2]
        if any(inner(h[1],k)%5 not in (0,4) for k in nt):
            if random.random()<.03: break
            if time.time()-t>100: break
            continue
        g=h; d=depth(nt); 
        try: P=fast(g[1])
        except Out: print('undecided',g[0],len(g[1])); continue
        assert P and valid(g[1],P)
        k=(d,); 
        if k not in found or found[k][2]<len(nt): found[k]=(g[0],len(g[1]),len(nt))
print('easy graphs: chain length of nested nontrivial 3-cut sides -> (vertices, edges, nontrivial sides), all with a checked 5-partition')
for k in sorted(found): print(k[0],found[k])
