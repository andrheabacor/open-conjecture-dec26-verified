"""The two counting lemmas of the proof, tested on actual s-partitions of small graphs built from the same gadget
(three ports, two hubs, 2s-2 edges minus a correction). The partitions are found by random exact search."""
import random,sys,itertools
random.seed(int(sys.argv[1]) if len(sys.argv)>1 else 5)
sys.setrecursionlimit(10000)
def hub(t,h):   # connected, h edges, three attachments, random shape (random tree plus maybe one chord)
    V=[(t,0)];E=[]
    for j in range(h):
        if len(V)>=3 and random.random()<.35:
            c=[p for p in itertools.combinations(V,2) if p not in E and p[::-1] not in E]
            if c: E.append(random.choice(c));continue
        v=(t,len(V));E.append((random.choice(V),v));V.append(v)
    return E,[random.choice(V) for _ in range(3)]
def build(sk,n,s,x,extra=0):
    E=[];tag=[];use=[0]*n
    for c in range(n):
        for b in(0,1):
            h=s-4-x[c][b]+(extra if (c,b)==(0,0) else 0)
            L,at=hub((c,b),h);E+=L;tag+=[('side',c,b,None)]*h
            for q in range(3):E.append((('p',c,q),at[q]));tag.append(('side',c,b,q))
    for a,b in sk:
        i=use[a];use[a]+=1;j=use[b];use[b]+=1;E.append((('p',a,i),('p',b,j)));tag.append(('ext',(a,i),(b,j),None))
    assert use==[3]*n
    return E,tag
def partitions(E,s,limit,nodes):
    m=len(E);assert m%s==0
    at={}
    for i,(a,b) in enumerate(E):
        for v in(a,b):at[v]=at.get(v,0)|1<<i
    nb=[(at[a]|at[b])&~(1<<i) for i,(a,b) in enumerate(E)]
    def nbs(P):
        r=0;Q=P
        while Q:l=Q&-Q;r|=nb[l.bit_length()-1];Q^=l
        return r
    def comps_ok(R):
        while R:
            C=R&-R
            while True:
                D=(C|nbs(C))&R
                if D==C:break
                C=D
            if bin(C).count('1')%s:return False
            R&=~C
        return True
    cnt=[0];out=[]
    def rec(R,parts):
        if len(out)>=limit or cnt[0]>nodes:return
        if not R:out.append(parts);return
        cand=[1<<i for i in range(m) if R>>i&1];f=min(cand,key=lambda e:(bin(nbs(e)&R).count('1'),random.random()))
        found=set()
        def grow(P,ban):
            if len(out)>=limit or cnt[0]>nodes:return
            cnt[0]+=1
            if bin(P).count('1')==s:
                if comps_ok(R&~P):rec(R&~P,parts+[P])
                return
            N=nbs(P)&R&~P&~ban;L=[]
            while N:l=N&-N;L.append(l);N^=l
            random.shuffle(L)
            for l in L:
                grow(P|l,ban);ban|=l
        grow(f,0)
    rec((1<<m)-1,[])
    return out,cnt[0]<=nodes
def test(E,tag,n,s,parts):
    m=len(E);col=[None]*m
    for k,P in enumerate(parts):
        assert bin(P).count('1')==s
        for i in range(m):
            if P>>i&1:assert col[i] is None;col[i]=k
    side={(c,b):[i for i in range(m) if tag[i][0]=='side' and tag[i][1:3]==(c,b)] for c in range(n) for b in(0,1)}
    ph={(c,q,b):next(i for i in side[c,b] if tag[i][3]==q) for c in range(n) for b in(0,1) for q in range(3)}
    act=set()
    for i in range(m):
        if tag[i][0]=='ext':
            p,q=tag[i][1:3]
            if all(col[i] in(col[ph[z+(0,)]],col[ph[z+(1,)]]) for z in(p,q)):act.add(i)
    deg=[sum(1 for i in act for z in tag[i][1:3] if z[0]==c) for c in range(n)]
    odd=sum(d%2 for d in deg)
    ineq=2*len(parts)+odd<=4*n
    closed=0
    for r in range(1,n+1):
        for S in itertools.combinations(range(n),r):
            if any((tag[i][1][0] in S)!=(tag[i][2][0] in S) for i in act):continue
            closed+=1
            Rr={i for c in S for b in(0,1) for i in side[c,b]};U={i for i in range(m) if col[i] in{col[j] for j in Rr}};T=U-Rr
            assert all(tag[i][0]=='ext' and(tag[i][1][0] in S or tag[i][2][0] in S) for i in T)
            assert all(i in T for i in range(m) if tag[i][0]=='ext' and tag[i][1][0] in S and tag[i][2][0] in S)
            assert(len(Rr)+len(T))%s==0
    return ineq,odd,closed,deg
K4=[(0,1),(0,2),(0,3),(1,2),(1,3),(2,3)];TH=[(0,1)]*3;C4=[(0,1),(0,1),(1,2),(2,3),(2,3),(3,0)]
import collections
tot=0;tight=0;cl=0;D=collections.Counter()
for name,sk,n in(('theta',TH,2),('K4',K4,4),('C4 doubled',C4,4)):
    for s in(5,6,7,8):
        got=0;graphs=0
        for _ in range(60):
            base=n*(2*s-2)+len(sk);xt=base%s
            x=[[0,0] for _ in range(n)]
            for _ in range(xt):
                L=[(c,b) for c in range(n) for b in(0,1) if x[c][b]<s-4];c,b=random.choice(L);x[c][b]+=1
            E,tag=build(sk,n,s,x);ps,_=partitions(E,s,40,20000);graphs+=1
            for p in ps:
                ok,odd,c,deg=test(E,tag,n,s,p);assert ok,(name,s,deg);tot+=1;got+=1;cl+=c;tight+=2*len(p)+odd in(4*n,4*n-1);D.update(deg)
        print(name,'s',s,'graphs',graphs,'partitions',got,flush=True)
print('all',tot,'partitions satisfy the counting inequality;',tight,'with equality or one short; closed sets checked',cl,'; used ports per gadget',dict(D));assert tot>500 and tight>0
# control: one hub side with s or more edges, so its hypothesis fails; the inequality must fail somewhere
bad=0;tried=0
for _ in range(400):
    s=5;n=2;ex=random.choice((2,3,4,5));base=n*(2*s-2)+3+ex;xt=base%s;x=[[0,0],[0,0]]
    if xt>3:continue
    for j in range(xt):x[(1,0,1)[j]][(0,1,1)[j]]+=1
    E,tag=build(TH,n,s,x,ex);ps,_=partitions(E,s,40,20000)
    for p in ps:tried+=1;bad+=not test(E,tag,n,s,p)[0]
print('control, hub too large:',bad,'of',tried,'partitions violate the inequality');assert bad>0
