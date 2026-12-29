"""Own rebuild of the n=56 boundary graph, own bound on the largest induced tree."""
from itertools import combinations
from core import *
m=28;MISS=(2,3,5,9);n=56
E=[(i,m+j) for i in range(m) for j in range(m) if (j-i)%m not in MISS]
p=m;cyc=[]
for L in (5,5,5,5,5,3):
    C=list(range(p,p+L));cyc.append(C);p+=L;E+=[(C[x],C[(x+1)%L]) for x in range(L)]
A=mk(n,E);I=(1<<m)-1
k=min(bin(a).count('1') for a in A);print('min degree',k,'k-connected',kconn(A,k),'k+1-connected',kconn(A,k+1),'star',star(A))
Q=[a>>m for a in A[:m]]          # neighbourhoods in Q as 28-bit masks
H=[A[m+j]>>m for j in range(m)]
def forest(S):
    S0=S
    while S:
        x=[v for v in bits(S) if bin(H[v]&S).count('1')<=1]
        if not x: return False
        for v in x: S&=~(1<<v)
    return True
def bound(S,s):
    """T=S+D, D in I: edges(S)+sum d_S(i)=|S|+|D|-1; maximise |D| greedily"""
    e=sum(bin(H[v]&S).count('1') for v in bits(S))//2
    room=s-1-e;t=0
    for d in sorted(bin(q&S).count('1') for q in Q):
        if d==0: continue
        if d-1>room: break
        room-=d-1;t+=1
    return s+t
best=0;cnt=0
for s in range(1,7):
    for c in combinations(range(m),s):
        S=sum(1<<x for x in c)
        if s>=3 and not forest(S): continue
        best=max(best,bound(S,s));cnt+=1
# s>=7: every i sees >=s-4>=3 vertices of S, sum(d-1)<=s-1 gives |D|<=(s-1)/(s-5)<=3; S is an induced forest of 5C5+C3
lens=[len(c) for c in cyc]
assert all(sorted((b-a)%m for a in MISS for b in MISS if a!=b)==sorted(set((b-a)%m for a in MISS for b in MISS if a!=b)) for _ in [0])
big=sum(l-1 for l in lens)+3
print('subsets',cnt,'|S|<=6 bound',best,'|S|>=7 bound',big,'tree<=',max(best,big),'kappa+2=',k+2)
print('4n',4*n,'9k+8',9*k+8,'n-2k-6',n-2*k-6)
P=[v for i in range(m) for v in (i,m+i)];print('path ok',okpath(A,P))
# control: a graph where the bound method must report a tree above kappa+2
B=mk(8,[(i,3+j) for i in range(3) for j in range(5)]);print('control K_{3,5}: kappa',kappa_def(B),'tree',tree_def(B),'path',hampath_dp(B))
