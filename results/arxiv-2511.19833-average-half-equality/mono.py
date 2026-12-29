# Is there an easier route? test: does adding an arc never lower the excess?
import itertools
def ex(n,N):
    return sum(2*S.bit_count()-n for S in range(1<<n) if all(N[v]&S for v in range(n) if S>>v&1))
for n in (3,4):
    ch=[[m for m in range(1,1<<n) if not m>>v&1] for v in range(n)]
    E={N:ex(n,N) for N in itertools.product(*ch)}
    bad=[(N,v,u,E[N],E[N[:v]+(N[v]|1<<u,)+N[v+1:]]) for N in E for v in range(n) for u in range(n) if u!=v and not N[v]>>u&1 and E[N[:v]+(N[v]|1<<u,)+N[v+1:]]<E[N]]
    print(n,len(E),"arc additions lowering excess",len(bad),bad[:3])
# functional connected: cycle m + forest; claim excess>= (m-1)(n-m)
# larger: v -> r disjoint 2-cycle members, then add v->u where u in another 2-cycle
for r in (1,2,3,4):
    n=2*r+3; N=[]
    for i in range(r+1): N+=[1<<(2*i+1),1<<(2*i)]
    v=n-1; M=sum(1<<(2*i) for i in range(r)); a=ex(n,N+[M]); b=ex(n,N+[M|1<<(2*r)]); print("2-cycles",r+1,"before",a,"after adding arc",b)
# v points at a source-rich big piece, small u
def tail(k): return [2]+[1<<(i-1) for i in range(1,k)]
for k in (3,5,7):
    N=tail(k)+[1<<(k+1),1<<k]; n=k+3
    a=ex(n,N+[1]); b=ex(n,N+[1|1<<k]); print("tail",k,"before",a,"after",b)
