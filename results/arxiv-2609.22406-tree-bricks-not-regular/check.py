"""Independent checks using the signed ranked alphabet of Sections 2-4. Python 3.10+."""
from itertools import combinations, product
from collections import Counter

# Vertex type +1 = S, -1 = T. Magnitudes 1,2,3 denote a,b,c.
# Generate the original graph, then forget all coordinates when reading a term.
def graph(m,n):
    edges=[]
    for tag,size in [('A',m),('B',n)]:
        for j in range(size):
            edges.extend([((tag,2*j+1),1,(tag,2*j)),((tag,2*j+1),2,(tag,2*j+2))])
    return edges+[(('A',1),3,('B',0))]

def encode(edges,root):
    adj={}
    for s,a,t in edges:
        adj.setdefault(s,[]).append((a,t))
        adj.setdefault(t,[]).append((-a,s))
    def step(x,parent):
        sign=1 if adj[x][0][0]>0 else -1
        return sign,tuple((a,step(y,x)) for a,y in sorted(adj[x],key=lambda it:abs(it[0])) if y!=parent)
    return step(root,None)

def term(m,n):
    # Literal expansion of the six constructors to the paper's symbols.
    leaf=(-1,())
    z=leaf
    for _ in range(n):
        z=(-1,((-1,(1,((2,z),))),))
    z=(-1,((-2,(1,((1,leaf),(3,z)))),))
    for _ in range(m-1):
        z=(-1,((-2,(1,((1,z),))),))
    return z

def decode(t):
    vertices={1:[],-1:[]}
    edges=[]
    def step(node,incoming=0):
        k,children=node
        assert k in (-1,1)
        v=(k,len(vertices[k]))
        vertices[k].append(v)
        labels=[a*k for a,_ in children]
        assert labels==sorted(set(labels)) and set(labels)<={1,2,3}
        assert -incoming not in [a for a,_ in children]
        for a,child in children:
            assert child[0]==-k
            w=step(child,a)
            edges.append((v,a,w) if k==1 else (w,-a,v))
        return v
    step(t)
    return vertices[1],vertices[-1],edges

# Solve all linear equations Y F = F X by sparse elimination modulo prime p.
# Build coefficients from the labelled edges only. Every variable is an ordered
# pair of actual vertices of the same type.
def dim(t,p):
    S,T,E=decode(t)
    basis={}
    for a in [1,2,3]:
        ar=[(x,y) for x,b,y in E if b==a]
        for y,x in product(T,S):
            row=Counter()
            for u,v in ar:
                if x==u:row[y,v]+=1
                if y==v:row[u,x]-=1
            while row:
                pos=min(row)
                z=row[pos]%p
                if not z:
                    del row[pos]
                elif pos not in basis:
                    basis[pos]={k:v*pow(z,-1,p)%p for k,v in row.items()}
                    break
                else:
                    for k,v in basis[pos].items():row[k]=(row[k]-v*z)%p
    return len(S)**2+len(T)**2-len(basis)

# Count every labelled isomorphism in Definitions 4.1-4.4. The tree has no
# repeated labels at a vertex, hence fixing one vertex image determines it.
def overlaps(t):
    S,T,E=decode(t)
    vertices=S+T
    adj={v:[] for v in vertices}
    for x,a,y in E:
        adj[x].append((a,y))
        adj[y].append((-a,x))
    def code(v,U,parent=None):
        return v[0],tuple(sorted((a,code(w,U,v)) for a,w in adj[v] if w in U and w!=parent))
    factors,images=Counter(),Counter()
    for l in range(1,len(vertices)+1):
        for subset in combinations(vertices,l):
            U=set(subset)
            if sum(x in U and y in U for x,a,y in E)!=l-1:continue
            if not any(x not in U and y in U for x,a,y in E):
                factors[code(subset[0],U)]+=1
            if not any(x in U and y not in U for x,a,y in E):
                for v in U:images[code(v,U)]+=1
    return sum(n*images[c] for c,n in factors.items())

def check():
    # Enumerate the source alphabet first, then encode by the omitted letter.
    codes={}
    for k in (-1,1):
        for rank in range(4):
            for letters in combinations([1,2,3],rank):
                code=k,rank, (letters[0] if rank==1 else 6-sum(letters) if rank==2 else None)
                assert code not in codes
                codes[code]=tuple(k*x for x in letters)
                assert codes[code]==tuple(k*x for x in [1,2,3] if
                    rank==3 or (rank==1 and code[2]==x) or (rank==2 and code[2]!=x))
    assert len(codes)==16
    print('PASS alphabet, 16 symbols')
    leaf=(-1,())
    good=(1,((1,leaf),(2,leaf),(3,leaf)))
    bad=[(1,((1,leaf),(1,leaf))),(1,((1,(1,())),)),(1,((-1,leaf),)),
         (1,((2,leaf),(1,leaf))),(1,((1,(-1,((-1,(1,())),))),))]
    decode(good)
    for v in bad:
        try:decode(v)
        except AssertionError:continue
        raise AssertionError(('incorrectly accepted',v))
    print('PASS rank-three star and 5 malformed controls')
    primes=[2,3,11]
    edge=(1,((1,leaf),))
    # Outside the proposed family: a-b-a path with a proper overlap.
    path=encode([(0,1,1),(2,2,1),(2,1,3)],0)
    for t,d in [(edge,1),(good,1),(path,2)]:
        assert overlaps(t)==d and all(dim(t,p)==d for p in primes)
    print('PASS edge and star are bricks, a-b-a path is not')
    for m,n in product(range(1,7),repeat=2):
        edges=graph(m,n)
        t=encode(edges,('A',2*m))
        assert term(m,n)==t
        ds=[dim(t,p) for p in primes]
        assert len(set(ds))==1 and (ds[0]==1)==(m>n),(m,n,ds)
        for root in [('B',0),('A',1)]:
            assert dim(encode(edges,root),3)==ds[0]
        if max(m,n)<=3:
            assert overlaps(t)==ds[0]
            print('M,N,dimension =',m,n,ds[0])
    print('PASS graph and ranked terms, 36 pairs over F2 F3 F11, two rerootings over F3, 9 overlap counts')
    # Enumerate ALL two-state transitions used by positive length B
    # subtrees (consolidate their two unary transitions). Equal child
    # states must clash when the context has the larger length.
    for s,f0,f1 in product(range(2),repeat=3):
        seen={}
        for n in range(1,4):
            s=(f0,f1)[s]
            if s in seen:
                assert dim(term(n,seen[s]),2)==1 and dim(term(n,n),2)>1
                break
            seen[s]=n
        else:raise AssertionError('no collision')
    print('PASS all two-state initial values and composite B transitions collide across a brick boundary')
if __name__=='__main__':
    assert __debug__
    check()
