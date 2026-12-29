"""Auditor r3. Standard library only, written from the definitions, with a different model from the earlier checks:
points are vectors over F_q (q = s^2) built as pairs a+b*w over F_s with w^2 = g, and the graph is tested directly
for four-cycles after deletion. Also rebuilds the 213-vertex graph from its description in the Lean file.
Usage: python check_r3.py PmE2Fix2.lean"""
import sys,re,random,itertools
random.seed(3)
def prime_field_ext(s,g):                       # s prime, elements a+b*s means a + b*w, w^2=g
    q=s*s
    add=lambda x,y:(x%s+y%s)%s+s*((x//s+y//s)%s)
    mul=lambda x,y:((x%s)*(y%s)+g*(x//s)*(y//s))%s+s*(((x%s)*(y//s)+(x//s)*(y%s))%s)
    return q,add,mul
def c4free(adj): # no pair of vertices with two common neighbours
    seen=set()
    for v,N in enumerate(adj):
        for a,b in itertools.combinations(sorted(N),2):
            if (a,b) in seen: return False
            seen.add((a,b))
    return True
def lower(s):
    g=next(g for g in range(2,s) if all(x*x%s!=g for x in range(s)))
    q,add,mul=prime_field_ext(s,g); neg=[next(y for y in range(q) if add(x,y)==0) for x in range(q)]
    half=next(h for h in range(q) if add(h,h)==1)
    sq={mul(x,x) for x in range(1,q)}
    # affine (x,y); direction ('d',x); last point 'O' : the coordinates used in the Lean file
    pts=[(x,y) for x in range(q) for y in range(q)]+[('d',x) for x in range(q)]+['O']
    def inc(a,b):
        if a=='O' and b=='O': return True
        if a=='O' or b=='O': return (b if a=='O' else a)[0]=='d'
        if a[0]=='d' and b[0]=='d': return False
        if a[0]=='d': return a[1]==b[0]
        if b[0]=='d': return b[1]==a[0]
        return mul(a[0],b[0])==add(a[1],b[1])
    sub=lambda a:a<s
    P=[p for p in pts if p=='O' or (p[0]=='d' and sub(p[1])) or (p[0]!='d' and sub(p[0]) and sub(p[1]))]
    W=[(x,mul(g,half)) for x in range(q) if add(mul(x,x),neg[g]) not in sq]
    assert len(P)==q+s+1 and len(W)==(q+3)//2 and not set(P)&set(W)
    def test(D):
        V=[p for p in pts if p not in D]; ix={p:i for i,p in enumerate(V)}
        A=[{j for j,r in enumerate(V) if j!=i and inc(p,r)} for i,p in enumerate(V)]
        return len(V),min(map(len,A)),c4free(A)
    T=s+(q+1)//2
    for t in sorted({s-1,(q+7)//2,T}):
        n=q*q-q-t; N,d,f=test(set(P)|set(random.sample(W,t+1-s)))
        assert N==q*q-t-1; print(f"q={q} t={t} n={n}: {N} vertices, min degree {d}, C4-free {f}, gives R(n)>={N+1}: {f and d>=N-n}")
    line=[(x,mul(g,half)) for x in range(q)]; inP=[p for p in line if p in P]; rest=[p for p in line if p not in W and p not in P]
    assert all(p[0]<s for p in inP) and len(inP)==s   # points already deleted with the subplane
    print(f"   line: {len(line)} affine points, {len(W)} in W, {len(inP)} in the subplane, {len(rest)} others")
    if rest:
        r=[test(set(P)|set(W)|{w}) for w in rest]
        print("   control, one more point of the line, rejected:",sum(d<q-1 for _,d,_ in r),"/",len(r))
def witness(path):
    t=open(path,encoding='utf8').read(); t=t[t.index('def rows'):]; r=[int(x,16) for x in re.findall('0x[0-9a-f]+',t[:t.index(']')])]
    A=[{j for j in range(x.bit_length()) if x>>j&1} for x in r]; n=len(A)
    ok=lambda A:all(i not in A[i] and all(j<n and i in A[j] for j in A[i]) for i in range(n)) and c4free(A)
    print("rows:",n,"vertices,",sum(map(len,A))//2,"edges, min degree",min(map(len,A)),"valid",ok(A),"R(199)>=214:",ok(A) and min(map(len,A))>=n-199,"| control n=198:",min(map(len,A))>=n-198)
    bad=0
    for _ in range(20):
        i,j=random.choice([(i,j) for i in range(n) for j in range(i) if j not in A[i]]); A[i].add(j);A[j].add(i);bad+=not ok(A);A[i].remove(j);A[j].remove(i)
    print("   control, one added edge, rejected:",bad,"/ 20")
def rebuild(path,poly):
    # GF(16) = GF(2)[x]/(poly); S: a translate of the GF(4) subplane, W: its image under the polarity, T: a norm block
    def m(a,b):
        r=0
        while b:
            if b&1: r^=a
            a<<=1; b>>=1
            if a&16: a^=poly
        return r
    f=lambda y:m(m(y,y),m(y,y)); H=[a for a in range(16) if f(a)==a]; assert len(H)==4
    pts=[(a,y) for a in range(16) for y in range(16)]+[('d',a) for a in range(16)]+['O']
    def inc(a,b):
        if a=='O' or b=='O': return a==b or (b if a=='O' else a)[0]=='d'
        if a[0]=='d' and b[0]=='d': return False
        if a[0]=='d': return a[1]==b[0]
        if b[0]=='d': return b[1]==a[0]
        return m(a[0],b[0])==a[1]^b[1]
    L={p:{r for r in pts if inc(p,r)} for p in pts}
    cross=lambda A:all(len(L[p]&A) in (1,5) for p in pts)
    t=open(path,encoding='utf8').read(); t=t[t.index('def rows'):]; rows=[int(x,16) for x in re.findall('0x[0-9a-f]+',t[:t.index(']')])]
    T={(a,y) for a in range(16) for y in range(16) if (m(f(y),y)==1 if a==0 else m(y,f(a))==a)}|{('d',0)}
    for b in range(16):
        if b in H: continue
        S={(a^b,y) for a in H for y in H}|{('d',a) for a in H}|{'O'}
        W={(a,y^m(b,a)) for a in H for y in H}|{('d',a^b) for a in H}|{'O'}
        polar=lambda A,B:{p for p in pts if len(L[p]&A)==5}==B
        cut=S|W|T; V=[p for p in pts if p not in cut]
        R=[sum(1<<j for j,r in enumerate(V) if r!=p and r in L[p]) for p in V]
        if R==rows:
            print("poly",bin(poly),"213-vertex graph rebuilt, rows equal:",True,"| set sizes",len(S),len(W),len(T),"union",len(cut),"| polarity exchanges the two subplanes:",polar(S,W) and polar(W,S),"| each set meets every line in 1 or 5 points:",cross(S) and cross(W) and cross(T),"| control, one point moved:",cross(S-{'O'}|{(b,b)} if (b,b) not in S else S-{'O'}|{(1,b)})); return
    print("poly",bin(poly),"(other field encoding, control) no match with the listed row order")
for poly in (19,25,31): rebuild(sys.argv[1],poly)
witness(sys.argv[1]); lower(3); lower(5); lower(7)
