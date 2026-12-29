"""Orders 2 and 3, exact arithmetic, placements searched for here.
Order 3: pieces from the inequalities in the Lean file (X,Y lattice coordinates, z = X + Y e^{i pi/3}). All edges lie on lines
X, Y, X+Y, X-Y, 2X+Y, X+2Y = integer, which cut the plane into small triangles; one interior point per triangle decides.
Order 2: every triangle is given by corners p+q*sqrt2 with rational p,q; cut positions checked by exact area and corner tests."""
import itertools
from fractions import Fraction as F
# ---- order 3
A=lambda x,y:0<=x and 2*x+y<=4 and(x<=y or 2<=x+y)
B=lambda x,y:0<=x<=y and x+2*y<=6
C=lambda x,y:0<=x<=y and x+y<=4 and y<=x+2
# barycentric generic points of the 6 parts of both unit triangles, in 1/9 units: weights are the permutations of (5,3,1)
pts=[(0,b,c) for a,b,c in itertools.permutations((5,3,1))]+[(1,b,c) for a,b,c in itertools.permutations((5,3,1))]
def cells(f,k=1,r=range(-1,9)):
    s=set()
    for i in r:
        for j in r:
            for up,b,c in pts:
                x,y=(9*i+b,9*j+c) if up==0 else (9*i+9-b,9*j+9-c)
                if f(F(x,9),F(y,9)): s.add((x,y))
    return s
S=[cells(f) for f in(A,B,C)]; print('small triangles per piece',[len(s) for s in S])
rot=lambda p:(-p[1],p[0]+p[1]); ref=lambda p:(p[0]+p[1],-p[1])
isos=[]
for m in(0,1):
    for r in range(6):
        def f(p,m=m,r=r):
            if m:p=ref(p)
            for _ in range(r):p=rot(p)
            return p
        isos.append(f)
def places(P,Q,step=9):
    out=set();q0=min(Q)
    for f in isos:
        I=sorted(map(f,P))
        for q in Q:
            dx,dy=q[0]-I[0][0],q[1]-I[0][1]
            if dx%9==0 and dy%9==0:
                m=frozenset((x+dx,y+dy) for x,y in I)
                if m<=Q: out.add(m)
    return out
def tilings(Q,T):
    p=[places(t,Q) for t in T]
    return sum(1 for a in p[0] for b in p[1] if not a&b for c in p[2] if not c&a and not c&b and len(a|b|c)==len(Q))
def big(f):  # {w : P(2/3,-1/3) w in S}, P(a,b)w has X=aX-bY, Y=aY+bX+bY : a copy enlarged by sqrt 3
    return lambda x,y:f(F(2,3)*x+F(1,3)*y,F(2,3)*y-F(1,3)*x-F(1,3)*y)
bigs=[cells(big(f),r=range(-8,14)) for f in(A,B,C)]
print('enlarged',[len(s) for s in bigs],'tilings by A,B,C:',[tilings(Q,S) for Q in bigs])
canon=lambda P:min(tuple(sorted((x-m[0],y-m[1]) for x,y in I)) for I in([f(p) for p in P] for f in isos) for m in[min(I)])
def moments(P):
    n=len(P);sx=sum(x for x,_ in P);sy=sum(y for _,y in P)
    return sum((lambda u,v:u*u+u*v+v*v)(n*x-sx,n*y-sy) for x,y in P)
print('second moments (approx. by triangle points; different = not congruent)',[moments(s) for s in S])
print('control, duplicate piece A,A,C:',[tilings(Q,[S[0],S[0],S[2]]) for Q in bigs],' control, wrong piece (rhombus-like):',
  [tilings(Q,[S[0],S[1],cells(lambda x,y:0<=x<=1 and 0<=y<=3)]) for Q in bigs])
# side lengths squared, from the corners
q=lambda a,b:(a[0]-b[0])**2+(a[0]-b[0])*(a[1]-b[1])+(a[1]-b[1])**2
for n,c in dict(A=[(0,0),(1,1),(2,0),(0,4)],B=[(0,0),(2,2),(0,3)],C=[(0,0),(2,2),(1,3),(0,2)]).items(): print(n,'side^2',[str(q(c[i],c[i-1])) for i in range(len(c))])
# ---- order 2 : numbers p+q sqrt2
class R:
    def __init__(s,p,q=0): s.p,s.q=F(p),F(q)
    def __add__(s,o): return R(s.p+o.p,s.q+o.q)
    def __sub__(s,o): return R(s.p-o.p,s.q-o.q)
    def __mul__(s,o): return R(s.p*o.p+2*s.q*o.q,s.p*o.q+s.q*o.p)
    def __eq__(s,o): return s.p==o.p and s.q==o.q
    def sgn(s):
        a,b=s.p,s.q
        if a>=0 and b>=0: return int(a>0 or b>0)
        if a<=0 and b<=0: return -1
        d=a*a-2*b*b; return (1 if d>0 else -1)*(1 if a>0 else -1)
    def __repr__(s): return f'{s.p}+{s.q}r2'
Z,O,r2=R(0),R(1),R(0,1)
dA=[(Z,Z),(O,Z),(Z,r2)]; dB=[(r2,Z),(Z,O),(Z,R(2))]
ineq={'A':[(R(-1),Z,Z),(Z,R(-1),Z),(r2,O,r2)],'B':[(R(-1),Z,Z),(R(-1),R(0,-1),R(0,-1)),(r2,O,R(2))]}
for nm,t in(('A',dA),('B',dB)):   # corners satisfy all three inequalities, two with equality each
    for x,y in t: assert sorted((c-(a*x+b*y)).sgn() for a,b,c in ineq[nm])==[0,0,1]
key=float
d2=lambda t:sorted([(a[0]-b[0])*(a[0]-b[0])+(a[1]-b[1])*(a[1]-b[1]) for a,b in itertools.combinations(t,2)],key=lambda r:float(r.p)+float(r.q)*2**.5)
print('order 2 squared sides',d2(dA),d2(dB))
def split(t,want):
    """cut the enlarged triangle t from a corner to a point of the opposite side: search lattice points k/12 along it"""
    n=0
    for i in range(3):
        a,b,c=t[i],t[i-1],t[i-2]
        for k in range(1,12):
            l=R(F(k,12));m=(b[0]+l*(c[0]-b[0]),b[1]+l*(c[1]-b[1]))
            s=[d2([a,b,m]),d2([a,c,m])]
            n+= s==want or s[::-1]==want
    return n
W=[d2(dA),d2(dB)]
for nm,t in(('A',dA),('B',dB)):
    T=[(r2*x,r2*y) for x,y in t]; print('sqrt2 *',nm,': cuts into one A and one B:',split(T,W),'| control two A:',split(T,[W[0],W[0]]),'| control unscaled:',split(t,W))
