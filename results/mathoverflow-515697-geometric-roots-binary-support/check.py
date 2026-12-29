"""Independent finite diagnostics for MathOverflow 515697. Run with Python and SymPy."""
from fractions import Fraction as F
from functools import lru_cache
from math import comb, factorial
from itertools import product
from sympy import QQ_I, primerange
from sympy.polys.rings import ring

R,x=ring('x',QQ_I)
I=QQ_I(0,1)

@lru_cache(None)
def integ(i,j):
    # t = ux, expand (1-u)^j and integrate powers of u from 0 to 1.
    return sum(F((-1)**k * comb(j,k), i+k+1) for k in range(j+1))

def factorial_rule(i,j):
    return F(factorial(i)*factorial(j),factorial(i+j+1))

def h(A,kernel=integ):
    out=R.zero
    for (i,),a in A.items():
        for (j,),b in A.items():
            q=kernel(i,j)
            out+= x**(1+i+j)*(a*b*QQ_I(q.numerator)/QQ_I(q.denominator))
    return out

def divides(A):
    assert A
    H=h(A)
    assert H==h(A,factorial_rule)
    quotient,remainder=H.div(A)
    assert H==quotient*A+remainder
    return not remainder

def admissible(d,k,p):
    return comb(d,k)%p!=0 and (p==2 or k==d or comb(2*d+1,d-k)%p==0)

def mod(q,p):
    return q.numerator*pow(q.denominator,-1,p)%p

@lru_cache(None)
def weight(d,i,j):
    return integ(d-i,d-j)/integ(d,d)

# Anchor division with the source's linear remainder and a deliberately false kernel.
assert h(x+3).rem(x+3)==R(-QQ_I(9)/QQ_I(2))
assert not divides(x+3)
assert not h(x+3,lambda i,j:F(1)).rem(x+3)  # x A^2 would pass incorrectly
assert not admissible(6,1,2) and admissible(6,2,2)
assert not admissible(8,3,5) and admissible(8,5,5)
assert not admissible(8,1,5) and comb(8,1)%5 !=0  # second condition really tested
assert not admissible(4,2,3) and comb(9,2)%3==0  # first fails on its own
for d in range(15):
    assert divides(x**d*(2-I))
print('PASS controls: constant and monomial divisors, source linear remainder, corrupted kernel, support boundaries')

geo=0
for d in range(1,11):
    for t,ns in product([QQ_I(1),-QQ_I(1),I,QQ_I(1,1),QQ_I(2,-1)/QQ_I(3)],
                         [list(range(d)),[2*(j//2) for j in range(d)],[1]*d]):
        A=R(2+I)
        for n in ns:
            A*=x-(3-2*I)*t**n
        assert A.degree()==d and A.get((0,))
        assert not divides(A)
        geo+=1
assert geo == 10*5*3
print('PASS geometric inputs',geo)

def top_shape(roots,p):
    # For rational numbers largest multiplicative valuation means least p-order.
    def order(x):
        v=0
        while x and x%p==0:
            x//=p
            v+=1
        return v
    vals=[order(a.numerator)-order(a.denominator) for a in roots]
    top={r for r,v in zip(roots,vals) if v==min(vals)}
    return min(vals)<max(vals), len(top)>1
assert top_shape([1,2,7,49],7)==(True,True)
assert top_shape([1,1,7,49],7)==(True,False)
assert top_shape([1,2,3,4],7)==(False,True)
for t in [F(7),F(1,7),F(2),F(-1),F(1)]:
    for e in product(range(4),repeat=4):
        assert top_shape([F(3,7)*t**n for n in e],7)!=(True,True)
print('PASS rational valuation patterns, repeated values and ties')

support=0
for d in range(1,11):
    for p in [2,3,5,7,11]:
        allowed=[k for k in range(d) if admissible(d,k,p)]
        for mask in range(1,1<<len(allowed)):
            A=x**d*(1+I)
            for bit,k in enumerate(allowed):
                if mask>>bit&1:A+=x**k*QQ_I((-1)**k*(1+k),d-k)
            assert A.degree()==d and not divides(A)
            support+=1
assert support==sum(2**sum(comb(d,k)%p!=0 and (p==2 or not comb(2*d+1,d-k)%p)
                           for k in range(d))-1 for d in range(1,11) for p in [2,3,5,7,11])
print('PASS support inputs including overlapping criteria',support)

# Independent check of every relevant coefficient rather than sampling residue classes.
for d in range(1,33):
    for i,j in product(range(d+1),repeat=2):
        assert integ(i,j)==factorial_rule(i,j)
    for p in primerange(2,2*d+2):
        S=[d-k for k in range(d+1) if admissible(d,k,p)]
        assert 0 in S
        for i in S:
            for j in S:
                q=weight(d,i,j)
                assert q.denominator%p
                assert mod((1 if i==j else 2)*q,p)==int(i==j==0)
        if p<=d+1:continue
        for i,j in product(range(d+1),repeat=2):
            assert (mod(weight(d,i,j),p)==0)==(i+j>2*d+1-p)
        # Reduced shape (1-y)^m, evaluated at y=1.
        for m in range(1,d+1):
            b=[(-1)**i*comb(m,i) for i in range(m+1)]
            assert sum(b[i]*b[j]*mod(weight(d,i,j),p)
                       for i,j in product(range(m+1),repeat=2))%p==1
# Negative controls: one lower binomial is a nonunit, and the constant kernel fails at the repeated root.
assert weight(2,1,0).denominator%2==0
assert sum(a*b for a,b in product([1,-2,1],repeat=2))==0
assert mod(weight(4,1,0),7)!=0 and mod(weight(4,1,2),7)==0
print('PASS integral, modular support, cutoff and repeated root checks through degree 32')
