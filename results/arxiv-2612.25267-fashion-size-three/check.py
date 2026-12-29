"""Independent checks for the all-rebel game with 3 players per part. Python 3.10+."""
from itertools import product
from functools import cache
from math import ceil
from fractions import Fraction as Q

def score(a):
    """Check all directed neighbour pairs, literally using the game definition."""
    assert len(a) % 3 == 0 and a
    same = []
    pay = []
    for i, x in enumerate(a):
        neighbours = [y for j,y in enumerate(a) if j//3 != i//3]
        same.append(neighbours.count(x))
        pay.append(sum(1 if y != x else -1 for y in neighbours))
    assert min(pay) == len(a) - 3 - 2*max(same)
    return max(same), min(pay)

def search(h):
    """Cover vertices by independent choices of one legal action class at a time.
    A state counts uncoloured parts with 1, 2 or 3 vertices left. An action can
    consume one of 1, one or two of 2, one, two or three of 3, in distinct parts.
    The constraint on a class of size N taking x vertices here is N-x <= h.
    Every class has N <= h+3. Enumerate all class types once per h.
    """
    patterns=[]
    weights=(1,1,2,1,2,3)
    def add(prefix,space):
        if len(prefix)<6:
            w=weights[len(prefix)]
            for x in range(space//w+1):
                add(prefix+(x,),space-w*x)
            return
        n=h+3-space
        if n==0 or any(count and n-w>h for count,w in zip(prefix,weights)):return
        a,b,c,d,e,f=prefix
        patterns.append((n,a,b+c,d+e+f,b+e,d))
    add((),h+3)
    patterns.sort(reverse=True)
    top=patterns[0][0]
    @cache
    def recur(i,j,l,k):
        mass=i+2*j+3*l
        if mass==0:return True
        if mass>k*top:return False
        if mass<=h+1:return True
        for n,a,b,c,u,v in patterns:
            if mass-n>(k-1)*top:break
            if a>i or b>j or c>l:continue
            # Any specified part can be represented in the next class by reordering classes.
            if (l and not c) or (not l and j and not b):continue
            if recur(i-a+u,j-b+v,l-c,k-1):return True
        return False
    return lambda m,k:recur(0,0,m,k)

def claim(k,h):
    t=1+h//3
    return k*t+(k*t//(3*t+2) if h%3==2 else 0)

if __name__=='__main__':
    # Explicit positive control, then one mutation changing the minimum payoff.
    a=(0,0,3, 0,0,3, 1,1,3, 1,1,4, 2,2,4, 2,2,4)
    assert score(a)==(2,11)
    assert score(a[:-1]+(0,))==(4,7)
    assert score((0,0,0,1,1,1))==(0,3)
    assert score((0,)*6)==(3,-3)
    print('Vertex controls OK. Split and one changed action:',score(a),score(a[:-1]+(0,)))
    direct={}
    for m,k in [(2,2),(2,3),(3,2),(3,3),(4,2)]:
        direct[m,k]=min(score(a)[0] for a in product(range(k),repeat=3*m))
    print('Brute-force optima',direct)
    total=good=bad=0
    for h in range(12):
        test=search(h)
        for (m,k),opt in direct.items():assert test(m,k)==(h>=opt)
        for k in range(12):
            for m in range(0,47):
                got=test(m,k)
                assert got==(m<=claim(k,h)),(m,k,h,got)
                good+=got
                bad+=not got
                total+=1
        for m,k in [(6,5),(13,4),(29,9),(30,9),(36,11)]:
            if h in (1,2) and m==6 or h in (7,8,9) and m>6:
                print('m k h, fits:',m,k,h,test(m,k))
    print('Total, feasible, infeasible:',total,good,bad)
    # Independent arithmetic for the literature comparison
    for m,k in [(13,4),(29,9),(30,9),(36,11)]:
        q=ceil(Q(m,k));a=q*k-m
        ltz=ceil(Q(3*(q-1)*(m-1),q*k-2))
        theta=Q(k,m)-Q(1,q)
        bound=ceil(3/(Q(1,q-1)+theta/(1-theta)))
        print('m k q a LTZ-lower balanced(5)-lower:',m,k,q,a,ltz,bound)
    for k,m in [(9,29),(9,30),(19,62),(19,63)]:
        q=ceil(Q(m,k)); a=q*k-m
        lower=ceil(Q(3*(q-1)*(m-1),q*k-2))
        theta=Q(k,m)-Q(1,q)
        balanced=ceil(3/(Q(1,q-1)+theta/(1-theta)))
        print('m k q a LTZ-lower balanced(5)-lower:',m,k,q,a,lower,balanced)
        outcomes=[search(h)(m,k) for h in (7,8,9)]
        print(m,k,'for caps 7/8/9',outcomes)
        assert outcomes==[False,m in (29,62),True]
    def closed(m,k):
        if k>=m:return 0
        t,d=divmod(m-1,k)
        return 3*t-int((3*t+2)*(d+1)<=k*t)
    for m in range(2,85):
        for k in range(2,45):
            best=closed(m,k)
            assert claim(k,best)>=m and (best==0 or claim(k,best-1)<m)
    print('Direct optimum formula agrees with both sides of the threshold for m=2..84 and k=2..44')
