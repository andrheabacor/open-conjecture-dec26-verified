"""Independent local-order obstruction. No parser, SAT library or Lean certificate needed."""
from itertools import combinations, pairwise
from collections import Counter
from check import G,H,E,paths,walk,rank,mixed,AB,h

def obstruction(graph,k,choice=None):
    # Every edge order induces a strict order on the edges incident at each vertex.
    # We relax global consistency. A local triple cannot form a directed triangle.
    incident={v:tuple(e for e in graph if v in e) for v in {v for e in graph for v in e}}
    ids={p:i for i,p in enumerate(sorted(set().union(*(set(combinations(sorted(s),2)) for s in incident.values()))),1)}
    def lt(a,b):
        return ids[a,b] if a<b else -ids[b,a]
    clauses=[]
    for s in incident.values():
        for a,b,c in combinations(s,3):
            z=(lt(a,b),lt(b,c),lt(c,a))
            clauses.extend([z,tuple(-q for q in z)])
    # Every simple k-edge vertex path must have a descent in its edge ranks.
    for path in paths(graph,k):
        clauses.append(tuple(lt(b,a) for a,b in pairwise(walk(path))))
    if choice is not None:
        assert Counter(choice)==Counter(graph)
        r=rank(choice)
        clauses.extend((i if r[a]<r[b] else -i,) for (a,b),i in ids.items())
    # Exhaust both comparison directions, repeatedly applying unit clauses.
    visits=0
    def possible(C,units):
        nonlocal visits
        visits+=1
        while units:
            if any(-x in units for x in units): return False
            pending=set()
            reduced=[]
            for c in C:
                if units.isdisjoint(c):
                    t=tuple(x for x in c if -x not in units)
                    if not t:return False
                    if len(t)==1:pending.add(t[0])
                    else:reduced.append(t)
            C,units=reduced,pending
        if not C:return True
        score=Counter()
        for c in C:
            for x in c:score[abs(x)]+=8 if len(c)==2 else 1
        pivot=max(score,key=score.get)
        return possible(C,{pivot}) or possible(C,{-pivot})
    answer=not possible(clauses,{c[0] for c in clauses if len(c)==1})
    print('edges',len(graph),'k',k,'fixed order?',choice is not None,'obstruction?',answer,'nodes',visits,flush=True)
    return answer

if __name__=='__main__':
    assert obstruction(G,2) and not obstruction(G,3)
    assert obstruction(H,3) and not obstruction(H,4)
    assert not obstruction(H,4,h)
    assert obstruction(E,5,AB)
    assert not obstruction(E,5,mixed)
    assert obstruction(E,4)
