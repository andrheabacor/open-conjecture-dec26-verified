"""Independent finite witness audit. Pass the single Lean source as argv[1]. No external libraries."""
from collections import Counter
from itertools import combinations
from pathlib import Path
import hashlib, re, sys, json

assert __debug__
data=Path(sys.argv[1]).read_bytes()
assert hashlib.sha256(data).hexdigest()=='e115dfffbf508ff1a8cf9ca3899f048b03ec95631ce7388b9c548e802f7ccb4a'
source=data.decode().replace('\r','')

class Reader:
    def __init__(self,x): self.x=x
    def take(self,n):
        self.x,low=divmod(self.x,2**n)
        return low
    def many(self,n,width): return tuple(self.take(width) for _ in range(n))

def readblock(z,r):
    b=Reader(z)
    for _ in range(b.take(8)):
        op=b.take(2)
        if op==0: yield 'branch',b.take(8)
        if op==1:
            depth,col,n=b.take(5),b.take(8),b.take(5)
            yield 'reuse',depth,col,b.many(r,5),b.many(n,5)
        if op==2:
            threshold=b.take(12)
            yield 'cut',threshold,b.many(r,12)
        if op==3:
            reserve,n=b.take(3),b.take(19)
            yield 'win',b.many(reserve,8),b.many(n,42)
    assert b.x==0

def rejects(f,*args):
    try: f(*args)
    except AssertionError: return
    raise ValueError('negative control was accepted')

def audit(r,k):
    R=range(r)
    d=r-1
    masks=[frozenset(i for i in R if v>>i&1) for v in range(2**r)]
    tally=Counter()
    def stop(word,columns,F,real):
        assert real and len(columns)==k
        if word>>41:
            assert any(sum(i in col for col in columns)<d for i in R)
            return 'underfull'
        i,y,z,*X=Reader(word).many(d+3,5)
        assert i in R and y<k and z<k and i not in columns[z]
        assert len(columns[y])>=len(columns[z])+2
        assert len(set(X))==d and z not in X and all(x<k and (i,x,y) in F for x in X)
        return 'exchange'
    def candidates(w,cols,F):
        A=Reader(w).many(r,5)
        assert len(set(A))==r and all(x<len(cols) and i not in cols[x] for i,x in enumerate(A))
        for i in R:
            for j in range(i):
                x,y=A[i],A[j]
                if j not in cols[x] or i not in cols[y]: continue
                if F.get((i,x,y),j)!=j or F.get((j,y,x),i)!=i:continue
                yield F|{(i,x,y):j,(j,y,x):i}
    def remaining(cols):
        return [max(0,d-sum(i in col for col in cols)) for i in R]
    def win(cols,vs,ws):
        remain=remaining(cols)
        for j,v in enumerate(vs,len(cols)):
            assert j+sum(remain[i] for i in R if i not in masks[v])<k
        avail=tuple(masks[v] for v in reversed(vs))+cols
        todo=[{}]
        for w in ws:
            assert todo
            F=todo.pop()
            if w>=2**40:
                kind=stop(w,avail,F,not vs)
                tally[kind]+=1
                # Turn a short row into an (impossible) all-zero exchange.
                # For exchanges replace z by y, and separately disallow exactness.
                bad=2**40 if w>>41 else (w&~(31<<10))|(((w>>5)&31)<<10)
                rejects(stop,bad,avail,F,True)
                rejects(stop,w,avail,F,False)
                tally['bad_stops_rejected']+=2
            else:
                if not tally['trial']:rejects(lambda:list(candidates(0,avail,F)))
                todo.extend(reversed(list(candidates(w,avail,F))))
                tally['trial']+=1
        assert not todo
    def cut(cols,done,t,w):
        assert sum(x*y for x,y in zip(remaining(cols),w))<t*max(k-len(cols),0)
        assert all(v in done or sum(w[i] for i in mask)>=t for v,mask in enumerate(masks))
    def reuse(cols,stack,j,v,rows,indices):
        assert j<len(stack)
        earlier,banned=stack[-1-j]
        assert v in banned and set(rows)==set(R)
        expected=(masks[v],)+earlier
        # Zero high digits can be omitted from the integer encoding.
        indices=indices+(0,)*(len(expected)-len(indices))
        assert len(indices)==len(expected)==len(set(indices))
        assert all(0<=a<len(cols) and cols[a]=={rows[i] for i in e} for a,e in zip(indices,expected))
    def boundary(n,z):
        b=Reader(z)
        path=[(b.take(8),b.take(2**r)) for _ in range(n)]
        frames=[]
        cols=()
        for v,done in reversed(path):
            if frames:cols=(masks[v],)+cols
            else:assert v==0
            frames.append((cols,{v for v in range(2**r) if done>>v&1}))
        assert b.x==0
        return frames
    pat=rf'lemma seg{r}_{k}_(\d+) : OK {r} {d} {k} \(stk {r} (\d+) (0x[0-9a-f]+)\) :=\s+piece \[(.*?)\] seg{r}_{k}_(\d+) \(by decide \+kernel\)'
    segments=sorted((int(i),int(n),int(z,16),s,int(nextid)) for i,n,z,s,nextid in re.findall(pat,source,re.S))
    assert segments and len(segments)==source.count(f'lemma seg{r}_{k}_')-1
    stack=[((),set())]
    for ix,(i,n,z,s,nextid) in enumerate(segments):
        assert ix==i and nextid==ix+1 and stack==boundary(n,z)
        for word in s.split(','):
            for op,*args in readblock(int(word,16),r):
                cols,done=stack[-1]
                tally[op]+=1
                if op=='branch':
                    stack.append(((masks[args[0]],)+cols,done.copy()))
                    continue
                if op=='reuse':
                    reuse(cols,stack,*args)
                    if tally[op]==1:rejects(reuse,cols,stack,*args[:2],(0,)*r,args[3])
                if op=='cut':
                    cut(cols,done,*args)
                    if tally[op]==1:rejects(cut,cols,done,0,args[1])
                if op=='win':win(cols,*args)
                stack.pop()
                if stack:stack[-1][1].add(masks.index(cols[0]))
    assert not stack and all(tally[x] for x in ('trial','cut','reuse','exchange','underfull'))
    tally['segments']=len(segments)
    tally['instructions']=sum(tally[x] for x in ('branch','reuse','cut','win'))
    assert tally['branch']+1==tally['reuse']+tally['cut']+tally['win']
    return tally

for r,k in ((5,9),(6,12)):
    print(r,k,json.dumps(audit(r,k),sort_keys=True))
