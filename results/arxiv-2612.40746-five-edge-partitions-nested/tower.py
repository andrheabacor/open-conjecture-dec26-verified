# explicit family of unlimited depth for theorem 2: cube, then repeatedly replace a vertex of the newest block by (Moebius ladder on 12 vertices minus a vertex)
import os
exec(open(os.path.join(os.path.dirname(__file__),'nest_check.py'),encoding='utf8').read().split('# control: agrees')[0])
ML=[tuple(sorted((i,(i+1)%12))) for i in range(12)]+[(i,i+6) for i in range(6)]
assert not [k for k in three_cuts(12,ML) if 2<=bin(k).count('1')<=10]
n,E=CU; at=0
for lev in range(1,8):
    # delete vertex `at`; block vertices n..n+10 (ladder vertex 11 removed); keep ids by using a dict
    nb=[a+b-at for a,b in E if at in (a,b)]; pt=[a+b-11 for a,b in ML if 11 in (a,b)]
    X=[e for e in E if at not in e]+[(a+n,b+n) for a,b in ML if 11 not in (a,b)]+[(x,y+n) for x,y in zip(nb,pt)]
    lab={x:i for i,x in enumerate(sorted({v for e in X for v in e}))}
    E=norm([(lab[a],lab[b]) for a,b in X]); at=lab[n+3]; n=len(lab)
    S=three_cuts(n,E); nt=[k for k in S if 2<=bin(k).count('1')<=n-2]
    assert all(inner(E,k)%5 in (0,4) for k in nt) and all(bin(k).count('1')%10 in (1,7) for k in nt)
    try: P=fast(E); assert P and valid(E,P); r='checked 5-partition'
    except Out: r='search undecided'
    print('level',lev,'vertices',n,'edges',len(E),'nontrivial sides',len(nt),'nesting depth',depth(nt),r,flush=True)
