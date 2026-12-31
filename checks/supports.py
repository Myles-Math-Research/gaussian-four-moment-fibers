"""Exact local certificates for the block construction. Python >= 3.11.

Run without arguments for the complete list. A single integer 4..13
restricts the last block size. No files, numerical linear algebra or
nonstandard packages are needed.
"""
from itertools import combinations, combinations_with_replacement as mon, product
from math import comb, prod
from random import Random
import sys

CASES = ('3', '4', '21+12', '31+22+13', '111', '211+121+112', '1111')
SEEDS = {(4, '211+121+112'): 1338, (5, '211+121+112'): 1338, (11, '3'): 1338}

def require(ok, what):
    if not ok:
        raise ArithmeticError(what)

def local(s):
    return max(s-2, 2*s-8)

def edge(s):
    return 2*s-(1 if s <= 7 else 2)

def dimension(n,d):
    return comb(n+d-1,d)

def indices(ds, groups):
    for d in ds:
        for m in product(*(mon(g,e) for g,e in zip(groups,d))):
            yield sum(m,())

def cube(v):
    return {m:(1 if len(set(m))==1 else 3 if len(set(m))==2 else 6)
             * prod(v[i] for i in m) for m in mon(v,3)}

def mult(f,u,index):
    return {index[v]:a for m,a in f.items() if (v:=tuple(sorted(m+u))) in index}

def system(s,tag):
    ds=[tuple(map(int,d)) for d in tag.split('+')]
    d=sum(ds[0])
    t=len(ds[0])
    require(ds==[m for m in product(range(1,d+1),repeat=t) if sum(m)==d][::-1],
            'incomplete support')
    p=5 if d==4 and t<=2 else 2
    seed=SEEDS.get((s,tag),1337)
    rng=Random(seed)
    sizes=(10,)*(t-1)+(s,)
    n=sum(sizes)
    groups=[range(sum(sizes[:j]),sum(sizes[:j+1])) for j in range(t)]
    row={m:i for i,m in enumerate(indices(ds,groups))}
    nr=sum(prod(dimension(b,u) for b,u in zip(sizes,v)) for v in ds)
    require(len(row)==nr,'monomial row count')
    types,quads,powers=[],[],[]
    qcount=powercount=0
    for i,j in mon(range(t),2):
        r=local(sizes[i]) if i==j else edge(sizes[j])
        g=tuple(groups[i]) if i==j else tuple(groups[i])+tuple(groups[j])
        support=list(mon(g,2)) if i==j else list(product(groups[i],groups[j]))
        assign=tuple((i==h)+(j==h) for h in range(t))
        # For products count independently by multidegrees of multipliers.
        qcount+=r*sum(prod(dimension(b,e-a) for b,e,a in zip(sizes,v,assign))
                      for v in ds if all(e>=a for e,a in zip(v,assign)))
        # A cube times a variable belongs to the union of their block sets.
        if d==3:
            powercount+=r if len({i,j})==t else 0
        elif t==len({i,j}):
            powercount+=r*n
        elif t==len({i,j})+1:
            powercount+=r*(n-len(g))
        for _ in range(r):
            Q={m:rng.randrange(p) for m in support}
            a={k:rng.randrange(p) for k in g}
            types.append(assign)
            for u in mon(range(n),d-2):
                c=mult(Q,u,row)
                if c: quads.append(c)
            if t>len({i,j})+d-3:
                continue
            f=cube(a)
            for u in mon(range(n),d-3):
                c=mult(f,u,row)
                if c: powers.append(c)
    require(qcount==len(quads) and powercount==len(powers),'monomial column count')
    minus=0
    if d==4:
        minus=sum(tuple(a+b for a,b in zip(v,w)) in ds for v,w in combinations(types,2))
    cols=quads+powers
    require(len(cols)-minus<=nr,'insufficient row capacity')
    return nr, cols, minus, p, seed

def rank(n, cols, p):
    # Highest digit first. One bit for F2, one hexadecimal digit for F5.
    pivots={}
    if p==2:
        for col in cols:
            z=sum((v%2)<<j for j,v in col.items())
            while z:
                pos=z.bit_length()-1
                if pos not in pivots:
                    pivots[pos]=z
                    break
                z^=pivots[pos]
        return len(pivots)
    require(p==5,'unsupported field')
    ones=((1<<(4*n))-1)//15
    hi,bias=8*ones,3*ones
    def add(a,b):
        z=a+b
        return z-5*(((z+bias)&hi)>>3)
    for col in cols:
        z=sum((v%5)<<(4*j) for j,v in col.items())
        while z:
            pos=(z.bit_length()-1)&~3
            a=z>>pos
            if pos not in pivots:
                v=[0,z]
                for _ in range(3):
                    v.append(add(z,v[-1]))
                pivots[pos]=[v[-b*pow(a,-1,5)%5] for b in range(5)]
                break
            z=add(z,pivots[pos][a])
    return len(pivots)

def main():
    for a,b in product(range(5),repeat=2):
        require(a+b-5*(((a+b+3)&8)>>3)==(a+b)%5,'digit control')
    for p in [2,5]:
        c=[{0:1,1:2},{1:1,3:1},{0:2,1:7,3:3}]
        require(rank(4,c,p)==2 and rank(4,c+[{2:1}],p)==3,'rank control')
    count=0
    for s in (range(4,14) if len(sys.argv)==1 else map(int,sys.argv[1:])):
        require(4<=s<=13,'block size')
        for tag in CASES:
            n,cols,minus,p,seed=system(s,tag)
            r=rank(n,cols,p)
            print(f"s={s:2d} | {tag:11s} | p={p} seed={seed} | rows={n:5d} "
                  f"cols={len(cols):5d} skew={minus:4d} rank={r:5d}",flush=True)
            require(r==len(cols)-minus,'unexpected rank')
            count+=1
    print('PASS', count, 'support tests')

if __name__=='__main__':
    main()
