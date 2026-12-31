"""A positive rational pair. Check raw joint moments by Gaussian recursion."""
from fractions import Fraction as Q
from functools import cache
from itertools import combinations_with_replacement as multisets

def need(x):
    if not x:
        raise ValueError("example check")

def example():
    n = 7
    indices = range(9)
    xs = range(n)
    f = (6, -1, -1, -1, -1, -1, -1, -1, 1)
    means = [[int(i == j+1 or i == 8) for j in xs] for i in indices]
    need(sum(f) == 0 and sum(c*c for c in f) == 44)
    need(all(sum(f[i]*means[i][j] for i in indices) == 0 for j in xs))
    # The unreflected and reflected conditional covariances.
    def cov(b, i, j, k):
        return (100+i)*int(j==k) + Q(b*f[i],22)*(21*int(j==k)-1)
    for i in indices:
        # Eigenvalues along the all-ones vector and on its perpendicular.
        need(100+i+Q(f[i]*14,22)>0 and 100+i+Q(f[i]*21,22)>0)
    need(cov(0,0,0,0)!=cov(1,0,0,0))
    @cache
    def raw(b, i, multi):
        if not multi:
            return Q(1)
        j, tail = multi[0], multi[1:]
        return means[i][j]*raw(b,i,tail) + sum(
            cov(b,i,j,k)*raw(b,i,tail[:t]+tail[t+1:]) for t,k in enumerate(tail))
    def moment(b, multi):
        return sum(raw(b,i,multi) for i in indices)/9
    tests = [m for d in range(1,5) for m in multisets(xs,d)]
    need(len(tests)==329 and all(moment(0,m)==moment(1,m) for m in tests))
    a, b = (moment(flag,(0,)*5) for flag in (0,1))
    need(a!=b)
    print("329 equal joint moments through degree four, two distinct positive lists")
    print("fifth moments along the first coordinate",a,b,"difference",b-a)
    # A doubled displacement does preserve the linear constraints, but
    # no longer preserves the fourth moment.
    need(all(moment(0,m)==moment(2,m) for m in tests if len(m)<=3))
    need(moment(0,(0,)*4)!=moment(2,(0,)*4))
    print("rejected a double displacement at order four")

if __name__=="__main__":
    example()
