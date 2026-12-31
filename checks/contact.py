"""Exact modular witnesses for the homogenized four-moment contact test.

Run python -B checks/contact.py [n [k]] from the project root.
Use 1009 through dimension 11 and 503 above. The default tests the largest
admissible k for n in 7,...,15. Use 'all' to check smaller k too. Requires NumPy.
"""
import os
for name in ("OPENBLAS_NUM_THREADS", "OMP_NUM_THREADS", "MKL_NUM_THREADS",
             "BLIS_NUM_THREADS", "VECLIB_MAXIMUM_THREADS", "NUMEXPR_NUM_THREADS"):
    os.environ[name] = "1"

from itertools import combinations_with_replacement as multisets
from math import comb, isqrt, prod
import sys
import numpy as np

P = 1009
DT = np.int32


def check(ok, label):
    if not ok:
        raise ValueError(label)


def reduce_rows(matrix):
    """Gauss-Jordan over F_P. Return the pivot rows, indices and free columns.

    The subtraction buffer stores signed integers. Reduce the pivot column
    and pivot row before each update. A stored entry receives at most width
    updates of size (P-1)^2. Pivot row rescaling uses reduced entries only.
    """
    a = np.asarray(matrix, dtype=DT).copy()
    a %= P
    rows, width = a.shape
    check(width * (P - 1)**2 + P < np.iinfo(DT).max, "row arithmetic bound")
    active = np.ones(rows, dtype=bool)
    buffer = np.empty_like(a)
    pivrows, pivcols, free = [], [], []
    for j in range(width):
        col = a[:, j] % P
        choices = np.flatnonzero(active & (col != 0))
        if not choices.size:
            free.append(j)
            continue
        i = int(choices[0])
        pivot = (a[i, j:] % P) * pow(int(col[i]), -1, P) % P
        np.multiply(col[:, None], pivot[None, :], out=buffer[:, j:])
        a[:, j:] -= buffer[:, j:]
        a[i, j:] = pivot
        pivrows.append(i)
        pivcols.append(j)
        active[i] = False
    check(not np.any(a[active] % P), "residual rows")
    reduced = a[pivrows] % P
    check(np.array_equal(reduced[:, pivcols], np.eye(len(pivcols), dtype=DT)),
          "pivot block")
    return reduced, pivcols, free


def annihilators(transpose, target):
    """Right kernel of transpose, equivalently the quartic annihilators."""
    r, piv, free = reduce_rows(transpose)
    check(len(piv) == target, f"tangent rank {len(piv)} vs {target}")
    normals = np.zeros((len(free), transpose.shape[1]), dtype=DT)
    normals[:, free] = np.eye(len(free), dtype=DT)
    normals[:, piv] = (-r[:, free].T) % P
    return normals


def product(f, g):
    h = {}
    for i, a in f.items():
        for j, b in g.items():
            m = tuple(sorted(i + j))
            h[m] = (h.get(m, 0) + a*b) % P
    return h


def coefficients(n, k):
    """A fixed integer sequence. Each case starts anew."""
    seed = 91173 + 100*n + k
    while True:
        seed = (48271 * seed) % 2147483647
        yield seed % P


def build(n, k):
    # 0 denotes z. The other variables are numbered 1 through n.
    x = range(1, n+1)
    q = list(multisets(range(n+1), 2))
    u = list(multisets(x, 2))
    quartics = list(multisets(range(n+1), 4))
    pos = {m: i for i, m in enumerate(quartics)}
    lmat = np.zeros((k, n+1), dtype=DT)
    bmat = np.zeros((k, len(q)), dtype=DT)
    tr = np.zeros((k*len(q), len(quartics)), dtype=DT)
    stream = coefficients(n, k)
    for i in range(k):
        # All unnormalized weights are 1. Sample each covariance entry once.
        a = {(0,): 1, **{(j,): next(stream) for j in x}}
        a2 = product(a, a)
        B = a2.copy()
        for j, h in u:
            B[j, h] = (B[j, h] + (1 if j == h else 2)*next(stream)) % P
        lmat[i] = list(a.values())
        bmat[i] = [B[m] for m in q]
        B2, a4 = product(B, B), product(a2, a2)
        cubic = product(a, {m: (3*B[m] - 2*a2[m]) % P for m in q})
        base = i*len(q)
        tr[base] = [(3*B2[m]-2*a4[m]) % P for m in quartics]
        for j in x:
            for m, c in cubic.items():
                tr[base+j, pos[tuple(sorted((j,) + m))]] = c
        for r, v in enumerate(u):
            for m, c in B.items():
                tr[base+n+1+r, pos[tuple(sorted(v + m))]] = c
    multiply = np.array([[pos[tuple(sorted(v+m))] for m in q] for v in u])
    return lmat, bmat, tr, multiply, pos[1, 1, 1, 1]


def check_evaluations(n, k, lmat, bmat, tr, multiply, test):
    """Check all columns at three points by differentiating raw moments.

    This diagnostic uses the unexpanded covariance and a centered difference
    stencil exact up to degree four. The rank proof uses the full matrices.
    """
    def moment(a, s):
        return (a**4 + 6*a*a*s + 3*s*s) % P

    def slope(f):
        return (f(-2) - 8*f(-1) + 8*f(1) - f(2)) * pow(12, -1, P) % P

    for shift in (0, 1, 7):
        point = [(j*j + 3*j + shift) % P for j in range(n+1)]

        def evaluations(d, start):
            return np.array([prod(point[j] for j in m) % P
                             for m in multisets(range(start, n+1), d)], dtype=DT)

        v4, v2, pure = evaluations(4, 0), evaluations(2, 0), evaluations(2, 1)
        check(np.array_equal(v4[multiply], (pure[:, None] * v2[None, :]) % P),
              "monomial products")
        check(v4[test] == point[1]**4 % P, "transverse monomial")
        stream = coefficients(n, k)
        linear, quadratic, columns = [], [], []
        for _ in range(k):
            a = point[0] + sum(next(stream) * y for y in point[1:])
            cov = [(x*y if i == j else 2*x*y) for i, x in enumerate(point[1:])
                   for j, y in enumerate(point[1:]) if i <= j]
            s = sum(next(stream) * z for z in cov)
            linear.append(a % P)
            quadratic.append((a*a+s) % P)
            columns.append(moment(a, s))
            for y in point[1:]:
                columns.append(slope(lambda t: moment(a+t*y, s)) * pow(4, -1, P) % P)
            for z in pure.tolist():
                columns.append(slope(lambda t: moment(a, s+t*z)) * pow(6, -1, P) % P)
        check(np.array_equal((lmat @ np.array(point, dtype=DT)) % P, linear),
              "homogeneous means")
        check(np.array_equal((bmat @ v2) % P, quadratic), "second moments")
        check(np.array_equal((tr @ v4) % P, columns), "raw moment derivatives")


def verify(n, k):
    p = comb(n+2, 2)
    N = comb(n+4, 4)
    target = k*p - comb(k-n-1, 2)
    lmat, bmat, tr, multiply, test = build(n, k)
    check(tr.shape == (k*p, N), "matrix dimensions")
    check(N * (P-1)**2 < np.iinfo(DT).max, "dot-product bound")
    check_evaluations(n, k, lmat, bmat, tr, multiply, test)
    check(len(reduce_rows(lmat)[1]) == n+1, "constant and mean columns")
    check(len(reduce_rows(bmat)[1]) == k, "conditional quadrics")
    normals = annihilators(tr, target)
    # A subset of the normal rows suffices to witness the lower bound.
    selected = normals[:min(4, len(normals))]
    check(not np.any((selected @ tr.T) % P), "normal equations")
    stack = selected[:, multiply].reshape(-1, p)
    check(not np.any((stack @ bmat.T) % P), "contact kernel")
    contact = len(reduce_rows(stack)[1])
    normal_value = next((int(t) for t in selected[:, test] if t), 0)
    print(f"n={n:2d} k={k:2d} p={P:4d} T={target:4d}/{N:4d} null={len(normals):3d} "
          f"used={len(selected)} contact={contact:2d}/{p-k:2d} "
          f"normal(x1^4)={normal_value:4d}", flush=True)
    check(contact == p-k, "contact rank")
    check(normal_value != 0, "transverse normal")


def main():
    global P
    for prime in (1009,503):
        check(all(prime % j for j in range(2, isqrt(prime)+1)), "prime")
    small = np.array([[0, 1, 2, 4], [0, 2, 4, 8], [0, 0, 1, 3]], dtype=DT)
    kernel = annihilators(small, 2)
    check(np.array_equal(kernel, [[1, 0, 0, 0], [0, 2, P-3, 1]]),
          "pivot and free column control")
    check(not np.any((small @ kernel.T) % P), "kernel check control")
    kernel[1, 1] += 1
    check(np.any((small @ kernel.T) % P), "corruption detection control")
    exhaustive = sys.argv[1:] == ["all"]
    dims = range(7, 16) if len(sys.argv) == 1 or exhaustive else [int(sys.argv[1])]
    for n in dims:
        check(7 <= n <= 15, "dimension out of scope")
        P=1009 if n <= 11 else 503
        allowed = range(n+2, ((n+3)*(n+4))//12+1)
        for k in allowed if exhaustive else [allowed[-1] if len(sys.argv) < 3 else int(sys.argv[2])]:
            check(k in allowed, "component count out of scope")
            verify(n, k)


if __name__ == "__main__":
    main()
