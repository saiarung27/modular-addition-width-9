"""Exact checks for the exceptional-column argument. Python standard library."""
from itertools import product

PRIMITIVE = (1, 2, 4, 5, 7, 8)

def require(test, context):
    if not test:
        raise ArithmeticError(context)

def reduce9(coeff):
    # z^9 = 1 and Phi_9(z) = z^6+z^3+1 = 0.
    a = list(coeff)
    for i in (8, 7, 6):
        a[i-3] -= a[i]
        a[i-6] -= a[i]
    return tuple(a[:6])

def det81(sign, k):
    # 81 times (mean^2 - |coefficient at k|^2).
    a = [sum(sign)**2]+[0]*8
    for i,j in product(range(9),repeat=2):
        a[k*(i-j)%9] -= sign[i]*sign[j]
    return reduce9(a)

def run():
    for k in PRIMITIVE:
        sums = {(a,b) for a in PRIMITIVE for b in PRIMITIVE if (a+b-k)%9==0}
        expected = {(-4*k%9, -4*k%9), (2*k%9,-k%9), (-k%9,2*k%9)}
        require(sums==expected,(k,sums))
    counts={3:0,6:0}
    seen=0
    for w in product((-1,1), repeat=9):
        if abs(sum(w))==9 or len({sum(w[i::3]) for i in range(3)})!=1:
            continue
        counts[w.count(1)]+=1
        for k in PRIMITIVE:
            d=det81(w,k)
            require(d[0]%4==1 and any(d),(w,k,d))
            seen+=1
    require(counts=={3:27,6:27} and seen==324,(counts,seen))
    # A unit point mass has equal mean and harmonic magnitudes.
    require(not any(det81((1,)+(0,)*8,2)),'singular control')
    print('PASS: 6 frequency lists, 54 signed patterns, 324 nonzero determinants, 1 singular control')

if __name__=='__main__':
    run()
