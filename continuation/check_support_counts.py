"""Finite rank bookkeeping only. The tensor lemmas are paper arguments."""
from itertools import product
from collections import Counter

def need(cond, detail):
    if not cond:
        raise ValueError(detail)

def possible(d, other, t, m):
    # d counts diagonal directions in the small configuration.
    # It has 4 + other ranks and t ordinary columns. Each full pair
    # has at least m positions by the global minimum support definition.
    if d == 0:
        return {'empty'} if t == 0 else set()
    out = set()
    for a, b in product(range(3), repeat=2):
        if a+b != d:
            continue
        # Two separately supported diagonal subspaces.
        cost = lambda x: [0, 2, max(m, 3)][x]
        if cost(a)+cost(b) <= t and sum(bool(x) for x in (a,b)) <= other:
            out.add('split' if a and b else 'single')
    # Joint component containing four units costs at least seven.
    if other >= 3 and (d < 3 or t >= m):
        out.add('joint')
    return out

def analyze(s,m):
    t = 11-s
    return {(d,e): (a,b) for d,e in product(range(5), repeat=2) if d+e==t
            and (a:=possible(d,e,t,m)) and (b:=possible(e,d,t,m))}

def run():
    # Cases involving deficit four at support sizes four/five.
    for m in (4,5):
        for d in range(5):
            if d+4 == 11-m:
                # If all four diagonal directions are available, splitting
                # would require two full supports on the complement.
                need(2*m > 11-m, m)
                need(('joint' in possible(4,d,11-m,m)) == (m == 4), (m,d))
    need(analyze(5,5) == {(3,3):({'joint'},{'joint'})}, analyze(5,5))
    large = {(s,d,e) for s in range(6,12) for d,e in analyze(s,6)}
    need(large == {(11,0,0),(9,1,1),(7,2,2)}, large)
    # Consequences of the local requirement that every omission consists of
    # at most one pure doublet in each other pair. All other positions are dense.
    layouts = Counter()
    for a,b,c in product(range(12), repeat=3):
        pure = [a,b,c]
        if sum(pure)>11 or any(pure[j] not in (0,2) for i in range(3)
                              for j in range(3) if j!=i):
            continue
        sizes = [11-sum(pure)+n for n in pure]
        need(set(sizes) <= {7,9,11},sizes)
        layouts[(sum(pure)//2,11-sum(pure))]+=1
    need(layouts == {(0,11):1,(1,9):3,(2,7):3,(3,5):1},layouts)
    # For the support-five contradiction, doubling maps predecessor to
    # missing label and missing label to successor, in one 3-cycle.
    I=(1,2,4,5,7,8)
    for k in I:
        i=2*k%9
        j=2*i%9
        need(2*j%9==(-k)%9,(k,i,j))
        exterior={k,-k%9,j,-j%9}
        need([(r,s) for r,s in product(exterior,repeat=2)
              if (r+s)%9==i]==[(k,k)],(k,i,j))
    print('PASS: support 5 forces deficits 3,3 and joint components')
    print('PASS: candidate counts for minimum >= 6',sorted(large))
    print('PASS: (doublets, core size) and labeled counts',sorted(layouts.items()))
    print('PASS: all six orientations of the missing-frequency square')
    print('Scope: integer consequences only. No proof of the tensor lemmas.')
if __name__ == '__main__':
    run()
