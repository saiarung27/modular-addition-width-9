"""A standalone check of the known width-16 control for MAIS-O62.

Only integer arithmetic is needed. We use 6 times the hidden lookup entries
and 18 times the readout entries in Z[t]/(t^12-t^6+1), t = exp(2*pi*i/36).
Sources and the trigonometric derivation are in the paper, Section 2.
"""
from itertools import product
from functools import lru_cache

def reduce_poly(a):
    v = list(a) + [0]*max(0,12-len(a))
    for i in range(len(v)-1, 11, -1):
        v[i-6] += v[i]
        v[i-12] -= v[i]
    return tuple(v[:12])

def scalar(n):
    return (n,) + (0,)*11

def add(*items):
    return tuple(map(sum, zip(*items)))

def scale(n, u):
    return tuple(n*t for t in u)

@lru_cache(None)
def mul(a,b):
    c = [0]*23
    for i,x in enumerate(a):
        if x:
            for j,y in enumerate(b):
                c[i+j] += x*y
    return reduce_poly(c)

def root(n):
    return reduce_poly([0]*(n%36)+[1])

def cos2(n):
    return add(root(4*n),root(-4*n))

def sin2(n):
    return add(root(4*n-9),scale(-1,root(-4*n-9)))

D = range(9)

def network():
    # Each triple stores scaled u(a), v(b), w(c), all real at our chosen t.
    bias = [scalar(2) for c in D]
    units = []
    for j in range(3):
        units.append(([scalar(6*(a%3==j)-2) for a in D],
                      [scalar(6*(b%3==j)-3) for b in D],
                      [scalar(6 if c%3==2*j%3 else -3) for c in D]))
    for k in (1,2,4):
        C = [cos2(k*a) for a in D]
        S = [sin2(k*a) for a in D]
        u = [scale(3,x) for x in C]
        v = [scale(3,x) for x in S]
        units.extend([(u,u,C), (v,[scale(-1,x) for x in v],C),
                      (u,v,S), (v,u,S)])
        bias = [add(b,scale(-2,add(c,s))) for b,c,s in zip(bias,C,S)]
    return [([scalar(6)]*9, [scalar(0)]*9, bias)] + units

def errors(net):
    count = 0
    for a,b in product(D,repeat=2):
        h = [add(u[a],v[b]) for u,v,w in net]
        h2 = [mul(t,t) for t in h]
        for c in D:
            y = add(*(mul(t,w[c]) for t,(_,_,w) in zip(h2,net)))
            if y != scalar(6*6*18*int((a+b)%9==c)):
                count += 1
    return count

if __name__ == '__main__':
    net = network()
    if len(net)!=16 or errors(net):
        raise SystemExit('FAIL: control')
    print('PASS: known width 16, all 81 inputs and all 729 scalar identities')
    counts = [errors(net[:i]+net[i+1:]) for i in range(len(net))]
    if min(counts)==0:
        raise SystemExit('Unexpected exact deletion')
    print('PASS: all 16 direct deletions fail (readout held fixed)')
    print('Incorrect scalar identities per deletion:', counts)
