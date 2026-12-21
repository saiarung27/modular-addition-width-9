"""Certify that even refitting the readout cannot repair a single deletion
from exact.network(). Proof uses a nonzero minor modulo 109.
"""
from itertools import product
from pathlib import Path
import sys
sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from exact import network, D

P = 109
if any(P % k == 0 for k in range(2,11)):
    raise ArithmeticError('modulus must be prime')
t = next(k for k in range(2,P) if (k**12-k**6+1)%P==0)

def evaluate(poly):
    return sum(x*pow(t,i,P) for i,x in enumerate(poly))%P

def rank(rows):
    pivots = {}
    for initial in rows:
        row = list(initial)
        for i in range(len(row)):
            n = row[i] % P
            if n == 0:
                continue
            if i not in pivots:
                pivots[i] = [(v * pow(n,-1,P))%P for v in row]
                break
            row = [(v-n*w)%P for v,w in zip(row,pivots[i])]
    return len(pivots)

def check():
    net = network()
    pairs = list(product(D,repeat=2))
    H = [[(evaluate(u[a])+evaluate(v[b]))**2%P for u,v,_ in net]
         for a,b in pairs]
    Y = [[int((a+b)%9==c) for c in D] for a,b in pairs]
    if rank(H)!=16:
        raise ArithmeticError('failed independence check')
    for i in range(16):
        reduced=[row[:i]+row[i+1:] for row in H]
        if rank([a+b for a,b in zip(reduced,Y)])<=15:
            raise ArithmeticError(('inconclusive minor',i))
    print(f'PASS: 16 independent columns, 16 deletion obstructions, prime {P}, t={t}')

if __name__=='__main__':
    check()
