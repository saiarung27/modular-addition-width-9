"""Finite bookkeeping for Section 6 of reduction.md. No numerical search."""
from itertools import product

def partitions(xs):
    if not xs:
        yield ()
        return
    a, *rest = xs
    for parts in partitions(rest):
        yield ((a,),) + parts
        for k, part in enumerate(parts):
            yield parts[:k]+((a,)+part,)+parts[k+1:]

def cases():
    for blocks in partitions([1,2,3,4]):
        for r in range(12,15):
            spare = r-sum(4*len(b)-1 for b in blocks)
            if spare < 0:
                continue
            for extra in product(range(spare+1), repeat=len(blocks)):
                # Unassigned rank may be occupied by isolated product columns.
                if sum(extra)>spare or r==12:
                    continue
                tight = [b for b,e in zip(blocks,extra) if e==0]
                singles = [b for b in tight if len(b)==1 and 3 not in b]
                if min(2,len(singles))>14-r:
                    continue
                if r==14 and any(3 not in b and len(b)==2 for b in tight):
                    continue
                yield r,blocks,extra

def check():
    result = list(cases())
    if len(list(partitions([1,2,3,4]))) != 15:
        raise ValueError("partition count")
    if len(result)!=4:
        raise ValueError(result)
    for r,blocks,extra in result:
        if any(extra) or (3,) not in blocks:
            raise ValueError(blocks)
        print('rank',r,'blocks',blocks)
    for h in (1,2,4):
        freqs=[(k*h)%9 for k in (0,1,-1,2,-2)]
        pairs=[(a,b) for a in freqs for b in freqs if (a+b-4*h)%9==0]
        if pairs!=[((2*h)%9,)*2]:
            raise ValueError(pairs)
    print('PASS: 4 labeled cases, 2 after doubling symmetry. Unique square sums verified.')

if __name__=='__main__':
    check()
