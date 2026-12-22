"""Independent checks of the displayed formulas in the paper draft (SymPy).

Every identity is recomputed from the definitions, not copied from the Lean files.
These checks support the text. The proof of the theorem is in formal/.
"""
from itertools import product
from math import cos, sin, pi
from sympy import symbols, expand, simplify, together, Poly, factor, cancel, Rational

# --- Section 2: the sixteen units, all 729 equations, in floating point -------------------
units = []
for k in (1, 2, 4):
    C = [cos(2*pi*k*a/9) for a in range(9)]; S = [sin(2*pi*k*a/9) for a in range(9)]
    units += [(C, C, [x/9 for x in C]), (S, [-x for x in S], [x/9 for x in C]),
              (C, S, [x/9 for x in S]), (S, C, [x/9 for x in S])]
const = [-sum(2/9*(cos(2*pi*k*c/9)+sin(2*pi*k*c/9)) for k in (1, 2, 4)) + 1/9 for c in range(9)]
for j in range(3):
    units.append(([(a % 3 == j)-1/3 for a in range(9)], [(b % 3 == j)-1/2 for b in range(9)],
                  [1/3 if (c-2*j) % 3 == 0 else -1/6 for c in range(9)]))
units.append(([1]*9, [0]*9, const))
assert len(units) == 16
err = max(abs(sum(w[c]*(u[a]+v[b])**2 for u, v, w in units) - ((a+b-c) % 9 == 0))
          for a, b, c in product(range(9), repeat=3))
assert err < 1e-12
print("Section 2: sixteen units, 729 equations, max error %.1e" % err)

# --- the rows (sq): coefficients of q at 2p and 3p by enumeration ----------------------------
I = {1, 2, 4, 5, 7, 8}
def pairs(k): return sorted(tuple(sorted((r, (k-r) % 9))) for r in I if (k-r) % 9 in I)
for p in I:
    m = lambda n: (n*p) % 9
    assert pairs(m(2)) == sorted([(m(1), m(1))] + 2*[tuple(sorted((m(4), m(-2))))])
    assert pairs(m(3)) == sorted(2*[tuple(sorted(t)) for t in
                                    [(m(1), m(2)), (m(4), m(-1)), (m(-2), m(-4))]])
print("Rows q(2p) and q(3p): correct for all six p")

s, c, al, be = symbols('s c alpha beta')
def names(prefix, keys): return dict(zip(keys, symbols(' '.join(prefix+str(i) for i in range(len(keys))))))

# --- two doublets --------------------------------------------------------------------------------
z = names('z', ['p', '-p', '2', '4']); a = names('a', ['p', '-p', '2', '4', '2c', '4c'])
b = names('b', ['p', '-p', '2', '4', '2c', '4c'])
L = {k: s-z[k] for k in z}
xx = {'p': a['p']/L['p'], '-p': a['-p']/L['-p'], '2': a['2']/L['2'], '-2': a['2c']/L['2'],
      '4': a['4']/L['4'], '-4': a['4c']/L['4']}
xx = {k: al*v for k, v in xx.items()}
yy = {'p': b['p']/L['p'], '-p': b['-p']/L['-p'], '2': b['2']/L['2'], '-2': b['2c']/L['2'],
      '4': b['4']/L['4'], '-4': b['4c']/L['4']}
yy = {k: be*v for k, v in yy.items()}
r1 = xx['p']**2+2*xx['4']*xx['-2']+2*c*xx['2']; r2 = xx['-p']**2+2*xx['-4']*xx['2']+2*c*xx['-2']
R = (a['2c']*a['p']**2*L['2']*L['4']*L['-p']**2 - a['2']*a['-p']**2*L['2']*L['4']*L['p']**2
     + 2*(a['4']*a['2c']**2-a['4c']*a['2']**2)*L['p']**2*L['-p']**2)
mult = L['p']**2*L['-p']**2*L['2']*L['4']/al
assert cancel(together((a['2c']*r1-a['2']*r2)*mult - al*R)) == 0
P = b['p']*b['2']*L['-p']*L['4']+b['4']*b['-p']*L['p']*L['2']+b['2c']*b['4c']*L['p']*L['-p']
D = L['p']*L['-p']*L['2']*L['4']
row = 2*(yy['p']*yy['2']+yy['4']*yy['-p']+yy['-2']*yy['-4'])
assert cancel(together(row*D/be**2 - 2*P)) == 0
assert Poly(expand(P*R), s).degree() <= 6
assert expand(P.subs(s, z['p']) - b['p']*b['2']*(z['p']-z['-p'])*(z['p']-z['4'])) == 0
assert expand(R.subs(s, z['p']) - a['2c']*a['p']**2*(z['p']-z['2'])*(z['p']-z['4'])*(z['p']-z['-p'])**2) == 0
print("Two doublets: R, P, degree 6 and both values at the nonreal pole")

# --- one doublet --------------------------------------------------------------------------------
K = ['p', '2', '-2', '4', '-4']
z = names('z', K); b = names('b', K+['pc']); a = names('a', K+['pc']); L = {k: s-z[k] for k in K}
y = {k: be*b[k]/L[k] for k in K}; y['-p'] = be*b['pc']/L['p']
x = {k: al*a[k]/L[k] for k in K}; x['-p'] = al*a['pc']/L['p']
r1 = y['-4']**2+2*y['2']*y['-p']+2*c*y['p']; r2 = y['4']**2+2*y['-2']*y['p']+2*c*y['-p']
R = (b['pc']*b['-4']**2*L['p']*(L['2']*L['-2']*L['4'])**2 - b['p']*b['4']**2*L['p']*(L['2']*L['-2']*L['-4'])**2
     + 2*b['pc']**2*b['2']*L['2']*(L['-2']*L['4']*L['-4'])**2 - 2*b['p']**2*b['-2']*L['-2']*(L['2']*L['4']*L['-4'])**2)
M = L['2']*L['-2']*L['4']*L['-4']
assert cancel(together((b['pc']*r1-b['p']*r2)*L['p']*M**2/be - be*R)) == 0
P = (a['p']*a['2']*L['-2']*L['4']*L['-4']+a['4']*a['pc']*L['2']*L['-2']*L['-4']+a['-2']*a['-4']*L['p']*L['2']*L['4'])
row = 2*(x['p']*x['2']+x['4']*x['-p']+x['-2']*x['-4'])
assert cancel(together(row*L['p']*M/al**2 - 2*P)) == 0
assert R.subs(s, z['2']) == 0 and R.subs(s, z['-2']) == 0
assert expand(R.subs(s, z['4']) + b['p']*b['4']**2*(L['p']*(L['2']*L['-2']*L['-4'])**2).subs(s, z['4'])) == 0
assert expand(P.subs(s, z['4']) - (a['4']*a['pc']*L['2']*L['-2']*L['-4']).subs(s, z['4'])) == 0
print("One doublet: R, P, the zeros at both poles and the values at the last pole")

# --- three doublets: equation (Ei) from q(2p) with its correction --------------------------------
z = symbols('z0:3'); a = symbols('a0:3'); ac = symbols('A0:3'); bc = symbols('B0:3'); lam = symbols('l0:3')
r, d = symbols('r d'); L = [s-t for t in z]
for i in range(3):
    j, k = (i+1) % 3, (i+2) % 3
    lhs = (al*a[i]/L[i])**2+2*al**2*a[j]*a[k]/(L[j]*L[k])+2*c*al*ac[k]/L[k]-lam[i]*al*be*a[i]*bc[i]/L[i]**2
    rhs = (al/be)*(a[i]**2*L[j]*L[k]+2*a[j]*a[k]*L[i]**2)+2*c/be*ac[k]*L[i]**2*L[j]-lam[i]*a[i]*bc[i]*L[j]*L[k]
    assert cancel(together(lhs*L[0]*L[1]*L[2]*L[i]/(al*be)-rhs)) == 0
    lab = [1, 4, 7]
    assert (2*lab[i]+lab[k]) % 9 == 0 and (4*lab[i]-lab[j]) % 9 == 0 and (7*lab[i]-lab[k]) % 9 == 0
print("Three doublets: equation (Ei) and the labelling")

# --- no doublets ----------------------------------------------------------------------------------
I = [1, 2, 4, 5, 7, 8]
z = names('z', I); a = names('a', I); L = {k: s-z[k] for k in I}; l = symbols('lambda')
T = lambda pr: sum(a[i]*a[j]*__import__('sympy').prod(L[k] for k in I if k not in (i, j)) for i, j in pr)
Ta, Tb = T([(1, 2), (4, 8), (5, 7)]), T([(8, 7), (5, 1), (4, 2)])
rels = {1: (5, 2, 1), 4: (2, 8, 4), 7: (8, 5, 7), 2: (4, 1, 2), 8: (7, 4, 8), 5: (1, 7, 5)}
printed = {1: (5, 1, 2, 2, 5), 4: (2, 4, 8, 8, 2), 7: (8, 7, 5, 5, 8), 2: (4, 2, 1, 1, 4), 8: (7, 8, 4, 4, 7), 5: (1, 5, 7, 7, 1)}
for q, (m1, e, f, m2, g) in printed.items():
    val = expand((Tb-l*Ta).subs(s, z[q]))
    claim = a[m1]*(z[e]-z[f])-l*a[m2]*(z[e]-z[g])
    quo = cancel(val/claim)
    assert Poly(1, s) is not None and together(quo).as_numer_denom()[1].free_symbols == set()
print("No doublets: the six relations")

W1, W4, p0, p1, p2 = symbols('W1 W4 pi0 pi1 pi2'); W7 = -W1-W4
form = expand((p1*W1-l*p0*W4)*(p0**2*W4*W7+2*p1*p2*W1**2)+(p2*W4-l*p1*W7)*(p1**2*W7*W1+2*p2*p0*W4**2)
              + (p0*W7-l*p2*W1)*(p2**2*W1*W4+2*p0*p1*W7**2))
f1 = l*p0**2+2*l*p1*p2-2*p0*p1+2*p2**2; f2 = l*p1**2+2*l*p0*p2-2*p1*p2+2*p0**2
f3 = l*p2**2+2*l*p0*p1-2*p0*p2+2*p1**2; f4 = l*(p0**3-p1**3)-7*p0**2*p1-p0*p2**2-p1**2*p2
at = lambda u, v: factor(form.subs({W1: u, W4: v}))
assert expand(at(0, 1)/p0-f1) == 0 or expand(at(0, 1)/p0+f1) == 0
assert expand(at(1, 0)/p1-f2) == 0 or expand(at(1, 0)/p1+f2) == 0
assert expand(at(1, -1)/p2-f3) == 0 or expand(at(1, -1)/p2+f3) == 0
assert expand(Poly(form, W1, W4).coeff_monomial(W1*W4**2)-f4) == 0
comb = (2*(2*l**2*p1*p2-18*l*p0*p1-6*l*p2**2+16*p0*p2-9*l**2*p0**2)*f1
        + 8*(2*p1*p2-l**2*p2**2+6*l*p0*p2-9*p0**2)*f2 + 8*p2*(3*p2+2*l**2*p0)*f3+16*p2*f4)
assert expand(comb+18*p0**4*(l**3+8)) == 0
# Theta in terms of the W's
A = {1: p0/(z[4]-z[7]), 4: p1/(z[7]-z[1]), 7: p2/(z[1]-z[4])}
w = {1: (z[4]-z[7])*L[1], 4: (z[7]-z[1])*L[4], 7: (z[1]-z[4])*L[7]}
th = ((z[4]-z[7])*(p1*w[1]-l*p0*w[4])*(A[1]**2*L[4]*L[7]+2*A[4]*A[7]*L[1]**2)
      + (z[7]-z[1])*(p2*w[4]-l*p1*w[7])*(A[4]**2*L[7]*L[1]+2*A[7]*A[1]*L[4]**2)
      + (z[1]-z[4])*(p0*w[7]-l*p2*w[1])*(A[7]**2*L[1]*L[4]+2*A[1]*A[4]*L[7]**2))
sub = form.subs({W1: w[1], W4: w[4]}, simultaneous=True)
assert cancel(together(th*(z[4]-z[7])*(z[7]-z[1])*(z[1]-z[4])-sub)) == 0
print("No doublets: the cubic form, its four coefficients and the final combination")
print("ALL PASSED")
