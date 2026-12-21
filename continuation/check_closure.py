"""Finite checks for the three-position proof and an independent polynomial audit.

Uses SymPy. The rank, support and geometric steps remain paper arguments.
"""
from itertools import product
import sympy as s

def require(ok, detail):
    if not ok:
        raise ValueError(detail)

def same(x, y, detail):
    require(s.cancel(x-y)==0, detail)

def frequencies():
    for j in [1,2,4,5,7,8]:
        k=2*j%9
        i=2*k%9
        ext={j,-j%9,k,-k%9}
        require(not ext.intersection({i,3*j%9}), 'bias contributions')
        def summands(a):
            return {(u,v) for u,v in product(ext,repeat=2) if (u+v-a)%9==0}
        require(summands(i)=={(k,k)},(j,k,i))
        require(summands(3*j)=={(j,k),(k,j)},(j,k,i))
    print('PASS: both square identities in all six three-position orientations')

def minors():
    t,K,V,U=s.symbols('t K V U')
    M=V/K**2
    f=2*(K**2*V-1)*t**4+5*K*(1-V)*t**3+3*(V-K**2)*t**2+K*(V-1)*t+K**2-V
    g=(1-V)*t**3+3*(V-1)*t+2*K*(1-M)
    def minor(n):
        rows=[s.Poly(t**j*poly,t) for poly,d in ((f,3-n),(g,4-n)) for j in range(d)]
        A=s.Matrix([[p.nth(i) for i in range(7-n) if i==0 or i>n] for p in rows])
        require(A.shape==(7-2*n,7-2*n),A.shape)
        return A.det(method='domain-ge')
    den=4*V**2-2*V+1
    num=V**2-2*V+4
    common=-18*K*(K**2-1)*(M-1)*(V-1)**2
    same(minor(1),common*(K**2*den-num),'5 by 5 minor')
    val=s.cancel(minor(0)/(-4*K**2*(K**2-1)**3*(M-1))).subs(K**2,U)
    require(K not in val.free_symbols,'odd exponent')
    special=27*(V-1)**3*(V+1)*(4*V**4-2*V**3+9*V**2-2*V+4)**2/(num**2*den)
    same(val.subs(U,num/den),special,'7 by 7 determinant')
    print('PASS: direct 5 by 5 and 7 by 7 minors including formal leading coefficients')

def normalization():
    t,a,b,p,q,h,l=s.symbols('t a b p q h l')
    # q and l stand for conjugates of p and h. Conjugates of a,b are reciprocals.
    x=h*t/(t-p)
    y=l*t/(t-q)
    K=(b/a)**3
    M=(a**4/b)**2
    V=(a*b**2)**2
    f=[a*a*x/b,a,b*t]
    bar=[b*y/a**2,1/a,t/b]
    def cross(u,v):
        return sum(u[j]*v[(j+1)%3] for j in range(3))
    def square(u,j):
        return u[j]**2+2*u[(j+1)%3]*u[(j-1)%3]
    def W(j):
        return square(f,j)*f[(j-1)%3]-square(bar,j)*bar[(j-1)%3]
    same(cross(f,bar),a/b*(x+t+K*t*y),'order minus three')
    same(cross(bar,f),b/a*(y+t+t*x/K),'order plus three')
    same(W(1),b/a**4*(M*x*(1+2*t*x)-y*(1+2*t*y)),'first bias cancellation')
    same(W(2),1/(a*b**2)*(V*(t**2+2*x/K)-(t**2+2*K*y)),'second bias cancellation')
    P=s.Poly(s.cancel((t-p)*(t-q)*(x+t+K*t*y)/t),t)
    same(P.nth(2),1+K*l,'infinity coefficient')
    same(P.nth(1).subs({h:-K,l:-1/K}),-q-K,'linear coefficient at infinity')
    same(V,K**2*M,'phase relation')
    print('PASS: order-three rows, both bias eliminations and infinity coefficients')

def dense_cubic():
    a,b,L,X,Y=s.symbols('a b L X Y')
    T=(X,Y,-X-Y)
    p=(1,a,b)
    C=s.expand(sum((p[(i+1)%3]*T[i]-L*p[i]*T[(i+1)%3])*
       (p[i]**2*T[(i+1)%3]*T[(i-1)%3]+2*p[(i+1)%3]*p[(i-1)%3]*T[i]**2)
       for i in range(3)))
    E=(C.subs({X:1,Y:0})/a,C.subs({X:0,Y:1}),C.subs({X:-1,Y:1})/b,
       s.Poly(C,X,Y).coeff_monomial(X*Y**2))
    M=(-8*(2*a*b-b*b*L*L+6*b*L-9),2*(2*a*b*L*L-18*a*L-6*b*b*L+16*b-9*L*L),
       -8*b*(3*b+2*L*L),16*b)
    same(sum(e*m for e,m in zip(E,M)),-18*(L**3+8),'dense cubic certificate')
    print('PASS: dense cubic certificate by full symbolic expansion')

if __name__=='__main__':
    frequencies()
    normalization()
    minors()
    dense_cubic()
    print('These checks do not certify the rank or interpolation proof.')
