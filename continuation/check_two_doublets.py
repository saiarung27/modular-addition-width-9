"""Verify polynomial identities in the proposed seven-node proof using SymPy."""
import sympy as s
def require(ok,name):
    if not ok:
        raise ArithmeticError(name)

def same(a,b,name):
    require(s.cancel(a-b)==0,name)

def check():
    t,K,U,V=s.symbols('t K U V')
    M=V/K**2
    x=t*(K*t-1)/(1-t**2)
    y=t*(t/K-1)/(1-t**2)
    F=M*x*(1+2*t*x)-y*(1+2*t*y)
    G=V*(t**2+2*x/K)-(t**2+2*K*y)
    f=2*(K**2*V-1)*t**4+K*(1-V)*5*t**3+3*(V-K**2)*t**2+K*(V-1)*t+K**2-V
    g=(1-V)*t**3+3*(V-1)*t+2*K*(1-M)
    same(f,F*(1-t**2)**2*K**2/t,'first normalized polynomial')
    same(g,G*(1-t**2)/t,'second normalized polynomial')
    den=4*V**2-2*V+1
    num=V**2-2*V+4
    R=K**2*den-num
    # The two rows of coefficients give all multiples f,t f,t^2 f
    # and g,...,t^3 g. A common quadratic makes every 6x6 minor zero.
    sub=s.subresultants(f,g,t)
    lin=[p for p in sub if s.degree(p,t)==1]
    require(len(lin)==1,'linear subresultant')
    expected=-18*K*(K-1)*(K+1)*(M-1)*(V-1)**2*R
    same(lin[0].subs(t,0),expected,'constant of linear subresultant')
    res=s.resultant(f,g,t)
    stripped=s.cancel(res/(-4*K**2*(K**2-1)**3*(M-1)))
    nu,de=s.fraction(stripped)
    require(all(n%2==0 for p in [nu,de] for (n,) in s.Poly(p,K).monoms()),'even powers')
    expr=stripped.subs(K**2,U)
    require(K not in expr.free_symbols,'eliminate K')
    special=27*(V-1)**3*(V+1)*(4*V**4-2*V**3+9*V**2-2*V+4)**2/(num**2*den)
    same(expr.subs(U,num/den),special,'resultant after eliminating U')
    same((4*V**4-2*V**3+9*V**2-2*V+4)/V**2,4*(V+1/V)**2-2*(V+1/V)+1,'quartic')
    for z in (1,-1):
        same(f.subs(K,z),(V-1)*(t-z)**3*(2*t+z),'K sign first')
        same(g.subs(K,z),-(V-1)*(t-z)**2*(t+2*z),'K sign second')
    for w in (s.sqrt(3),-s.sqrt(3)):
        same(f.subs(V,K**2).subs(t,w),K*(K**2-1)*w*(-14+6*(K+1/K)*w),'M one')
    p=s.symbols('p')
    vx=t*(p-1)/(2*(t-p))
    vy=t*(1/p-1)/(2*(t-1/p))
    a=V*vx*(1+2*t*vx)-vy*(1+2*t*vy)
    b=V*(t**2+2*vx)-(t**2+2*vy)
    same((s.diff(a,t)+s.diff(b,t)/2).subs(t,1),s.Rational(3,2)*(V-1),'double root derivative')
    q=s.symbols('q')
    vy=t*(q-1)/(2*(t-q))
    a=V*vx*(1+2*t*vx)-vy*(1+2*t*vy)
    b=V*(t**2+2*vx)-(t**2+2*vy)
    same((s.diff(a,t)+s.diff(b,t)/2).subs(t,1),s.Rational(3,2)*(V-1),'derivative with independent conjugate')
    quad=s.cancel((t-p)*(t-q)*(vx+t+t*vy)/t)
    require(s.denom(quad)==1 or not s.denom(quad).has(t),'quadratic')
    c=s.Poly(quad,t).all_coeffs()
    require(len(c)==3,'degree two')
    same(c[2]-c[0],(p*q-1)/2,'double root forces p*q=1')
    print('PASS: normalization, linear subresultant, resultant, quartic, phase cases and derivative')
    print('Scope: polynomial identities only. The rank and interpolation arguments need review.')
if __name__=='__main__':
    check()
