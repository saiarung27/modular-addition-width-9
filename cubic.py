"""Exact identity check for Section 8.6, with no solver or floating point."""

def cubic(a,b,L,X,Y):
    T=[X,Y,-X-Y]
    p=[1,a,b]
    return sum((p[j]*T[i]-L*p[i]*T[j]) *
               (p[i]**2*T[j]*T[k]+2*p[j]*p[k]*T[i]**2)
               for i,j,k in [(0,1,2),(1,2,0),(2,0,1)])

def identity(a,b,L):
    def f(u,v):
        return cubic(a,b,L,u,v)
    # Clear a,b and 2 in M.E + 18*(L^3+8).
    A=-8*(2*a*b-b*b*L*L+6*b*L-9)
    B=2*(2*a*b*L*L-18*a*L-6*b*b*L+16*b-9*L*L)
    D=-8*b*(3*b+2*L*L)
    F=16*b
    twice_xy2=f(1,1)+f(1,-1)-2*f(1,0)
    return (2*b*A*f(1,0)+2*a*b*B*f(0,1)+2*a*D*f(-1,1)
            +a*b*F*twice_xy2+36*a*b*(L**3+8))

def check():
    # Degree bounds in (a,b,L): cubic (3,3,1), multipliers (2,2,2),
    # clearing factors (1,1,0). Values on 7 x 7 x 4 suffice.
    for a in range(1,8):
        for b in range(1,8):
            for L in range(1,5):
                if identity(a,b,L):
                    raise ArithmeticError((a,b,L))
    print('PASS: polynomial identity by exact interpolation on 196 points')

if __name__=='__main__':
    check()
