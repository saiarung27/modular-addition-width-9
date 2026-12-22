"""Working script for the open two-doublet case (Part IV.C).

Expands the order-three polynomial and the two opposite-label differences over the
four poles. Exploratory: it proves nothing by itself, and the Lean proof of this case
has not been started.
"""
from sympy import *
s,w,wb,e1,e2,a,ab,c,cb,d,db=symbols('s w wb e1 e2 a ab c cb d db')
f0=a/(s-w); f0b=ab/(s-wb); g1=c/(s-e1); h1=cb/(s-e1); g2=d/(s-e2); h2=db/(s-e2)
D=(s-w)*(s-wb)*(s-e1)*(s-e2)
T=factor(cancel(D*(f0*h2+g1*f0b+g2*h1)))
W4=(g1**2+2*f0*g2)*f0-(h1**2+2*f0b*h2)*f0b
W7=(g2**2+2*f0*g1)*g1-(h2**2+2*f0b*h1)*h1
N4=factor(cancel(D**2*W4/(f0*f0b))); N7=factor(cancel(D**2*W7/(g1*h1)))
print(T); print(N4); print(N7)
for N in [N4,N7]:
  n,dd=fraction(N); print(degree(n,s), dd)
