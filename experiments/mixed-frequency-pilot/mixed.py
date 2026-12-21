import json, numpy as np, mpmath as mp
from scipy.optimize import minimize, least_squares
from fractions import Fraction
mp.mp.dps=100
cert=json.load(open('cert_p7_H12.json'))
def m(v):
 f=Fraction(v); return mp.mpf(f.numerator)/f.denominator
g,h=[(m(cert[k+'_lo'])+m(cert[k+'_hi']))/2 for k in ('g','h')]
powers=[g**i*h**j for j in range(7) for i in range(12)]
def e(d):return sum(n*v for n,v in zip(d['num'],powers))/d['den']
q=[e(c) for c in cert['quintic']]+[mp.mpf(1)]
x7=[];y7=[];w7=[]
for u in cert['explicit']:
 for k,a in zip(('x','y','V'),(x7,y7,w7)):a.append([float(e(c)) for c in u[k]])
for lo,hi in cert['roots']:
 t=(m(lo)+m(hi))/2
 for out,k in [(x7,'X'),(y7,'Y'),(w7,'W')]:
  d=mp.polyval([j*q[j] for j in range(5,0,-1)],t) if k=='W' else 1
  out.append([float(mp.polyval([e(v) for v in row][::-1],t)/d) for row in cert[k]])
x7,y7,w7=map(np.array,(x7,y7,w7))
def basis(p):
 a=np.arange(p);return np.array([np.ones(p)]+[f(2*np.pi*k*a/p) for k in range(1,(p+1)//2) for f in (np.cos,np.sin)])
def target(p):
 a=np.arange(p);return np.eye(p)[((a[:,None]+a)%p).ravel()]
def design(x,y):return ((x[:,:,None]+y[:,None,:])**2).reshape(len(x),-1).T
print("emb residual",np.linalg.norm(design(x7,y7)@w7-target(7)),flush=True)
b7=basis(7); cx=x7@np.linalg.inv(b7);cy=y7@np.linalg.inv(b7)
groups={}; bias=[j for j in range(7) if min(np.std(x7[j]),np.std(y7[j]))<1e-10]; assert len(bias)==1
assert np.std((x7[bias[0],:,None]+y7[bias[0],None,:])**2)<1e-10
for j in sorted(set(range(7))-set(bias)):
 k=int(np.argmax(np.linalg.norm(cx[j,1:].reshape(3,2),axis=1)))+1
 off=[i for i in range(1,7) if i not in (2*k-1,2*k)]
 assert np.max(abs(cx[j,off]))<1e-8 and np.max(abs(cy[j,off]))<1e-8, (j,k,cx[j],cy[j])
 groups.setdefault(k,[]).append(j)
assert all(len(g)==2 for g in groups.values())
def model(p):
 B=basis(p); n=(p-1)//2; H=12 if p==7 else 15
 rng=np.random.default_rng(20261221+p)
 pure=[k for k in range(1,n+1) for _ in range(2)]; mixed=H-1-len(pure)
 mask=[(i,side,k) for i,s in enumerate(pure) for side in (0,1) for k in ([0,2*s-1,2*s] if side==0 else [2*s-1,2*s])]
 mask += [(i,side,k) for i in range(len(pure),H-1) for side in (0,1) for k in range(p) if side==0 or k!=0]
 ii,ss,kk=np.array(mask).T
 coeff=np.zeros((H-1,2,p))
 for i,k in enumerate(pure):
  r=i%2
  if k<=3:
   j=groups[k][r];coeff[i,0,:7]=cx[j];coeff[i,1,:7]=cy[j];coeff[i,0,0]+=coeff[i,1,0];coeff[i,1,0]=0
  else:
   coeff[i,0,2*k-1+r]=1;coeff[i,1,2*k-1+r]=(-1)**r
 for i in range(mixed):
  j=7+i if i<5 else None
  if j is not None:
   coeff[len(pure)+i,0,:7]=cx[j];coeff[len(pure)+i,1,:7]=cy[j]
   coeff[len(pure)+i,0,0]+=coeff[len(pure)+i,1,0];coeff[len(pure)+i,1,0]=0
  else:coeff[len(pure)+i]=rng.normal(size=(2,p))
 yT=target(p); start=coeff[ii,ss,kk]
 eye=np.eye(H);eye[-1,-1]=0
 def build(theta):
  cc=np.zeros_like(coeff);cc[ii,ss,kk]=theta
  xy=cc@B; z=xy[:,0,:,None]+xy[:,1,None,:]
  scale=np.sqrt(np.mean(z*z,axis=(1,2))); scale=np.maximum(scale,1e-12)
  q=(z/scale[:,None,None])**2
  return z,scale,np.column_stack((q.reshape(H-1,-1).T,np.ones(p*p)))
 def solve(theta,lam):
  z,sc,A=build(theta)
  if lam: W=np.linalg.solve(A.T@A+lam*eye,A.T@yT)
  else: W=np.linalg.lstsq(A,yT,rcond=1e-12)[0]
  R=A@W-yT; return z,sc,A,W,R
 def fun(theta,lam):
  z,sc,A,W,R=solve(theta,lam)
  D=(R@W[:-1].T).T.reshape(-1,p,p)
  dz=2*z/(sc[:,None,None]**2)*(D-np.mean(D*(z/sc[:,None,None])**2,axis=(1,2))[:,None,None])
  gh=np.stack([dz.sum(axis=2)@B.T,dz.sum(axis=1)@B.T],axis=1)
  return (np.sum(R*R)+lam*np.sum(W[:-1]**2))/2,gh[ii,ss,kk]
 def stats(theta,lam):
  z,sc,A,W,R=solve(theta,lam)
  return float(np.linalg.norm(R)),float(np.linalg.norm(W[:-1])),float(np.linalg.svd(A,compute_uv=False)[-1])
 def polish(theta, nfev):
  def valjac(t):
   z,sc,A,W,R=solve(t,0)
   Ap=np.linalg.pinv(A,rcond=1e-12); P=np.eye(p*p)-A@Ap
   raw=np.array([np.broadcast_to(B[k,:,None] if side==0 else B[k,None,:],(p,p)) for side,k in zip(ss,kk)])
   zc=z[ii]; norm=sc[ii,None,None]
   ds=(2*zc/norm**2*(raw-zc*np.mean(zc*raw,axis=(1,2))[:,None,None]/norm**2)).reshape(len(ii),-1)
   dsP=ds@P.T
   j1=dsP[:,:,None]*W[ii,None,:]
   j2=Ap[ii,:,None]*(ds@R)[:,None,:]
   return R.ravel(),(j1-j2).reshape(len(ii),-1).T
  dr=np.random.default_rng(12).normal(size=len(theta))
  dr/=np.linalg.norm(dr)
  eps=1e-6
  fd=(valjac(theta+eps*dr)[0]-valjac(theta-eps*dr)[0])/(2*eps)
  assert np.linalg.norm(fd-valjac(theta)[1]@dr)<1e-5
  opt=least_squares(lambda t:valjac(t)[0],theta,jac=lambda t:valjac(t)[1],method='trf',
      max_nfev=nfev,gtol=1e-13,ftol=1e-13,xtol=1e-13)
  return opt.x, opt.nfev
 if __import__('sys').argv[1:]==['polish']:
  for trial in range(5 if p==9 else 4):
   if p==7: trial+=1
   inp=np.load(f'pilot-{p}-{trial}.npz')['theta']
   opt, steps=polish(inp,90 if p==7 else 160)
   print('polish',p,trial,stats(opt,0),steps,flush=True)
   np.savez(f'polished-{p}-{trial}.npz',theta=opt)
  return
 print(p,"family",H,len(mask),"seed",stats(start,0),flush=True)
 if p==7 and stats(start,0)[0]>1e-10:raise RuntimeError("family failed control")
 for trial in range(5):
  st=start.copy()
  if trial:st+=rng.normal(0,np.linalg.norm(start)*(.001 if p==7 else .035)/np.sqrt(len(st)),len(st))
  if p==9:
   big=np.isin(ii, np.arange(len(pure),H-1))
   st[big&(kk>=7)]+=rng.normal(0,.04+trial*.03,np.sum(big&(kk>=7)))
  pre=stats(st,0)
  res=minimize(fun,st,args=(1e-7 if p==9 else 1e-10,),jac=True,method='L-BFGS-B',options=dict(maxiter=600,ftol=1e-15,gtol=1e-11,maxcor=30))
  print(p,trial,"pre",pre,"ridge",stats(res.x,1e-7 if p==9 else 1e-10),"refit",stats(res.x,0),"iter",res.nit,flush=True)
  np.savez(f'pilot-{p}-{trial}.npz',theta=res.x,initial=st)
model(7); model(9)
