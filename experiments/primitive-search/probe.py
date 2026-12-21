"""Reproducible floating-point probes of the primitive block. No proof claims.

Run OPENBLAS_NUM_THREADS=1 python3 probe.py --count 8
"""
import argparse
import math
import json
import numpy as np
from scipy.optimize import minimize

def inputs(p):
    if p not in (7,9):
        raise ValueError('supported moduli are 7 and 9')
    k = [1,2,4 if p==9 else 3]
    z=np.exp((2j*np.pi/p)*np.outer(np.arange(p), k))
    B=np.stack([z.real,z.imag],axis=-1).reshape(p,-1)*np.sqrt(2)
    a,b=np.indices((p,p)).reshape(2,-1)
    A=np.column_stack((B[a],B[b],np.ones(p*p)))
    Y=B[(a+b)%p]/p
    return A,Y

def layout(name):
    mask=np.ones((13,11),bool)
    modes={'free':0,'leaf':1,'two':2,'three':3,'chain':2,'split':1,'asym':1}
    for i in range(modes[name]):
        mask[:,2*i:2*i+2]=False
        for j in (0,6):
            mask[j+2*i:j+2*i+2,2*i:2*i+2]=True
    if name=='chain':
        mask[0:2,4:7]=False
        mask[6:8,4:7]=False
        mask[2:4,7:]=False
        mask[8:10,7:]=False
    if name in ('split','asym'):
        mask[0:2,2:4]=False
        if name=='split':
            mask[6:8,2:4]=False
    return mask

def solver(p,mask):
    A,Y=inputs(p)
    H=mask.shape[1]
    def evaluate(t,reg,details=False):
        W=np.zeros(mask.shape)
        W[mask]=t
        norms=np.linalg.norm(W,axis=0)
        if np.min(norms)<1e-14:
            raise ValueError('degenerate column')
        W/=norms
        U=A@W
        # Each column has mean square 1. Centering allows one shared offset unit.
        X=(U*U-1)/p
        V=np.linalg.solve(X.T@X+reg*np.eye(H),X.T@Y)
        R=X@V-Y
        if details:
            return np.linalg.norm(R),np.linalg.norm(V),W,V
        f=(R*R).sum()+reg*(V*V).sum()
        G=A.T@((R@V.T)*U)*(4/p)
        G=(G-W*(G*W).sum(0))/norms
        return f,G[mask]
    return evaluate

def verify_numerics():
    # An independent direct Fourier control for all six target waves.
    A,Y=inputs(9)
    W=np.zeros((13,12))
    for j in range(3):
        i=2*j
        for n,(a,b,s) in enumerate(((i,i,1),(i+1,i+1,-1),(i,i+1,1),(i+1,i,1))):
            W[a,4*j+n]=1
            W[6+b,4*j+n]=s
    mask=np.ones(W.shape,bool)
    err,_,_,_=solver(9,mask)(W[mask],0,True)
    if err>1e-12:
        raise ValueError(('positive control failed',err))
    mask=layout('split')
    rng=np.random.default_rng(62)
    fun=solver(9,mask)
    t,d=rng.normal(size=(2,int(mask.sum())))
    d/=np.linalg.norm(d)
    step=1e-5
    df=(fun(t+step*d,1e-4)[0]-fun(t-step*d,1e-4)[0])/(2*step)
    if abs(df-fun(t,1e-4)[1]@d)>1e-7:
        raise ValueError('gradient mismatch')
    return err

def run(name,p,seed):
    mask=layout(name)
    fun=solver(p,mask)
    x=np.random.default_rng(seed).normal(size=int(mask.sum()))
    for reg,it in ((1e-4,450),(1e-6,700),(1e-8,1200)):
        sol=minimize(fun,x,args=(reg,),jac=True,method='L-BFGS-B',
                     options=dict(maxiter=it,maxcor=30,ftol=1e-14,gtol=1e-12))
        x=sol.x
        if sol.fun>0.15:
            break
    err,norm,W,V=fun(x,reg,True)
    # Reconstruct the one-hot targets in the original coordinates for mod 9.
    if p==9:
        A,Y=inputs(9)
        base=((A@W)**2-1)@V/9
        i,j=np.indices((9,9)).reshape(2,-1)
        k=np.arange(9)
        target=(i[:,None]+j[:,None]-k)%9
        full=base@(Y[:9]*9).T+(target%3==0)/3
        full_err=np.linalg.norm(full-(target==0))
        max_error=np.abs(full-(target==0)).max()
        if abs(3*err-full_err)>1e-9:
            raise ValueError('primitive and full test disagree')
    else:
        max_error=None
    if not math.isfinite(err+norm):
        raise ValueError('non-finite output')
    return dict(layout=name,p=p,seed=seed,reg=reg,error=float(err),
                full_error=float(full_err) if p==9 else None,readout_norm=float(norm),max_coordinate_error=max_error)

if __name__=='__main__':
    parser=argparse.ArgumentParser()
    parser.add_argument('--count',type=int,default=4)
    parser.add_argument('--offset',type=int,default=0)
    parser.add_argument('--layout',choices=['free','leaf','two','three','chain','split','asym'],default='free')
    parser.add_argument('--p',type=int,choices=[7,9],default=9)
    params=parser.parse_args()
    verify_numerics()
    for seed in range(params.offset,params.offset+params.count):
        print(json.dumps(run(params.layout,params.p,seed)),flush=True)
