"""Exact modular check of the middle-cut rank at a = ln 2."""
import itertools
import numpy as np

# The rational entries of the original matrices have power-of-two denominators.
# Reducing modulo the Mersenne prime 2^31-1 supplies exact lower bounds on rank.
p = 2147483647

def rank_mod(X):
    Y=X.copy()
    i=0
    for j in range(Y.shape[1]):
        nz=np.flatnonzero(Y[i:,j])
        if nz.size==0:
            continue
        t=i+nz[0]
        Y[[i,t]]=Y[[t,i]]
        Y[i,:]=Y[i,:]*pow(int(Y[i,j]),-1,p)%p
        Y[i+1:,:]=(Y[i+1:,:]-Y[i+1:,j,None]*Y[i,:])%p
        i+=1
    return i

def experiment(m):
    n=2*m
    words=np.array(list(itertools.product((-1,1),repeat=n)),dtype=np.int64)
    z=0
    E4=0
    for y in words.T:
        d=y[:,None]-y[None,:]
        E4=E4+(3*z*z+3*z*d+d*d)
        z=z+d
    if np.any(E4%4):
        raise AssertionError('integral')
    q=E4//4+n
    vals=np.array([pow(2,-j,p) for j in range(int(q.max())+1)],dtype=np.int64)
    G=vals[q]
    M=G*(z==0)
    for tag,A in [('G',G),('M',M)]:
        R=A.reshape((2**m,)*4).transpose(0,2,1,3).reshape(G.shape)
        rk=rank_mod(R)
        if rk!=2*m+1:
            raise AssertionError((m,tag,rk))
        print('length',2*m,tag,'rank modulo',p,'=',rk)

if __name__=="__main__":
    for m in range(1,6):
        experiment(m)
