"""Exact certificates for the strictly positive all-n EC Q6.3 upper construction."""
from fractions import Fraction as Q

def check_opt(v,p,x):
    u=tuple(sum(ai*xi for ai,xi in zip(a,row)) for a,row in zip(v,x))
    assert all(ui>0 for ui in u)
    assert all(sum(row[j] for row in x)==1 for j in range(len(p)))
    for i in range(len(v)):
        assert sum(x[i][j]*p[j] for j in range(len(p)))==1
        assert all(v[i][j]/u[i]<=p[j] for j in range(len(p)))
        assert all(not x[i][j] or v[i][j]/u[i]==p[j] for j in range(len(p)))
    return u

checked=0
for n in [*range(2,21),32,64,96,128]:
    eps=Q(1,100)
    F=(Q(2),Q(3,4))+(eps,)*(n-2)
    T=(Q(2),Q(1))+(eps,)*(n-2)
    R=(Q(4),Q(1))+(eps,)*(n-2)
    K=tuple(tuple(Q(1) if i==j else eps for j in range(n)) for i in range(2,n))
    for truth in (True,False):
        p=((Q(4,3),Q(2,3)) if truth else (Q(16,11),Q(6,11)))+(Q(1),)*(n-2)
        x0=Q(1,4) if truth else Q(5,16)
        extra=tuple(tuple(Q(int(i==j)) for j in range(n)) for i in range(2,n))
        x=((x0,Q(1))+(Q(0),)*(n-2),
           (1-x0,Q(0))+(Q(0),)*(n-2))+extra
        v=((T if truth else F),R)+K
        u=check_opt(v,p,x)
        assert tuple([u[0],u[1]])==((Q(3,2),Q(3)) if truth else (Q(11,8),Q(11,4)))
        assert sum(T[j]*x[0][j] for j in range(n))==(Q(3,2) if truth else Q(13,8))
        for i in range(n):
            for j in range(n):
                if (i<2 and j>=2) or (i>=2 and i!=j):
                    assert v[i][j]/u[i]<=eps<p[j]
                    checked+=1
        assert R[1]/u[1]<p[1]
        assert all(v[0][j]/u[0]==p[j] for j in range(2))
        assert R[0]/u[1]==p[0]
print("strictly positive truth/lie certificates, sizes 2..20,32,64,96,128:",checked,
      "exact strict cross-cells; all gains 1/8")
