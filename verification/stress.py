"""Independent finite rational stress for the EC Q6.3 candidate, not a theorem prover."""
from fractions import Fraction as Q

def dot(a,b):
    return sum(x*y for x,y in zip(a,b))

def verify(v, p, x):
    """All-valued cells released from budget flow, and independent log certificate."""
    v,p,x=tuple(tuple(map(Q,row)) for row in v),tuple(map(Q,p)),tuple(tuple(map(Q,row)) for row in x)
    N=len(v)
    assert N==len(x)
    assert all(0<=col<=1 for col in map(sum,zip(*x)))
    assert all(not pj or sum(z[j] for z in x)==1 for j,pj in enumerate(p))
    u=tuple(dot(a,b) for a,b in zip(v,x))
    active=tuple(i for i in range(N) if any(v[i]))
    assert all(u[i]>0 for i in active)
    assert all(max((v[i][j]/u[i] for i in active),default=0)==p[j] for j in range(len(p)))
    for i in range(N):
        assert dot(p,x[i])==int(i in active)
        if i in active:
            assert all(not x[i][j] or v[i][j]==u[i]*p[j] for j in range(len(p)))
    return u

def shares(p,m):
    return tuple(tuple(c/pj if pj else Q(0) for c,pj in zip(row,p)) for row in m)

def perturbation():
    T=(2,1,1); F=(1,1,0)
    # Anchor gives first clone B and second clone A. C can go anywhere in
    # an anchor optimum but all positive-e optima give it to clone 2.
    p=(Q(1),Q(1),Q(0))
    u0=verify((F,F),p,((0,1,0),(1,0,0)))
    assert u0==(1,1)
    for e in [Q(1,2),Q(1,10),Q(1,100),Q(1,1000),Q(1,10000)]:
        a,b,c=1+2*e,1+e,e
        x=1-c/(2*a)
        price=(1/(2-x),1/(2-x),c/(a*x+c))
        share=((1-x,1,0),(x,0,1))
        verify((F,(a,b,c)),price,share)
        assert dot(T,share[0])==1+e/(1+2*e)
        assert dot(T,share[1])==3-e/(1+2*e)
        # Other optimal anchor split A/B for clone 2, with C assigned either side.
        for j in range(11):
            t=Q(j,10)
            for d in (0,1):
                alt=((1-t,t,1-d),(t,1-t,d))
                assert verify((F,F),p,alt)==u0
                P=dot(F,alt[0])*dot(F,alt[1])
                D=dot(F,alt[0])*dot(T,alt[1])
                pu=dot(F,share[0])*dot(F,share[1])
                du=dot(F,share[0])*dot(T,share[1])
                assert e*(du-D)>=P-pu>=0
    print("perturbation: 5 exact e × 22 anchor ties; free T cell goes to unknown; exposure checked")

p=(Q(1,2),Q(1,2),Q(1,2),Q(1,2),Q(1),Q(1),Q(0)) # g,d,h,X1,X2,z,new
F=tuple(p[j] if j in (0,3,4,5) else Q(0) for j in range(7))
K1=tuple(p[j] if j in (0,1,2,3) else Q(0) for j in range(7))
K2=tuple(p[j] if j in (1,2,5) else Q(0) for j in range(7))
T=tuple(p[j] if j in (3,4,5) else Q(0) for j in range(7))
ids=(0,1,2,3)
zero=(Q(0),)*7
h=Q(1,2)

def costs(entries):
    return tuple(Q(entries.get(j,0)) for j in range(7))

old=(
    costs({3:h,5:h}),costs({4:1}),
    costs({0:h,2:h}),costs({1:h,5:h}),
)
assert verify((F,F,K1,K2),p,shares(p,old))==(1,1,1,1)
assert verify((T,F,K1,K2),p,shares(p,old))==(1,1,1,1)
X={j for j in range(7) if old[0][j]+old[1][j]>0}
assert X=={3,4,5}

def restores(q,m,lam,U,path,agents,delta):
    assert q[:6]==tuple(lam*z for z in p[:6]) and q[6]>=lam*p[6]
    V=(F,U,K1,K2)
    us=verify(V,q,shares(q,m))
    assert us[0]==1/lam
    assert len(path)==len(set(path)) and path[0] not in X and path[-1] in X
    assert all(old[i][g]>0 and m[i][h]>0 for i,g,h in zip(agents,path,path[1:]))
    mm=[list(t) for t in m]
    mm[0][path[0]]-=delta
    mm[0][path[-1]]+=delta
    for i,g,h in zip(agents,path,path[1:]):
        assert q[g]>0 and q[h]>0 and m[i][h]>=delta
        assert V[i][g]==us[i]*q[g] and V[i][h]==us[i]*q[h]
        mm[i][g]+=delta
        mm[i][h]-=delta
    assert all(t>=0 for ts in mm for t in ts)
    assert all(sum(x)==sum(y) for x,y in zip(mm,m))
    assert list(map(sum,zip(*mm)))==list(map(sum,zip(*m)))
    assert verify(V,q,shares(q,mm))==us
    assert sum(mm[0][j] for j in X)==sum(m[0][j] for j in X)+delta
    actual=dot(T,shares(q,m)[0])
    truth=verify((T,U,K1,K2),q,shares(q,mm))[0]
    assert actual<truth==1/lam
    print("augmenting budget:",str(lam),"path",tuple(path),"buyers",tuple(agents),"actual",str(actual),"truth",str(truth))

# lambda=1, simple path visits the SAME known buyer K1 twice.
m=(costs({0:h,5:h}),costs({4:1}),costs({1:h,3:h}),costs({2:h,5:h}))
restores(p,m,Q(1),(0,0,0,0,1,0,0),(0,1,2,3),(2,3,2),h)
# lambda<1, U can value a brand-new formerly free cell, or be inactive.
lam=Q(3,4)
for on in (0,1):
    q=tuple(lam*z for z in p[:-1])+(Q(on),)
    m=(costs({0:Q(1,4),4:lam}),costs({6:on}),
       costs({0:Q(1,8),1:Q(3,8),2:Q(1,8),3:Q(3,8)}),
       costs({2:Q(1,4),5:lam}))
    U=zero[:-1]+(Q(on),)
    restores(q,m,lam,U,(0,1,5),(2,3),Q(1,4))
perturbation()
for n in range(2,11):
    own=(Q(2),Q(1))+(Q(0),)*(n-2)
    lie=(Q(1),Q(2))+(Q(0),)*(n-2)
    rival=(Q(0),Q(1))+(Q(0),)*(n-2)
    filler=tuple(tuple(Q(int(i==j)) for j in range(n)) for i in range(2,n))
    base=tuple(tuple(Q(int(i==j)) for j in range(n)) for i in range(n))
    truth_weights=(own,rival)+filler
    lie_weights=(lie,rival)+filler
    result=((Q(1),Q(1,4))+(Q(0),)*(n-2),(Q(0),Q(3,4))+(Q(0),)*(n-2))+filler
    assert verify(truth_weights,(Q(1),)*n,base)[0]==2
    assert verify(lie_weights,(Q(2,3),Q(4,3))+(Q(1),)*(n-2),result)[0]==Q(3,2)
    assert dot(own,result[0])==Q(9,4)
print("all size-n upper certificates n=2..10 pass; exact finite diagnostic, not all-n Lean")
