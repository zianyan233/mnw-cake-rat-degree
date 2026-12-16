"""Exact independent checks for the MNW cake proof; no numerical optimizer."""
from fractions import Fraction as Q
from functools import lru_cache
from itertools import product, combinations_with_replacement

Z, I = Q(0), Q(1)
V = ((0,0), (0,1), (1,0), (1,1), (1,2), (2,1), (1,3), (3,1),
     (3,2), (2,3))
V = tuple(tuple(map(Q,w)) for w in V)


def dot(a,b):
    return sum((x*y for x,y in zip(a,b)),Z)


def certificate(vals, x, p):
    """Check every interval cell at unit supply and every normalized marginal bid."""
    assert all(sum(col)==1 for col in zip(*x))
    assert all(w>=0 for row in x for w in row)
    assert len(vals)==len(x) and all(len(v)==len(p) for v in vals+x)
    utilities = [dot(v,row) for v,row in zip(vals,x)]
    for v,u,row in zip(vals,utilities,x):
        assert u>0 and dot(row,p)==1
        assert all(c<=u*price for c,price in zip(v,p))
        assert all(c==u*price for c,price,y in zip(v,p,row) if y)
    return utilities


def full_witness(n, positive):
    """Verify complete matrices and tie-independent focal value."""
    d = Q(1,100) if positive else Z
    base = [[d]*n for _ in range(n)]
    for i in range(2,n):
        base[i][i]=I
    if positive:
        T,F,rival=(Q(2),I),(Q(2),Q(3,4)),(Q(4),I)
        prices=((Q(4,3),Q(2,3)),(Q(16,11),Q(6,11)))
        shares=((Q(1,4),I),(Q(5,16),I))
        goals=(Q(3,2),Q(13,8))
    else:
        T,F,rival=(Q(2),I),(I,Q(2)),(Z,I)
        prices=((I,I),(Q(2,3),Q(4,3)))
        shares=((I,Z),(I,Q(1,4)))
        goals=(Q(2),Q(9,4))
    for a,(r,prefix,share) in enumerate(zip((T,F),prices,shares)):
        vals=[w[:] for w in base]
        vals[0][:2],vals[1][:2]=r,rival
        x=[[Z]*n for _ in range(n)]
        x[0][:2]=share
        x[1][:2]=[1-y for y in share]
        for i in range(2,n):
            x[i][i]=I
        p=list(prefix)+[I]*(n-2)
        utilities=certificate(vals,x,p)
        # Every nonfocal agent has a unique tight cell; the full allocation is forced.
        for i in range(1,n):
            tight=[g for g in range(n) if vals[i][g]==p[g]*utilities[i]]
            assert len(tight)==1 and x[i][tight[0]]*p[tight[0]]==1
        assert dot(T,x[0][:2])==goals[a]
    return goals[1]-goals[0]


@lru_cache(None)
def market(A,others):
    """All focal optimal first-cell *spending* values form [lo,hi].

    With two unit-supply goods and n' active budgets, a buyer with
    r = value_1/(value_1+value_2) buys only good 1 for r>p_1/n',
    only good 2 for r<p_1/n', and may split in the equality case.
    """
    vals=(A,)+tuple(b for b in others if sum(b))
    n=len(vals)
    frac=tuple(a/(a+b) for a,b in vals)
    possibles=set(frac)|{Q(m,n) for m in range(n+1)}
    solutions=[]
    for s in possibles:
        must=sum(r>s for r in frac)
        can=sum(r>=s for r in frac)
        if must<=s*n<=can:
            must0,can0=int(frac[0]>s),int(frac[0]>=s)
            lo=max(Q(must0),s*n-(can-can0))
            hi=min(Q(can0),s*n-(must-must0))
            assert 0<=lo<=hi<=1
            solutions.append((s*n,(1-s)*n,lo,hi))
    assert len(solutions)==1
    return solutions[0]


def focal_range(T,A,others):
    """Allow every optimal tie, including free residue assigned to or away from focal."""
    p,q,lo,hi=market(A,others)
    def val(z):
        return (z*T[0]/p if p else Z)+((1-z)*T[1]/q if q else Z)
    pair=(val(lo),val(hi))
    free=(T[0] if not p else Z)+(T[1] if not q else Z)
    return min(pair),max(pair)+free


def utility(T,others):
    lo,hi=focal_range(T,T,others)
    assert lo==hi and lo>0
    return hi


def two_cells():
    """Grid is a check, not a substitute for the unrestricted proof."""
    count=harm=locked=states=profitable=zero=0
    for k in range(3):
        for K in combinations_with_replacement(V,k):
            for T,F in product(V[1:],repeat=2):
                count+=1
                Ue=tuple(a+b/1024 for a,b in zip(F,T))
                truth_e=utility(T,K+(Ue,))
                lie_e=focal_range(T,F,K+(Ue,))[1]
                bad=lie_e<truth_e
                harm+=int(bad)
                z=utility(T,K+(F,))
                u=utility(F,K+(F,))
                anchor=market(F,K+(F,))[:2]
                if not bad:
                    # In this grid the fixed perturbation already separates
                    # every case except when the anchor certificate holds.
                    assert all(v<=p*z for v,p in zip(T,anchor))
                    locked+=1
                gain=False
                for U in V:
                    states+=1
                    others=K+(U,)
                    truth=utility(T,others)
                    lie=focal_range(T,F,others)[1]
                    gain|=lie>truth
                    # An inactive liar cannot profit from the leftovers.
                    raw_free=sum(tt for i,tt in enumerate(T) if not any(v[i] for v in others))
                    assert raw_free<=truth
                    zero+=1
                    lam=u/utility(F,others)
                    q=market(F,others)[:2]
                    assert lam<=1 and all(a>=lam*b for a,b in zip(q,anchor))
                    if not bad:
                        mu=z/truth
                        r=market(T,others)[:2]
                        assert mu==lam
                        assert all(a>=mu*b for a,b in zip(r,anchor))
                        assert lie*lam<=z
                        assert lie<=truth
                if gain:
                    profitable+=1
                    assert bad
    assert harm+locked==count
    print("two-cell (K,T,F) cases:",count,"strictly harmed by F+T/1024:",harm,
          "anchor cases:",locked)
    print("arbitrary-U grid comparisons:",states,"K,T,F with some possible gain:",profitable)
    print("inactive-lie bounds:",zero)


def transfer_chain(m,shrink):
    """Optional check for the alternative support-exchange derivation."""
    # Current cells B_1,...,B_m,X_1,X_2 all have anchor price one.
    # Known i owns B_i and also ties the next cell at anchor.
    # New U buys X_2 when active. Otherwise all prices decrease.
    n=m+2
    d=Q(1,n) if shrink else Z
    lam=1-d
    w=d/2 if shrink else I
    p=[lam]*n
    xs=[[Z]*n for _ in range(m+1+(not shrink))]
    f=[I]*n
    t=[Z]*m+[I,I]
    vals=[f]
    for j in range(m):
        v=[Z]*n
        v[j]=v[j+1]=I
        vals.append(v)
        xs[j+1][j]=lam-j*d-w
        xs[j+1][j+1]=(j+1)*d+w
    xs[0][0]=w
    xs[0][m]=lam-m*d-w
    if shrink:
        xs[0][m+1]=lam
    else:
        vals.append([Z]*(m+1)+[I])
        xs[-1][m+1]=I
    def convert():
        return [[z/lam for z in row] for row in xs]
    before=certificate(vals,convert(),p)
    real_before=dot(t,convert()[0])
    xs[0][0]-=w
    xs[0][m]+=w
    for j in range(m):
        xs[j+1][j+1]-=w
        xs[j+1][j]+=w
    assert certificate(vals,convert(),p)==before
    assert certificate([t]+vals[1:],convert(),p)[0]==1/lam>real_before


def fair_zero(n):
    """Two exact override profiles for the *raw report* convention."""
    assert n >= 3
    true_payoffs=[]
    for c in (I,2*I):
        # Four equal-length cells: column g represents one full quarter.
        values=[[c/4]*4,[I/2,I/2,Z,Z]] + [[Z]*4 for _ in range(n-2)]
        rival=[I,I if c==1 else Z,Z,Z]
        alloc=[[1-z for z in rival],rival]+[[Z]*4 for _ in range(n-2)]
        assert all(sum(col)==1 for col in zip(*alloc))
        utility=[dot(v,row) for v,row in zip(values,alloc)]
        assert all(utility[i]>=dot(values[i],row) for i in range(n) for row in alloc)
        assert all(x==0 for x in utility[2:]) # bare product zero
        # Positive weights on the two active buyers; zero buyers cannot gain.
        optimum=sum(max(a/c,b/2) for a,b in zip(values[0],values[1]))
        assert utility[0]/c+utility[1]/2==optimum==1
        true_payoffs.append(utility[0]/c)
    assert true_payoffs==[Q(1,2),Q(3,4)]


if __name__=="__main__":
    sizes=tuple(range(2,13))+(16,32,64)
    for n in sizes:
        assert full_witness(n,True)==Q(1,8)
        assert full_witness(n,False)==Q(1,4)
    print("full KKT matrices and unique coefficients:",2*len(sizes),
          "positive gain 1/8, sparse gain 1/4")
    for n in sizes[1:]:
        fair_zero(n)
    print("raw zero-product overrides: 2 profiles x",len(sizes)-1,"sizes; EF + PE gain 1/4")
    for m in (1,2,3,7,13,31):
        for shr in (False,True):
            transfer_chain(m,shr)
    print("independent support-transport cases: 12")
    two_cells()
    print("PASS")
