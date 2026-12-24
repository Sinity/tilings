"""Exact test whether an integer linear system L z = c has an integer solution: column echelon form of L by unimodular
column operations.  No dependencies; used by reslat.py, lift1.py, lift8.py, semi11.py, val11.py, four.py."""
def int_solvable(L,c):
    """is there an integer z with L z = c ?"""
    m=len(L); n=len(L[0]); A=[row[:] for row in L]; c=c[:]
    col=0; piv=[]
    for r in range(m):
        # make row r have a single nonzero entry in columns >= col, by gcd column operations
        while True:
            nz=[j for j in range(col,n) if A[r][j]]
            if len(nz)<=1: break
            j0=min(nz,key=lambda j:abs(A[r][j]))
            for j in nz:
                if j!=j0:
                    q=A[r][j]//A[r][j0]
                    for i in range(m): A[i][j]-=q*A[i][j0]
        nz=[j for j in range(col,n) if A[r][j]]
        if nz:
            j=nz[0]
            if j!=col:
                for i in range(m): A[i][j],A[i][col]=A[i][col],A[i][j]
            piv.append((r,col)); col+=1
    # now A is in column echelon form: solve by forward substitution
    w=[0]*n; res=c[:]
    k=0
    for r in range(m):
        if k<len(piv) and piv[k][0]==r:
            j=piv[k][1]
            if res[r]%A[r][j]: return False
            w[j]=res[r]//A[r][j]
            for i in range(m): res[i]-=A[i][j]*w[j]
            k+=1
        elif res[r]!=0: return False
    return True
