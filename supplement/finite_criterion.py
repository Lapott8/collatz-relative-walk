#!/usr/bin/env python3
# Claude Science — the python cells of one conversation, exported 2026-12-31 13:01 UTC
# assembled by Claude Science from its record of each cell (the cell's code as read back after it ran) — the code that RAN, nothing re-derived but for ACCOUNT-ID-REMOVED, which stands for an account's folder in a path, and for a cell marked kept, which stands indented inside try/except and ends with the statement that failed; run it top to bottom in one interpreter
# Comments and printed messages were translated into English after the run, and the names of the output files were changed to English.
# The code is otherwise the code that ran (the syntax trees of the two versions were compared).

# ── cell 1 · run_wy2v6exdr9qy6wmbg71frcxv3p · succeeded ─────────────────────────────────────────────
import numpy as np, json, time, random, math, os
t0=time.time()
# ---------- arithmetic of the Gaussian integers ----------
def gnorm(a): return a[0]*a[0]+a[1]*a[1]
def gdivides(p,a):
    n=gnorm(p); x=a[0]*p[0]+a[1]*p[1]; y=a[1]*p[0]-a[0]*p[1]
    return x%n==0 and y%n==0
def gdiv(a,p):
    n=gnorm(p); x=a[0]*p[0]+a[1]*p[1]; y=a[1]*p[0]-a[0]*p[1]
    return (x//n,y//n)
PRIMES=[(1,1),(2,1),(2,-1),(3,0),(3,2),(3,-2),(4,1),(4,-1),(7,0)]
def Lvec(M):
    v=[]; m=M
    for p in PRIMES:
        e=0
        while gdivides(p,m): m=gdiv(m,p); e+=1
        v.append(e)
    assert gnorm(m)==1,M
    return v
BETA=(2,1); q=5
def setup(k):
    qk=q**k
    I=(-BETA[0]*pow(BETA[1],-1,q))%q
    for _ in range(8): I=(I-(I*I+1)*pow(2*I,-1,qk))%qk
    assert (I*I+1)%qk==0 and (BETA[0]+BETA[1]*I)%q==0
    return qk,I
def phi(x,I,qk): return (x[0]+x[1]*I)%qk
UNITS=[(1,0),(-1,0),(0,1),(0,-1)]
def make_rule(Ms,k):
    """Ms: dict class (1..4) -> multiplier. Returns tables modulo q^k."""
    qk,I=setup(k)
    PM=np.zeros(q,dtype=np.int64); PA=np.zeros(q,dtype=np.int64); PMi=np.zeros(q,dtype=np.int64)
    PM[0]=1; PMi[0]=1; L=[[0]*len(PRIMES)]
    A={}
    for c in range(1,q):
        M=Ms[c]; pm=phi(M,I,qk); PM[c]=pm; PMi[c]=pow(pm,-1,qk)
        a=[u for u in UNITS if (pm*c+phi(u,I,qk))%q==0]
        assert len(a)==1; A[c]=a[0]; PA[c]=phi(a[0],I,qk)
        L.append(Lvec(M))
    L=np.array(L,dtype=float)
    d=np.linalg.matrix_rank(L)
    U,S,Vt=np.linalg.svd(L,full_matrices=False)
    Lc=L@Vt[:d].T                      # coordinates in an orthonormal basis of the space of exponents
    phibar=phi((BETA[0],-BETA[1]),I,qk)
    return dict(k=k,qk=qk,PM=PM,PA=PA,PMi=PMi,Lc=Lc,d=int(d),phibar=phibar,A=A)
def covarianze(rule):
    k=rule['k']; qk=rule['qk']; PM,PA,PMi,Lc,d=rule['PM'],rule['PA'],rule['PMi'],rule['Lc'],rule['d']
    Us=np.array([u for u in range(qk) if u%q!=0],dtype=np.int64)
    Ds=np.arange(qk,dtype=np.int64)
    P=np.arange(qk,dtype=np.int64)
    digs=[(P//q**t)%q for t in range(k)]
    R=np.broadcast_to(Us[:,None,None],(len(Us),qk,qk)).copy()
    dl=np.broadcast_to(Ds[None,:,None],(len(Us),qk,qk)).copy()
    dX=np.zeros((len(Us),qk,qk,d))
    for t in range(k):
        p=k-t; mod=q**p
        r=np.broadcast_to(digs[t][None,None,:],R.shape)
        s=(R*r+dl)%q
        Rn=(R*PM[s]%qk)*PMi[r]%qk
        num=(PM[s]*dl+PA[s]-Rn*PA[r])%mod
        assert (num%q==0).all()
        dl=((num//q)*rule['phibar'])%(mod//q) if p>1 else np.zeros_like(dl)
        dX+=Lc[s]-Lc[r]
        R=Rn
    m=np.abs(dX.mean(axis=2)).max()
    S=np.einsum('udpi,udpj->udij',dX,dX)/qk
    return S.reshape(-1,d,d),float(m),Us
def rapporti(S,W):
    St=W@S@W
    ev=np.linalg.eigvalsh(St)
    tr=ev.sum(axis=1); mx=ev[:,-1]
    mov=tr>1e-12
    return np.where(mov,tr/np.where(mov,mx,1),np.inf),mov
def invsqrt(A):
    w,V=np.linalg.eigh(A); w=np.maximum(w,1e-12)
    return (V/np.sqrt(w))@V.T
def criterio(S,iters=60):
    A=S.mean(axis=0); W=invsqrt(A); rat,mov=rapporti(S,W)
    base=float(rat.min()); best=base; bestA=A.copy()
    for it in range(iters):
        idx=np.argsort(rat)[:max(1,int(0.03*mov.sum()))]
        A=0.8*A+0.2*S[idx].mean(axis=0)*(np.trace(A)/max(np.trace(S[idx].mean(axis=0)),1e-12))
        W=invsqrt(A); rat,mov=rapporti(S,W)
        if rat.min()>best: best=float(rat.min()); bestA=A.copy()
    return base,best,int(mov.sum()),int((~mov).sum())
# ---------- P20: the explicit rule of Proposition 4.2 of the paper (called Theorem C in the working notes) ----------
TC={1:(-1,-1),3:(-2,1),2:(0,-3),4:(-3,-2)}
qk1,I1=setup(1)
print('Theorem C, multipliers modulo beta:',{c:phi(M,I1,qk1) for c,M in TC.items()})
out={'teoremaC':{}}
for k in (1,2,3):
    rule=make_rule(TC,k); S,m,Us=covarianze(rule)
    base,best,nmov,nfermi=criterio(S)
    out['teoremaC'][k]=dict(base=base,best=best,mov=nmov,fermi=nfermi,media=m,rango=rule['d'])
    print('Theorem C  k=%d rank=%d  smallest ratio (mean metric)=%.4f  best=%.4f  moving states=%d idle=%d  |mean|=%.1e'%(k,rule['d'],base,best,nmov,nfermi,m))
# ---------- random family ----------
CAND=[(a,b) for a in range(-3,4) for b in range(-3,4) if 1<a*a+b*b<=13 and not gdivides(BETA,(a,b))]
print('candidates:',len(CAND))
random.seed(20261231)
def lam(Ms): return sum(0.5*math.log(gnorm(M)) for M in Ms.values())/q-0.5*math.log(q)
fam={3:[],4:[]}
seen=set()
while (len(fam[4])<120 or len(fam[3])<80) and len(seen)<200000:
    Ms={c:random.choice(CAND) for c in range(1,q)}
    key=tuple(Ms[c] for c in range(1,q))
    if key in seen: continue
    seen.add(key)
    if lam(Ms)>=0: continue
    d=int(np.linalg.matrix_rank(np.array([Lvec(Ms[c]) for c in range(1,q)],dtype=float)))
    if d in fam and len(fam[d])<(120 if d==4 else 80): fam[d].append(Ms)
print('rules: rank 4 =',len(fam[4]),' rank 3 =',len(fam[3]),' t=%.1fs'%(time.time()-t0))
res=[]
for d in (4,3):
    for Ms in fam[d]:
        rec=dict(M=[list(Ms[c]) for c in range(1,q)],rango=d,lam=lam(Ms))
        for k in (1,2,3):
            rule=make_rule(Ms,k); S,m,Us=covarianze(rule)
            base,best,nmov,nfermi=criterio(S,iters=40)
            rec['k%d'%k]=dict(base=base,best=best,media=m)
            if best>2.02 and k>=2: break
        res.append(rec)
out['famiglia']=res
def passa(rec,k):
    for j in range(1,k+1):
        if 'k%d'%j in rec and rec['k%d'%j]['best']>2.02: return True
    return False
for d in (4,3):
    rr=[r for r in res if r['rango']==d]
    print('rank %d: %d rules; pass at k=1: %d, within k=2: %d, within k=3: %d'%(d,len(rr),sum(r['k1']['best']>2.02 for r in rr),sum(passa(r,2) for r in rr),sum(passa(r,3) for r in rr)))
    b1=[r['k1']['best'] for r in rr]; print('   k=1 best ratio: min %.3f median %.3f max %.3f'%(min(b1),float(np.median(b1)),max(b1)))
    last=[max(r[kk]['best'] for kk in ('k1','k2','k3') if kk in r) for r in rr]
    print('   best ratio within k=3: min %.3f median %.3f max %.3f'%(min(last),float(np.median(last)),max(last)))
    print('   largest |mean displacement| (must be 0): %.1e'%max(r[kk]['media'] for r in rr for kk in ('k1','k2','k3') if kk in r))
os.makedirs('results',exist_ok=True) if not os.path.isdir('results') else None
json.dump(out,open('criterion_k123.json','w'))
print('total time %.1f s'%(time.time()-t0))

# ── cell 2 · run_ndr91cgm5zb3k50nvk4wndtbtr · succeeded ─────────────────────────────────────────────
def sottogruppo(rule):
    qk=rule['qk']; gens=[int(rule['PM'][c]) for c in range(1,q)]
    H={1}; front=[1]
    while front:
        new=[]
        for h in front:
            for g in gens:
                for e in (g,pow(g,-1,qk)):
                    v=h*e%qk
                    if v not in H: H.add(v); new.append(v)
        front=new
    return H
for k in (1,2,3):
    rule=make_rule(TC,k); S,m,Us=covarianze(rule)
    H=sottogruppo(rule); keep=np.array([int(u) in H for u in Us])
    Sr=S.reshape(len(Us),rule['qk'],rule['d'],rule['d'])[keep].reshape(-1,rule['d'],rule['d'])
    base,best,nmov,nfermi=criterio(Sr)
    print('Theorem C, reachable R only (%d of %d): k=%d smallest ratio mean metric=%.4f best=%.4f moving=%d idle=%d'%(len(H),len(Us),k,base,best,nmov,nfermi))
res=out['famiglia']
for d in (4,3):
    rr=[r for r in res if r['rango']==d]
    for kk in ('k1','k2','k3'):
        v=[r[kk]['best'] for r in rr if kk in r]
        print('rank %d %s: n=%d min %.3f median %.3f max %.3f; above 2: %d'%(d,kk,len(v),min(v),float(np.median(v)),max(v),sum(x>2+1e-9 for x in v)))
r4=[r for r in res if r['rango']==4]
print('rank 4, rules that needed k=3:',sum('k3' in r for r in r4))
print('lambda rank 4: min %.3f max %.3f; rank 3: min %.3f max %.3f'%(min(r['lam'] for r in r4),max(r['lam'] for r in r4),min(r['lam'] for r in res if r['rango']==3),max(r['lam'] for r in res if r['rango']==3)))

# ── cell 3 · run_g3nq5rv4cs3whpj34krwavgcxk · succeeded ─────────────────────────────────────────────
import numpy as np, json, time, os
assert 'make_rule' in globals() and 'out' in globals() and 'sottogruppo' in globals()
t0=time.time()
def C1_table(rule):
    Lc=rule['Lc']; d=rule['d']; C=np.zeros((q,q,d,d))
    for rho in range(1,q):
        for dd in range(q):
            r=np.arange(q); s=(rho*r+dd)%q; D=Lc[s]-Lc[r]
            C[rho,dd]=D.T@D/q
    return C
def dp_levels(Ms,kmax,use):
    """Covariance over j steps for every state (R mod 5^j, delta mod 5^j):
    Sigma_j(state) = C1(state mod 5) + mean over the 5 digits of Sigma_(j-1)(next state).
    use(j,T,rule) is called at every level."""
    r1=make_rule(Ms,1); d=r1['d']; C1=C1_table(r1).astype(np.float32)
    prev=None; res={}
    for j in range(1,kmax+1):
        rule=make_rule(Ms,j); qj=rule['qk']; PM=rule['PM'].astype(np.int64); PA=rule['PA'].astype(np.int64); PMi=rule['PMi'].astype(np.int64); pb=int(rule['phibar'])
        T=np.zeros((qj,qj,d,d),dtype=np.float32)
        dl=np.arange(qj,dtype=np.int64)[None,:]; qp=qj//q
        blk=max(1,400000//qj)
        for a in range(0,qj,blk):
            Rv=np.arange(a,min(a+blk,qj),dtype=np.int64); Rv=Rv[Rv%q!=0]
            if len(Rv)==0: continue
            R=Rv[:,None]
            acc=np.zeros((len(Rv),qj,d,d),dtype=np.float32)
            if j>1:
                for r in range(q):
                    s=(R*r+dl)%q
                    Rn=(R*PM[s]%qj)*PMi[r]%qj
                    num=(PM[s]*dl+PA[s]-Rn*PA[r])%qj
                    assert (num%q==0).all()
                    dn=((num//q)*pb)%qp
                    acc+=prev[Rn%qp,dn]
                acc/=q
            acc+=C1[(R%q),(dl%q)]
            T[Rv]=acc
        res[j]=use(j,T,rule); prev=T
    return res
MULT=np.array([pow(1000003,i,2**61-1) for i in range(16)],dtype=np.int64)
def unici(T,rule):
    d=rule['d']; qj=T.shape[0]; H=np.array(sorted(sottogruppo(rule)),dtype=np.int64)
    keys=np.empty(len(H)*qj,dtype=np.int64)
    for a in range(0,len(H),100):
        X=T[H[a:a+100]].reshape(-1,d*d)
        keys[a*qj:a*qj+len(X)]=np.round(X.astype(np.float64)*1e4).astype(np.int64)@MULT[:d*d]
    _,idx=np.unique(keys,return_index=True)
    U=T[H[idx//qj],idx%qj].astype(np.float64)
    tr=np.trace(U,axis1=1,axis2=2)
    return U[tr>1e-9],len(H)
def ratios(U,A):
    St=A@U@A.T
    ev=np.linalg.eigvalsh((St+St.transpose(0,2,1))/2)
    return ev.sum(1)/ev[:,-1]
def ottimizza(U,rng,rounds=3,its=200):
    Ab=invsqrt(U.mean(0)); rb=ratios(U,Ab); base=float(rb.min()); best=base; extra=np.array([],dtype=int)
    for rd in range(rounds):
        act=np.argsort(rb)[:3000]
        if len(U)>6000: act=np.union1d(act,rng.choice(len(U),3000,replace=False))
        act=np.union1d(act,extra).astype(int)
        Ua=U[act]; A=Ab.copy(); cur=float(ratios(Ua,A).min()); step=0.15
        for it in range(its):
            A2=A+step*(rng.standard_normal(A.shape)@A)
            v=float(ratios(Ua,A2).min())
            if v>cur: A,cur=A2,v; step=min(step*1.3,0.5)
            else: step=max(step*0.85,0.005)
        rr=ratios(U,A)
        if rr.min()>best: best=float(rr.min()); Ab=A; rb=rr
        else: extra=np.union1d(extra,np.argsort(rr)[:3000])
    return base,best
# ---- P23: check of the recurrence against the list of all paths, k=3 ----
r3=[r for r in out['famiglia'] if r['rango']==3]
def Msof(rec): return {c:tuple(rec['M'][c-1]) for c in range(1,q)}
for nome,Ms in (('Teorema C',TC),('prima regola di rango 3',Msof(r3[0]))):
    keep={}
    dp_levels(Ms,3,lambda j,T,rule: keep.__setitem__(j,T.copy()))
    rule=make_rule(Ms,3); S,m,Us=covarianze(rule)
    S=S.reshape(len(Us),rule['qk'],rule['d'],rule['d'])
    print('P23 %s: largest difference recurrence - list at k=3 = %.2e'%(nome,float(np.abs(keep[3][Us]-S).max())))
# ---- 40 rules of rank 3 ----
rng=np.random.default_rng(20261231)
ris=[]
for n,rec in enumerate(r3[:40]):
    Ms=Msof(rec); t1=time.time()
    def use(j,T,rule):
        if j==1:
            U1=T[1,1:q].astype(np.float64)        # R=1, delta not a multiple of beta: states after a pause
            return dict(un_passo_R1=ottimizza(U1,rng,rounds=2,its=300)[1])
        if j<3: return None
        U,nH=unici(T,rule); b,best=ottimizza(U,rng)
        return dict(base=b,best=best,unici=int(len(U)),H=int(nH))
    res=dp_levels(Ms,5,use)
    ris.append(dict(M=rec['M'],lam=rec['lam'],vecchio_k3=rec['k3']['best'],un_passo_R1=res[1]['un_passo_R1'],k3=res[3],k4=res[4],k5=res[5]))
    if n%10==9 or n==0: print('rule %d done in %.1f s; k3 %.3f k4 %.3f k5 %.3f; distinct at k5: %d; total %.0f s'%(n+1,time.time()-t1,res[3]['best'],res[4]['best'],res[5]['best'],res[5]['unici'],time.time()-t0),flush=True)
json.dump(dict(nota='rank 3, first 40 rules of the seventh round; smallest ratio trace/largest eigenvalue over the states with R in the subgroup of the multipliers; threshold 2.02',regole=ris),open('criterion_rank3.json','w'))
for kk in ('k3','k4','k5'):
    v=np.array([r[kk]['best'] for r in ris]); b=np.array([r[kk]['base'] for r in ris])
    print('%s: pass (>2.02) %d of %d; best ratio min %.3f median %.3f max %.3f; with the mean metric alone: pass %d, median %.3f'%(kk,int((v>2.02).sum()),len(v),v.min(),float(np.median(v)),v.max(),int((b>2.02).sum()),float(np.median(b))))
u=np.array([r['un_passo_R1'] for r in ris]); v5=np.array([r['k5']['best'] for r in ris]); old=np.array([r['vecchio_k3'] for r in ris]); v3=np.array([r['k3']['best'] for r in ris])
print('one step, states with R=1: above 2.02 in %d rules of %d; min %.3f median %.3f max %.3f'%(int((u>2.02).sum()),len(u),u.min(),float(np.median(u)),u.max()))
print('pass at k5 among those with one step R=1 above 2.02: %d of %d; among the others: %d of %d'%(int(((v5>2.02)&(u>2.02)).sum()),int((u>2.02).sum()),int(((v5>2.02)&(u<=2.02)).sum()),int((u<=2.02).sum())))
print('k3 new minus old (all states, old search): min %.3f median %.3f max %.3f'%(float((v3-old).min()),float(np.median(v3-old)),float((v3-old).max())))
print('subgroup H at k5: values',sorted(set(r['k5']['H'] for r in ris)))
print('total time %.0f s'%(time.time()-t0))

# ── cell 4 · run_cxt5vama4x6rqaqkadjz4fwdgp · succeeded ─────────────────────────────────────────────
import numpy as np, json, time
assert 'make_rule' in globals() and 'sottogruppo' in globals() and 'invsqrt' in globals() and 'out' in globals()
t0=time.time()
def ratios(U,A):
    St=A@U@A.T
    ev=np.linalg.eigvalsh((St+St.transpose(0,2,1))/2)
    return ev.sum(1)/ev[:,-1]
def Lint(Ms):
    L=np.array([[0]*len(PRIMES)]+[Lvec(Ms[c]) for c in range(1,q)],dtype=np.int64)   # rows: classes 0..4, integer exponents
    d=int(np.linalg.matrix_rank(L.astype(float))); cols=[]
    for c in range(L.shape[1]):
        if np.linalg.matrix_rank(L[:,cols+[c]].astype(float))==len(cols)+1: cols.append(c)
        if len(cols)==d: break
    return L[:,cols],d
def dp_exact(Ms,kmax):
    """N_j(state) = 5^j * covariance over j steps, in exact integers; states with R in the subgroup of the multipliers."""
    Li,d=Lint(Ms)
    C1=np.zeros((q,q,d,d),dtype=np.int64)
    for rho in range(1,q):
        for dd in range(q):
            r=np.arange(q); s=(rho*r+dd)%q; D=Li[s]-Li[r]; C1[rho,dd]=D.T@D
    prev=None; lev={}
    for j in range(1,kmax+1):
        rule=make_rule(Ms,j); qj=rule['qk']; PM=rule['PM'].astype(np.int64); PA=rule['PA'].astype(np.int64); PMi=rule['PMi'].astype(np.int64); pb=int(rule['phibar'])
        H=np.array(sorted(sottogruppo(rule)),dtype=np.int64)
        N=np.zeros((qj,qj,d,d),dtype=np.int64)
        R=H[:,None]; dl=np.arange(qj,dtype=np.int64)[None,:]; qp=qj//q
        acc=np.zeros((len(H),qj,d,d),dtype=np.int64)
        if j>1:
            for r in range(q):
                s=(R*r+dl)%q; Rn=(R*PM[s]%qj)*PMi[r]%qj
                num=(PM[s]*dl+PA[s]-Rn*PA[r])%qj; assert (num%q==0).all()
                acc+=prev[Rn%qp,((num//q)*pb)%qp]
        acc+=q**(j-1)*C1[(R%q),(dl%q)]
        N[H]=acc; prev=N
        X=np.unique(acc.reshape(-1,d*d),axis=0); X=X[np.abs(X).sum(1)>0]
        lev[j]=(X.reshape(-1,d,d),int(len(H)),int(len(H)*qj))
    return lev,d
def ottimizzaA(U,rng,its=300):
    A=invsqrt(U.mean(0)); rb=ratios(U,A)
    act=np.argsort(rb)[:1500]
    if len(U)>3000: act=np.union1d(act,rng.choice(len(U),1500,replace=False))
    Ua=U[act]; cur=float(ratios(Ua,A).min()); step=0.15
    for it in range(its):
        A2=A+step*(rng.standard_normal(A.shape)@A); v=float(ratios(Ua,A2).min())
        if v>cur: A,cur=A2,v; step=min(step*1.3,0.5)
        else: step=max(step*0.85,0.005)
    return A,float(ratios(U,A).min())
def det_int(M):                      # Bareiss with Python integers: exact
    n=len(M); M=[row[:] for row in M]; prev=1; sign=1
    for i in range(n-1):
        if M[i][i]==0:
            for r in range(i+1,n):
                if M[r][i]!=0: M[i],M[r]=M[r],M[i]; sign=-sign; break
            else: return 0
        for r in range(i+1,n):
            for c in range(i+1,n):
                M[r][c]=(M[r][c]*M[i][i]-M[r][i]*M[i][c])//prev
        prev=M[i][i]
    return sign*M[n-1][n-1]
def posdef_int(M): return all(det_int([row[:m] for row in M[:m]])>0 for m in range(1,len(M)+1))
def adj_int(P):
    n=len(P); A=[[0]*n for _ in range(n)]
    for i in range(n):
        for j in range(n):
            A[j][i]=(-1)**(i+j)*det_int([[P[a][b] for b in range(n) if b!=j] for a in range(n) if a!=i])
    return A
def certifica(U,Pint):
    """True if for every N: tr(adj(P) N) P - 2 det(P) N is positive definite, that is tr(Q S) > 2 lambda_max with Q = P^-1."""
    d=len(Pint)
    if not posdef_int(Pint): return -1
    adj=adj_int(Pint); detP=det_int(Pint); bad=0
    for Nm in U.tolist():
        t=sum(adj[i][j]*Nm[j][i] for i in range(d) for j in range(d))
        if not posdef_int([[t*Pint[i][j]-2*detP*Nm[i][j] for j in range(d)] for i in range(d)]): bad+=1
    return bad
rng=np.random.default_rng(7)
def prova(Ms,kmax=3):
    lev,d=dp_exact(Ms,kmax); storia=[]
    for j in range(1,kmax+1):
        Nu,nH,nstati=lev[j]; U=Nu.astype(float)/q**j
        A,cur=ottimizzaA(U,rng); storia.append(round(cur,4))
        if cur<=2.003: continue
        P=np.linalg.inv(A.T@A); P=(P+P.T)/2
        for scala in (60,400,4000):
            Pint=np.rint(P*scala/np.abs(P).max()).astype(np.int64).tolist()
            if certifica(Nu,Pint)==0:
                return dict(ok=True,k=j,rapporto=cur,P=Pint,matrici_distinte=int(len(Nu)),stati=nstati,H=nH,storia=storia,d=d)
    return dict(ok=False,k=None,storia=storia,d=d)
cert={}
c=prova(TC,1); cert['teoremaC']=c
print('Theorem C: exact certificate at k=%s ok=%s ratio=%.4f distinct matrices=%s states=%s P=%s'%(c['k'],c['ok'],c.get('rapporto',float('nan')),c.get('matrici_distinte'),c.get('stati'),c.get('P')))
r4=[r for r in out['famiglia'] if r['rango']==4]; lista=[]
for n,rec in enumerate(r4):
    Ms={cc:tuple(rec['M'][cc-1]) for cc in range(1,q)}
    c=prova(Ms,3); c['M']=rec['M']; c['lam']=rec['lam']; lista.append(c)
    if n%30==29: print('done %d rules, %.0f s'%(n+1,time.time()-t0),flush=True)
cert['rango4']=lista
json.dump(cert,open('certificates_rank4.json','w'))
ok=[c for c in lista if c['ok']]
print('rank 4: exactly certified %d of %d; by k: %s'%(len(ok),len(lista),{k:sum(c['k']==k for c in ok) for k in (1,2,3)}))
print('   ratio (floating point) among the certified: min %.3f median %.3f max %.3f'%(min(c['rapporto'] for c in ok),float(np.median([c['rapporto'] for c in ok])),max(c['rapporto'] for c in ok)))
print('   distinct matrices checked in all: %d; states in all: %d'%(sum(c['matrici_distinte'] for c in ok),sum(c['stati'] for c in ok)))
print('   not certified:',[(c['M'],c['storia']) for c in lista if not c['ok']][:5])
# small computation for the case of two independent multipliers (three numbers measured earlier)
kk=np.array([100,1000,3000.]); Q=np.array([0.687,0.577,0.538])
sl,ic=np.polyfit(np.log(kk),1/Q,1)
print('two independent: 1/fraction = %.3f + %.3f ln k; drop of 1/ln k between 100 and 3000: %.1f%%; measured drop: %.1f%%; residuals of the fit: %s'%(ic,sl,100*(1-np.log(100)/np.log(3000)),100*(1-Q[2]/Q[0]),np.round(1/Q-(ic+sl*np.log(kk)),4)))
print('time %.0f s'%(time.time()-t0))

