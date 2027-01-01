#!/usr/bin/env python3
# Claude Science — the python cells of one conversation, exported 2026-12-31 12:54 UTC
# assembled by Claude Science from its record of each cell (the cell's code as read back after it ran) — the code that RAN, nothing re-derived but for ACCOUNT-ID-REMOVED, which stands for an account's folder in a path, and for a cell marked kept, which stands indented inside try/except and ends with the statement that failed; run it top to bottom in one interpreter
# Comments and printed messages were translated into English after the run, and the names of the output files were changed to English.
# The code is otherwise the code that ran (the syntax trees of the two versions were compared).

# ── cell 1 · run_q98m8k1ddx356792v2cebjb3gz · succeeded ─────────────────────────────────────────────
import random, json, time, math
t0=time.time()
# Rule: divisor beta = 2+i; class of z = (x+3y) mod 5; class 0 only divides.
# classes 1 (residue 1) and 2 (residue -i): multiplier 1+i; classes 3 (residue i) and 4 (residue -1): multiplier 3.
MULT={0:(1,0),1:(1,1),2:(1,1),3:(3,0),4:(3,0)}
UN=[(1,0),(0,1),(-1,0),(0,-1)]
def cl(x,y): return (x+3*y)%5
ADD={0:(0,0)}
for c in range(1,5):
    rep={1:(1,0),2:(0,-1),3:(0,1),4:(-1,0)}[c]; m=MULT[c]
    w=(m[0]*rep[0]-m[1]*rep[1], m[0]*rep[1]+m[1]*rep[0])
    a=[u for u in UN if cl(w[0]+u[0],w[1]+u[1])==0]; assert len(a)==1; ADD[c]=a[0]
lam=sum(0.5*math.log(m[0]**2+m[1]**2) for m in MULT.values())/5-0.5*math.log(5)
print('added terms:',ADD,' lambda = %.3f'%lam)
def step(x,y):
    c=(x+3*y)%5; m=MULT[c]; a=ADD[c]
    if c==0: u,v=x,y
    elif m[1]==0: u,v=3*x+a[0],3*y+a[1]
    else: u,v=x-y+a[0],x+y+a[1]
    p=2*u+v; r=2*v-u            # division by 2+i: (u+iv)(2-i)/5
    return p//5,r//5
KMAX=10000; N=3000; marks=[30,100,300,1000,3000,10000]
rng=random.Random(20261231); side=5**(KMAX//2+12)
tm=[]                           # merging time, or None
for n in range(N):
    x=rng.randrange(side); y=rng.randrange(side)
    a=(x,y); b=(x+1,y); t=None
    for k in range(1,KMAX+1):
        a=step(*a); b=step(*b)
        if a==b: t=k; break
    tm.append(t)
    if n%500==499: print('pairs %d, %.0f s'%(n+1,time.time()-t0),flush=True)
S={k:sum(1 for t in tm if t is None or t>k)/N for k in marks}
import numpy as np
ks=np.array(marks,float); Sv=np.array([S[k] for k in marks]); se=np.sqrt(Sv*(1-Sv)/N)
b,a0=np.polyfit(np.log(ks),1/Sv,1)
print('unmerged fraction:',{k:round(S[k],4) for k in marks},' standard error about %.4f'%se.max())
print('1/fraction = %.3f + %.3f ln k; residuals: %s'%(a0,b,np.round(1/Sv-(a0+b*np.log(ks)),4)))
print('drop between 3000 and 10000: %.2f points'%(100*(S[3000]-S[10000])))
json.dump(dict(regola={str(c):list(MULT[c]) for c in MULT},sommati={str(c):list(ADD[c]) for c in ADD},lam=lam,N=N,KMAX=KMAX,quota_separata={str(k):S[k] for k in marks},retta=dict(intercetta=float(a0),pendenza=float(b)),tempi=[t if t is not None else -1 for t in tm]),open('two_multipliers_10000.json','w'))
print('time %.0f s'%(time.time()-t0))

