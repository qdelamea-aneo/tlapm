# Independent check of the witnesses used in the validity arguments of TRACE and INSERT,
# on random behaviours given as (prefix, state repeated for ever).  Exact, not only on a prefix:
# after the prefix, the tail is periodic and we check a full period.
import random
random.seed(1)
def beh():
    n=random.randint(0,8); return [random.randint(0,2) for _ in range(n)]+[random.randint(0,2)]
def trace(v):
    # v: list, last value repeated for ever
    v=v+[v[-1]]*2; h=[0]
    for a,b in zip(v,v[1:]): h.append(h[-1]+(a!=b))
    t={}
    for a,b in zip(h,v): t.setdefault(a,b)
    ok=h[0]==0 and all(t[a]==b for a,b in zip(h,v))
    ok&=all((a!=b and h[i+1]==h[i]+1) or (h[i+1]==h[i] and a==b) for i,(a,b) in enumerate(zip(v,v[1:])))
    return ok
def insert(v,k):
    # tail: last state repeated for ever, k(last)+1 occurrences each: periodic, take two periods
    src=v+[v[-1]]*3; rho=[];s=[]
    for a in src:
        for j in range(k(a),-1,-1): rho.append(a); s.append(j)
    ok=s[0]==k(rho[0]); moves=0
    for i in range(len(s)-1):
        a,b,c,d=rho[i],rho[i+1],s[i],s[i+1]
        act=(d==k(b)) if c==0 else (a==b and d==c-1)
        if not(act or (a==b and c==d)): ok=False
        if i>=len(s)-2*(k(v[-1])+1)-1 and c==0 and d!=c: moves+=1   # in the periodic tail
    def des(x): return [y for i,y in enumerate(x) if i==0 or x[i-1]!=y]
    return ok and moves>0 and des(rho)==des(v)
N=20000; assert all(trace(beh()) for _ in range(N))
for _ in range(N):
    m=[random.randint(1,4) for _ in range(3)]; assert insert(beh(),lambda a:m[a])
print("TRACE, INSERT witnesses ok on",N,"behaviours; INSERT with k=0:",insert([1],lambda a:0))
