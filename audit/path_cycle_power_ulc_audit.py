"""Exact audits of the gap-composition ULC proof for all path/cycle powers.
Includes independent direct graph subset count and general endpoint capacities.
"""
from math import comb
import json,random
def box(a,d,N):
 c=[0]*(N+1);s=0
 for k in range(N+1):
  s+=a[k] if k<len(a) else 0
  if k>d:s-=a[k-d-1] if k-d-1<len(a) else 0
  c[k]=s
 return c
def counts(N,l):
 p=[1]+[0]*N
 Dp=[[0]*(n+1) for n in range(N+1)];Dc=[[0]*(n+1) for n in range(N+1)]
 for i in range(1,N+1):
  e=box(box(p,l,N),l,N)
  p=box(p,2*l,N)
  for n in range(i,N+1):
   r=n-i;Dp[n][i]=e[r]
   x=n*p[r];assert x%i==0;Dc[n][i]=x//i
 Dp[0][0]=Dc[0][0]=1
 return Dp,Dc
def test(c,n):
 for i in range(1,n):
  assert i*(n-i)*c[i]**2>=(i+1)*(n-i+1)*c[i-1]*c[i+1],(n,c,i)
 return n-1
N=160;instances=0;det=0
for l in range(1,N+1):
 DP,DC=counts(N,l)
 for n in range(1,N+1):
  instances+=2;det+=test(DP[n],n)+test(DC[n],n)
print('exact powers',instances,det,flush=True)
# Independently enumerate graph neighborhoods, no gaps used.
direct=0;coef=0;subsets=0
for l in range(1,13):
 DP,DC=counts(12,l)
 for n in range(1,13):
  for cycle,exp in [(False,DP[n]),(True,DC[n])]:
   nbr=[]
   for u in range(n):
    mask=0
    for v in range(n):
     d=abs(u-v)
     if cycle:d=min(d,n-d)
     if d<=l:mask|=1<<v
    nbr.append(mask)
   d=[0]*(n+1)
   for S in range(1<<n):
    if all(S&m for m in nbr):d[S.bit_count()]+=1
   assert d==exp,(n,l,cycle,d,exp)
   direct+=1;coef+=len(d);subsets+=1<<n
print('direct graph counts',direct,coef,subsets,flush=True)
# Arbitrary left/right endpoint cap <= common interior cap.
rng=random.Random(41720);extra=0
for _ in range(2000):
 n=rng.randint(1,70);d=rng.randint(1,30);a=rng.randint(0,d);b=rng.randint(0,d)
 p=[1]+[0]*n;q=[0]*(n+1)
 for i in range(1,n+1):
  q[i]=box(box(p,a,n),b,n)[n-i]
  p=box(p,d,n)
 extra+=test(q,n)
print('unequal-endpoint tests',extra)
json.dump(dict(power_instances=instances,ulc_determinants=det,direct_graph_instances=direct,direct_coefficients=coef,direct_subsets=subsets,asymmetric_endpoint_determinants=extra),open('path-cycle-power-ulc-audit.json','w'),indent=2)
