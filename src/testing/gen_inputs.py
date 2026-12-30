# SPDX-License-Identifier: Apache-2.0
"""Writes inputs.txt for tests.rs / Tests.lean: random and edge-case arguments, fixed seed."""
import random
random.seed(7)
T=dict(u8=(0,255),i8=(-128,127),u16=(0,65535),i16=(-32768,32767),u32=(0,2**32-1),i32=(-2**31,2**31-1),i64=(-2**63,2**63-1),us=(0,2**64-1))
sig=dict(mix=['u8','u8','i32','i32'],sgn=['i8','i8'],casts=['i64','u16'],bools=['u8','u8'],gcd=['u32','u32'],fact=['u16'],sw=['i16','u8'],bump=['us']*3)
def v(t):
    lo,hi=T[t]; k=random.random()
    if k<.25: return random.choice([lo,lo+1,hi,hi-1,0,1,max(lo,-1),min(hi,2)])
    if k<.6: return max(lo,min(hi,random.randint(-10,300)))
    return random.randint(lo,hi)
L=[]
for f,ts in sig.items():
    for _ in range(2500): L.append(f+' '+' '.join(str(v(t)) for t in ts))
for a in range(-128,128,1):
    for b in (-128,-3,-1,0,1,2,7,127): L.append(f'sgn {a} {b}')
for n in range(0,14): L.append(f'fact {n}')
for a in (-32768,-3,0,5,6,181,182):
    for b in (0,1,2,3,200): L.append(f'sw {a} {b}')
for _ in range(1500):
    c=random.randint(0,1000);L.append(f'bump {c} {random.randint(0,2000)} {random.randint(0,1500)}')
open('inputs.txt','w').write('\n'.join(L)+'\n'); print(len(L))
