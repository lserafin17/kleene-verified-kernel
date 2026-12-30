# SPDX-License-Identifier: Apache-2.0
"""Writes inputs6.txt for tests6.rs / Tests6.lean, fixed seed.
Kernel: `function used map0..map3 page entry`; the others: `function arguments...`."""
import random
random.seed(19)
M=2**64-1; L=[]; R=random.randint
def val(t):
    b=int(t[1:]); lo,hi=(0,2**b-1) if t[0]=='u' else (-2**(b-1),2**(b-1)-1)
    return random.choice([lo,hi,0,1,hi-1,lo+1,hi//3,R(lo,hi),R(lo,hi),R(lo,hi)])
def word(): return random.choice([0,M,M,M-(1<<R(0,63)),2**R(0,64)-1,R(0,M)])
def bmap(): return random.choice([[M]*R(0,3)+[word() for _ in range(4)],[M]*4])[:4]
def page(): return random.choice([0,1,3,7,9,511,511,512,513,M,R(0,511),R(0,511),R(0,511)])
def used(): return random.choice([0,1,2,3,255,256,2**32-1,R(0,256),R(0,256),R(0,256)])
def add(f,*a): L.append(' '.join(map(str,(f,*a))))
for _ in range(600):
    e=random.choice([0,2,R(0,M)&~1,0]); add('call_map',used(),*bmap(),page(),e if R(0,4) else e|1)
    e=random.choice([R(0,255)<<12|1]*8+[R(0,300)<<12|1,0,R(0,M),R(0,2**52-1)<<12|1]); add('call_unmap',used(),*bmap(),page(),e)
for _ in range(400):
    c=bmap(); c[0]=random.choice([0,0,1,5,R(0,M)&~255,R(0,M),c[0]])
    add('kstart',random.choice([0,0,1,5,2**26,2**31,2**32-3,2**32-1]),*c,random.choice([0,3,7,9,R(0,511)]),random.choice([0,0,1,R(0,255)<<12|1,R(0,M)]))
for _ in range(500):
    add('cmd',R(0,4),val('i64'),val('i64')); add('pair',val('u32'),val('u64')); add('spread',val('i16'),val('i16'))
    add('chained',random.choice([R(0,1000),1000,1001,val('u32')]),random.choice([0,1,R(0,1000),R(0,9),1001,val('u32')])); add('recur',R(0,25),random.choice([R(0,9),val('u64')]))
open('inputs6.txt','w').write('\n'.join(L)+'\n'); print(len(L))
