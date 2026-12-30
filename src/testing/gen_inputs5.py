# SPDX-License-Identifier: Apache-2.0
"""Writes inputs5.txt for tests5.rs / Tests5.lean, fixed seed.
Kernel: `function used map0..map3 page entry`; Mix: `function f a b y r0 r1 r2 target z arg1 arg2`."""
import random
random.seed(17)
M=2**64-1; L=[]; R=random.randint
def val(t):
    b=int(t[1:]); lo,hi=(0,2**b-1) if t[0]=='u' else (-2**(b-1),2**(b-1)-1)
    return random.choice([lo,hi,0,1,hi-1,lo+1,hi//3,R(lo,hi),R(lo,hi),R(lo,hi)])
def word(): return random.choice([0,M,M,M-(1<<R(0,63)),2**R(0,64)-1,R(0,M)])
def bmap(): return random.choice([[M]*R(0,3)+[word() for _ in range(4)],[M]*4])[:4]
def page(): return random.choice([0,1,3,7,9,511,511,512,513,M,R(0,511),R(0,511),R(0,511)])
def add(f,*a): L.append(' '.join(map(str,(f,*a))))
def used(): return random.choice([0,1,2,3,255,256,2**32-1,R(0,256),R(0,256),R(0,256)])
for _ in range(700):
    e=random.choice([0,2,R(0,M)&~1,0]); add('map_page',used(),*bmap(),page(),e if R(0,4) else e|1)
    e=random.choice([R(0,255)<<12|1]*8+[R(0,300)<<12|1,0,R(0,M),R(0,2**52-1)<<12|1]); add('unmap_page',used(),*bmap(),page(),e)
for _ in range(300):
    c=bmap(); c[0]=random.choice([0,0,1,5,R(0,M)&~255,R(0,M)])
    add('kstart',random.choice([0,0,1,5,2**26,2**31,2**32-2,2**32-3,2**32-1]),*c,random.choice([0,3,7,9,R(0,511)]),random.choice([0,0,1,R(0,255)<<12|1,R(0,M)]))
def mix(): return [R(0,1),val('u8'),val('u32'),val('i16'),val('u16'),val('u16'),val('u16'),val('i64'),val('i64')]
def small(b): return [b[0],R(0,130),random.choice([R(0,2**32//3),b[2]]),R(-20000,20000),*b[4:]]
for _ in range(600):
    m=mix(); add('total',*m); add('redirect',*m); add('field',*m,val('i64'))
    m=random.choice([m,small(m),small(m)])
    add('outer',*m,val('u8') if R(0,2) else R(0,120)); add('bump',*m,R(0,125))
    add('put',*m,random.choice([0,1,2,2,3,M]),val('u16') if R(0,1) else R(0,5000)); add('follow',*m,val('i64') if R(0,1) else R(-99,99))
open('inputs5.txt','w').write('\n'.join(L)+'\n'); print(len(L))
