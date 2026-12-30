# SPDX-License-Identifier: Apache-2.0
"""Writes inputs4.txt for tests4.rs / Tests4.lean: `function cell0..cell3 args...`, fixed seed."""
import random
random.seed(13)
M=2**64-1; L=[]; R=random.randint
def val(t):
    b=int(t[1:]); lo,hi=(0,2**b-1) if t[0]=='u' else (-2**(b-1),2**(b-1)-1)
    return random.choice([lo,hi,0,1,hi-1,lo+1,hi//3,R(lo,hi),R(lo,hi),R(lo,hi),1<<R(0,b-2)])
def amt(t):
    b=int(t[1:]); return random.choice([0,1,b-1,b-1,b,R(0,b-1),R(0,b-1),R(0,b-1),R(0,b-1)]+([-1,-R(1,99)] if t[0]=='i' else []))
def arr(t): return [val(t) for _ in range(4)]
def word(): return random.choice([0,M,M,M-(1<<R(0,63)),M-(1<<R(0,63)),2**R(0,64)-1,R(0,M),R(0,M)])
def bmap(): return random.choice([[M]*R(0,3)+[word() for _ in range(4)],[M]*4])[:4]
def add(f,c,*a): L.append(' '.join(map(str,(f,*c,*a))))
T=['u8','u16','u32','u64','i8','i16','i32','i64']
Z=[0]*4
for _ in range(220):
    for t in T:
        for k in range(6): add('b_'+t,Z,k,val(t),val(t) if k<4 else max(-2**(int(t[1:])-1),min(amt(t),127)))
for _ in range(700):
    add('is_used',bmap(),R(0,255)); add('free',bmap(),R(0,255))
    add('sh1',Z,val('i64'),R(0,66)); add('sh2',Z,val('u8'),R(-1,8)); add('sh3',Z,val('i16'),R(-1,16)); add('rotl',Z,val('u32'),R(0,33))
    add('ones',Z,val('u64')); add('sum',arr('u8')); add('rev',arr('i32')); add('fill',arr('i16'),val('i16'))
    add('put',arr('u64'),R(0,4),val('u64')); add('mv',arr('u64'),R(0,4),R(0,4))
for i in (256,257,300,M,M-63): add('free',bmap(),i); add('is_used',bmap(),i); add('put',arr('u64'),i,1)
for _ in range(300):
    c=bmap(); c[0]=M-(1<<R(0,63)) if R(0,2) else R(0,M); add('alloc',c)
    add('kmain',[R(0,M),*bmap()[1:]])
for _ in range(20): add('alloc',bmap()); add('kmain',bmap())
open('inputs4.txt','w').write('\n'.join(L)+'\n'); print(len(L))
