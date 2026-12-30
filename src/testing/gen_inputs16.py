# SPDX-License-Identifier: Apache-2.0
"""Writes inputs16.txt for tests16.rs / Tests16.lean, fixed seed: `function arguments...`."""
import random
random.seed(41)
L=[]; R=random.randint
def val(t):
    b=int(t[1:]); lo,hi=(0,2**b-1) if t[0]=='u' else (-2**(b-1),2**(b-1)-1)
    return random.choice([lo,hi,0,1,hi-1,lo+1,hi//3,R(lo,hi),R(lo,hi),R(0,20)])
def add(f,*a): L.append(' '.join(map(str,(f,*a))))
for i in range(1500):
    # up to 19 operations; often the table is full in between
    add('script',int(''.join(str(random.choice([0,1,2,3,4,5,6,7,8,9] if i%3 else [0,1,2,3,3,3,4,6])) for _ in range(R(1,19)))),val('u64'),random.choice([0,R(0,2**64-1)]))
    if i%3==0: add('matrix',R(0,8),val('u32'),val('u32'))
    if i%2==0: add('grid',R(0,60),val('u32'))
    if i%3==0: add('list',val('i16'),val('i16'),random.choice([0,1,2,3,3,4,val('u64')]))
    if i%3==0: add('fill',val('u64'))
add('boot')
open('inputs16.txt','w').write('\n'.join(L)+'\n'); print(len(L))
