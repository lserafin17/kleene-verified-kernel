# SPDX-License-Identifier: Apache-2.0
"""Writes inputs8.txt for tests8.rs / Tests8.lean, fixed seed: `function arguments...`."""
import random
random.seed(23)
L=[]; R=random.randint
def val(t):
    b=int(t[1:]); lo,hi=(0,2**b-1) if t[0]=='u' else (-2**(b-1),2**(b-1)-1)
    return random.choice([lo,hi,0,1,hi-1,lo+1,hi//3,R(lo,hi),R(lo,hi),R(0,20)])
def add(f,*a): L.append(' '.join(map(str,(f,*a))))
for i in range(700):
    add('median',*random.sample([R(0,5),R(0,5),val('u64'),val('u64'),val('u64')],3))
    add('reverse',val('u32')); add('after',val('u32')); add('nest',val('u32'),val('u32')); add('dflts',val('i32'))
    # mostly programs that keep the stack between 1 and 4 entries
    d,ops=0,[]
    for _ in range(R(1,9)):
        o=random.choice([1,2] if d<2 else [3,4,5,1,2]) if R(0,9) else R(0,9)
        ops.append(o); d+=1 if o in (1,2) else -1
    add('rpn',int(''.join(map(str,reversed(ops))) or 0),val('i64'),val('i64'))
    add('opts',random.choice([R(0,200),val('u32')]),val('u32'))
    small=lambda: random.choice([0,0,1,1,2,R(0,255),255]); add('window',small(),small(),small(),random.choice([R(-99,99),val('i32')]))
    add('points',random.choice([R(-99,99),val('i32')]),random.choice([R(-99,99),val('i32')])); add('rounds',R(0,40))
    add('lend',val('u32'),val('u8'),val('u16')); add('minus',val('i64'),val('i64'))
    add('results',random.choice([0,R(0,1100),1000,1001,val('u32')]),random.choice([0,R(0,1100),1000,1001,val('u32')]))
add('kstart'); add('boot')
open('inputs8.txt','w').write('\n'.join(L)+'\n'); print(len(L))
