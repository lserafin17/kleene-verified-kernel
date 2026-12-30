# SPDX-License-Identifier: Apache-2.0
"""Writes inputs3.txt for tests3.rs / Tests3.lean: `function cell1 cell2 args...`, fixed seed."""
import random
random.seed(12)
M=2**64-1; U=2**32-1; I=2**31; L=[]; R=random.randint
def cell(): return random.choice([0,1,M,M-1,R(0,1000),R(0,1000),R(0,M)])
def u32(): return random.choice([0,1,2,U,U-1,R(0,100),R(0,100),R(0,U),R(0,U)])
def i32(): return random.choice([0,1,-1,I-1,-I,R(-100,100),R(-100,100),R(-I,I-1)])
def add(f,*a): L.append(' '.join(map(str,(f,cell(),cell())+a)))
for _ in range(2000):
    add('gcd',u32(),u32()); add('abs_diff',u32(),u32()); add('clamp',i32(),i32(),i32()); add('swap'); add('sort2')
    add('pair',cell(),cell()); add('bump_n',R(0,60)); add('tri',R(0,300))
for n in range(30): add('fact',n); add('even',n); add('odd',n)
for n in (0,1,2): add('tri',n); add('bump_n',n)
open('inputs3.txt','w').write('\n'.join(L)+'\n'); print(len(L))
