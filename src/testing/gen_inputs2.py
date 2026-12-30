# SPDX-License-Identifier: Apache-2.0
"""Writes inputs2.txt for tests2.rs / Tests2.lean: `function cell1 cell2 args...`, fixed seed."""
import random
random.seed(11)
M=2**64-1; L=[]; R=random.randint
def cell(): return random.choice([0,1,M,M-1,R(0,1000),R(0,1000),R(0,M)])
def add(f,*a): L.append(' '.join(map(str,(f,cell(),cell())+a)))
for _ in range(2000): L.append(f'pair {R(0,1000)} {cell()} {R(0,3000)} {R(0,1500)}'); add('pair',cell(),cell()); add('swap'); add('sort2')
for n in list(range(0,30))*3: add('fact',n)
for n in list(range(0,60))+[199,500,1001]: add('even',n); add('odd',n)
for n in range(0,17): add('fib',n)
for m in range(0,3):
    for n in range(0,9): add('ack',m,n)
for n in (65534,65535): add('ack',0,n)
for a in (-2**31,-2**31+1,2**31-1,-1,0,1):
    for b in (-2**31,-1,0,1,2,2**31-1): add('egcd',a,b)
for _ in range(2000): add('egcd',R(-2**31,2**31-1),R(-2**31,2**31-1)); add('egcd',R(-100,100),R(-100,100))
for _ in range(600): add('count',R(0,140))
open('inputs2.txt','w').write('\n'.join(L)+'\n'); print(len(L))
