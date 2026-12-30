# SPDX-License-Identifier: LicenseRef-INRIA-CompCert
"""Changes one instruction at a time in the optimized assembly and counts how many changes the
comparison detects.  Run in this directory after compare_asm.sh."""
import subprocess,random,re
random.seed(1)
swap={'je':'jne','jne':'je','jb':'jbe','ja':'jae','jl':'jle','jg':'jge','jae':'ja','jbe':'jb','setb':'setbe','seta':'setae','setl':'setle','setg':'setge','sete':'setne','setne':'sete','addq':'subq','subq':'addq','cqto':'xorl %edx, %edx #','shlq':'shrq','imulq':'addq'}
n=c=0; miss=[]
for i in ['','2','3','4','5','6']:
    L=open(f's{i}true.s').read().split('\n'); ref=open(f'../../clight/testing/rust{i}.out').read()
    idx=[k for k,l in enumerate(L) if l.split() and l.split()[0] in swap and '%rsp' not in l]
    for k in random.sample(idx,min(12,len(idx))):
        M=L[:]; op=L[k].split()[0]; M[k]=L[k].replace(op,swap[op],1); open('mm.s','w').write('\n'.join(M))
        if subprocess.run(f'gcc -w -o mm h{i}.c mm.s',shell=True).returncode: continue
        n+=1
        try: o=subprocess.run(f'timeout 3 ./mm < ../../clight/testing/inputs{i}.txt',shell=True,capture_output=True,text=True).stdout
        except Exception: o=''
        if o!=ref: c+=1
        else: miss.append((i,k+1,L[k].strip()))
print(n,'altered,',c,'detected; missed:',miss)
