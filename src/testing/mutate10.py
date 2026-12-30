# SPDX-License-Identifier: Apache-2.0
"""Break the translated programs of Trap.lean in one place at a time and check the proofs again.
Run from the package directory after `lake build`: python3 testing/mutate10.py [how many]   (a random choice; about 15 seconds each)
Prints the function, the change, the number of errors (0 means accepted) and the first error."""
import re,subprocess,os,sys,random
from concurrent.futures import ThreadPoolExecutor
src=open('Trap.lean').read()
src=src[:src.index("/-! ## Part 4. The processor and the running system")]+"end MIR.Calls.Paging.Process.Trap\n"
defs={}
for m in re.finditer(r"^def (\w+) : Prog := \[\n(.*?)\n\n",src,re.S|re.M): defs[m[1]]=(m.start(),m.end())
swap=[(".bin .lt",".bin .le"),(".bin .le",".bin .lt"),(".bin .ge",".bin .gt"),(".bin .eq",".bin .ne"),(".bin .ne",".bin .eq"),(".ovf .add",".ovf .sub"),(".ovf .mul",".ovf .add"),(".bin .rem",".bin .div"),
 (".int (0)",".int (1)"),(".int (1)",".int (0)"),(".int (3)",".int (2)"),(".int (4)",".int (3)"),(".int (5)",".int (4)"),(".int (16)",".int (17)"),(".int (17)",".int (16)"),(".int (18)",".int (17)"),(".int (288)",".int (289)"),
 (".int (514)",".int (2)"),(".int (4095)",".int (4096)"),(") 16)",") 17)"),(") 18)",") 17)"),(") 288)",") 289)"),
 (".int (512)",".int (511)"),(".int (511)",".int (510)"),(".int (39)",".int (38)"),(".int (30)",".int (31)"),(".int (21)",".int (22)"),(".int (8192)",".int (8191)"),(".int (131072)",".int (131071)"),(".int (4096)",".int (4095)"),(".int (47)",".int (48)"),(".bin .div",".bin .rem"),(".bool false",".bool true"),(") 8192)",") 8193)"),("131463","131447"),("131447","131463"),("131124","131125"),("131125","131124"),("131141","131159"),("131159","131141"),("131076","131092"),('"save"','"load"'),('"load"','"save"'),('"start"','"pick"'),('"quit"','"spawn"'),(".int (6)",".int (7)"),(".int (9)",".int (8)"),(".bin .or",".bin .xor"),(".bin .xor",".bin .or"),(".bin .shl",".bin .shr"),(".bin .shr",".bin .shl"),(".int (17)",".int (1)"),(".int (1)",".int (17)"),(".int (7)",".int (6)"),(".int (8)",".int (7)"),(".int (257)",".int (256)"),(".int (255)",".int (254)"),(".int (12)",".int (11)"),(".int (256)",".int (257)"),(".int (2)",".int (1)"),(".int (64)",".int (65)"),(".bin .gt",".bin .ge"),(".bin .and",".bin .or"),(".ovf .sub",".ovf .add"),('"in_use"','"pick"'),(".fld 23",".fld 29"),(".copy 15",".copy 19"),(".copy 19",".copy 15")]
out=[]
for f,(a,b) in defs.items():
    body=src[a:b]
    for x,y in swap:
        for m in re.finditer(re.escape(x),body): out.append((f,x+" -> "+y,src[:a]+body[:m.start()]+y+body[m.end():]+src[b:]))
    for m in re.finditer(r"\.store \d+ \([^()]*(?:\([^()]*\))?[^()]*\)(, )?",body): out.append((f,"drop store "+m[0],src[:a]+body[:m.start()]+body[m.end():]+src[b:]))
    for m in re.finditer(r"\(\.copy (\d+)\) \(\.copy (\d+)\)",body): out.append((f,"swap operands "+m[0],src[:a]+body[:m.start()]+f"(.copy {m[2]}) (.copy {m[1]})"+body[m.end():]+src[b:]))
    for m in re.finditer(r"\.call \"\w+\" \[.*?\]",body):
        c=re.findall(r"\.copy \d+",m[0])
        for x,y in zip(c[1:],c[2:]): out.append((f,"swap arguments "+m[0]+" "+x+" "+y,src[:a]+body[:m.start()]+m[0].replace(x+",","#").replace(y,x).replace("#",y+",")+body[m.end():]+src[b:]))
    for m in re.finditer(r"\.call \"(quit|discard|leave|adopt)\" .*? (\d+)\)",body): out.append((f,"drop the call of "+m[1],src[:a]+body[:m.start()]+f".goto {m[2]})"+body[m.end():]+src[b:]))
    for m in re.finditer(r"\[\(0, (\d+)\)\] \(some (\d+)\)",body): out.append((f,"swap branches "+m[0],src[:a]+body[:m.start()]+f"[(0, {m[2]})] (some {m[1]})"+body[m.end():]+src[b:]))
def run(k):
    f,d,t=out[k]; p=f'testing/mut10_{k}.lean'; open(p,'w').write(t)
    try: r=subprocess.run(['lake','env','lean','-M','3000',p],capture_output=True,text=True,timeout=400); o=r.stdout+('' if r.returncode in (0,1) else 'error: ended with '+str(r.returncode))
    except subprocess.TimeoutExpired: o="timeout error:"
    os.remove(p); errs=[l for l in o.splitlines() if 'error' in l]
    return f,d,len(errs),(errs or [''])[0][-110:]
print(len(out),"altered programs in all",flush=True)
if len(sys.argv)>1: random.Random(10).shuffle(out); out=[x for x in out if x[0] in sys.argv[2:] or not sys.argv[2:]][:int(sys.argv[1])]
with ThreadPoolExecutor(2) as ex:
    for r in ex.map(run,range(len(out))): print(*r,sep=" | ",flush=True)
