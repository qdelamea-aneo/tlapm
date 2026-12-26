#!/usr/bin/env python3
# trace_checker.py Theory [seconds]: check one theory sequentially, in a temporary copy, with a marker
# before each proof step.  A proof method that loops gives no error message in a batch build;
# this script then prints the last step that was started.
import sys,re,subprocess,os,tempfile
D=os.path.dirname(os.path.dirname(os.path.abspath(__file__)))+'/checker/'; P=os.path.dirname(D[:-1])
B=tempfile.mkdtemp(prefix="isa-trace-")+"/"; H=B
name=sys.argv[1];T=int(sys.argv[2]) if len(sys.argv)>2 else 25
src=open(D+name+'.thy').read().split('\n')
log=H+'/trace.log'; open(log,'w').close()
out=[];body=False;q=0;txt=0
import time
for i,l in enumerate(src):
    if body and q%2==0 and txt==0:
        m='File.append (Path.explode "%s") "%d\\n"'%(log,i+1)
        if re.match(r'(lemma|theorem|corollary|definition|fun|proposition)\b',l): l='ML \\<open>'+m+'\\<close> '+l
        elif re.match(r'\s+(have|show|moreover|also|ultimately|finally|obtain|case|next|define|then|with|from)\b',l): l='ML_prf \\<open>'+m+'\\<close> '+l
    if l.strip()=='begin': body=True
    raw=src[i]
    q+=raw.count('"'); txt+=raw.count('\\<open>')-raw.count('\\<close>')
    out.append(l)
for f in os.listdir(D):
    if f.endswith('.thy'): open(B+f,'w').write(open(D+f).read())
open(B+name+'.thy','w').write('\n'.join(out)+'\n')
open(B+'ROOT','w').write('session BIS = TLA_EE +\n theories %s\n'%name)
r=subprocess.run(['/home/user/isa/Isabelle2025/bin/isabelle','build','-o','threads=2','-o','parallel_proofs=0','-o','timeout=%d'%T,'-d',P,'-D',B],capture_output=True,text=True,env=dict(os.environ,USER_HOME='/home/user/isa/user'))
print(re.sub(r'(/tmp|/home)\S*/','',r.stdout)[:7000])
ls=open(log).read().split()
if ls: print('last line started:',ls[-1],src[int(ls[-1])-1])
