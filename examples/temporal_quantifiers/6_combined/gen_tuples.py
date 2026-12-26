# writes AuxHistoryT.tla and AuxProphecyT.tla: the library theorems for tuples of 2..5 variables
import sys
def names(n): return [f"x{i}" for i in range(1,n+1)]
def one(n,thm,form,bound,prem,step,stepdef,formdef):
    x=names(n); tup="<<"+", ".join(x)+">>"; bv=", ".join(x); nv=", ".join("NEW VARIABLE "+a for a in x)
    P=(lambda e: prem.replace("@",e)+" => ") if prem else (lambda e:"")
    F=lambda e,h: form.replace("@",e).replace("#",h)
    S=lambda e,h: step.replace("@",e).replace("#",h)
    out=f'''LEMMA {thm}Of{n} == ASSUME {nv}
{' '*(len(thm)+13)}PROVE  {P(tup)}\\EE {bound} : {F(tup,bound)}
<1>1. \\EE v : [](v = {tup})
  <2>1. ASSUME NEW VARIABLE v PROVE [](v = {tup}) => [](v = {tup})  OBVIOUS
  <2>. QED BY <2>1, EEIntro
<1>2. ASSUME NEW VARIABLE v PROVE [](v = {tup}) => ({P(tup)}\\EE {bound} : {F(tup,bound)})
  <2>1. {P("v")}\\EE {bound} : {F("v",bound)}  BY {thm}, AAElim
  <2>2. ASSUME NEW VARIABLE r
        PROVE  {F("v","r")} => ([](v = {tup}) => \\EE {bound} : {F(tup,bound)})
    <3>1. v = {tup} /\\ (v = {tup})' /\\ [{S("v","r")}]_<<r, v>>
            => [{S(tup,"r")}]_<<r, {tup}>>
      BY DEF {stepdef}
    <3>2. {F("v","r")} /\\ [](v = {tup}) => {F(tup,"r")}
      {formdef[0]}
    <3>. QED BY <3>2, EEIntro
  <2>3. (\\EE {bound} : {F("v",bound)}) => ([](v = {tup}) => \\EE {bound} : {F(tup,bound)})
    BY <2>2, EEElim
'''
    if prem:
        out+=f'''  <2>4. [](v = {tup}) /\\ {prem.replace("@",tup)} => {prem.replace("@","v")}
    <3>1. v = {tup} /\\ (v = {tup})' /\\ [PossibleA({tup})]_{tup} => [PossibleA(v)]_v
      BY DEF PossibleA
    <3>. QED BY <3>1, PTL DEF Possible, PossibleA
  <2>. QED BY <2>1, <2>3, <2>4, PTL
'''
    else: out+="  <2>. QED BY <2>1, <2>3, PTL\n"
    out+=f'''<1>. QED BY <1>1, <1>2, EEElim
THEOREM {thm}{n} == \\AA {bv} : {P(tup)}\\EE {bound} : {F(tup,bound)}
BY {thm}Of{n}, AAIntro

'''
    return out
L=80
s="----------------------------- MODULE AuxHistoryT ------------------------------\n(* Theorem History for v = <<x1, ..., xn>>, n = 2..5 (generated).              *)\nEXTENDS AuxHistory\nHistA(v, h) == v' # v /\\ h' = G(v, v', h)\n\n"
for n in range(2,6):
    s+=one(n,"History","Hist(@, #)","h","","HistA(@, #)","HistA",["\n        ".join([f"<4>1. v = <<{', '.join(names(n))}>> /\\ r = F(v) => r = F(<<{', '.join(names(n))}>>)  OBVIOUS","    <4>. QED BY <3>1, <4>1, PTL DEF Hist, HistA"]).replace("\n        ","\n  ")])
open("AuxHistoryT.tla","w").write(s+"="*L+"\n")
s="----------------------------- MODULE AuxProphecyT -----------------------------\n(* Theorem ProphecyArray for v = <<x1, ..., xn>>, n = 2..5 (generated).        *)\nEXTENDS AuxProphecy\nPossibleA(v) == \\A d \\in D : C(d, v, v') => \\E i \\in Pi : P(d, i, v, v')\n\n"
for n in range(2,6):
    s+=one(n,"ProphecyArray","Array(@, #)","p","Possible(@)","Next(@, #)","Next",["BY <3>1, PTL DEF Array"])
open("AuxProphecyT.tla","w").write(s+"="*L+"\n")
