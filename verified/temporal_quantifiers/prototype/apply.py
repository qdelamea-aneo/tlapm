# Insert the prototype translation in a scratch copy of tlapm (directory given as argument).
import sys,shutil,os
T=sys.argv[1]; H=os.path.dirname(os.path.abspath(__file__)); O=H+'/../checker/ocaml/'
s=open(O+'ee_checker.ml').read(); open(T+'/src/expr/ee_checker.ml','w').write('[@@@ocaml.warning "-a"]\n'+s)
s=open(O+'search.ml').read(); open(T+'/src/expr/search.ml','w').write('[@@@ocaml.warning "-a"]\n'+s)
p=T+'/src/expr/e_tquant.ml'; orig='/home/user/tlapm/src/expr/e_tquant.ml'
s=open(orig).read()
mark='''(****************************************************************************)
(* Entry points                                                             *)'''
assert s.count(mark)==1
s=s.replace(mark,'[@@@ocaml.warning "-a"]\n'+open(H+'/translate.ml').read()+mark)
mark='''(* Debugging (`--debug tquant`): the hypotheses'''
assert s.count(mark)==1
s=s.replace(mark,'''(* Prototype: compare with the verified checker; the results are appended to the file $TQCMP. *)
let check (r : Method.tquant_rule) (sq : sequent) : verdict =
  let old = check r sq in
  begin match Sys.getenv_opt "TQCMP" with
    | None -> ()
    | Some file ->
        let t0 = Unix.gettimeofday () in
        let nw = try Verified.verdict r (make_view sq) with Refuse msg -> "UNSUPPORTED " ^ msg | Too_large -> "LIMIT" in
        let t = Unix.gettimeofday () -. t0 in
        let ch = open_out_gen [Open_append ; Open_creat] 0o644 file in
        Printf.fprintf ch "%s|%s|%s|%s|%.4f\\n" (Util.location ~cap:false sq.active)
          (Method.tquant_rule_name r) (match old with Accepted _ -> "ACCEPT" | Refused _ -> "REFUSE") nw t;
        close_out ch
  end;
  old

'''+mark)
open(p,'w').write(s)
