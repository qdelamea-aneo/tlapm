(*
 * module/m_dep.ml --- module dependencies
 *
 *
 * Copyright (C) 2008-2010  INRIA and Microsoft Corporation
 *)
open Ext
open Property
open Util.Coll

open Expr.T

open M_t


(* The names of modules in `m` that are not submodules of `m`, and the names
of all submodules of `m`.  A submodule is visible after its text, in the
modules that contain it.  The other names are modules that are files, or
submodules of the modules that `m` extends. *)
let external_deps m =
  let deps = ref Hs.empty in
  let submodules = ref Hs.empty in
  let depend visible (name : Util.hint) =
    if not (Hs.mem name visible) then deps := Hs.add name !deps in
  let mapper visible = object (self : 'self)
    inherit [unit] Proof.Visit.iter_concrete as super
    method defn scx df = begin match df.core with
      | Recursive (_, _) -> ()
      | Operator (_, e) ->
          self#expr scx e
      | Bpragma (_,e,l) ->
          self#expr scx e
      | Instance (_, ins) ->
          depend visible (ins.inst_mod @@ df);
          List.iter begin
            fun (_, e) -> self#expr scx e
          end ins.inst_sub
    end; super#defn scx df
  end in
  let rec visit visible mu = match mu.core with
    | Submod subm ->
        let m = subm.core in
        List.iter (depend visible) m.extendees;
        ignore (List.fold_left visit visible m.body);
        submodules := Hs.add m.name !submodules;
        Hs.add m.name visible
    | Anoninst (ins, _) ->
        ignore ((mapper visible)#defn ((), Deque.empty)
                  (Instance ("_" @@ mu, ins) @@ mu));
        visible
    | _ ->
        List.iter begin
          fun h -> ignore ((mapper visible)#hyp ((), Deque.empty) h)
        end (hyps_of_modunit mu);
        (* a DEFINE step can contain an INSTANCE *)
        begin match mu.core with
          | Theorem (_, _, _, prf, _, _) ->
              (mapper visible)#proof ((), Deque.empty) prf
          | _ -> ()
        end;
        visible
  in
  ignore (List.fold_left visit Hs.empty m.core.body);
  List.iter (depend Hs.empty) m.core.extendees;
  !deps, !submodules

(**
 @param mcx Sm (StringMap) of mule_ wrapped *)
let schedule mcx =

  (* computes the dependency order between modules*)
  let moddeps = Sm.map (fun modul -> fst (external_deps modul)) mcx in
  let seen = ref Hs.empty in
  let order = ref [] in
  let rec spin mn m =
    let mn = mn @@ m in
    if Hs.mem mn !seen then () else begin
      seen := Hs.add mn !seen;
      Hs.iter begin
        fun dep ->
          match Sm.find_opt dep.core mcx with
          | Some m -> spin dep.core m
          (* a submodule of an extended module, which comes before `m`; if
          there is no such module, then `M_elab` reports it *)
          | None -> ()
      end (Sm.find mn.core moddeps);
      order := m :: !order
    end
  in
  Sm.iter spin mcx;
  let modules = M_flatten.modules mcx in
  let order = List.rev_map begin
    fun m ->
      match m.core.stage with
        | Special | Flat | Final _ -> m
        | Parsed -> M_flatten.flatten modules m
  end !order in
  let mc = List.fold_left begin
    fun mc m -> Sm.add m.core.name.core m mc
  end Sm.empty order in
  (mc, order)


let%test_module _ = (module struct
  let sexp_of_string = Sexplib.Std.sexp_of_string
  let sexp_of_list = Sexplib.Std.sexp_of_list
  let sexp_of_int = Sexplib.Std.sexp_of_int
  let compare_string = Base.compare_string
  let compare_list = Base.compare_list
  let compare_int = Base.compare_int

  module B = Builtin

  let stloc =
    { Loc.file = "<Test>" ;
      Loc.start = Loc.dummy ;
      Loc.stop = Loc.dummy }

  let stm x = Util.locate x stloc
  let st = stm ()

  let nullary what op =
    Definition (Operator (what @@ st, Apply (Internal op @@ st, []) @@ st)
      @@ st, Builtin, Visible, Export) @@ st

  let create_test_case ls =
    List.fold_left begin
      fun acc (nm,depls,df) ->
        let m = begin
          stm {
            name = noprops nm ;
            extendees = List.map (function x -> noprops x) depls ;
            instancees = [] ;
            defdepth = 0 ;
            important = true ;
            body = [ noprops (Variables [noprops df]) ];
            stage = Parsed ;
          }
        end in
        Sm.add m.core.name.core m acc
    end Sm.empty ls

  let cmd (_,modlist) n = List.flatten (
          List.map (function
        | {core=Variables(varlist);props=_}
          -> List.map (function x -> x.core) varlist
        | _ -> failwith "not supported"
      ) ((List.nth modlist n).core.body))

  let asrt = ["A";"B";"C"]

  let%test_unit "t1" =
    let test_case_list = [("a",[],"A");("b",["a"],"B");("c",["b";"a"],"C")] in
    let test_case = create_test_case  test_case_list in
      [%test_eq: int] 3 (List.length (cmd (schedule test_case) 2));
      [%test_eq: string list] asrt (cmd (schedule test_case) 2 )

  let%test_unit "t2" =
    let test_case_list = [("a",[],"A");("b",["a"],"B");("c",["a";"b"],"C")] in
    let test_case = create_test_case  test_case_list in
      [%test_eq: int] 3 (List.length (cmd (schedule test_case) 2));
      [%test_eq: string list] asrt (cmd (schedule test_case) 2 )

  let%test "t3" = (* display dependency on local modules even if they have the same name as standard ones *)
    let test_case_list = [("a",["TLC"],"B")] in
    let test_case = create_test_case  test_case_list in
      Hs.exists
        (fun x -> x.core = "TLC")
        (fst (external_deps (Sm.find "a" test_case)))

end)
