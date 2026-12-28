(* Loading of modules.

Copyright (C) 2008-2010  INRIA and Microsoft Corporation
*)
open Property
open Util.Coll

open Tla_parser
open Tla_parser.P

open M_t
open M_parser


(* let debug = Printf.eprintf *)
exception Unknown_module_exception


let clocking cl fn x =
    match cl with
    | Some cl ->
        Timing.start cl;
        let ret = fn x in
        Timing.stop ();
        ret
    | None ->
        fn x



type module_content = Channel of in_channel | String of string | Filesystem

let module_content_prop = Property.make "module_content"

let file_search' fh =
    if Filename.is_implicit fh.core then
        let rec scan = function
            | [] -> None
            | d :: ds ->
                let f = Filename.concat d fh.core in
                if Sys.file_exists f then
                    Some (f @@ fh)
                else scan ds
        in scan ("." :: List.rev !Params.rev_search_path)
    else
        if Sys.file_exists fh.core then
            Some fh
        else None

let file_search'' fh =
    match file_search' fh with
    | None -> (
        match Loader.Global.load fh.core with
        | Some content ->
            let fh = Property.assign fh module_content_prop (String content) in
            Some fh
        | None -> None)
    | Some fh -> Some fh

let file_search fh =
    match Property.query fh module_content_prop with
    | Some (Channel _)
    | Some (String _) -> Some fh
    | Some Filesystem
    | None -> file_search'' fh


let really_parse_file fn =
    match file_search fn with
    | None ->
        Util.eprintf ~at:fn
            "Could not find file %S in the search path."
            fn.core;
        failwith "Module.Parser.parse_file"
    | Some fn ->
        let (flex, _) = match Property.query fn module_content_prop with
            | Some (Channel ch) -> Alexer.lex_channel fn.core ch
            | Some (String str) -> Alexer.lex_string ~fn:fn.core str
            | Some Filesystem
            | None -> Alexer.lex fn.core
        in
        let hparse = use parse in
        match P.run hparse ~init:Tla_parser.init ~source:flex with
        | None ->
            Util.eprintf ~at:fn
                "Could not parse %S successfully."
                fn.core;
            failwith "Module.Parser.parse_file"
        | Some mule ->
            if !Params.verbose then begin
                Util.printf
                    "(* module %S parsed from %S *)"
                    mule.core.name.core
                    fn.core;
            end;
            let rawname =
                Filename.chop_suffix
                    (Filename.basename fn.core)
                    ".tla" in
            if mule.core.name.core <> rawname then begin
                Errors.err  ~at:mule
                    "Warning: module name %S does not match \
                    file name %S."
                    mule.core.name.core
                    (Filename.basename fn.core);
                let newname = {mule.core.name with core=rawname} in
                {mule with core={mule.core with name=newname}}
            end else
                mule


let load_module ?clock ?root:(r="") mn =
    clocking clock begin fun () ->
        match file_search ((Filename.concat r (mn.core ^ ".tla")) @@ mn) with
        | Some fn -> really_parse_file fn
        | None -> raise Unknown_module_exception
    end ()


let parse_file ?clock gfn =
    clocking clock begin fun () ->
        let fn =
            if Filename.check_suffix gfn.core ".tla" then
                gfn.core
            else
                gfn.core ^ ".tla" in
        match file_search (fn @@ gfn) with
        | Some fn -> really_parse_file fn
        | None ->
            Util.eprintf ~at:gfn
                "File %S not found" gfn.core;
            Errors.set
                gfn (Printf.sprintf "File %s not found" gfn.core);
            failwith "Module.Parser.parse_file"
    end ()


let complete_load ?clock ?root:(r="") ~expand mcx =
    clocking clock
    begin fun () ->
        let requested = ref Hs.empty in
        (* The names of the submodules of all modules.  A name that is not a
        file can be a submodule of an extended module; `M_elab` checks that
        it is visible.  *)
        let found = ref Hs.empty in
        let mods = ref Deque.empty in
        Sm.iter (fun _ mule -> mods := Deque.snoc !mods mule) mcx;
        let rec spin mcx =
            match Deque.front !mods with
            | None -> mcx
            | Some (mule, rest) ->
                mods := rest;
                let (eds, submodule_names) = M_dep.external_deps mule in
                found := Hs.union submodule_names !found;
                let mcx = Hs.fold begin
                    fun ed mcx ->
                        (* let mn = ed in *)
                        (* if module name is also a name of
                        a standrd module, try to load it anyway
                        *)
                        if ((not !Params.prefer_stdlib) && (Sm.mem ed.core M_standard.initctx)) then
                            try
                                let emule = expand (load_module ~root:r ed) in
                                mods := Deque.snoc !mods emule;
                                Sm.add ed.core emule mcx
                            with Unknown_module_exception ->
                                (* expected behavior--standard module
                                will be used
                                *)
                                mcx
                        (* else load it only if it is not loaded already *)
                        else if (Sm.mem ed.core mcx) then mcx
                        else
                            try
                                let emule = expand (load_module ~root:r ed) in
                                mods := Deque.snoc !mods emule;
                                Sm.add ed.core emule mcx
                            with Unknown_module_exception ->
                                (* Modules from `INSTANCE` and `EXTENDS`
                                statements could be
                                submodules of a module that the
                                module extends, and is
                                itself another file.
                                *)
                                requested := Hs.add ed !requested;
                                mcx
                                (*
                                Util.eprintf ~at:mn
                                    "Unknown module %S" mn.core;
                                Errors.set
                                    mn
                                    (Printf.sprintf
                                        "Unknown module %S" mn.core);
                                failwith "Module.Parser.load_module"
                                *)
                    end eds mcx in
                spin mcx in
                let res = spin mcx in
                (*
                print_int (Sm.cardinal res);
                print_int (Hs.cardinal !found);
                print_int (Hs.cardinal !requested);

                print_string "\nResult:\n";
                Sm.iter
                    (fun x y -> print_string (y.core.name.core ^ "\n"))
                    res;

                print_string "\nFound modules:\n";
                Hs.iter
                    (fun x -> print_string (x.core ^ "\n"))
                    !found;

                print_string "\nRequested modules:\n";
                Hs.iter
                    (fun x -> print_string (x.core ^ "\n"))
                    !requested;
                *)
                if not (Hs.subset !requested !found) then begin
                    let not_found = Hs.diff !requested !found in
                    Hs.iter (fun mn ->
                        Util.eprintf ~at:mn
                            "Unknown module %S" mn.core;
                            Errors.set
                                mn
                                (Printf.sprintf
                                    "Unknown module %S" mn.core)
                        ) not_found;
                    failwith "Module.Parser.load_module"
                end;
                res
    end ()


(* The standard modules on which the built-in ones depend. *)
let standard_dependencies = [
    ("Integers", ["Naturals"]);
    ("Reals", ["Naturals"; "Integers"]);
    ("Sequences", ["Naturals"])]


(* A module next to the user's modules is used instead of the module of the
library with the same name.  Its theorems and axioms are then taken as true, and
nothing else tells that they are not those of the library. *)
let warn_replaced_library_modules mcx =
    let content file = In_channel.with_open_bin file In_channel.input_all in
    let check library name (mule : mule) =
        let file dir = Filename.concat dir (name ^ ".tla") in
        let used = List.find_opt Sys.file_exists
            (List.map file (Params.search_path ())) in
        match used with
        | Some used
          when mule.core.stage <> Special
            && not (List.mem (name ^ ".tla") !Params.input_files)
            && Sys.file_exists (file library)
            && content used <> content (file library) ->
            Errors.warn
                "Warning: the module %s is read from the file %s, which is \
                 not the module of the library.  What it states without a \
                 proof is taken as true."
                name used
        | _ -> () in
    Option.iter (fun library -> Sm.iter (check library) mcx)
        Params.stdlib_path


let check_standard_modules mcx =
    warn_replaced_library_modules mcx;
    let is_builtin name = match Sm.find_opt name mcx with
        | Some m -> m.core.stage = Special
        | None -> false in
    let check mule (dep : Util.hint) =
        let is_replaced name =
            match file_search ((name ^ ".tla") @@ dep) with
            | Some _ -> true
            | None -> false in
        let standard = Option.value ~default:[]
            (List.assoc_opt dep.core standard_dependencies) in
        match List.filter is_replaced standard with
        | name :: _ when is_builtin dep.core ->
            Errors.err ~at:dep
                "The module %s uses %s, which is built in and stands on the \
                 standard module %s, but there is another file %s.tla in the \
                 module search path.  Use the option --prefer-stdlib to \
                 ignore this file, or remove it."
                mule.core.name.core dep.core name name;
            failwith "Module.Save: a standard module is replaced"
        | _ -> () in
    if not !Params.prefer_stdlib then
        Sm.iter (fun _ mule ->
            if mule.core.stage <> Special then
                Hs.iter (check mule) (fst (M_dep.external_deps mule))) mcx


let%test_module _ = (module struct

    let stloc =
        { Loc.file = "<Test>" ;
          Loc.start = Loc.dummy ;
          Loc.stop = Loc.dummy }
    let stm x = Util.locate x stloc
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
    end M_standard.initctx ls

    let%test "t1: load external modules correctly for external modules which has the same name as a standard module - load local module" =
        Loader.Global.setup [];
        let test_case_list = [("a",["TLC"],"B")] in
        let test_case = create_test_case  test_case_list in
            let rfold = List.fold_left Filename.concat ".." ["test"; "resources"; "module"; "m_save"] in
            (List.exists
                (function
                    | {core = Variables ls} -> List.exists (fun x -> x.core = "m_save_t1") ls
                    | _ -> false )
                (Sm.find "TLC" (complete_load ~root:rfold ~expand:Fun.id test_case)).core.body)

    let%test "t2: load external modules correctly for external modules which has the same name as a standard module - load standard module" =
        Loader.Global.setup [];
        let test_case_list = [("a",["TLC"],"B")] in
        let test_case = create_test_case  test_case_list in
            (Sm.mem "TLC" (complete_load ~expand:Fun.id test_case))

end)
