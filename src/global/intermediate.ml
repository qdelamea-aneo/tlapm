(* Intermediate syntax-tree mappings.

These mappings need to occur after the
parser and before positional indexing.
*)
module Expr = Expr
module Proof = Proof
(* module Refs = Subexpression_references *)
module Module = Module
module Tuply = Expr.Tuply_declarations


type mule = Module.T.mule


let not_supported at what =
    Errors.err ~at "A declaration of a tuple is not supported in %s.\n\
        Declare one identifier, for example: PICK t \\in S : P(t[1], t[2])" what;
    failwith "Intermediate.expand: declaration of a tuple"


let expand_tuplys
        (tla_module: mule):
            mule =
    let visitor =
        object (self: 'self)
        inherit Module.Visit.deep_map as module_map
        inherit [unit]
            Expr.Visit.map_concrete as super
        (* dependencies of `super`:
        `Expr.Visit.map`
        `Proof.Visit.map`
        `M_visit.map`

        so `Expr.Visit.map_concrete` overrides
        the methods of `Expr.Visit.map`. *)

        method expr scx e =
            e
            |> Tuply.expand_tuply_declarations
            (* |> Tuply.tuplify_functions *)
            (* function tuplification requires
            first expanding subexpression references *)

        method step scx st =
            begin match st.core with
            | Proof.T.TakeTuply _ -> not_supported st "TAKE"
            | Proof.T.PickTuply _ -> not_supported st "PICK"
            | _ -> ()
            end;
            module_map#step scx st

        method hyp scx h =
            begin match h.core with
            | Expr.T.FreshTuply _ -> not_supported h "NEW"
            | _ -> ()
            end;
            super#hyp scx h
        end in
    visitor#tla_module_root
        tla_module


let expand
        (module_tree: mule):
            mule =
    (* Expand tuplys. *)
    module_tree
    (* |> Refs.expand *)
    |> expand_tuplys
