(** This module converts SANY's abstract syntax tree (AST) into TLAPM's AST.
    The two trees are quite different. SANY makes great use of globally unique
    identifiers to reference one entity from another; for example, when the
    symbol "x" is declared in a module, it is given a unique integer ID, and
    all subsequent references to "x" use that ID. TLAPM, in contrast, uses De
    Bruijn indices to represent variable references and has no equivalent to
    a global symbol table. TLAPM also makes greater use of variants, as would
    be expected in OCaml code; SANY is written in Java, so has a greater focus
    on abstracting different AST nodes into a single AST node type. Nowhere is
    this more apparent than in SANY's OpApplNode type, which is used for
    everything from simple expressions like 1 + 3 to complex constructs like
    \A x, y, z \in S : P.

    Much of the challenge of this module, in addition to the sheer number of
    TLA+ syntax node types it has to convert, is the difficulty in mapping
    the information in each SANY AST node to the fields expected in each
    TLAPM node type. Often, TLAPM fields have no obvious use at this point in
    the parsing process; they are clearly set up to be used later on during
    proof elaboration or level-checking. TLAPM also wraps many AST nodes with
    a generic key-value map used to store all kinds of things, most
    prominently location & level information. SANY does not have an
    equivalent, and prefers to store such information directly as fields in
    each AST node. Internally, SANY actually has two different AST formats:
    a very low-level one with close conformance to TLA+ syntax, and a more
    abstract which is presented to us here. Thus the SANY AST has already
    been processed significantly, and we are translating it to a form that is
    comparatively much rougher & earlier in the parse process.

    There are two places in this conversion code where we revert to actually
    just parsing the underlying "raw" TLA+ syntax from SANY's AST: proof names
    and references to named instanced modules. We need to parse proof names
    because we have to attach the name (sans level) as metadata properties on
    each proof step. We need to parse references to named instanced modules
    because if a module is imported with M == INSTANCE Modname, all
    definitions from Modname will be inlined in the importing module while
    prefixed like M!Defname. This is mostly fine because TLAPM runs its own
    De Bruijn-index-based name resolution algorithm, except for the case where
    Defname == OtherDefname. Then when analyzing M!Defname, TLAPM will search
    for OtherDefname instead of M!OtherDefname. Thus we need to "undo" the
    SANY name resolution process further by filtering out all inlined operators
    and breaking references like M!Defname down into [M; Defname] components.
    We do this by splitting on !, see [split_name].
*)

open Property;;
open Module.T;;
open Expr.T;;
open Proof.T;;
open Util;;

type language_feature =
  | RecursiveOperator
  | InstanceProofStep

exception Unsupported_language_feature of Loc.locus option * language_feature

type conversion_failure_kind =
  | NotYetImplemented
  | InvalidBoundsOrOperands

exception Conversion_failure of conversion_failure_kind * string option * string

let () = Printexc.register_printer (function
  | Conversion_failure (_, location, msg) ->
    Some (String.concat ": " (Option.to_list location @ [msg]))
  | _ -> None)

(** Utility function constructing & raising an exception for when conversion
    of a TLA+ language feature is not yet implemented, although is planned to
    be; Unsupported_language_feature is used when support is not currently
    planned although could be added in the future. It is possible that calls
    to this function actually occupy gaps in the mapping from SANY's XML
    format to TLAPM's internal AST which are not actually possible to
    instantiate with a valid TLA+ spec. However, if a user encounters this
    failure mode with a real TLA+ spec then it should be considered a bug
    or shortfall with this conversion process.
*)
let todo (category : string) (msg : string) (loc : Xml.location option) : 'a =
  raise (Conversion_failure (NotYetImplemented, Option.map Xml.show_location loc, Printf.sprintf "%s not yet implemented: %s" category msg))

(** Utility function constructing & raising an exception for when conversion
    of a TLA+ language construct fails due to invalid bounds or operands from
    SANY's parse output. This can broadly be viewed as a way to account for
    the projection from Java's type system to OCaml's variants, in that Java
    allows representation of invalid data (for example: more than one arg to
    existential quantification) which is occluded by OCaml's variants.
*)
let conversion_failure (msg : string) (loc : Xml.location option) : 'a =
  raise (Conversion_failure (InvalidBoundsOrOperands, Option.map Xml.show_location loc, msg))

(** A module-global table of SANY AST entities, indexed by UID.
*)
let entries : Xml.entry_kind Coll.Im.t ref = ref Coll.Im.empty

(** The LET definitions met so far, by UID, numbered in the order they were
    met: the definitions of a LET before those of the LETs nested in them,
    and the definitions of a LET in their order. Those of the units and proof
    steps of all modules are met before the conversion: a part of them can be
    named in a unit or a proof that is converted before it.
*)
let let_definitions : (int, int) Hashtbl.t = Hashtbl.create 64

(** The definitions of the DEFINE steps, by UID. *)
let proof_definitions : (int, unit) Hashtbl.t = Hashtbl.create 64

(** The copies of definitions that the INSTANCEs of all modules, proofs and
    LETs make, by the UID of the original definition. *)
let copies : (int, int) Hashtbl.t = Hashtbl.create 64

(** The LET definitions in scope where the expression being converted is.
*)
let let_scope : int list ref = ref []

(** While converting a subexpression, like F!1 where F is a LET: the LET
    definitions it refers to outside of their scope.
*)
let out_of_scope_let_refs : int list ref option ref = ref None

(** Whether the expression being converted can be a part of a definition or of a
    theorem that is written elsewhere, like F!1, or the body of a LAMBDA. *)
let in_subexpression () : bool = !out_of_scope_let_refs <> None

(** While converting a definition that an INSTANCE in a LET adds, like J!Def of
    LET J == INSTANCE M: where the INSTANCE is. SANY gives the definition as it
    is written in M.
*)
let instance_copy : Xml.node option ref = ref None

(** Whether the expression being converted can be written elsewhere, so that a
    name can mean something else here.
*)
let is_moved () : bool = in_subexpression () || !instance_copy <> None

(** Where the unit being converted is written. *)
let current_unit : Xml.location option ref = ref None

(** Whether what is written at the given place comes after the unit being
    converted, which then cannot name it. *)
let is_later (location : Xml.location option) : bool =
  match location, !current_unit with
  | Some l, Some unit ->
    l.filename = unit.filename
    && compare (fst l.line, fst l.column) (fst unit.line, fst unit.column) > 0
  | _ -> false

(** Whether the given user-defined operator is a LET definition referred to
    outside of its scope.
*)
let is_out_of_scope_let_definition (uid : int) : bool =
  Hashtbl.mem let_definitions uid && not (List.mem uid !let_scope)

(** Notes a reference to a user-defined operator, for out_of_scope_let_refs.
*)
let note_definition_reference (uid : int) : unit =
  match !out_of_scope_let_refs with
  | Some refs when is_out_of_scope_let_definition uid && not (List.mem uid !refs) ->
    refs := uid :: !refs
  | _ -> ()

(** A theorem or an assumption, named in a module like I!J!Thm: its UID, and the
    instances I and J.
*)
type fact = {
  original : int;
  path : Xml.instance_node list;
}

(** What the conversion needs to know about a module whose units are being
    converted.
*)
type module_scope = {
  mule : Xml.module_node;
  (** What its units declare and define, by UID. *)
  visible : (int, unit) Hashtbl.t;
  (** What its units declare and define, by name. *)
  names : (string, int) Hashtbl.t;
  (** Its theorems and assumptions with a name, also those that INSTANCE adds to
      it, which are not among its units. *)
  facts : fact list Lazy.t;
}

(** The scopes of the module whose units are being converted, and of the
    modules it is nested in, innermost first.
*)
let module_scopes : module_scope list ref = ref []

(** While converting an expression of an instance with substitutions, like
    the subexpression S!Def!1 of S == INSTANCE M WITH c <- 2: the location
    of the instance, the module M, the names given to the declarations of M it
    substitutes, by UID, those that it substitutes by something else than
    themselves, and the LET definitions that what contains the expression
    refers to.
*)
type substitution_scope = {
  instance_location : Xml.location option;
  instantiated : Xml.module_node;
  fresh_names : (int * string) list;
  changed : int list;
  outer_let_refs : int list ref option;
}

let substitution_scope : substitution_scope option ref = ref None

(** How to refer to a definition, see [instantiated_name]. *)
type reference =
  | Named of string * int * Expr.T.expr list
  | Expanded

(** The names given to some parameters instead of their own, by UID. *)
let renamed_params : (int * string) list ref = ref []

(** Sets a reference for the duration of a function call. *)
let with_ref (r : 'a ref) (v : 'a) (f : unit -> 'b) : 'b =
  let saved = !r in
  r := v;
  Fun.protect ~finally:(fun () -> r := saved) f

(** The parameters of the LAMBDAs and of the LET definition that contain the
    expression being converted. *)
let params_in_scope : int list ref = ref []

let with_params (params : Xml.leibniz_param list) (f : unit -> 'a) : 'a =
  with_ref params_in_scope
    (List.map (fun ({ref} : Xml.leibniz_param) -> ref) params @ !params_in_scope) f

(** The recursive functions whose definitions are being converted, by UID. The
    UID of the function in f[x \in S] == ... f[y] ... is not that of the
    definition. *)
let recursive_functions : int list ref = ref []

(** The definitions of the recursive functions of all modules and LETs, by the
    UID of the function in f[x \in S] == ... f[y] ... *)
let recursive_definitions : (int, int) Hashtbl.t = Hashtbl.create 16

(** The recursive function that is the whole of the definition being converted,
    with the name of this definition. *)
let defined_function : Xml.op_appl_node option ref = ref None

(** Expressions refer to declarations by name, as in the source. SANY expands
    subexpressions like P!1, so that a reference can be in a place where its
    name means something else. The UID attached to references, to declarations,
    and to the definitions inside theorems and expressions, lets [Expr.Anon]
    refuse this. A definition of a module has none: TLAPM does not keep a
    second definition with the same text.
*)
let with_uid (uid : int) (value : 'a wrapped) : 'a wrapped =
  if List.mem uid !recursive_functions then value
  else Property.assign value Expr.Anon.declaration uid

(** The parts of a name like I!J!op: the instances and what they define. *)
let split_name (name : string) : string list =
  match String.length name with
  | 2 when name = "!!" -> [name]
  | n when String.ends_with ~suffix:"!!!" name ->
    String.split_on_char '!' (String.sub name 0 (n - 3)) @ ["!!"]
  | _ -> String.split_on_char '!' name

(** TLAPM's name for what SANY names [name]. SANY and TLAPM can use different
    canonical names for the same operator, like SANY's \geq vs. TLAPM's >=.
*)
let tlapm_name (name : string) : string =
  split_name name
  |> List.map (fun part -> (Optable.lookup part).name)
  |> String.concat "!"

let param_name (uid : int) (param : Xml.formal_param_node) : string =
  Option.value (List.assoc_opt uid !renamed_params) ~default:(tlapm_name param.name)

(** Converts SANY's location format to TLAPM's, for attachment to node
    metadata. Since the SANY location does not include data for byte offsets
    from beginning of file, we set those to 0 here. SANY's final column is
    that of the last character, whereas TLAPM's is the one after it.
*)
let convert_location ({column = (col_start, col_finish); line = (line_start, line_finish); filename} : Xml.location) : Loc.locus = {
  start = Actual {
    line = line_start;
    bol = 0;
    col = col_start;
  };
  stop = Actual {
    line = line_finish;
    bol = 0;
    col = col_finish + 1;
  };
  file = filename ^ ".tla";
}

(** The smallest location containing both given ones. Unlike Loc.merge, this
    does not compare offsets, which converted locations lack.
*)
let merge_locations (l1 : Loc.locus) (l2 : Loc.locus) : Loc.locus =
  let point = function Loc.Actual p -> (p.line, p.col) | Dummy -> (0, 0) in
  { l1 with
    start = if point l1.start <= point l2.start then l1.start else l2.start;
    stop = if point l1.stop >= point l2.stop then l1.stop else l2.stop }

(** An attempt to reduce code duplication between tuple & non-tuple bounds by
    wrapping them in a variant.
*)
type bounds_kind =
  | Tuply of tuply_bounds
  | NonTuply of bounds

(** Wraps the given proof step with its name in the metadata.
*)
let attach_proof_step_name (proof_name : stepno) (step : 'a) : 'a =
  assign step Props.step proof_name

(** Whether a unit is written in the given module, rather than inlined into it
    from another module by EXTENDS or INSTANCE. Location filenames name the
    file, which a submodule shares with the module enclosing it, so the unit
    must also be located within the module.
*)
let is_own_unit (mule : Xml.module_node) (node : Xml.node) : bool =
  match mule.node.location, node.location with
  | Some m, Some n ->
    m.filename = n.filename
    && compare (fst n.line, fst n.column) (fst m.line, fst m.column) >= 0
    && compare (snd n.line, snd n.column) (snd m.line, snd m.column) <= 0
  | _ -> false

(** The text of a module, as SANY read it, if it can be found. *)
let source_text : (string -> string option) ref = ref (fun _ -> None)

(** The modules that a module extends, in the order in which its EXTENDS
    statement names them.  The XML gives them in another order, but the order
    decides what a name means that several of them define.  So the statement is
    read from the file. *)
let extendees (mule : Xml.module_node) : string list =
  match mule.extends, mule.node.location with
  | _ :: _ :: _, Some loc ->
    let text = Option.value ~default:"" (!source_text loc.filename) in
    (* The text from the given place on, with a space for each comment *)
    let code = Buffer.create 1000 in
    let rec copy i ~depth =
      if i < String.length text then
        let two = if i + 1 < String.length text then String.sub text i 2 else "" in
        if two = "(*" then copy (i + 2) ~depth:(depth + 1)
        else if two = "*)" && depth > 0 then begin
          Buffer.add_char code ' ';
          copy (i + 2) ~depth:(depth - 1)
        end
        else if two = "\\*" && depth = 0 then
          Option.iter (copy ~depth) (String.index_from_opt text i '\n')
        else begin
          if depth = 0 then Buffer.add_char code text.[i];
          copy (i + 1) ~depth
        end
    in
    let rec start_of_line line i =
      if line <= 1 then i else start_of_line (line - 1) (String.index_from text i '\n' + 1) in
    if text <> "" then copy (start_of_line (fst loc.line) 0) ~depth:0;
    let statement = Str.regexp
      ("MODULE[ \t\r\n]+" ^ mule.name ^ "[ \t\r\n]*----+[ \t\r\n]*EXTENDS[ \t\r\n]+"
       ^ "\\(\\([A-Za-z0-9_]+[ \t\r\n]*,[ \t\r\n]*\\)*[A-Za-z0-9_]+\\)") in
    let code = Buffer.contents code in
    let written =
      match Str.search_forward statement code 0 with
      | _ -> Str.split (Str.regexp "[ \t\r\n,]+") (Str.matched_group 1 code)
      | exception Not_found -> [] in
    if List.sort_uniq compare written <> List.sort_uniq compare mule.extends then
      conversion_failure ("Cannot find the EXTENDS statement of the module " ^ mule.name
        ^ " in the file " ^ loc.filename ^ ".tla") mule.node.location;
    written
  | _ -> mule.extends

(** Wrap the given object in location data.
    TODO: also wrap with level data.
*)
let attach_props (props : Xml.node) (value : 'a) : 'a wrapped =
  match props.location with
  | Some loc -> Util.locate value (convert_location loc)
  | None -> noprops value

(** Look up the given ref in the global entries table, failing if not found.
*)
let resolve_ref (node : Xml.node) (uid : int) : Xml.entry =
  match Coll.Im.find_opt uid !entries with
  | Some kind -> {uid; kind}
  | None -> conversion_failure ("Unresolved reference to entry UID: " ^ string_of_int uid) node.location

(** A typed version of resolve_ref for module nodes.
*)
let resolve_module_node (node : Xml.node) (uid : int) : Xml.module_node =
  match (resolve_ref node uid).kind with
  | ModuleNode mule -> mule
  | _ -> conversion_failure ("Expected module node for UID: " ^ string_of_int uid) node.location

(** Whether the definition is written in this module. Another module can have
    the same name: a submodule of a module that this one extends.
*)
let is_defined_in (mule : Xml.module_node) (op : Xml.user_defined_op_kind) : bool =
  resolve_module_node op.node op.originalModule == mule

(** A typed version of resolve_ref for operator declaration nodes.
*)
let resolve_op_decl_node (node : Xml.node) (uid : int) : Xml.op_decl_node =
  match (resolve_ref node uid).kind with
  | OpDeclNode odn -> odn
  | _ -> conversion_failure ("Expected operator declaration node for UID: " ^ string_of_int uid) node.location

(** A typed version of resolve_ref for user-defined operators.
*)
let resolve_user_defined_op_kind (node : Xml.node) (uid : int) : Xml.user_defined_op_kind =
  match (resolve_ref node uid).kind with
  | UserDefinedOpKind udok -> udok
  | _ -> conversion_failure ("Expected user defined operator for UID: " ^ string_of_int uid) node.location

(** A typed version of resolve_ref for operator parameter nodes.
*)
let resolve_formal_param_node (node : Xml.node) (uid : int) : Xml.formal_param_node =
  match (resolve_ref node uid).kind with
  | Xml.FormalParamNode xml -> xml
  | _ -> conversion_failure ("Expected formal parameter node for UID: " ^ string_of_int uid) node.location

(** A typed version of resolve_ref for theorem definition nodes.
*)
let resolve_theorem_def_node (node : Xml.node) (uid : int) : Xml.theorem_def_node =
  match (resolve_ref node uid).kind with
  | TheoremDefNode xml -> xml
  | _ -> conversion_failure ("Expected theorem definition node for UID: " ^ string_of_int uid) node.location

(** A typed version of resolve_ref for assume definition nodes.
*)
let resolve_assume_def_node (node : Xml.node) (uid : int) : Xml.assume_def_node =
  match (resolve_ref node uid).kind with
  | AssumeDefNode xml -> xml
  | _ -> conversion_failure ("Expected assume definition node for UID: " ^ string_of_int uid) node.location

(** A typed version of resolve_ref for theorem nodes.
*)
let resolve_theorem_node (node : Xml.node) (uid : int) : Xml.theorem_node =
  match (resolve_ref node uid).kind with
  | TheoremNode xml -> xml
  | _ -> conversion_failure ("Expected theorem node for UID: " ^ string_of_int uid) node.location

(** A typed version of resolve_ref for bound symbols.
*)
let resolve_bound_symbol (node : Xml.node) (uid : int) : hint =
  match (resolve_ref node uid).kind with
  | FormalParamNode ({arity = 0} as xml) -> attach_props xml.node (param_name uid xml) |> with_uid uid
  | FormalParamNode _ -> conversion_failure ("Bound symbol cannot be an operator: " ^ string_of_int uid) node.location
  | _ -> conversion_failure ("Unresolved formal parameter node UID: " ^ string_of_int uid) node.location

(** Resolves definitions referenced in BY proofs or USE/HIDE statements.
*)
let resolve_def (node : Xml.node) (ref : int) : use_def wrapped =
    (* SANY does not locate the items of DEF, which TLAPM locates where they
       are written: locate them in the BY, USE or HIDE citing them, which is
       given, rather than at the definitions. *)
    match (resolve_ref node ref).kind with
    | UserDefinedOpKind op -> Dvar (tlapm_name op.name) |> attach_props node
    | TheoremDefNode thm -> Dvar thm.name |> attach_props node
    | AssumeDefNode assume -> Dvar assume.name |> attach_props node
    | other -> conversion_failure ("Invalid definition reference in BY proof: " ^ (Xml.show_entry_kind other)) node.location

(** Predicate for quickly checking whether a given UID corresponds to the
    given built-in operator.
*)
let is_builtin_op (node : Xml.node) (uid : int) (op : Xml.built_in_operator) : bool =
  match (resolve_ref node uid).kind with
  | BuiltInKind {operator} when operator = op -> true
  | _ -> false

(** Unboxes the Leibniz param into a formal param node and converts it into
    the form usually (but not always; see labels) used within TLAPM.
*)
let convert_leibniz_param_node (node : Xml.node) ({ref} : Xml.leibniz_param) : (hint * shape) =
  let fpn = resolve_formal_param_node node ref in
  attach_props fpn.node (param_name ref fpn) |> with_uid ref,
  match fpn.arity with
  | 0 -> Shape_expr
  | n -> Shape_op n

(** An OpApplNode's operands can be either expressions or operator arguments.
    Often we only want them to be expressions. This function coerces the list
    items into expressions, raising an error if they are operators.
*)
let as_expr_ls (name : string) (loc : Xml.location option) (operands : Xml.expr_or_op_arg list) : Xml.expression list =
  let exprs = List.filter_map
    (fun (operand : Xml.expr_or_op_arg) -> match operand with Expression e -> Some e | _ -> None)
    operands
  in if List.length exprs <> List.length operands
  then conversion_failure (Format.sprintf "Expected all operands to be expressions in %s" name) loc
  else exprs

(** Several places require special handling of the last element of a list,
    for example proof steps which end in a QED and CASE pairs which end
    (possibly) in an OTHER statement. This utility function helps with that.
*)
let split_last_ls (node : Xml.node) (ls : 'a list) : 'a list * 'a =
  match List.rev ls with
  | [] -> conversion_failure "Cannot get last element of empty list" node.location
  | hd :: tl -> (List.rev tl, hd)

(** Utility function to convert a list of operands to a list of expression pairs.
*)
let as_pair (node : Xml.node) (operand : Xml.expr_or_op_arg) : (Xml.expression * Xml.expression) =
  match operand with
  | Expression OpApplNode {operator; bound_symbols = []; operands = [Expression left; Expression right]} -> (
    match (resolve_ref node operator).kind with
    | BuiltInKind {operator = Pair} -> (left, right)
    | _ -> conversion_failure "Expected pair of expressions" node.location
  ) | _ -> conversion_failure "Expected pair of expressions" node.location

(** SANY exports string literals with their escape sequences resolved, but
    TLAPM's parser keeps them as written: escape them back.
*)
let escape_string (s : string) : string =
  let buf = Buffer.create (String.length s) in
  String.iter (function
    | '"' -> Buffer.add_string buf "\\\""
    | '\\' -> Buffer.add_string buf "\\\\"
    | '\n' -> Buffer.add_string buf "\\n"
    | '\r' -> Buffer.add_string buf "\\r"
    | '\t' -> Buffer.add_string buf "\\t"
    | '\012' -> Buffer.add_string buf "\\f"
    | c -> Buffer.add_char buf c) s;
  Buffer.contents buf

(** Converts a SANY built-in operator to a TLAPM built-in operator. This is
    only defined for a subset of the operators that SANY considers built-in,
    and not all operators that TLAPM considers built-in are represented in
    the SANY built-in operators. TLAPM also considers all the standard module
    operators to be built-in operators.
*)
let sany_to_tlapm_builtin (node : Xml.node) (builtin : Xml.built_in_operator) : Builtin.builtin =
  match builtin with
  (* Reserved words *)
  | TRUE -> Builtin.TRUE
  | FALSE -> Builtin.FALSE
  | BOOLEAN -> Builtin.BOOLEAN
  | STRING -> Builtin.STRING
  (* Prefix operators *)
  | LogicalNegation -> Builtin.Neg
  | UNION -> Builtin.UNION
  | SUBSET -> Builtin.SUBSET
  | DOMAIN -> Builtin.DOMAIN
  | ENABLED -> Builtin.ENABLED
  | UNCHANGED -> Builtin.UNCHANGED
  | Always -> (Builtin.Box true)
  | Eventually -> Builtin.Diamond
  (* Postfix operators *)
  | Prime -> Builtin.Prime
  (* Infix operators *)
  | SetIn -> Builtin.Mem
  | SetNotIn -> Builtin.Notmem
  | Implies -> Builtin.Implies
  | Equivalent -> Builtin.Equiv
  | Conjunction -> Builtin.Conj
  | Disjunction -> Builtin.Disj
  | Equals -> Builtin.Eq
  | NotEquals -> Builtin.Neq
  | SetMinus -> Builtin.Setminus
  | Union -> Builtin.Cup
  | Intersect -> Builtin.Cap
  | SubsetEq -> Builtin.Subseteq
  | LeadsTo -> Builtin.Leadsto
  | ActionComposition -> Builtin.Cdot
  | PlusArrow -> Builtin.Actplus
  | _ -> conversion_failure ("SANY built-in operator cannot be translated to TLAPM built-in operator: " ^ Xml.show_built_in_operator builtin) node.location

(** The modules that are files, by name. *)
let files : Xml.module_node Coll.Sm.t ref = ref Coll.Sm.empty

(** The submodules of a module, among its units. *)
let submodules (mule : Xml.module_node) : Xml.module_node list =
  List.filter_map (function
    | Xml.Ref uid ->
      (match Coll.Im.find_opt uid !entries with
       | Some (ModuleNode m) -> Some m
       | _ -> None)
    | _ -> None) mule.units

(** The submodules, each with the module that contains it. *)
let enclosing_modules : (Xml.module_node * Xml.module_node) list ref = ref []

(** The module that the name means in the given module, in an INSTANCE or in its
    EXTENDS: submodules of different modules can have the same name.  It is a
    submodule of the module, of a module that this one extends, or of an
    enclosing module, or else a file.  A module that contains the place is not
    complete there, so the name means another one. *)
let rec module_named ?(within : Xml.module_node list = []) (mule : Xml.module_node) (name : string) : Xml.module_node option =
  let within = mule :: within in
  match submodule_named ~within mule name with
  | Some m -> Some m
  | None -> extended_module ~within mule name

and submodule_named ~(within : Xml.module_node list) (mule : Xml.module_node) (name : string) : Xml.module_node option =
  let is_named (m : Xml.module_node) = m.name = name && not (List.memq m within) in
  match List.find_opt is_named (submodules mule) with
  | Some m -> Some m
  | None ->
    List.find_map (fun extendee ->
      Option.bind (extended_module mule extendee) (fun m ->
        submodule_named ~within m name)) mule.extends

(** The module that the name means in the EXTENDS of the given module. *)
and extended_module ?(within : Xml.module_node list = []) (mule : Xml.module_node) (name : string) : Xml.module_node option =
  match List.assq_opt mule !enclosing_modules with
  | Some outer -> module_named ~within:(mule :: within) outer name
  | None -> Coll.Sm.find_opt name !files

(** Whether the module, or one that it extends, has this unit. EXTENDS adds
    the units of a module to those of the other one, except the declarations
    and definitions of a name that this one has already. *)
let rec has_unit (uid : int) (mule : Xml.module_node) : bool =
  List.mem (Xml.Ref uid) mule.units
  || List.exists (fun name ->
       Option.fold ~none:false ~some:(has_unit uid) (extended_module mule name)) mule.extends

(** What a unit of a module defines or declares: its name and its UID. *)
let name_of_unit (uid : int) : (string * int) option =
  match Coll.Im.find_opt uid !entries with
  | Some (UserDefinedOpKind {name; _} | OpDeclNode {name; _}) -> Some (name, uid)
  | Some (TheoremNode {definition = Some uid; _} | AssumeNode {definition = Some uid; _}) ->
    (match Coll.Im.find_opt uid !entries with
     | Some (TheoremDefNode {name; _} | AssumeDefNode {name; _}) -> Some (name, uid)
     | _ -> None)
  | _ -> None

(** Where a unit of a module is written. *)
let unit_location (mule : Xml.module_node) (unit : Xml.unit_kind) : Xml.location option =
  match unit with
  | Instance {node; _} | UseOrHide {node; _} -> node.location
  | Ref uid ->
    match (resolve_ref mule.node uid).kind with
    | ModuleNode {node; _} | AssumeNode {node; _} | OpDeclNode {node; _}
    | UserDefinedOpKind {node; _} | TheoremNode {node; _}
    | ModuleInstanceKind {node; _} -> node.location
    | _ -> None

(** The function f[x \in S] == e that is the whole definition, if e mentions f,
    and the UID of f in e. *)
let recursive_function (op : Xml.user_defined_op_kind) : (Xml.op_appl_node * int) option =
  match op.body with
  | OpApplNode ({bound_symbols = Unbound {symbol_ref; _} :: _; _} as apply)
    when is_builtin_op op.node apply.operator RecursiveFunctionDefinition ->
    Some (apply, symbol_ref)
  | _ -> None

let fact_name (fact : fact) : string =
  let name = match Coll.Im.find fact.original !entries with
    | TheoremDefNode {name; _} | AssumeDefNode {name; _} -> name
    | _ -> "" in
  List.fold_right (fun (instance : Xml.instance_node) name ->
    match instance.name with
    | Some prefix -> prefix ^ "!" ^ name
    | None -> name) fact.path name

(** See [module_scope]. *)
let rec facts_of_module (mule : Xml.module_node) : fact list =
  let of_instance (instance : Xml.instance_node) =
    Option.fold ~none:[] ~some:facts_of_module (module_named mule instance.module_name)
    |> List.map (fun fact -> { fact with path = instance :: fact.path }) in
  List.concat_map (function
    | Xml.Instance instance -> of_instance instance
    | Ref uid ->
      (match Coll.Im.find_opt uid !entries, name_of_unit uid with
       | Some (ModuleInstanceKind instance), _ -> of_instance instance
       | Some (TheoremNode _ | AssumeNode _), Some (_, original) -> [{ original; path = [] }]
       | _ -> [])
    | UseOrHide _ -> []) mule.units

(** Computes the scope of a module. *)
let scope_of_module (mule : Xml.module_node) : module_scope =
  let visible = Hashtbl.create 256 and names = Hashtbl.create 256 in
  List.iter (function
    | Xml.Ref uid ->
        Option.iter (fun (name, uid) ->
          Hashtbl.replace visible uid ();
          Hashtbl.add names name uid) (name_of_unit uid)
    | _ -> ()) mule.units;
  { mule; visible; names; facts = lazy (facts_of_module mule) }

(** The declarations that a substitution replaces by something else than
    themselves. *)
let changed_by (substitutions : Xml.substitution list) : int list =
  List.filter_map (fun (s : Xml.substitution) ->
    match s.substitute with
    | Expression (OpApplNode {operator; operands = []; _}) | OpArg operator
      when operator = s.target_uid -> None
    | _ -> Some s.target_uid) substitutions

(** Conversion of application of all traditional built-in operators like = or
    \cup but also things like CHOOSE and \A which one would ordinarily not
    view as built-in operators.
*)
let rec convert_built_in_op_appl (apply : Xml.op_appl_node) (op : Xml.built_in_kind) : Expr.T.expr =
  (** TLAPM has a specific set of operators it considers "built in" which is
      different from the set that SANY consideres "built-in"; this function
      constructs operators for the TLAPM built-in operator set.
  *)
  let mk (builtin : Builtin.builtin) : Expr.T.expr =
    match apply.operands with
    | [] -> Internal builtin |> attach_props apply.node
    | args -> Apply (
      Internal builtin |> attach_props op.node,
      args |> as_expr_ls (Builtin.builtin_to_string builtin) apply.node.location |> List.map convert_expression
    ) |> attach_props apply.node
  in match op.operator with
  (* Reserved words *)
  | TRUE -> mk Builtin.TRUE
  | FALSE -> mk Builtin.FALSE
  | BOOLEAN -> mk Builtin.BOOLEAN
  | STRING -> mk Builtin.STRING
  (* Prefix operators *)
  | LogicalNegation -> mk Builtin.Neg
  | UNION -> mk Builtin.UNION
  | SUBSET -> mk Builtin.SUBSET
  | DOMAIN -> mk Builtin.DOMAIN
  | ENABLED -> mk Builtin.ENABLED
  | UNCHANGED -> mk Builtin.UNCHANGED
  | Always -> mk (Builtin.Box true)
  | Eventually -> mk Builtin.Diamond
  (* Postfix operators *)
  | Prime -> mk Builtin.Prime
  (* Infix operators *)
  | SetIn -> mk Builtin.Mem
  | SetNotIn -> mk Builtin.Notmem
  | Implies -> mk Builtin.Implies
  | Equivalent -> mk Builtin.Equiv
  | Conjunction -> mk Builtin.Conj
  | Disjunction -> mk Builtin.Disj
  | Equals -> mk Builtin.Eq
  | NotEquals -> mk Builtin.Neq
  | SetMinus -> mk Builtin.Setminus
  | Union -> mk Builtin.Cup
  | Intersect -> mk Builtin.Cap
  | SubsetEq -> mk Builtin.Subseteq
  | LeadsTo -> mk Builtin.Leadsto
  | ActionComposition -> mk Builtin.Cdot
  | PlusArrow -> mk Builtin.Actplus
  (* Language operators *)
  | FiniteSetLiteral -> SetEnum (
      apply.operands |> as_expr_ls "FiniteSetLiteral" apply.node.location |> List.map convert_expression
    ) |> attach_props apply.node
  | TupleLiteral -> Tuple (
      apply.operands |> as_expr_ls "TupleLiteral" apply.node.location |> List.map convert_expression
    ) |> attach_props apply.node
  | ConjunctionList -> List (
      And, apply.operands |> as_expr_ls "ConjunctionList" apply.node.location |> List.map convert_expression
    ) |> attach_props apply.node
  | DisjunctionList -> List (
      Or, apply.operands |> as_expr_ls "DisjunctionList" apply.node.location |> List.map convert_expression
    ) |> attach_props apply.node
  | CartesianProduct -> Product (
      apply.operands |> as_expr_ls "CartesianProduct" apply.node.location |> List.map convert_expression
    ) |> attach_props apply.node
    | WeakFairness -> convert_fairness Weak apply
    | StrongFairness -> convert_fairness Strong apply
    | BoundedChoose -> convert_choose apply
    | UnboundedChoose -> convert_choose apply
    | ActionOrStutter -> convert_action_expr Box apply
    | ActionNoStutter -> convert_action_expr Dia apply
    | BoundedExists -> convert_quantification Exists apply
    | BoundedForAll -> convert_quantification Forall apply
    | UnboundedExists -> convert_quantification Exists apply
    | UnboundedForAll -> convert_quantification Forall apply
    | TemporalExists -> convert_temporal_quantification Exists apply
    | TemporalForAll -> convert_temporal_quantification Forall apply
    | FiniteSetMap -> convert_set_map apply
    | FiniteSetFilter -> convert_set_filter apply
    | FunctionSet -> convert_function_set apply
    | FunctionConstructor -> convert_function_constructor apply
    | FunctionDefinition -> convert_function_constructor apply
    | RecursiveFunctionDefinition -> convert_recursive_function_definition apply
    | FunctionApplication -> convert_function_application apply
    | RecordSet -> convert_record_set apply
    | RecordConstructor -> convert_record_constructor apply
    | RecordSelect -> convert_record_select apply
    | Except -> convert_except apply
    | IfThenElse -> convert_if_then_else apply
    | Case -> convert_case apply
    | Subexpression -> convert_subexpression apply
    (* Grouping operators used within other operators *)
    | Pair | Sequence
    (* Proof step operators *)
    | CaseProofStep | PickProofStep | TakeProofStep | HaveProofStep | WitnessProofStep | SufficesProofStep | QedProofStep
      -> conversion_failure ("Operator invalid at this location : " ^ Xml.show_built_in_operator op.operator) apply.node.location

(** Converts a top-level module node. *)
and convert_module_node (mule : Xml.module_node) : Module.T.mule =
  (** Converts an entry, which is an abstract type that can be all sorts of
      things; SANY heavily uses GUIDs to reference one entity from another and
      those GUIDs are resolved in a global table with no real type information.
      Thus in-scope operator parameters coexist alongside entire modules, and
      here we branch out to the appropriate conversion method.
  *)
  let convert_entry (unit : Xml.unit_kind) : Module.T.modunit list =
    with_ref current_unit (unit_location mule unit) (fun () ->
    match unit with
    | Instance instance -> Option.to_list (convert_unit_instance instance mule)
    | UseOrHide use_or_hide -> [convert_use_or_hide use_or_hide]
    | Ref uid -> let entry = resolve_ref mule.node uid in
    match entry.kind with
    | ModuleNode submod ->
      (* As TLAPM's parser does, so that their proofs are checked *)
      let m = convert_module_node submod in
      m.core.important <- true;
      [Submod m |> attach_props submod.node]
    (* The assumptions of the modules that are extended are listed too:
       TLAPM copies them itself. *)
    | AssumeNode assume when not (is_own_unit mule assume.node) -> []
    | AssumeNode assume -> [convert_assume_node assume]
    | OpDeclNode op_decl_node -> Option.to_list (convert_op_decl_node uid op_decl_node mule)
    (* The copies that an INSTANCE makes: TLAPM makes them itself. *)
    | UserDefinedOpKind op when op.originalOp <> uid -> []
    | UserDefinedOpKind op -> convert_unit_user_defined_op_kind op mule
    | TheoremNode theorem_node -> Option.to_list (convert_theorem_node entry.uid 0 theorem_node mule)
    | ModuleInstanceKind instance -> Option.to_list (convert_unit_instance instance mule)
    | BuiltInKind _ -> conversion_failure "BuiltInKind not expected at module top-level" None
    | FormalParamNode _ -> conversion_failure "FormalParamNode not expected at module top-level" None
    | AssumeDefNode assume -> conversion_failure "AssumeDefNode should not be converted directly" None
    | TheoremDefNode theorem_def_node -> conversion_failure "TheoremDefNode should not be converted directly" None)
  (** Returns 0 if equal, positive if first is greater, negative if second is
      greater; This is used to sort units in increasing order, where order is
      given by the unit definition's position in the file. This function is
      necessary because the XML Exporter does not provide unit definitions in
      the same order as they appear in the file.
  *)
  in let order_unit (first : Module.T.modunit) (second : Module.T.modunit) : int =
    let first_loc = Util.get_locus first in
    let first_line_start, first_col_start = Loc.line first_loc.start, Loc.column first_loc.start in
    let second_loc = Util.get_locus second in
    let second_line_start, second_col_start = Loc.line second_loc.start, Loc.column second_loc.start in
    let line_order = first_line_start - second_line_start
    in if line_order <> 0 then line_order else first_col_start - second_col_start
  (* Operators declared by the same RECURSIVE statement (or one enclosing
     them at the same LET/IN level) share a recursiveSection value, which
     convert_unit_user_defined_op_kind has no way to see on its own -- it
     only ever looks at the one operator it's converting. Gather this
     module's own (non-inlined) recursive operators here instead, so a
     joint declaration like RECURSIVE f(_), g(_) can be combined into a
     single Recursives unit rather than one per operator, the way it was
     actually written.
  *)
  in let own_recursive_op (unit : Xml.unit_kind) : Xml.user_defined_op_kind option =
    match unit with
    | Ref uid -> (
        match (resolve_ref mule.node uid).kind with
        | UserDefinedOpKind op
          when op.recursive
            && Option.is_some op.recursive_section
            && is_defined_in mule op
            && List.length (split_name op.name) = 1
          -> Some op
        | _ -> None
      )
    | _ -> None
  in let recursive_ops = List.filter_map own_recursive_op mule.units
  in let recursive_sections = recursive_ops
    |> List.map (fun (op : Xml.user_defined_op_kind) -> Option.get op.recursive_section)
    |> List.sort_uniq compare
  (* The Recursives unit must sort ahead of every one of its members' own
     Definition units, so it takes on the earliest location among them
     rather than, say, that of the first one encountered in mule.units
     (unit order is not guaranteed to match source order; see order_unit). *)
  in let earliest_op_node (ops : Xml.user_defined_op_kind list) : Xml.node =
    let loc_key (op : Xml.user_defined_op_kind) = Option.map (fun (l : Xml.location) -> (fst l.line, fst l.column)) op.node.location
    in ops |> List.fold_left (fun best op -> if loc_key op < loc_key best then op else best) (List.hd ops)
    |> fun (op : Xml.user_defined_op_kind) -> op.node
  in let recursive_group_units : Module.T.modunit list =
    recursive_sections |> List.map (fun section ->
      let ops = recursive_ops |> List.filter (fun (op : Xml.user_defined_op_kind) -> op.recursive_section = Some section)
      in Recursives (List.map convert_recursive_decl ops) |> attach_props (earliest_op_node ops)
    )
  in {
    name = noprops mule.name;
    extendees = List.map (fun name -> noprops name) (extendees mule);
    instancees = []; (* TODO: collate list of instancees from units *)
    (* Filter map to skip all operators which were inlined during import. *)
    body = with_ref module_scopes (scope_of_module mule :: !module_scopes) (fun () ->
      (recursive_group_units @ (mule.units |> List.concat_map convert_entry)) |> List.stable_sort order_unit);
    defdepth = 0;
    stage = Parsed;
    important = false
  } |> attach_props mule.node

(** Converts M(x, y) == INSTANCE ModuleName WITH op <- x, op2 <- y. Also
    converts non-named (anonymous) unit-level instances.

    TODO: SANY can handle named instances accepting an operator as a
    parameter, but TLAPM does not seem to be able to represent this; it uses
    a simple 'hint' for the parameter name instead of a hint * shape tuple
    which would capture arity. This doesn't *necessarily* mean that TLAPM
    does not handle operator parameters, but it is odd that arity info is not
    captured. For now we will just error in that case.
*)
and convert_instance (instance : Xml.instance_node) : Expr.T.instance =
  let mk_arg (uid : int) : hint =
    let param = resolve_formal_param_node instance.node uid in
    match param.arity with
    | 0 -> attach_props param.node param.name |> with_uid uid
    | _ -> conversion_failure "TLAPM cannot handle operators as instance arguments" param.node.location
  in let mk_substitution (sub : Xml.substitution) : (hint * Expr.T.expr) =
    let target = resolve_op_decl_node instance.node sub.target_uid in (
      attach_props target.node (tlapm_name target.name),
      convert_expression_or_operator_argument instance.node sub.substitute
    )
  in {
    inst_args = List.map mk_arg instance.parameters;
    inst_mod = instance.module_name;
    inst_sub = List.map mk_substitution instance.substitutions;
  }

(** INSTANCE conversion at the module unit level. This just wraps a converted
    instance in a Definition or Anoninst variant.
*)
and convert_unit_instance (instance : Xml.instance_node) (enclosing_module : Xml.module_node) : Module.T.modunit option =
  if not (is_own_unit enclosing_module instance.node) then None else
  Some ((
      let instantiation = convert_instance instance in
      let export = if instance.local then Local else Export in
      match instance.name with
      | Some name -> Definition (Instance (noprops name, instantiation) |> noprops, User, Hidden, export)
      | None -> Anoninst (instantiation, export)
    ) |> attach_props instance.node)

(** Converts USE x, y, z and HIDE a, b, c statements. These statements will
    reveal or conceal the given definitions to all subsequent proof steps.
    The USE ONLY x, y, z statement ensures that only the given definitions
    will be considered in subsequent proof steps.
*)
and convert_use_or_hide (use_or_hide : Xml.use_or_hide_node) : Module.T.modunit =
  let action = if use_or_hide.hide then `Hide else `Use use_or_hide.only in
  Mutate (action, convert_usable use_or_hide) |> attach_props use_or_hide.node

(** Called both from unit-level USE/HIDE conversion and from proof step USE/
    HIDE conversion. De-duplication of shared conversion logic.
*)
and convert_usable (use_or_hide : Xml.use_or_hide_node) : Proof.T.usable = {
  facts = List.map convert_expression use_or_hide.facts;
  defs = List.map (resolve_def use_or_hide.node) use_or_hide.def_refs;
}

(** Converts an ASSUME unit-level construct. This can be named or unnamed. If
    named, this name is given by resolving a reference to an AssumeDefNode,
    which is different from an AssumeNode. Probably this duplication will be
    removed on the SANY side eventually.
*)
and convert_assume_node (assume : Xml.assume_node) : Module.T.modunit =
  Module.T.Axiom (
    Option.map (fun uid -> let def = resolve_assume_def_node assume.node uid in attach_props def.node def.name) assume.definition,
    convert_expression assume.body
  ) |> attach_props assume.node

(** Converts operator declarations such as CONSTANTS and VARIABLES. In a
    declaration like VARIABLES x, y, z, each of x, y, and z are given as
    separate OpDeclNode entries. In contrast, TLAPM wraps all of these in a
    single Variables modunit. Returns None for declarations inlined into this
    module by EXTENDS or INSTANCE.
*)
and convert_op_decl_node (uid : int) (xml : Xml.op_decl_node) (enclosing_module : Xml.module_node) : Module.T.modunit option =
  (* Skip inlined declarations. TODO: modify SANY to add originalModule field to OpDeclNode *)
  if not (is_own_unit enclosing_module xml.node) then None else
  match xml.kind with
  | Constant -> Some (attach_props xml.node (Constants [attach_props xml.node (tlapm_name xml.name) |> with_uid uid, match xml.arity with | 0 -> Shape_expr | n -> Shape_op n]))
  | Variable -> Some (attach_props xml.node (Variables [attach_props xml.node xml.name |> with_uid uid]))
  | _ -> todo "Operator declaration kind" (Xml.show_declaration_kind xml.kind) xml.node.location

(** Converts fairness expressions such as WF_sub(expr) and SF_sub(expr).
*)
and convert_fairness (fairness : fairness_op) (apply : Xml.op_appl_node) : Expr.T.expr = (
  match apply.bound_symbols, apply.operands with
  | [], [Expression sub; Expression expr] -> Fair (fairness, convert_expression sub, convert_expression expr)
  | _ -> conversion_failure "Wrong number of operands to fairness expression" apply.node.location
) |> attach_props apply.node

(** Converts action-level expressions such as [expr]_sub and <<expr>>_sub.
    TODO: construct the TSub type if this is prefixed with [] or <>.
*)
and convert_action_expr (op : modal_op) (apply : Xml.op_appl_node) : Expr.T.expr =
  match apply.operands with
  | [Expression expr; Expression sub] -> Sub (
    op,
    convert_expression expr,
    convert_expression sub
  ) |> attach_props apply.node
  | _ -> conversion_failure "Wrong number of operands to action expression" apply.node.location

(** This method handles conversion of four cases:
    1. Bounded non-tuple choice like CHOOSE x \in S : P
    2. Bounded tuple choice like CHOOSE <<x, y>> \in S : P
    3. Unbounded non-tuple choice like CHOOSE x : P
    4. Unbounded tuple choice like CHOOSE <<x, y>> : P

    The XML representation of these does not really adhere very well to the
    principle of making invalid state unrepresentable, so there is a range of
    possible input data that theoretically should never occur but nonetheless
    must be handled in OCaml match statements.
*)
and convert_choose (apply : Xml.op_appl_node) : Expr.T.expr = (
  match apply.bound_symbols, apply.operands with
  (* Case 1: Bounded non-tuple CHOOSE expression *)
  | [Bound {is_tuple = false; symbol_refs = [param]; expression}], [Expression body] ->
    Choose (
      resolve_bound_symbol apply.node param,
      Some (convert_expression expression),
      convert_expression body
    )
  (* Case 2: Bounded tuple CHOOSE expression *)
  | [Bound ({is_tuple = true} as symbol)], [Expression body] ->
    ChooseTuply (
      List.map (resolve_bound_symbol apply.node) symbol.symbol_refs,
      Some (convert_expression symbol.expression),
      convert_expression body
    )
  (* Case 3: Unbounded non-tuple CHOOSE expression *)
  | [Unbound ({is_tuple = false} as symbol)], [Expression body] ->
    Choose (
      resolve_bound_symbol apply.node symbol.symbol_ref,
      None,
      convert_expression body
    )
  (* Case 4: Unbounded tuple CHOOSE expression; this is the only place in TLA+ where an unbounded tuple quantifier is valid. *)
  | Unbound {is_tuple = true} :: _, [Expression body] ->
    let symbols = List.filter_map (fun (s : Xml.symbol) -> match s with | Unbound ({is_tuple = true} as u) -> Some u | _ -> None) apply.bound_symbols in
    if List.length symbols <> List.length apply.bound_symbols
    then conversion_failure "Inconsistent bound/unbound or tuple/non-tuple symbols in CHOOSE" apply.node.location
    else ChooseTuply (
      List.map (fun (s : Xml.unbound_symbol) -> resolve_bound_symbol apply.node s.symbol_ref) symbols,
      None,
      convert_expression body
    )
  (* Case 4b: Unbounded tuple CHOOSE where XMLExporter emits individual
     <unbound> elements without a <tuple/> wrapper (the only known case is
     unbounded tuple CHOOSE, which is the sole place in TLA+ where an
     unbounded tuple quantifier is valid). *)
  | Unbound {is_tuple = false} :: _, [Expression body]
    when List.for_all (fun (s : Xml.symbol) -> match s with Unbound _ -> true | _ -> false) apply.bound_symbols ->
    let symbols = List.filter_map (fun (s : Xml.symbol) -> match s with | Unbound ({is_tuple = false} as u) -> Some u | _ -> None) apply.bound_symbols in
    if List.length symbols > 1
    then ChooseTuply (
      List.map (fun (s : Xml.unbound_symbol) -> resolve_bound_symbol apply.node s.symbol_ref) symbols,
      None,
      convert_expression body
    )
    else conversion_failure "Invalid number of bounds or operands to CHOOSE" apply.node.location
  | _ -> conversion_failure "Invalid number of bounds or operands to CHOOSE" apply.node.location
) |> attach_props apply.node

(** General utility function to convert the given bound symbol into a non-
    tuple bound type.
*)
and convert_non_tuply_bounds (node : Xml.node) (bound : Xml.bound_symbol) : bounds =
  if bound.is_tuple then conversion_failure "Tuple bound passed to non-tuple bound conversion" node.location else
  match List.map (resolve_bound_symbol node) bound.symbol_refs with
  | hd :: tl -> (hd, Constant, Domain (convert_expression bound.expression))
    :: List.map (fun s -> (s, Constant, Ditto)) tl
  | [] -> conversion_failure "Bound symbol groups must have at least one symbol" node.location

(** General utility function to convert the given bound symbol into a tuply
    bound type, regardless of whether it is of the form <<x, y>> \in S. If
    even one quantifier bound in a list of quantifier bounds has tuple form,
    then all must be put in the tuply_bounds type; see comment on the
    convert_quantification function for more info.
*)
and convert_tuply_bounds (node : Xml.node) (bound : Xml.bound_symbol) : tuply_bounds =
  if bound.is_tuple
  then match List.map (resolve_bound_symbol node) bound.symbol_refs with
  | (_ :: _ as symbols) -> [(Bound_names symbols, Domain (convert_expression bound.expression))]
  | [] -> conversion_failure "Tuple bound symbol groups must have at least one symbol" node.location
  else match List.map (resolve_bound_symbol node) bound.symbol_refs with
  | hd :: tl -> (Bound_name hd, Domain (convert_expression bound.expression))
    :: List.map (fun s -> (Bound_name s, Ditto)) tl
  | [] -> conversion_failure "Bound symbol groups must have at least one symbol" node.location

(** General utility function to convert a list of quantifier bounds either to
    tuple or non-tuple type. If even one quantifier bound in a list of quantifier
    bounds has tuple form, then all must be put in the tuply_bounds type; see
    comment on the convert_quantification function for more info. This function
    requires all bounds to actually have a set bound, and will error if given
    an unbounded quantifier bound.
*)
and convert_bounds (node : Xml.node) (all_bound_symbols : Xml.symbol list) : bounds_kind =
  let bound_symbols = List.filter_map (fun (s : Xml.symbol) -> match s with | Bound b -> Some b | _ -> None) all_bound_symbols in
  if List.length bound_symbols <> List.length all_bound_symbols
  then conversion_failure "Cannot have unbound symbols" node.location
  else if List.exists (fun (b : Xml.bound_symbol) -> b.is_tuple) bound_symbols
  then Tuply (List.map (convert_tuply_bounds node) bound_symbols |> List.flatten)
  else NonTuply (List.map (convert_non_tuply_bounds node) bound_symbols |> List.flatten)

(** General utility function to convert a list of quantifier bounds either to
    tuple or non-tuple type. As above, one tuple bound means all are given as
    tuple bounds. The difference between this and the convert_bounds function
    is that unbounded symbols are accepted here, albeit not unbounded tuple
    bounds (those are only acceptable within a CHOOSE expression). However,
    if one quantifier bound is unbounded, then all must be unbounded.
*)
and convert_bound_or_unbound_symbols (node : Xml.node) (all_symbols : Xml.symbol list) : bounds_kind =
  let bound_symbols = List.filter_map (fun (s : Xml.symbol) -> match s with | Bound b -> Some b | _ -> None) all_symbols in
  let unbound_symbols = List.filter_map (fun (s : Xml.symbol) -> match s with | Unbound b -> Some b | _ -> None) all_symbols in
  if unbound_symbols <> []
  then
    if bound_symbols <> []
    then conversion_failure "Cannot mix bound and unbound symbols" node.location
    else if List.exists (fun (b : Xml.unbound_symbol) -> b.is_tuple) unbound_symbols
    then conversion_failure "Unbounded tuple quantification is not supported" node.location
    else let mk_bound (bound : Xml.unbound_symbol) : bound = (
      resolve_bound_symbol node bound.symbol_ref,
      Constant,
      No_domain
    ) in NonTuply (List.map mk_bound unbound_symbols)
  else if List.exists (fun (b : Xml.bound_symbol) -> b.is_tuple) bound_symbols
  (* Bounded, includes at least one tuple *)
  then Tuply (List.map (convert_tuply_bounds node) bound_symbols |> List.flatten)
  (* Bounded, no tuples *)
  else NonTuply (List.map (convert_non_tuply_bounds node) bound_symbols |> List.flatten)

(** Handles conversion of both bounded & unbounded quantification. Both sides
    of the conversion here are fairly weird. The SANY AST has the same issues
    as in the CHOOSE conversion where many invalid states are representable
    although at least the troublesome unbounded tuple case does not exist.
    The TLAPM AST has an artificial distinction between tuple and non-tuple
    quantification due to support for tuple quantification being added at a
    later date. In reality, mixed tuple/non-tuple quantification is a regular
    feature of TLA+ so ideally these would be folded into a single variant.
    This is perhaps a good target for future refactoring. TLAPM's method of
    representing bounds is also very odd (and that oddity is, unfortunately,
    made worse by its duplication in the tuply_bounds type). Of particular
    note is the bound_domain type, a variant which encompasses an ordinary
    domain expression, no domain, and also "ditto". The latter is used to
    indicate that the domain of a bound is the same as the previous bound's
    domain. At a functional level this is complex to deal with as it means
    each bound must be processed in sequence with knowledge of the previous
    bound's domain, necessitating use of fold instead of map. The resulting
    code never fails to be mind-bending. It also allows representation of
    invalid states, as bound & unbound quantification cannot be mixed in
    valid TLA⁺ syntax. Ideally quantification would be split at the top level
    between bound & unbound, where the bound case has a nonempty list of
    bounds, each of which is either tuple or non-tuple and consists of a
    nonempty list of symbols and a domain expression. The unbound case would
    be a simple nonempty list of symbols.
*)
and convert_quantification (quant : Expr.T.quantifier) (apply : Xml.op_appl_node) : Expr.T.expr = (
  match apply.bound_symbols, apply.operands with
  | _ :: _, [Expression body] -> (
      match convert_bound_or_unbound_symbols apply.node apply.bound_symbols with
      | Tuply tuply_bounds -> QuantTuply (quant, tuply_bounds, convert_expression body)
      | NonTuply bounds -> Quant (quant, bounds, convert_expression body)
    )
  | _ -> conversion_failure "Invalid number of bounds or operands to quantification" apply.node.location
) |> attach_props apply.node

(** Temporal quantification; these symbols are always unbound.
*)
and convert_temporal_quantification (quant : Expr.T.quantifier) (apply : Xml.op_appl_node) : Expr.T.expr = (
  match apply.bound_symbols, apply.operands with
  | _ :: _, [Expression body] ->
    let unbound_symbols = List.filter_map (fun (s : Xml.symbol) -> match s with | Unbound b -> Some b | _ -> None) apply.bound_symbols in
    if List.length unbound_symbols <> List.length apply.bound_symbols
    then conversion_failure "Temporal quantification requires unbound symbols" apply.node.location
    else if List.exists (fun (b : Xml.unbound_symbol) -> b.is_tuple) unbound_symbols
    then conversion_failure "Unbounded tuple quantification is not supported" apply.node.location
    else let bounds = List.map (fun (b : Xml.unbound_symbol) -> resolve_bound_symbol apply.node b.symbol_ref) unbound_symbols in
    Tquant (quant, bounds, convert_expression body)
  | _ -> conversion_failure "Invalid number of bounds or operands to temporal quantification" apply.node.location
) |> attach_props apply.node

(** Conversion of expressions of the form {f(x, y) : x \in S, y \in Z}
*)
and convert_set_map (apply : Xml.op_appl_node) : Expr.T.expr =
  match apply.bound_symbols, apply.operands with
  | _ :: _, [Expression body] -> (
      match convert_bounds apply.node apply.bound_symbols with
      | Tuply tuply_bounds -> SetOfTuply (convert_expression body, tuply_bounds)
      | NonTuply bounds -> SetOf (convert_expression body, bounds)
    ) |> attach_props apply.node
  | _ -> conversion_failure "Invalid number of bounds or operands to set mapping" apply.node.location

(** Conversion of expressions of the form {x \in S : P(x)} or {<<x, y>> \in S \X T : P(x, y)}
*)
and convert_set_filter (apply : Xml.op_appl_node) : Expr.T.expr = (
  match apply.bound_symbols, apply.operands with
  | [Bound {symbol_refs = [symbol_ref]; is_tuple = false; expression}], [Expression predicate] -> SetSt (
    resolve_bound_symbol apply.node symbol_ref,
    convert_expression expression,
    convert_expression predicate
  )
  | [Bound {symbol_refs = (_ :: _) as symbol_refs; is_tuple = true; expression}], [Expression predicate] -> SetStTuply (
    List.map (resolve_bound_symbol apply.node) symbol_refs,
    convert_expression expression,
    convert_expression predicate
  )
  | _ -> conversion_failure "Invalid bounds or operands to set filter" apply.node.location
) |> attach_props apply.node

(** Conversion of recursive functions where the function body refers to the
    function definition, for example f[x \in Nat] == f[x - 1]. Both SANY and
    TLAPM represent these as f == [x \in Nat |-> f[x - 1]], and here we
    convert the right-hand side of this definition. The function name is
    introduced as the first symbol, unbound.

    TLAPM knows that the function is recursive because it mentions the name of
    the definition. This is not the case in J!f, which an INSTANCE in a LET
    adds: J!f == LET f == [x \in Nat |-> f[x - 1]] IN f.
*)
and convert_recursive_function_definition (apply : Xml.op_appl_node) : Expr.T.expr =
  let function_name, bounds, body = match apply.bound_symbols, apply.operands with
    | Unbound function_name :: (_ :: _ as all_bound_symbols), [Expression body] ->
      function_name.symbol_ref, all_bound_symbols, body
    | _ -> conversion_failure "Invalid number of bounds or operands to function definition" apply.node.location
  in let body = with_ref recursive_functions
      (function_name :: !recursive_functions) (fun () -> convert_expression body)
  in let fcn = (match convert_bounds apply.node bounds with
    | Tuply tuply_bounds -> FcnTuply (tuply_bounds, body)
    | NonTuply bounds -> Fcn (bounds, body)) |> attach_props apply.node
  in match !defined_function with
  | Some defined when defined == apply -> fcn
  | _ ->
    let name = resolve_bound_symbol apply.node function_name in
    Let ([Operator (name, fcn) |> attach_props apply.node],
         Opaque name.core |> attach_props apply.node |> with_uid function_name)
    |> attach_props apply.node

(** Converts function construction expressions like [x \in S, y \in P |-> x + y]
    and also f[x \in S, y \in P] == x + y.
*)
and convert_function_constructor (apply : Xml.op_appl_node) : Expr.T.expr =
  match apply.bound_symbols, apply.operands with
  | _ :: _, [Expression body] -> (
      match convert_bounds apply.node apply.bound_symbols with
      | Tuply tuply_bounds -> FcnTuply (tuply_bounds, convert_expression body)
      | NonTuply bounds -> Fcn (bounds, convert_expression body)
    ) |> attach_props apply.node
  | _ -> conversion_failure "Invalid operands to function constructor" apply.node.location

(** Converts function set expressions of the form [P -> Q]
*)
and convert_function_set (apply : Xml.op_appl_node) : Expr.T.expr = (
  match apply.bound_symbols, apply.operands with
  | [], [Expression domain; Expression range] ->
    Arrow (convert_expression domain, convert_expression range)
  | _ -> conversion_failure "Invalid operands to function set expression" apply.node.location
) |> attach_props apply.node

(** Conversion of function application, like f[x, y, z]. Function application
    with multiple arguments is represented using a tuple, with the special
    case of a tuple with a single element being just that tuple itself as an
    argument instead of the argument being destructured from it. The empty
    tuple argument is also a weird one which must be handled. So:
     - f[x] args given as expression x, transformed into list [x]
     - f[x, y] args given as a tuple <<x, y>>, transformed into list [x; y]
     - f[<<x>>] args given as tuple <<x>>, transformed into list [<<x>>]
     - f[<<>>] args given as tuple <<>>, transformed into list [<<>>]

     TODO: validate all of these cases
*)
and convert_function_application (apply : Xml.op_appl_node) : Expr.T.expr = (
  match apply.bound_symbols, apply.operands with
  | [], [Expression fn; Expression args] -> (
      let args = match args with
      | OpApplNode {node; operator; operands} when is_builtin_op apply.node operator TupleLiteral -> (
        match operands with
        | [] -> [args] (* Empty tuple *)
        | [Expression single_arg] -> [args] (* Tuple with single element *)
        | _ -> as_expr_ls __FUNCTION__ node.location operands (* Tuple with multiple elements *)
        )
      | _ -> [args] (* Not a tuple; single expression *)
      in FcnApp (convert_expression fn, List.map convert_expression args)
    )
  | _ -> conversion_failure "Invalid operands to function application" apply.node.location
) |> attach_props apply.node

(** Conversion of record selection expressions like r.fieldName
*)
and convert_record_select (apply : Xml.op_appl_node) : Expr.T.expr = (
  match apply.bound_symbols, apply.operands with
  | [], [Expression record; Expression (StringNode {value})] -> Dot (convert_expression record, value)
  | _ -> conversion_failure "Invalid operands to record selection" apply.node.location
) |> attach_props apply.node

(** Conversion of record set expressions like [field1 : expr1, field2 : expr2, ...]
*)
and convert_record_set (apply : Xml.op_appl_node) : Expr.T.expr =
  convert_record_operator apply (fun arg -> Rect arg)

(** Conversion of record construction expressions like [field1 |-> expr1, field2 |-> expr2, ...]
*)
and convert_record_constructor (apply : Xml.op_appl_node) : Expr.T.expr =
  convert_record_operator apply (fun arg -> Record arg)

(** The conversion logic for both record sets and record constructors is
    identical except for the wrapping constructor (Rect vs Record). This
    method captures that shared logic, taking the constructor as a parameter.
*)
and convert_record_operator (apply : Xml.op_appl_node) (constructor : (string * Expr.T.expr) list -> Expr.T.expr_) : Expr.T.expr = (
  match apply.bound_symbols, apply.operands with
  | [], _ :: _ ->
    let mk_field (left, right : Xml.expression * Xml.expression) : (string * Expr.T.expr) =
      match left, right with
      | StringNode {value}, expr -> (value, convert_expression expr)
      | _ -> conversion_failure "Expected field name to be a string" apply.node.location
    in apply.operands |> List.map (as_pair apply.node) |> List.map mk_field |> constructor
  | _ -> conversion_failure "Invalid operands to record operator" apply.node.location
) |> attach_props apply.node

(** Converts expressions of the form [f EXCEPT ![1].2[<<3, 4>>] = val, ![2] = val2, ...]
    Note that SANY does not distinguish between function and record EXCEPT;
    the expression [f EXCEPT !["field"] = val] is the same as [f EXCEPT !.field = val].
    TLAPM *does* distinguish these with the Except_dot and Except_apply variants,
    so we make a best-effort attempt to determine which is which. Whether this
    leads to buggy behavior is currently unknown (TODO).
*)
and convert_except (apply : Xml.op_appl_node) : Expr.T.expr = (
  match apply.bound_symbols, apply.operands with
  | [], Expression base :: (_ :: _ as updates) ->
    let mk_path (path_item : Expr.T.expr) : Expr.T.expoint =
      match path_item.core with
      | String s -> Except_dot s
      | _ -> Except_apply path_item
    in let mk_update (operand : Xml.expr_or_op_arg) : (Expr.T.expoint list * Expr.T.expr) option =
      match operand with
      | Expression OpApplNode {operator; bound_symbols = []; operands = [Expression OpApplNode {operator = update_op; bound_symbols = []; operands = update_path}; Expression new_value]} -> (
        match (resolve_ref apply.node operator).kind, (resolve_ref apply.node update_op).kind with
        | BuiltInKind {operator = Pair}, BuiltInKind {operator = Sequence} ->
          let path = update_path |> as_expr_ls __FUNCTION__ apply.node.location |> List.map convert_expression in
          Some (List.map mk_path path, convert_expression new_value)
        | _ -> None
      ) | _ -> None
    in let updates_converted = List.filter_map mk_update updates in
    if List.length updates_converted <> List.length updates
    then conversion_failure "Invalid operands to EXCEPT; expected pairs of update paths and new values" apply.node.location
    else Except (convert_expression base, updates_converted)
  | _ -> conversion_failure "Invalid operands to EXCEPT" apply.node.location
) |> attach_props apply.node

(** Conversion of expression IF predicate THEN A ELSE B
*)
and convert_if_then_else (apply : Xml.op_appl_node) : Expr.T.expr = (
  match apply.bound_symbols, apply.operands with
  | [], [Expression cond; Expression then_branch; Expression else_branch] ->
    If (convert_expression cond, convert_expression then_branch, convert_expression else_branch)
  | _ -> conversion_failure "Invalid operands to IF/THEN/ELSE" apply.node.location
) |> attach_props apply.node

(** Conversion of expression CASE p1 -> e1 [] p2 -> e2 [] ... [] OTHER -> e.
    Operands are given as a list of (predicate, expression) pairs, with the
    optional final OTHER node having its predicate represented as a string
    with value "$Other". Unlike the string that is written in
    CASE "$Other" -> expr, it has no location.
*)
and convert_case (apply : Xml.op_appl_node) : Expr.T.expr = (
  match apply.bound_symbols, apply.operands with
  | [], _ :: _ -> (
      let cases = List.map (as_pair apply.node) apply.operands in
      let mk_case ((predicate, expr) : Xml.expression * Xml.expression) : (Expr.T.expr * Expr.T.expr) =
        (convert_expression predicate, convert_expression expr)
      in match split_last_ls apply.node cases with
      | prefix, (StringNode {value = "$Other"; node = {location = None; _}}, other) -> Case (List.map mk_case prefix, Some (convert_expression other))
      | _ -> Case (List.map mk_case cases, None)
    )
  | _ -> conversion_failure "Invalid bound symbols or operands to CASE" apply.node.location
) |> attach_props apply.node

(** Converts subexpressions and labels. SANY does not export sufficient info
    to convert basic cases like op!1 (TODO: fix SANY XML Exporter), so only
    some cases are handled here.
*)
and convert_subexpression (apply : Xml.op_appl_node) : Expr.T.expr =
  with_let_definitions apply.node (fun () ->
    match apply.operands with
    | [Expression (LabelNode {body = Expression expr; _})] -> convert_expression expr
    | [Expression (LabelNode {body = AssumeProveLike _ as body; node; _})] ->
      Sequent (convert_sequent body) |> attach_props node
    | [operand] -> convert_expression_or_operator_argument apply.node operand
    | _ -> conversion_failure "Expected a single operand to subexpression ($Nop) operator" apply.node.location)

(** SANY gives references like M!op as opaque strings; these are resolved
    using the UID system. We need to parse these back into Bang instances.
    Probably this could most easily be done on the SANY side then attached
    to various references, but we will do it here for now. Note that these
    will not contain subexpression elements like :, <<, @, etc. because those
    would have been given by SANY as the $Nop operator and thus are handled
    in the convert_subexpression method.
    TODO: How are things like M!N(a)!op represented?
*)
and convert_definition_reference (node : Xml.node) ?(instance_args : Expr.T.expr list = []) (uid : int) (name : string) (op_or_apply : [ `Op | `Apply of Xml.expr_or_op_arg list]) : Expr.T.expr =
  let args = instance_args @ match op_or_apply with
    | `Op when instance_args <> [] -> todo "Definition reference" "operator of an instance with parameters as argument" node.location
    | `Op -> []
    | `Apply args -> List.map (convert_expression_or_operator_argument node) args
  in match split_name (tlapm_name name) with
  | [] -> conversion_failure "Unexpected empty definition reference" node.location
  | [name] -> (
    let op = Opaque name |> attach_props node |> with_uid uid in
    match args with
    | [] -> op
    | _ -> Apply (op, args) |> attach_props node
    )
  | head :: tail ->
    let prefix, last = split_last_ls node tail in
    Bang (
      Opaque head |> noprops |> with_uid uid,
      List.map (fun name -> Sel_lab (name, [])) prefix @ [Sel_lab (last, args)]
    ) |> attach_props node

(** Conversion of application of user-defined operators, including operators
    defined in the standard modules.
*)
and convert_user_defined_op_appl (apply : Xml.op_appl_node) (op : Xml.user_defined_op_kind) : Expr.T.expr =
  (* SANY represents a subexpression with arguments for its binders, like
     F!(x, y), as an application of a LAMBDA operator *)
  if op.name = "LAMBDA" then Apply (
      convert_lambda op,
      List.map (convert_expression_or_operator_argument apply.node) apply.operands
    ) |> attach_props apply.node else
  (check_call apply.node apply.operator op apply.operands;
  match instantiated_name apply.node apply.operator op with
  | Named (name, uid, instance_args) ->
    convert_definition_reference apply.node ~instance_args uid name (`Apply apply.operands)
  | Expanded when op.params = [] ->
    with_let_definitions apply.node (fun () -> convert_expression op.body)
  | Expanded ->
    Apply (
      convert_lambda op,
      List.map (convert_expression_or_operator_argument apply.node) apply.operands
    ) |> attach_props apply.node)

(** Conversion of reference to in-scope operator parameters, such as in
    op(a, b, c) == a. This is a case where information is actually lost,
    since the reference is converted to a simple string that will be resolved
    again later on by turning it into a De Bruijn index (Ix) type.
*)
and convert_formal_param_node_op_appl (apply : Xml.op_appl_node) (param : Xml.formal_param_node) : Expr.T.expr =
  match Hashtbl.find_opt recursive_definitions apply.operator with
  | Some definition when not (List.mem apply.operator !recursive_functions) ->
    (* A part of the definition of a recursive function mentions the function *)
    convert_op_appl_node { apply with operator = definition }
  | _ ->
  match param.arity with
  | 0 -> Opaque (param_name apply.operator param) |> attach_props param.node |> with_uid apply.operator
  | n -> Apply (
      Opaque (param_name apply.operator param) |> attach_props param.node |> with_uid apply.operator,
      List.map (convert_expression_or_operator_argument apply.node) apply.operands
    ) |> attach_props apply.node

(** Conversion of reference to module-level constants or variables. Again
    information is lost and the string will need to be resolved into a De
    Bruijn index later on.
*)
and convert_op_decl_node_op_appl (apply : Xml.op_appl_node) (decl : Xml.op_decl_node) : Expr.T.expr =
  convert_definition_reference apply.node apply.operator
    (substituted_name apply.node apply.operator decl) (`Apply apply.operands)

(** Conversion of the name of a theorem, assumption or proof step. A part of a
    definition written elsewhere, like I!Def!1, can mention a theorem T of the
    module of Def. This is then I!T, or I!J!T if J substitutes nothing. It is
    also T, if this is visible here and does not depend on what I substitutes.
    What is mentioned can itself be K!T, where K is an instance in this module.
    SANY gives such a copy only if the source mentions it, without T.

    If the theorem has no name here, or if J is an INSTANCE in a LET, which has
    no theorems in TLAPM, its statement replaces the name.
*)
and convert_fact_reference (apply : Xml.op_appl_node) (def : Xml.node) (name : string) : Expr.T.expr =
  let uid = apply.operator in
  if Hashtbl.mem let_definitions uid then convert_let_fact_reference apply def name else
  let convert instance_args name =
    convert_definition_reference apply.node ~instance_args uid name (`Apply apply.operands) in
  if not (is_moved ()) || String.starts_with ~prefix:"<" name then convert [] name else
  let is_mentioned fact = match fact.path with
    | [] -> fact.original = uid
    | instance :: _ -> instance.node.location = def.location && fact_name fact = name in
  let is_this_instance (instance : Xml.instance_node) = match !substitution_scope with
    | Some {instance_location; _} -> instance.node.location = instance_location
    | None -> false in
  (* The parameters of the instances, if the fact is the one that is needed *)
  let rec parameters ~depends fact = match fact.path with
    | _ when not depends && is_mentioned fact -> Some []
    | instance :: path when is_this_instance instance || changed_by instance.substitutions = [] ->
      parameters ~depends:(depends && not (is_this_instance instance)) { fact with path }
      |> Option.map (fun parameters -> instance.parameters @ parameters)
    | _ -> None in
  let depends = depends_on_substitution uid in
  let is_known fact = match fact.path with
    | [] -> true
    | instance :: _ -> not (is_later instance.node.location) in
  let names = List.concat_map (fun s -> Lazy.force s.facts) !module_scopes
    |> List.filter is_known
    |> List.filter_map (fun fact ->
         match parameters ~depends fact with
         | Some params when List.for_all (fun p -> List.mem p !params_in_scope) params ->
           Some (List.length fact.path, fact_name fact, fact, params)
         | _ -> None)
    |> List.sort (fun (n, name, _, _) (n', name', _, _) -> compare (n, name) (n', name')) in
  match names with
  | (_, name, fact, params) :: _ when in_subexpression () || fact.path = [] ->
    (match fact.path with
     | [] -> check_not_hidden apply.node name fact.original None
     | instance :: _ -> check_not_hidden apply.node name fact.original instance.node.location);
    convert (List.map (instance_argument apply.node) params) name
  | _ ->
    match (resolve_ref apply.node uid).kind with
    | TheoremDefNode {body = Expression body; _} | AssumeDefNode {body = Expression body; _}
      when not (!substitution_scope <> None && mentions_enabled body) ->
      with_let_definitions apply.node (fun () -> convert_expression body)
    | _ ->
      conversion_failure ("The theorem or assumption " ^ name ^ " cannot be named here") apply.node.location

(** Conversion of the name of a theorem or assumption that an INSTANCE in a LET
    adds, like L!T or L(3)!T: its statement replaces the name. SANY does not give
    the parameters of L with it, so they are taken from a definition that the
    same INSTANCE adds.
*)
and convert_let_fact_reference (apply : Xml.op_appl_node) (def : Xml.node) (name : string) : Expr.T.expr =
  let statement : Xml.expression = match (resolve_ref apply.node apply.operator).kind with
    | TheoremDefNode {body; _} | AssumeDefNode {body; _} ->
      (match body with
       | Expression body -> body
       | AssumeProveLike (AssumeProveSubstitution
           {node; substitutions; body = Expression body; instance_from_mule_ref; instance_to_mule_ref}) ->
         SubstInNode {node; substitutions; body; instance_from_mule_ref; instance_to_mule_ref}
       | _ -> conversion_failure ("The ASSUME/PROVE " ^ name ^ " cannot be named here") apply.node.location)
    | _ -> conversion_failure ("Expected a theorem or an assumption: " ^ name) apply.node.location in
  if !substitution_scope <> None && mentions_enabled statement then
    todo "Substitution" "instantiated ENABLED, \\cdot, WF or SF" apply.node.location;
  let moved convert = with_ref instance_copy (Some def) convert in
  match List.length apply.operands with
  | 0 ->
    with_let_definitions apply.node (fun () -> moved (fun () -> convert_expression statement))
  | n ->
    let instances name = fst (split_last_ls apply.node (split_name name)) in
    let same_instance uid = match Coll.Im.find uid !entries with
      | Xml.UserDefinedOpKind op when op.originalOp <> uid && op.node.location = def.location
                                      && instances op.name = instances name -> Some op
      | _ -> None in
    match Seq.find_map same_instance (Hashtbl.to_seq_keys let_definitions) with
    | None ->
      conversion_failure ("The theorem or assumption " ^ name ^ " of an INSTANCE with "
        ^ "parameters in a LET cannot be named here") apply.node.location
    | Some op ->
      let params = List.filteri (fun i _ -> i < n) op.params in
      Apply (
        moved (fun () -> convert_lambda { op with params; body = statement }),
        List.map (convert_expression_or_operator_argument apply.node) apply.operands
      ) |> attach_props apply.node

(** OpApplNode is a very general node used by SANY to represent essentially
    all expression types. Things like \A x \in S : P are represented as an
    application of the built-in "forall" operator, with operand P and symbol
    x bound by S. This complicated method de-abstracts this into the more
    detailed Expr.T.expr variant type used by TLAPS.
*)
and convert_op_appl_node (apply : Xml.op_appl_node) : Expr.T.expr =
  let op_kind = (resolve_ref apply.node apply.operator).kind in
  match op_kind with
  (* Operators like = and \cup but also CHOOSE and \A *)
  | BuiltInKind op -> convert_built_in_op_appl apply op
  (* An operator defined by the user, including operators in the standard modules *)
  | UserDefinedOpKind userdef ->
    convert_definition_reference_in_scope apply.node apply.operator (fun () ->
      convert_user_defined_op_appl apply userdef)
  (* A reference to an in-scope operator parameter *)
  | FormalParamNode param -> convert_formal_param_node_op_appl apply param
  (* A reference to a CONSTANT or VARIABLE identifier *)
  | OpDeclNode decl -> convert_op_decl_node_op_appl apply decl
  (* A reference to a named THEOREM or a proof step. It has operands if the
     theorem is that of an instance with parameters, like I(e)!T. *)
  | TheoremDefNode thm ->
    convert_fact_reference apply thm.node thm.name
  (* A reference to a named ASSUME node *)
  | AssumeDefNode assume ->
    convert_fact_reference apply assume.node assume.name
  | _ -> conversion_failure ("Invalid operator reference in OpApplNode : " ^ (Xml.show_entry_kind op_kind)) apply.node.location

(** Some places in TLA⁺ syntax allow both normal expressions and also
    operators. Mainly this occurs when applying an operator that could accept
    another operator as a parameter. So any time the user calls an operator
    like op(x, y, z), x, y, and z can each be either expressions or operator
    references. LAMBDA operators can also appear here.
*)
and convert_expression_or_operator_argument (node : Xml.node) (op_expr : Xml.expr_or_op_arg) : Expr.T.expr =
  match op_expr with
  | Expression expr -> convert_expression expr
  | OpArg uid -> match (resolve_ref node uid).kind with
    | FormalParamNode param -> Opaque (param_name uid param) |> attach_props param.node |> with_uid uid
    | UserDefinedOpKind userdef ->
      (* The XML export format identifies lambda operators with just the string name LAMBDA *)
      if userdef.name = "LAMBDA" then convert_lambda userdef else
      convert_definition_reference_in_scope node uid (fun () ->
        match instantiated_name node uid userdef with
        | Named (name, uid, instance_args) ->
          convert_definition_reference userdef.node ~instance_args uid name `Op
        | Expanded -> convert_lambda userdef)
    | BuiltInKind builtin ->
      let op = sany_to_tlapm_builtin builtin.node builtin.operator in
      Internal op |> attach_props builtin.node
    | OpDeclNode decl ->
      convert_definition_reference decl.node uid (substituted_name node uid decl) `Op
    | ModuleInstanceKind instance -> conversion_failure ("Invalid operator argument reference to module instance: " ^ Option.get instance.name) instance.node.location
    | AssumeNode assume -> conversion_failure "Invalid operator argument reference to ASSUME" assume.node.location
    | AssumeDefNode assume -> conversion_failure ("Invalid operator argument reference to ASSUME: " ^ assume.name) assume.node.location
    | TheoremNode thm -> conversion_failure "Invalid operator argument reference to THEOREM" thm.node.location
    | TheoremDefNode thm -> conversion_failure ("Invalid operator argument reference to THEOREM: " ^ thm.name) thm.node.location
    | ModuleNode mule -> conversion_failure ("Invalid operator argument reference to MODULE: " ^ mule.name) mule.node.location

(** Converts a basic expression type, which will be either a primitive value
    or an operator application.
*)
and convert_expression (expr : Xml.expression) : Expr.T.expr =
  match expr with
  (* TODO: true means @ from EXCEPT, false means @ from proof step (???) *)
  | AtNode at_node -> At true |> attach_props at_node.node
  | DecimalNode {node; integralPart; fractionalPart} -> Num (integralPart, fractionalPart) |> attach_props node
  | LabelNode label -> convert_label label
  | LetInNode let_in -> convert_let_in_node let_in
  | NumeralNode n -> Num (n.value, "") |> attach_props n.node
  | OpApplNode apply -> convert_op_appl_node apply
  | StringNode s -> String (escape_string s.value) |> attach_props s.node
  | SubstInNode subst -> convert_substitution_in subst
  | TheoremDefRef uid -> todo "Expression" "TheoremDefRef" None
  | AssumeDefRef uid -> todo "Expression" "AssumeDefRef" None

(** Gives new names to the parameters of an operator during a function call, if
    its body is that of an instance, like I!F(x)!1. It contains the substitutes
    of the instance, which are written outside of the scope of the parameters.
*)
and with_renamed_params : 'a. Xml.user_defined_op_kind -> (unit -> 'a) -> 'a = fun op f ->
  let names =
    if exists_subexpression (function Xml.SubstInNode _ -> true | _ -> false) op.body
    then List.map (fun ({ref} : Xml.leibniz_param) ->
      let param = resolve_formal_param_node op.node ref in
      (ref, Printf.sprintf "%s__param%d" param.name ref)) op.params
    else [] in
  with_ref renamed_params (names @ !renamed_params) f

(** Converts LAMBDA x : x + 1 type operators.
*)
and convert_lambda (op : Xml.user_defined_op_kind) : Expr.T.expr =
  with_params op.params (fun () ->
  with_renamed_params op (fun () -> Lambda (
    List.map (convert_leibniz_param_node op.node) op.params,
    (* SANY represents a subexpression with arguments, like F!(x, y), as a
       LAMBDA, whose body may refer to LET definitions of F *)
    with_let_definitions op.node (fun () -> convert_expression op.body)
  ) |> attach_props op.node))
  |> fun lambda -> Property.assign lambda Expr.Subst.by_name ()

(** Converts a subexpression, like F!1 or F!:!G where F is a LET. SANY gives
    the expression inside the definition of F, which may refer to the LET
    definitions of F, out of their scope. Put the expression in a LET with
    these definitions, and those they refer to, as TLAPM's parser does.
*)
and with_let_definitions (node : Xml.node) (convert : unit -> Expr.T.expr) : Expr.T.expr =
  let refs = ref [] in
  with_ref out_of_scope_let_refs (Some refs) (fun () ->
  let expr = convert () in
  (* Converting a definition adds the LET definitions it refers to *)
  let rec convert_definitions (converted : (int * Expr.T.defn list) list) =
    match List.find_opt (fun uid -> not (List.mem_assoc uid converted)) !refs with
    | None -> converted
    | Some uid -> convert_definitions ((uid, convert_let_definition node uid) :: converted)
  in
  match convert_definitions [] with
  | [] -> expr
  | definitions ->
    let order (uid, _) = Hashtbl.find let_definitions uid in
    let definitions = List.sort (fun a b -> compare (order a) (order b)) definitions in
    Let (List.concat_map snd definitions, expr) |> attach_props node)

(** Converts a reference to a user-defined operator. SANY gives a
    subexpression like F!:!G, where F is a LET defining G, as a reference to
    G, out of its scope: put it in a LET with the definitions it needs,
    unless it is already part of a subexpression that will be.
*)
and convert_definition_reference_in_scope (node : Xml.node) (uid : int) (convert : unit -> Expr.T.expr) : Expr.T.expr =
  if not (in_subexpression ()) && is_out_of_scope_let_definition uid
  then with_let_definitions node (fun () -> note_definition_reference uid; convert ())
  else (note_definition_reference uid; convert ())

(** Converts a definition of a LET, with the RECURSIVE declaration it needs.
*)
and convert_let_definition (node : Xml.node) (def_ref : int) : Expr.T.defn list =
  match (resolve_ref node def_ref).kind with
  | UserDefinedOpKind op ->
    if !substitution_scope <> None && mentions_enabled op.body then
      todo "Substitution" "instantiated ENABLED, \\cdot, WF or SF" node.location;
    let convert () = convert_user_defined_op_kind ~uid:def_ref op in
    let definition =
      if op.originalOp = def_ref then convert () else
      with_ref instance_copy (Some op.node) (fun () ->
        with_renamed_params op convert) in
    if op.recursive
    then let (hint, shape) = convert_recursive_decl op in
      [Recursive (hint, shape) |> noprops; definition]
    else [definition]
  (* SANY gives LET Q == INSTANCE M as the definitions of M it instantiates,
     like Q!A for a definition A of M, followed by Q without the module or
     the substitutions. The definitions of Q!A and the like are enough: Q
     itself cannot be referred to by an expression, and the statements of the
     theorems and assumptions like Q!T replace their names. *)
  | ModuleInstanceKind instance when instance.module_name = "" -> []
  | TheoremDefNode _ | AssumeDefNode _ -> []
  | ModuleInstanceKind instance -> (
      match instance.name with
      | Some name -> [Instance (noprops name, convert_instance instance) |> noprops]
      | None -> conversion_failure "Anonymous INSTANCE not expected within LET/IN" instance.node.location
    )
  | _ -> todo "LET/IN definition" "" None

(** When a module has been imported using INSTANCE along with one or more
    substitutions, and then an expression referencing an operator or definition
    from that module is used, that reference is given as a subst_in_node by
    SANY. This provides various details on the substitutions necessary in the
    given expression to properly evaluate it. Here, we throw away all of that
    information and let TLAPM re-derive the substitutions later on in the parse
    process.

    Example:

    M == INSTANCE Mod WITH x <- y
    op == M!op

    Here, the expression M!op is given as a subst_in_node. Compare this with
    an INSTANCE import that does not use substitution:

    M == INSTANCE Naturals
    op == M!Nat

    In this case, M!Nat is actually introduced as a new operator named M!Nat
    in the importing module, and directly referenced with the usual uid-based
    resolution mechanism. This might spell trouble for TLAPM as M!Nat is not
    a valid TLA+ identifier name; TODO check whether this causes trouble.
*)
and convert_substitution_in (subst : Xml.subst_in_node) : Expr.T.expr =
  with_substitutions subst (fun () -> convert_expression subst.body)

(** Converts an expression of an instance with substitutions, like the
    subexpression S!Def!1 of S == INSTANCE M WITH c <- 2. SANY gives it as
    written in M, with the substitutions. Give each substituted declaration
    a fresh name, defined in a LET around the expression, so that the
    substitutes cannot be captured by the bound variables of the expression,
    and refer to the definitions of M through the copies the instance made
    of them, like S!Helper, so that TLAPM instantiates them itself.

    Substituting is not sound for ENABLED and \cdot, or WF and SF, which
    involve ENABLED: for these, an instantiated expression is refused.
*)
and with_substitutions (subst : Xml.subst_in_node) (convert : unit -> Expr.T.expr) : Expr.T.expr =
  match subst.substitutions with
  | [] -> convert ()
  | substitutions ->
    if !substitution_scope <> None then
      todo "Substitution" "nested instance with substitutions" subst.node.location;
    if mentions_enabled subst.body then
      todo "Substitution" "instantiated ENABLED, \\cdot, WF or SF" subst.node.location;
    let fresh_name (s : Xml.substitution) =
      match (resolve_ref subst.node s.target_uid).kind with
      | OpDeclNode decl -> Printf.sprintf "%s__inst%d" decl.name s.target_uid
      | _ -> conversion_failure "Substitution of something else than a declaration" subst.node.location
    in
    let fresh_names = List.map (fun (s : Xml.substitution) -> (s.target_uid, fresh_name s)) substitutions in
    (* The substitutes are written at the instance, outside of the scope *)
    let definitions = List.map (fun (s : Xml.substitution) ->
      Operator (noprops (List.assoc s.target_uid fresh_names) |> with_uid s.target_uid,
                convert_expression_or_operator_argument subst.node s.substitute) |> noprops)
      substitutions in
    let scope = {
      instance_location = subst.node.location;
      instantiated = resolve_module_node subst.node subst.instance_to_mule_ref;
      fresh_names;
      changed = changed_by substitutions;
      outer_let_refs = !out_of_scope_let_refs } in
    (* The LET definitions that the expression refers to are instantiated too *)
    let body = with_ref substitution_scope (Some scope) (fun () ->
      with_let_definitions subst.node convert) in
    Let (definitions, body) |> attach_props subst.node

(** Whether ENABLED, \cdot, WF or SF appear in the given expression, outside
    of the definitions it refers to.
*)
and mentions_enabled (expr : Xml.expression) : bool =
  exists_subexpression (fun expr -> match expr with
    | OpApplNode apply ->
      (match (resolve_ref apply.node apply.operator).kind with
       | BuiltInKind {operator = ENABLED | ActionComposition | WeakFairness | StrongFairness; _} -> true
       | _ -> false)
    | LabelNode {body = AssumeProveLike _; _} -> true
    | _ -> false) expr

(** Whether the predicate holds of the given expression or a part of it,
    outside of the definitions it refers to.
*)
and exists_subexpression (p : Xml.expression -> bool) (expr : Xml.expression) : bool =
  exists_in_statement p (Expression expr)

(** Same as [exists_subexpression], for what can be an ASSUME/PROVE. *)
and exists_in_statement (p : Xml.expression -> bool) (body : Xml.expr_or_assume_prove) : bool =
  let rec statement (body : Xml.expr_or_assume_prove) = match body with
    | Expression expr -> expression expr
    | AssumeProveLike ap -> assume_prove ap
  and assume_prove (ap : Xml.assume_prove_like) = match ap with
    | AssumeProveNode {assumptions; prove; _} ->
      List.exists (fun (assumption : Xml.assumption_kind) -> match assumption with
        | Expression expr -> expression expr
        | AssumeProveLike ap -> assume_prove ap
        | NewSymbol {domain; _} -> Option.fold ~none:false ~some:expression domain) assumptions
      || expression prove
    | AssumeProveSubstitution {body; _} -> statement body
  and expression (expr : Xml.expression) = p expr || match expr with
    | OpApplNode apply ->
      (match (resolve_ref apply.node apply.operator).kind with
       | UserDefinedOpKind op when op.name = "LAMBDA" -> expression op.body
       | _ -> false)
      || List.exists operand apply.operands
      || List.exists symbol apply.bound_symbols
    | LetInNode let_in ->
      expression let_in.body
      || List.exists (fun uid -> match (resolve_ref let_in.node uid).kind with
          | UserDefinedOpKind op -> expression op.body
          | _ -> false) let_in.def_refs
    | LabelNode {body; _} -> statement body
    | SubstInNode subst -> expression subst.body
    | AtNode _ | DecimalNode _ | NumeralNode _ | StringNode _
    | TheoremDefRef _ | AssumeDefRef _ -> false
  and operand (arg : Xml.expr_or_op_arg) = match arg with
    | Expression expr -> expression expr
    | OpArg uid -> (match (resolve_ref Xml.{location = None; level = None} uid).kind with
        | UserDefinedOpKind op when op.name = "LAMBDA" -> expression op.body
        | _ -> false)
  and symbol (s : Xml.symbol) = match s with
    | Bound b -> expression b.expression
    | Unbound _ -> false
  in statement body

(** Whether what has the given UID is declared or defined by a unit of the
    current module or of those it is nested in. A part of a definition written
    elsewhere can mention what only a later INSTANCE adds here: this is not
    visible yet.
*)
and is_visible (uid : int) : bool =
  List.exists (fun s ->
    Hashtbl.mem s.visible uid && not (is_moved () && is_added_later s.mule uid)) !module_scopes

(** Whether the definition is only added to the module by an INSTANCE without
    name that comes after the unit being converted. *)
and is_added_later (mule : Xml.module_node) (uid : int) : bool =
  let adds (m : Xml.module_node option) = Option.fold ~none:false ~some:(has_unit uid) m in
  let instances = List.filter_map (fun (unit : Xml.unit_kind) ->
    match unit with
    | Instance instance -> Some instance
    | Ref uid ->
      (match Coll.Im.find_opt uid !entries with
       | Some (ModuleInstanceKind instance) -> Some instance
       | _ -> None)
    | UseOrHide _ -> None) mule.units
    |> List.filter (fun (i : Xml.instance_node) -> i.name = None && adds (module_named mule i.module_name)) in
  instances <> []
  && List.for_all (fun (i : Xml.instance_node) -> is_later i.node.location) instances
  && not (List.exists (fun name -> adds (extended_module mule name)) mule.extends)

(** Whether the definition, theorem or declaration can depend on what the
    instance whose expression is being converted substitutes.
*)
and depends_on_substitution (uid : int) : bool =
  match !substitution_scope with
  | None | Some {changed = []; _} -> false
  | Some {changed; _} ->
    let visited = Hashtbl.create 16 in
    let rec depends uid =
      not (Hashtbl.mem visited uid) && begin
        Hashtbl.add visited uid ();
        match Coll.Im.find uid !entries with
        | OpDeclNode _ -> List.mem uid changed
        | UserDefinedOpKind {body; _}
        | TheoremDefNode {body = Expression body; _}
        | AssumeDefNode {body = Expression body; _} -> exists_subexpression mentions body
        | FormalParamNode _ | BuiltInKind _ -> false
        | _ -> true
      end
    and operand (arg : Xml.expr_or_op_arg) = match arg with
      | OpArg uid -> depends uid
      | Expression expr -> exists_subexpression mentions expr
    and mentions (expr : Xml.expression) = match expr with
      | OpApplNode {operator; operands; _} ->
        depends operator || List.exists (function Xml.OpArg uid -> depends uid | _ -> false) operands
      | SubstInNode {substitutions; _} ->
        List.exists (fun (s : Xml.substitution) -> operand s.substitute) substitutions
      | LabelNode {body = AssumeProveLike _; _} | TheoremDefRef _ | AssumeDefRef _ -> true
      | _ -> false in
    depends uid

(** Fails if the name does not mean, in the current module, what has this UID,
    or what the INSTANCE with this location adds: a submodule can extend a
    module that defines a name of the enclosing module again.
*)
and check_not_hidden (node : Xml.node) (name : string) (uid : int) (location : Xml.location option) : unit =
  if not (is_meaning name uid location) then
    conversion_failure ("Another meaning of " ^ name ^ " hides the one needed here") node.location

and is_meaning (name : string) (uid : int) (location : Xml.location option) : bool =
  let rec is_meaning = function
    | [] -> false
    | s :: outer ->
      match Hashtbl.find_all s.names name with
      | _ :: _ as uids -> List.for_all ((=) uid) uids
      | [] ->
        match List.filter (fun fact -> fact_name fact = name) (Lazy.force s.facts) with
        | [] -> is_meaning outer
        | facts -> List.for_all (fun fact -> match fact.path with
            | instance :: _ -> instance.node.location = location
            | [] -> false) facts in
  is_meaning !module_scopes

(** Fails if the name of the declaration does not mean this declaration here.
    If two modules that a module extends declare the same name, these are two
    declarations, and the name stands for the first one.
*)
and check_declaration (node : Xml.node) (uid : int) (decl : Xml.op_decl_node) : unit =
  if is_visible uid then begin
    if is_moved () then check_not_hidden node decl.name uid None
  end
  else if List.exists (fun s -> has_unit uid s.mule) !module_scopes then
    check_not_hidden node decl.name uid None
  else
    conversion_failure ("The declaration of " ^ decl.name ^ " is not visible here") node.location

(** The name to refer to a declaration by: a fresh one if it is substituted by
    the instance whose expression is being converted. If the module of the
    instance has two declarations with this name, SANY substitutes only the
    first one: this is an error, as in `Module.Elab`.
*)
and substituted_name (node : Xml.node) (uid : int) (decl : Xml.op_decl_node) : string =
  let is_substituted fresh_names = List.exists (fun (target, _) ->
    (resolve_op_decl_node node target).name = decl.name) fresh_names in
  match !substitution_scope with
  | Some {fresh_names; _} when List.mem_assoc uid fresh_names ->
    List.assoc uid fresh_names
  | Some {fresh_names; instantiated; _}
    when is_substituted fresh_names && has_unit uid instantiated ->
    conversion_failure ("The module " ^ instantiated.name ^ " extends two modules that declare "
      ^ decl.name ^ ", and an instance would replace only one of them") node.location
  | _ ->
    (match decl.kind with
     | Constant | Variable -> check_declaration node uid decl
     | _ -> ());
    decl.name

(** A parameter of an instance, as the argument of what the instance defines. *)
and instance_argument (node : Xml.node) (uid : int) : Expr.T.expr =
  let param = resolve_formal_param_node node uid in
  Opaque (param_name uid param) |> attach_props node |> with_uid uid

(** How to refer to a definition: by a name, with its UID and the arguments it
    needs first, or by its body, if it has no name here. SANY gives an
    expression of an instance, like the subexpression I(x)!Def!1 of
    I(a) == INSTANCE M WITH c <- a, with references to the definitions of M. If
    such a definition is not visible in the current module, or if it can depend
    on what the instance substitutes, the name is that of the copy that the
    instance made of it, like I(x)!Helper for Helper. The parameters of the
    instance are then those of the LAMBDA that contains the expression.
*)
and instantiated_name (node : Xml.node) (uid : int) (op : Xml.user_defined_op_kind) : reference =
  let is_let = Hashtbl.mem let_definitions in
  (* Whether its name means this definition here *)
  let has_name uid name =
    not (is_moved () && is_visible uid) || is_meaning name uid None in
  if !module_scopes = [] || op.name = "LAMBDA" || is_let uid then Named (op.name, uid, [])
  else if not (is_instantiated uid) && has_name uid op.name then Named (op.name, uid, [])
  else
    let depends = depends_on_substitution uid in
    let candidate copy_uid =
      let copy = resolve_user_defined_op_kind node copy_uid in
      let same_instance = (not depends && copy.body = op.body)
        || match !substitution_scope, copy.body with
        | Some {instance_location; _}, SubstInNode subst ->
          subst.node.location = instance_location && subst.body = op.body
        | _ -> false in
      let params = List.map (fun ({ref} : Xml.leibniz_param) -> ref) copy.params in
      let instance_params = List.filteri
        (fun i _ -> i < List.length params - List.length op.params) params in
      let is_here = if is_let copy_uid
        then List.mem copy_uid !let_scope || in_subexpression ()
        else is_in_scope copy_uid && has_name copy_uid copy.name
             (* An instance that is written later is not known yet *)
             && not (is_later copy.node.location) in
      if same_instance && is_here
         && List.for_all (fun p -> List.mem p !params_in_scope) instance_params
      then
        let is_near = match !instance_copy with
          | Some instance -> copy.node.location = instance.location
          | None -> not (is_let copy_uid) || List.mem copy_uid !let_scope in
        Some ((not is_near, - List.length instance_params, String.length copy.name),
              (copy_uid, copy.name, instance_params))
      else None in
    (* Several instances can have the same definition: take that of the LAMBDA,
       and I!Def rather than I!J!Def, and the first one if these are the same *)
    let copies = Hashtbl.find_all copies op.originalOp in
    match List.sort compare (List.filter_map candidate (op.originalOp :: copies)) with
    | (_, (uid, name, params)) :: _ ->
      let args = List.map (instance_argument node) params in
      if is_let uid then begin
        (* The copy is written outside of the substitution *)
        let refs = match !substitution_scope with
          | Some {outer_let_refs; _} -> outer_let_refs
          | None -> !out_of_scope_let_refs in
        if refs = None && is_out_of_scope_let_definition uid then
          conversion_failure ("Definition " ^ name ^ " is not visible here") node.location;
        with_ref out_of_scope_let_refs refs (fun () -> note_definition_reference uid)
      end;
      Named (name, uid, args)
    | [] ->
      let is_standard = Coll.Sm.mem
        (resolve_module_node node op.originalModule).name Module.Standard.initctx in
      if op.recursive || is_standard then
        conversion_failure ("Definition " ^ op.name ^ " is not visible here") node.location;
      if !substitution_scope <> None && mentions_enabled op.body then
        todo "Substitution" "instantiated ENABLED, \\cdot, WF or SF" node.location;
      Expanded

(** Whether what is given is a definition of a proof, or of a module that
    contains the current one. *)
and is_in_scope (uid : int) : bool =
  is_visible uid || Hashtbl.mem proof_definitions uid

(** Whether a reference to this definition of a module means the one that an
    instance adds. *)
and is_instantiated (uid : int) : bool =
  not (is_in_scope uid) || depends_on_substitution uid

(** Whether ENABLED, \cdot, WF or SF appear in the given definition, or in those
    it refers to. *)
and reaches_enabled (uid : int) : bool =
  let visited = Hashtbl.create 16 in
  let rec reaches uid =
    not (Hashtbl.mem visited uid) && begin
      Hashtbl.add visited uid ();
      match Coll.Im.find uid !entries with
      | UserDefinedOpKind {body; _}
      | TheoremDefNode {body = Expression body; _}
      | AssumeDefNode {body = Expression body; _} ->
        mentions_enabled body || exists_reference reaches body
      | OpDeclNode _ | FormalParamNode _ | BuiltInKind _ -> false
      | _ -> true
    end in
  reaches uid

(** Whether the predicate holds of an operator, definition or theorem that the
    expression mentions. *)
and exists_reference (p : int -> bool) (expr : Xml.expression) : bool =
  let operand (arg : Xml.expr_or_op_arg) = match arg with
    | OpArg uid -> p uid
    | Expression _ -> false in
  exists_subexpression (function
    | OpApplNode {operator; operands; _} -> p operator || List.exists operand operands
    | SubstInNode {substitutions; _} ->
      List.exists (fun (s : Xml.substitution) -> match s.substitute with
        | OpArg uid -> p uid
        | Expression expr -> exists_reference p expr) substitutions
    | _ -> false) expr

(** Refuses a call in an expression of an instance like En(v), written I!En(e)
    here if the instance I substitutes e for v, if En contains ENABLED or
    \cdot. The instance of ENABLED (v' # x') is ENABLED (v_1 # x'), so that
    I!En(e) is ENABLED (v_1 # e'). But En(v) is ENABLED (v' # v'), and its
    instance is ENABLED (v_1 # v_1). The two are the same if the argument is
    constant. An operator that is an argument is refused in any case, because
    nothing is known about what it is applied to.
*)
and check_call (node : Xml.node) (uid : int) (op : Xml.user_defined_op_kind) (operands : Xml.expr_or_op_arg list) : unit =
  if is_moved () && operands <> [] then begin
    let visited = Hashtbl.create 16 in
    let rec is_concerned uid =
      not (Hashtbl.mem visited uid) && begin
        Hashtbl.add visited uid ();
        match Coll.Im.find uid !entries with
        | UserDefinedOpKind {name; body; _}
          when name = "LAMBDA" || Hashtbl.mem let_definitions uid ->
          exists_reference is_concerned body
        | UserDefinedOpKind op -> is_instantiated uid && reaches_enabled uid
        | _ -> false
      end in
    let is_constant (expr : Xml.expression) = match expr with
      | OpApplNode {node; _} | LetInNode {node; _} | LabelNode {node; _} -> node.level = Some 0
      | SubstInNode _ | AtNode _ | TheoremDefRef _ | AssumeDefRef _ -> false
      | DecimalNode _ | NumeralNode _ | StringNode _ -> true in
    let is_refused (arg : Xml.expr_or_op_arg) = match arg with
      | OpArg uid -> is_concerned uid
      | Expression expr -> not (is_constant expr) && is_concerned uid in
    if List.exists is_refused operands then
      todo "Substitution"
        ("a part of a definition of an instance with a call of " ^ op.name ^
         ", because ENABLED, \\cdot, WF or SF are applied to its arguments")
        node.location
  end

(** Adds the definitions of a LET to [let_definitions], in an order where each
    one comes after those it refers to. SANY gives the copies that an instance
    makes, like J!Def, in no particular order, but the UIDs of the originals
    follow the order of their module.
*)
and note_let_definitions (node : Xml.node) (def_refs : int list) : int list =
  let original uid = match (resolve_ref node uid).kind with
    | UserDefinedOpKind op when op.originalOp <> uid -> Some op.originalOp
    | _ -> None in
  let location uid = match (resolve_ref node uid).kind with
    | UserDefinedOpKind {node; _} | TheoremDefNode {node; _} | AssumeDefNode {node; _}
    | ModuleInstanceKind {node; _} -> node.location
    | _ -> None in
  (* Those of one instance are next to each other, with its theorems and
     assumptions, of which the place does not matter *)
  let rec insert uid = function
    | next :: rest when original uid <> None && location next = location uid
                        && original next < original uid ->
      next :: insert uid rest
    | rest -> uid :: rest in
  let def_refs = List.fold_right insert def_refs [] in
  List.iter (fun uid ->
    if not (Hashtbl.mem let_definitions uid) then
      Hashtbl.add let_definitions uid (Hashtbl.length let_definitions)) def_refs;
  def_refs

(** Notes the definitions of the LETs and of the proof of a definition,
    assumption, theorem or proof step. *)
and note_local_definitions (uid : int) : unit =
  let note_lets body =
    ignore (exists_in_statement (function
      | LetInNode {node; def_refs; _} -> ignore (note_let_definitions node def_refs); false
      | _ -> false) body) in
  match Coll.Im.find_opt uid !entries with
  | Some (UserDefinedOpKind {body; _} | AssumeNode {body; _}) -> note_lets (Expression body)
  | Some (TheoremNode {body; proof; _}) ->
    note_lets body;
    (match proof with
     | Some (Steps {steps; _}) ->
       List.iter (function
         | Xml.TheoremNodeRef uid -> note_local_definitions uid
         | DefStep {def_refs; _} ->
           List.iter (fun uid ->
             Hashtbl.replace proof_definitions uid ();
             note_local_definitions uid) def_refs
         | UseOrHide _ | InstanceNode _ | TheoremNode -> ()) steps
     | _ -> ())
  | _ -> ()

(** Converts LET/IN definition sets, consisting of one or more definitions
    followed by a body expression in which the definitions are available.
*)
and convert_let_in_node ({node; def_refs; body} : Xml.let_in_node) : Expr.T.expr =
  let def_refs = note_let_definitions node def_refs in
  with_ref let_scope (def_refs @ !let_scope) (fun () ->
    Let (List.concat_map (convert_let_definition node) def_refs, convert_expression body) |> attach_props node)

(** Converts user-defined operators defined within LET/IN expressions.
*)
and convert_user_defined_op_kind ?(uid : int option) (op : Xml.user_defined_op_kind) : Expr.T.defn =
  let defined = match recursive_function op with
    | Some (apply, name) when (resolve_formal_param_node op.node name).name = op.name -> Some apply
    | _ -> None in
  let body = with_params op.params (fun () ->
    with_ref defined_function defined (fun () -> convert_expression op.body)) in
  (* TLAPS represents op(x) == expr as op == LAMBDA x : expr *)
  let expr = match op.params with
  | [] -> body
  | params ->
    Lambda (List.map (convert_leibniz_param_node op.node) params, body)
    |> attach_props op.node
  in
  let name = attach_props op.node (tlapm_name op.name) in
  let name = match uid with None -> name | Some uid -> with_uid uid name in
  match leading_pragma op.precomments with
  | None -> Operator (name, expr) |> attach_props op.node
  | Some pragma -> Bpragma (name, expr, convert_backend_pragma op.node pragma) |> attach_props op.node

(** The backend pragma of a definition, written in line comments right
    before it, like
      \* (*{ by (prover:"smt3") }*)
      SMT == TRUE (*{ by (prover:"smt3") }*)
    TLAPM's parser reads the pragma after the body, which SANY doesn't
    export, and rejects a pragma before the definition unless it is in a
    comment. A pragma after the body of the previous definition is among the
    comments SANY exports before this one, which is why only line comments
    are considered. A pragma may span several line comments.
*)
and leading_pragma (precomments : string option) : string option =
  let line_comment line =
    let line = String.trim line in
    if String.starts_with ~prefix:"\\*" line
    then Some (String.sub line 2 (String.length line - 2))
    else None
  in
  (* The line comments ending the comments before the definition, which
     SANY joins with newlines *)
  let rec trailing_line_comments acc = function
    | line :: lines -> (
        match line_comment line with
        | Some text -> trailing_line_comments (text :: acc) lines
        | None -> acc)
    | [] -> acc
  in
  let rec from_last_pragma_start = function
    | [] -> None
    | text :: rest as texts -> (
        match from_last_pragma_start rest with
        | Some _ as pragma -> pragma
        | None when String.starts_with ~prefix:"(*{" (String.trim text) -> Some texts
        | None -> None)
  in
  match precomments with
  | None -> None
  | Some precomments ->
    let texts = trailing_line_comments [] (List.rev (String.split_on_char '\n' precomments)) in
    match from_last_pragma_start texts with
    | Some texts ->
      let pragma = String.trim (String.concat "\n" texts) in
      if String.ends_with ~suffix:"}*)" pragma then Some pragma else None
    | None -> None

(** Parses a backend pragma like (*{ by (prover:"smt3") }*) with TLAPM's
    parser.
*)
and convert_backend_pragma (node : Xml.node) (pragma : string) : (hint * backend_args) list list =
  (* TLAPM's lexer rejects tabs *)
  let text = String.map (fun c -> if c = '\t' then ' ' else c) pragma in
  let (flex, _) = Alexer.lex_string text in
  match Tla_parser.P.run (Tla_parser.P.use Expr.Parser.read_new_method) ~init:Tla_parser.init ~source:flex with
  | Some args -> args
  | None -> conversion_failure ("Invalid backend pragma " ^ pragma) node.location

(** Builds the (hint, shape) pair RECURSIVE declarations are made of, from
    the same name/arity fields a non-recursive definition would use.
*)
and convert_recursive_decl (xml : Xml.user_defined_op_kind) : hint * Expr.T.shape =
  attach_props xml.node (tlapm_name xml.name),
  match xml.arity with | 0 -> Shape_expr | n -> Shape_op n

(** Converts user-defined operators defined in a module top-level. If operator
    was defined in a different module, returns the empty list.

    The RECURSIVE declarations of recursive operators are normally emitted
    by convert_module_node, grouped by recursiveSection. If that information
    is missing (e.g. with an older tla2tools.jar), each recursive operator
    gets its own singleton Recursives modunit, immediately preceding its
    definition.
*)
and convert_unit_user_defined_op_kind (xml: Xml.user_defined_op_kind) (enclosing_module : Xml.module_node) : Module.T.modunit list =
  (* Skip operators inlined into this module by EXTENDS or INSTANCE *)
  if not (is_defined_in enclosing_module xml) then [] else
  if List.length (split_name xml.name) > 1 then [] else
  let definition = Definition (
      convert_user_defined_op_kind xml,
      User,
      Hidden, (* If Visible, will be auto-included in all BY proofs *)
      if xml.local then Local else Export
    ) |> attach_props xml.node
  in if xml.recursive && xml.recursive_section = None
  (* No recursiveSection info (e.g. an older tla2tools.jar): fall back to a
     singleton Recursives unit, losing any joint-declaration grouping.
     Normally grouped by recursive_section instead; see convert_module_node. *)
  then [Recursives [convert_recursive_decl xml] |> attach_props xml.node; definition]
  else [definition]

(** This type is redundant with the below TheoremNode type and its conversion
    does not need to be handled. Probably the SANY XML exporter should be
    refactored to combine these two types. The only difference is that this
    type contains the name of the theorem, like in THEOREM thm == expr, while
    the other does not.
*)
and convert_theorem_def_node (theorem_def_node : Xml.theorem_def_node) : Module.T.modunit =
  todo "TheoremDefNode" "" theorem_def_node.node.location

(** Converts theorem nodes. Oddly, SANY has two different theorem node types
    containing identical information except TheoremDefNode contains the name
    and TheoremNode does not. TLAPM's theorem node construction has some
    oddities in the form of additional metadata. The proof is stored twice,
    as one copy is rewritten during proof elaboration while the other remains
    unchanged for error message purposes. Returns None for theorems inlined
    into this module by EXTENDS or INSTANCE.
*)
and convert_theorem_node (uid : int) (previous_proof_level : int) (thm : Xml.theorem_node) (enclosing_module : Xml.module_node) : Module.T.modunit option =
  (* Skip theorems inlined by EXTENDS or INSTANCE; TODO add originalModule field on SANY side *)
  if not (is_own_unit enclosing_module thm.node) then None else
  let proof = convert_proof ~after_theorem:true thm.node uid previous_proof_level thm.proof in
  Theorem (
    Option.map (fun uid -> let def = resolve_theorem_def_node thm.node uid in attach_props def.node def.name) thm.definition,
    convert_sequent thm.body,
    0 (* The purpose of this integer parameter is unknown. *),
    proof,
    proof,
    empty_summary
  ) |> attach_props thm.node |> Option.some

(** Converts ASSUME/PROVE constructs; this method de-duplicates some logic
    and is called both from the theorem sequent conversion method and also
    the label conversion method.
*)
and convert_assume_prove (ap : Xml.assume_prove_node) : sequent =
  if ap.boxed then todo "ASSUME/PROVE" "the form []ASSUME ... []PROVE ..." ap.node.location;
  let convert_hypothesis (hypothesis : Xml.assumption_kind) : Expr.T.hyp =
    match hypothesis with
    | Expression (LabelNode ({parameters = []; _} as label)) ->
      Fact (convert_label ~in_assumption:true label, Visible, NotSet) |> attach_props ap.node
    | Expression expr -> Fact (convert_expression expr, Visible, NotSet) |> attach_props ap.node
    | NewSymbol ns ->
      let symbol = resolve_op_decl_node ns.node ns.symbol_ref in
      (* As TLAPM's parser does, a NEW VARIABLE is a variable, not a constant
         of state level *)
      if symbol.kind = NewVariable then Flex (attach_props ns.node symbol.name |> with_uid ns.symbol_ref) |> attach_props ns.node else
      let arity = match symbol.arity with | 0 -> Shape_expr | n -> Shape_op n in
      let kind = match symbol.kind with
        | NewConstant -> Constant
        | NewVariable -> State
        | NewState -> State
        | NewAction -> Action
        | NewTemporal -> Temporal
        | _ -> conversion_failure "Invalid symbol kind in NEW" ns.node.location
      in let domain = match ns.domain with
      | Some domain -> Bounded (convert_expression domain, Visible)
      | None -> Unbounded
      in Fresh (noprops (tlapm_name symbol.name) |> with_uid ns.symbol_ref, arity, kind, domain)
      |> attach_props ns.node
    | AssumeProveLike AssumeProveNode apl ->
      Fact (Sequent (convert_assume_prove apl) |> attach_props apl.node, Visible, NotSet) |> attach_props apl.node
    | AssumeProveLike AssumeProveSubstitution apl -> todo "ASSUME/PROVE" "nested ASSUME/PROVE with substitution" apl.node.location
  in {
    context = List.map convert_hypothesis ap.assumptions |> Deque.of_list;
    active = convert_expression ap.prove;
  }

(** Sequents are theorem bodies, which are either simple expressions or
    ASSUME/PROVE constructs.
    TODO: handle ASSUME/PROVE substitution case (uncertain what this is).
*)
and convert_sequent (seq : Xml.expr_or_assume_prove) : sequent =
  match seq with
  | Expression expr -> {context = Deque.empty; active = convert_expression expr}
  | AssumeProveLike AssumeProveNode ap -> convert_assume_prove ap
  | AssumeProveLike AssumeProveSubstitution aps -> todo "Sequent" "ASSUME/PROVE with substitution" aps.node.location

(** Converts lbl(a, b, c) :: expr and lbl(a, b, c) :: ASSUME ... PROVE. TLAPM
    treats labels as parentheses subtypes.
    TODO: Determine whether labels should be able to handle operators here.
*)
and convert_label ?(in_assumption = false) (label : Xml.label_node) : Expr.T.expr = (
  let mk_arg (uid : int) : hint =
    let param = resolve_formal_param_node label.node uid in
    match param.arity with
    | 0 -> attach_props param.node (param_name uid param) |> with_uid uid
    | _ -> conversion_failure "TLAPM cannot handle operators as label arguments" param.node.location
  in let parameters = List.map mk_arg label.parameters in
  (* TLAPM's parser makes labels of assumptions indexed labels *)
  let lbl = (if in_assumption then Xlabel (label.name, []) else Nlabel (label.name, parameters))
    |> attach_props label.node in
  match label.body with
  | Expression expr -> Parens (convert_expression expr, lbl)
  | AssumeProveLike AssumeProveNode ap -> Parens (Sequent (convert_assume_prove ap) |> attach_props ap.node, lbl)
  | AssumeProveLike AssumeProveSubstitution aps -> todo "Label" "ASSUME/PROVE with substitution" aps.node.location
) |> attach_props label.node

(** Converts a proof, which can either be OMITTED, OBVIOUS, BY, or a series
    of individual proof steps culminated in a QED step. We need to attach a
    proof name to each proof step type, which in most of them is fairly
    meaningless but is required by subsequent TLAPM processing. Thus we just
    attach the incremented previous proof level and the reference UID.
*)
and convert_proof ?(after_theorem = false) (enclosing_thm : Xml.node) (uid : int) (previous_proof_level : int) (proof : Xml.proof_node_group option) : Proof.T.proof =
  let proof_name = Unnamed (previous_proof_level + 1, uid) in
  (* Like TLAPM, locate a missing proof of a theorem right after it, and the
     others without the PROOF keyword SANY includes. *)
  let locate_at_end (node : Xml.node) (keyword : string) (value : 'a) : 'a wrapped =
    match node.location with
    | None -> noprops value
    | Some loc ->
      let loc = convert_location loc in
      match keyword, loc.stop with
      | "", _ -> Util.locate value (Loc.right_of loc)
      | _, Actual stop ->
        Util.locate value {loc with start = Actual {stop with col = stop.col - String.length keyword}}
      | _, Dummy -> Util.locate value loc
  in
  match proof with
  | None when after_theorem -> Omitted Implicit |> locate_at_end enclosing_thm "" |> attach_proof_step_name proof_name
  | None -> Omitted Implicit |> attach_props enclosing_thm |> attach_proof_step_name proof_name
  | Some Omitted node -> Omitted Explicit |> locate_at_end node "OMITTED" |> attach_proof_step_name proof_name
  | Some Obvious node -> Obvious |> locate_at_end node "OBVIOUS" |> attach_proof_step_name proof_name
  | Some By proof -> convert_by_proof proof |> attach_proof_step_name proof_name
  | Some Steps proof -> convert_proof_steps uid proof

(** Converts proofs of the form BY x, y, z DEF a, b, c. This is another place
    where information is lost, as the facts and definitions are converted to
    strings that will need to be resolved to De Bruijn indices later on.
*)
and convert_by_proof ({node; facts; defs; only} : Xml.by_proof_node) : Proof.T.proof =
  By ({
    facts = List.map convert_expression facts;
    defs = List.map (resolve_def node) defs;
  },
  only
) |> attach_props node

(** Extracts the proof step name from a string like <1>abc. This is done by
    taking the substring between the > and either the end of the string or
    the first '.' character. Probably this information should be exposed by
    SANY.
*)
and convert_proof_step_name (node : Xml.node) (uid : int) (proof_level : int) (theorem_def_ref : int option) : stepno =
  match theorem_def_ref with
  | Some uid ->
    let proof_name = (resolve_theorem_def_node node uid).name in
    let name_start = (String.index proof_name '>') + 1 in
    let name_end = match String.index_opt proof_name '.' with | Some n -> n | None -> String.length proof_name in
    let name_len = name_end - name_start in
    let name = String.sub proof_name name_start name_len in
    Named (proof_level, name, false)
  | None -> Unnamed (proof_level, uid)

(** One possible proof form is a series of steps, culminating in a QED step.
    This method converts that structure.
*)
and convert_proof_steps (uid : int) ({node; proof_level; steps} : Xml.steps_proof_node) : Proof.T.proof =
  let convert_qed_step (qed_proof_step : Xml.proof_step_group) : Proof.T.qed_step =
    match qed_proof_step with
    | TheoremNodeRef uid ->
      let thm = resolve_theorem_node node uid in
      let step_name = convert_proof_step_name node uid proof_level thm.definition in
      let qed = Qed (convert_proof thm.node uid (step_number step_name) thm.proof) |> attach_props thm.node
      |> attach_proof_step_name step_name in
      (* Like TLAPM, note where the QED step is up to the QED keyword *)
      (match thm.node.location, thm.body with
       | Some loc, Expression (OpApplNode {node = {location = Some qed_loc; _}; _}) ->
         Property.assign qed Proof.Parser.qed_loc_prop
           (merge_locations (Loc.left_of (convert_location loc)) (convert_location qed_loc))
       | _ -> qed)
    | _ -> conversion_failure "QED step must be a theorem node" node.location
  in let steps, qed = split_last_ls node steps in
  let steps = List.map (convert_proof_step node proof_level) steps in
  let qed = convert_qed_step qed in
  (* Like TLAPM, locate the steps without the PROOF keyword SANY includes *)
  let loc = List.fold_left (fun loc step -> match loc, Util.query_locus step with
      | Some l, Some s -> Some (merge_locations l s)
      | _ -> None) (Util.query_locus qed) steps in
  let proof = Steps (steps, qed) in
  (match loc with
   | Some loc -> Util.locate proof loc
   | None -> attach_props node proof)
  |> attach_proof_step_name (Unnamed (proof_level, uid))

(** Converts a specific proof step into the Proof.T.step variant expected by
    TLAPM. While TLAPM has thirteen proof variants as of this writing, SANY
    bundles everything into only five: DefStepNode (where the user introduces
    new operator definitions into scope), UseOrHideNode, InstanceNode (removed
    from TLA+; see https://github.com/tlaplus/rfcs/issues/18), TheoremNodeRef,
    and TheoremNode. In keeping with the odd duplication of purpose between
    TheoremDefNode and TheoremNode, the TheoremNode type is not believed to be
    used. TheoremNodeRef is the real workhorse proof step type, as it is used
    for all proof step types that can have sub-proofs. The specific proof step
    subtype is identified by a special built-in operator as the theorem body.
*)
and convert_proof_step (node : Xml.node) (proof_level : int) (step : Xml.proof_step_group) : Proof.T.step =
  match step with
  | InstanceNode {node} -> raise (Unsupported_language_feature (Option.map convert_location node.location, InstanceProofStep))
  | TheoremNode -> todo "TheoremNode proof step" "" None
  | DefStep {node; def_refs} ->
    convert_definition_proof_step node def_refs |> attach_proof_step_name (Unnamed (proof_level, 0))
  | UseOrHide use_or_hide ->
    (if use_or_hide.hide
     then Hide (convert_usable use_or_hide)
     else Use (convert_usable use_or_hide, use_or_hide.only))
    |> attach_props use_or_hide.node |> attach_proof_step_name (Unnamed (proof_level, 0))
  | TheoremNodeRef uid ->
    let thm = resolve_theorem_node node uid in
    let step_name = convert_proof_step_name thm.node uid proof_level thm.definition in
    let proof = convert_proof thm.node uid (step_number step_name) thm.proof in
    let step = match thm.body with
    | Expression OpApplNode ({operator} as apply) when is_builtin_op node operator CaseProofStep ->
      convert_case_proof_step apply proof
    | Expression OpApplNode ({operator} as apply) when is_builtin_op node operator PickProofStep ->
      convert_pick_proof_step apply proof
    | Expression OpApplNode ({operator} as apply) when is_builtin_op node operator TakeProofStep ->
      convert_take_proof_step apply
    | Expression OpApplNode ({operator} as apply) when is_builtin_op node operator HaveProofStep ->
      convert_have_proof_step apply
    | Expression OpApplNode ({operator} as apply) when is_builtin_op node operator WitnessProofStep ->
      convert_witness_proof_step apply
    | Expression OpApplNode ({operator} as apply) when is_builtin_op node operator SufficesProofStep ->
      convert_suffices_proof_step apply proof
    (* SUFFICES ASSUME ... PROVE ... is encoded as an assume/prove body with
       a theorem-level "suffices" flag rather than a $Suffices operator. *)
    | _ when thm.suffices -> Suffices (convert_sequent thm.body, proof)
    | _ -> Assert (convert_sequent thm.body, proof)
    in step |> attach_props thm.node |> attach_proof_step_name step_name

(** Converts DEFINE proof steps, like
      DEFINE
        P(x) == x
        Q(y) == y
        M(z) == INSTANCE Naturals
*)
and convert_definition_proof_step (node : Xml.node) (def_refs : int list) : Proof.T.step =
  let mk_def (uid : int) : Expr.T.defn =
    match (resolve_ref node uid).kind with
    | UserDefinedOpKind op -> convert_user_defined_op_kind ~uid op
    (* SANY gives neither the module nor the substitutions. *)
    | ModuleInstanceKind m when m.module_name = "" ->
      conversion_failure "INSTANCE in a DEFINE proof step is not supported with the SANY parser" node.location
    | ModuleInstanceKind m -> (
      match m.name with
      | Some name -> Instance (noprops name, convert_instance m) |> attach_props m.node
      | None -> conversion_failure "Unnamed module instance in DEFINE proof step" m.node.location
    )
    | _ -> conversion_failure "Invalid reference type in DEFINE proof step" node.location
  in Define (List.map mk_def def_refs) |> attach_props node

(** Converts CASE proof steps, like: <2>7. CASE UNCHANGED vars
*)
and convert_case_proof_step (apply : Xml.op_appl_node) (proof : Proof.T.proof) : Proof.T.step_ =
  match apply.bound_symbols, apply.operands with
  | [], [Expression expr] -> Pcase (convert_expression expr, proof)
  | _ -> conversion_failure "Invalid operands to CASE proof step" apply.node.location

(** Converts PICK proofs steps, like PICK a, b, c : P
*)
and convert_pick_proof_step (apply : Xml.op_appl_node) (proof : Proof.T.proof) : Proof.T.step_ =
  match apply.bound_symbols, apply.operands with
  | _ :: _, [Expression body] -> (
      match convert_bound_or_unbound_symbols apply.node apply.bound_symbols with
      | Tuply tuply_bounds -> PickTuply (tuply_bounds, convert_expression body, proof)
      | NonTuply bounds -> Pick (bounds, convert_expression body, proof)
    )
  | _ -> conversion_failure "Invalid number of bounds or operands to PICK proof step" apply.node.location

(** Converts TAKE a, b, c, d or TAKE a, b \in S, c \in P, <<d, e>> \in Q
    proof step type.
*)
and convert_take_proof_step (apply : Xml.op_appl_node) : Proof.T.step_ =
  match apply.bound_symbols, apply.operands with
  | _ :: _, [] -> (
      match convert_bound_or_unbound_symbols apply.node apply.bound_symbols with
      | Tuply tuply_bounds -> TakeTuply tuply_bounds
      | NonTuply bounds -> Take bounds
    )
  | _ -> conversion_failure "Invalid number of bounds or operands to TAKE proof step" apply.node.location

(** Converts HAVE P proof steps.
*)
and convert_have_proof_step (apply : Xml.op_appl_node) : Proof.T.step_ =
  match apply.bound_symbols, apply.operands with
  | [], [Expression expr] -> Have (convert_expression expr)
  | _ -> conversion_failure "Invalid bounds or operands to HAVE proof step" apply.node.location

(** Converts WITNESS x, y, z proof steps.
*)
and convert_witness_proof_step (apply : Xml.op_appl_node) : Proof.T.step_ =
  match apply.bound_symbols, apply.operands with
  | [], expressions ->
      Witness (expressions |> as_expr_ls __FUNCTION__ apply.node.location |> List.map convert_expression)
  | _ -> conversion_failure "Invalid bounds or operands to WITNESS proof step" apply.node.location

(** Converts SUFFICES P PROOF BY x, y, z proof steps.
*)
and convert_suffices_proof_step (apply : Xml.op_appl_node) (proof : Proof.T.proof) : Proof.T.step_ =
  match apply.bound_symbols, apply.operands with
  | [], [Expression expr] -> Suffices (convert_sequent (Expression expr), proof)
  | _ -> conversion_failure "Invalid bounds or operands to SUFFICES proof step" apply.node.location

(** The top-level method converting the entire SANY AST to TLAPM's AST. SANY
    uses a lot of GUIDs for one entity to reference another, so we load those
    into a global table for fast lookup. This table would have to be a
    parameter to every conversion method in this file; for simplicity we make
    it a module-level mutable variable instead. This method returns both the
    converted root module and a context, which is a mapping from module names
    to module structures for the transitive closure of modules imported from
    root. [local_module name] says whether SANY read the module from a file of
    the user; such a module is not replaced by the built-in one.
*)
let convert_ast ~(local_module : string -> bool) (ast : Xml.modules) : (Module.T.modctx * Module.T.mule, (string option * string)) result =
  Hashtbl.reset let_definitions;
  Hashtbl.reset proof_definitions;
  Hashtbl.reset copies;
  Hashtbl.reset recursive_definitions;
  List.iter (fun (e : Xml.entry) -> match e.kind with
    | UserDefinedOpKind {originalOp; _} when originalOp <> e.uid ->
      Hashtbl.add copies originalOp e.uid
    | _ -> ()) ast.context;
  entries :=
    List.fold_left
      (fun m (e : Xml.entry) -> Coll.Im.add e.uid e.kind m)
      Coll.Im.empty
      ast.context;
  let toplevel_node : Xml.node = {location = None; level = None} in
  files := List.fold_left (fun files uid ->
    let mule = resolve_module_node toplevel_node uid in
    Coll.Sm.add mule.name mule files) Coll.Sm.empty ast.module_refs;
  let rec contents mule =
    List.concat_map (fun m -> (m, mule) :: contents m) (submodules mule) in
  enclosing_modules := List.concat_map (fun (_, mule) -> contents mule)
    (Coll.Sm.bindings !files);
  List.iter (fun (e : Xml.entry) -> match e.kind with
    | UserDefinedOpKind op when op.originalOp = e.uid ->
      Option.iter (fun (_, name) -> Hashtbl.replace recursive_definitions name e.uid)
        (recursive_function op)
    | _ -> ()) ast.context;
  let units = List.concat_map (fun (e : Xml.entry) -> match e.kind with
    | ModuleNode mule -> mule.units
    | _ -> []) ast.context in
  List.iter (function
    | Xml.Ref uid -> note_local_definitions uid
    | _ -> ()) (List.sort_uniq compare units);
  let mcx : Module.T.modctx = List.fold_left
    (fun (map : Module.T.modctx) (mule_ref : int) ->
      let mule : Xml.module_node = resolve_module_node toplevel_node mule_ref in
      match Coll.Sm.find_opt mule.name Module.Standard.initctx with
      | Some std_mule when not (local_module mule.name) ->
        if Params.debugging "sany" then print_endline ("Using built-in standard module " ^ mule.name) else ();
        Coll.Sm.add mule.name std_mule map
      | _ ->
        if Params.debugging "sany" then print_endline ("Converting parsed module " ^ mule.name) else ();
        Coll.Sm.add mule.name (convert_module_node mule) map
    )
    Coll.Sm.empty
    ast.module_refs
  in let root_module = Coll.Sm.find ast.root_module mcx in
  root_module.core.important <- true;
  if Params.debugging "sany" then print_endline ("Root module " ^ root_module.core.name.core) else ();
  Ok (mcx, root_module)

(** Calls SANY to parse the given module, then converts SANY's AST into the
    TLAPM AST format.
*)
let parse (module_path : string) : (Module.T.modctx * Module.T.mule, (string option * string)) result =
  let ( >>= ) = Result.bind in
  let file name =
    if name = Filename.remove_extension (Filename.basename module_path) then Some module_path
    else List.map (fun dir -> Filename.concat dir (name ^ ".tla")) (Params.search_path ())
      |> List.find_opt Sys.file_exists in
  let read path = In_channel.with_open_bin path In_channel.input_all in
  (* SANY searches last in the root file, which can have several modules, one
     after the other. The lines of such a module are counted from its first. *)
  let in_root_file name =
    let text = read module_path in
    let head = Str.regexp ("^[ \t]*----+[ \t]*MODULE[ \t]+" ^ name ^ "[ \t]*----") in
    match Str.search_forward head text 0 with
    | i -> Some (String.sub text i (String.length text - i))
    | exception Not_found -> None in
  source_text := (fun name -> match file name with
    | Some path -> Some (read path)
    | None ->
      match Xml.source_in_jars name with
      | Some text -> Some text
      | None -> in_root_file name);
  let local_module name = not !Params.prefer_stdlib && file name <> None in
  if Params.stdlib_path = None then Error (None, "TLAPS standard library cannot be found")
  else Xml.get_module_ast_xml module_path >>= convert_ast ~local_module

open Sexplib;;

let module_to_sexp (mule : Module.T.mule) : Sexp.t =
  mule
  |> Translate_syntax_tree.translate_tla_source_file
  |> Translate_syntax_tree.ts_node_to_sexpr
