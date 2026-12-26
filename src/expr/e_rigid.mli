(** Expressions that have the same value in all states.

    An expression is rigid if its value at a behavior does not depend on the
    behavior. Then `e'`, `[]e` and `<>e` are equal to `e` as far as their truth
    is concerned, and equals can be substituted for `e` in any context.

    The value of an expression is determined by the values of its free
    identifiers. So an expression all of whose free identifiers are rigid is
    rigid, whatever operators it contains. This is the only criterion used
    here, so `x = x` is not recognized. *)
open E_t


(** What may still be substituted for the identifiers of an expression, after
    the question has been answered. *)
type use =
  | Obligation
      (** Nothing: the context is that of a proof obligation. What it
          declares as a constant is one. *)
  | Before_instance of int
      (** The expression belongs to a module that is being instantiated,
          whose units follow the given number of declarations. The constants
          before that position can be replaced by parameters of the instance,
          and definitions can depend on them. So only what is declared at
          that position or after it is known to be constant: the constants
          bound around the expression. *)

(** [exists_free_identifier cx e test]: whether [test cx' n e'] holds for an
    occurrence [e'] = `Ix n`, in the context [cx'], of an identifier that is
    not declared within [e]. With [~primed:false], occurrences under a prime do
    not count. *)
val exists_free_identifier :
    ?primed:bool -> ctx -> expr -> (ctx -> int -> expr -> bool) -> bool

(** Whether an expression mentions a parameter of a `LAMBDA` (or of the
    enclosing definition) that is declared outside the expression. Such a
    parameter has level 0, but it stands for any argument, also for an
    action: with `Op(F(_)) == F(x')`, the value of `a` in
    `Op(LAMBDA a:  G(a))` is that of `x'`. *)
val has_free_parameter : ctx -> expr -> bool

(** Whether the identifier `Ix n` denotes the same value (or operator) in
    all states: a constant, or, in an obligation, a definition of constant
    level that mentions no parameter. *)
val is_rigid_identifier : use -> ctx -> int -> bool

(** Whether an expression is rigid. A symbol (`Opaque`) is not, unless
    [~symbols:true] says that the symbols in the expression stand for
    constants. *)
val is_rigid : ?symbols:bool -> use -> ctx -> expr -> bool

(** Whether an expression of an obligation depends on nothing but the current
    state. *)
val is_state_level : ctx -> expr -> bool

(** Whether an expression of an obligation depends on nothing but the next
    state: it is rigid, or it is not a temporal formula and every part of it
    that is not constant is under a prime. *)
val is_next_state : ctx -> expr -> bool
