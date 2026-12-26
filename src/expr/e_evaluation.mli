(** Where the parts of an expression are evaluated, relative to the operators
    `ENABLED` and `\cdot` (or their wrappers, see `Expr.Wrapper`) around
    them. *)
open E_t


type position =
  | Bound  (** In a state that the operator binds. Correct for a constant. *)
  | Current
      (** As [Free], but within the operator, which binds the primed variables
          of the expression. Correct for a state-level expression. *)
  | Free
      (** In a state of the step at which the whole formula is evaluated. *)

(** The order: `Bound < Current < Free`. *)
val min : position -> position -> position

(** What is known about the operators of the contexts visited so far. It can
    be used for one expression or for many. *)
type memo
val new_memo : unit -> memo

(** Visits an expression with the positions of its parts. The state is the
    pair of the position of what is not under a prime, and of what is. The
    argument of an operator is visited with the positions at which the
    operator evaluates it. An argument of an operator about which nothing is
    known is visited as [Bound], and so are the operator and the arguments of
    an application in which {!binds_argument} holds for an argument. *)
class virtual visitor : memo -> object
    inherit [position * position] E_visit.iter

    (** An identifier `Ix n`, or the operator `Ix n` applied to arguments. *)
    method virtual leaf : position * position -> ctx -> int -> expr -> unit

    (** An operator that binds or primes, other than a wrapper. *)
    method action_operator : ctx -> expr -> unit
end

(** [arguments memo cx n n_args]: for each argument of the operator `Ix n`,
    applied to [n_args] arguments, the least position at which the operator
    evaluates it.

    A parameter of the operator can be an operator `F(_)`. What `F` does with
    its argument is not known where the operator is defined, and is ignored
    here. So the result is correct only for an application in which no
    argument is an operator for which {!binds_argument} holds. *)
val arguments : memo -> ctx -> int -> int -> position list

(** Whether an expression is an operator (a `LAMBDA`, or the name of an
    operator) that does not evaluate all its arguments as [Free]. *)
val binds_argument : memo -> ctx -> expr -> bool
