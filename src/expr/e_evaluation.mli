(** Where the parts of an expression are evaluated, relative to the operators
    `ENABLED` and `\cdot` (or their wrappers, see `Expr.Wrapper`) around
    them. *)
open E_t


type position =
  | Bound  (** In a state that the operator binds. Correct for a constant. *)
  | Current
      (** As [Free], but within the operator, which binds the primed variables
          of the expression. Correct for a state-level expression. *)
  | Next
      (** Of an argument of an operator: under a prime of the operator, or
          not, but not within `ENABLED` or `\cdot` of the operator. The prime
          is that of an `ENABLED` or `\cdot` around the application, if there
          is one. *)
  | Free
      (** In a state of the step at which the whole formula is evaluated. Of
          an argument of an operator: where the application is evaluated. *)

(** What is correct for both positions. `Bound < Current < Free` and
    `Bound < Next < Free`; [min Current Next] is `Bound`. *)
val min : position -> position -> position

(** What is known about the operators of the contexts visited so far. It can
    be used for one expression or for many. *)
type memo
val new_memo : unit -> memo

(** Visits an expression with the positions of its parts. The state is the
    pair of the position of what is not under a prime, and of what is. The
    argument of an operator is visited with the positions at which the
    operator evaluates it. An argument of an operator about which nothing is
    known is visited as [Bound]. If an argument of an application is itself an
    operator, then the operator that is applied and all its arguments are
    visited with (at least) the positions at which this argument evaluates
    its own arguments. *)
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
    here. So the result is correct only for an application in which every
    argument that is an operator evaluates its own arguments as [Free]. *)
val arguments : memo -> ctx -> int -> int -> position list

(** Whether an expression is an operator (a `LAMBDA`, or the name of an
    operator) that evaluates an argument within `ENABLED` or `\cdot`. This
    does not hold for an operator that only primes an argument ([Next]), whose
    level is at least 2. *)
val binds_argument : memo -> ctx -> expr -> bool
