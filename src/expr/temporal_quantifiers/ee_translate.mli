(** The translation of a proof obligation for the verified checker of the
    rules for the temporal quantifiers `\EE` and `\AA`.

    TRUSTED. The theorem `checker_sound` (verified/temporal_quantifiers) says
    that `Ee_checker.check` accepts an obligation only if its goal holds in
    every behavior that satisfies its assumptions. For the obligation of tlapm
    to be proved, this module must do three things:

    + {b send every assumption}, usable or not, with the domain `c \in S` of
      each declaration `NEW c \in S`. {!view} returns one {!content} for each
      hypothesis, and only a fact that is known to be proved
      ({!E_provenance.proved}) can be [Omitted];
    + {b send as derived only what has been proved} from these assumptions:
      only such a fact can be [Proved];
    + {b keep the meaning}: the value of the term in a behavior is the value
      of the TLA+ expression, for an interpretation of the symbols that does
      not depend on the obligation, and different constant operators have
      different symbols. What is not understood is refused.

    test/ocaml/translation_test.ml compares the values of random expressions
    with the values of their translations. *)
open E_t

module C = Ee_checker.Ee_checker


(** What cannot be translated, with the reason, for the user. *)
exception Refuse of string

(** The formulas are too large when all definitions are expanded. *)
exception Too_large

val max_nodes : int


(** What a hypothesis says. *)
type content =
  | Nothing
      (** a declaration without domain, or a definition *)
  | Assumption of { usable : bool ; formula : C.tm }
      (** an assumption, or the domain of a declaration *)
  | Unknown_assumption of { usable : bool ; reason : string }
      (** an assumption that has no translation: an arbitrary formula *)
  | Proved of E_provenance.proved * Util.hint list * C.hyp
      (** a usable proved fact, with the names of the variables that it
          declares *)
  | Omitted of E_provenance.proved * string option
      (** a proved fact that is not sent: it is not usable, or it has no
          translation for the reason given *)

type t = {
  context : hyp array ;
  contents : content array ;  (** one for each hypothesis *)
  goal : C.tm ;
  names : (Util.hint list * C.tm) list ;
      (** the names of the identifiers bound in the given bodies; only for
          messages *)
}

(** All definitions are expanded, whatever their visibility.
    @raise Refuse if the goal cannot be translated, or if the declaration of
    a hypothesis is not supported
    @raise Too_large *)
val view : sequent -> t

(** The obligation for `Ee_checker.check`. *)
val obligation : t -> C.obligation


(** A constant operator is sent as a symbol. Two operators have the same
    symbol only if they have the same meaning. *)
module Symbol : sig
  (** The place where `EXCEPT` changes a function: `!.l` or `![e]`. *)
  type point = Label of string | Index

  type t =
    | Declared of int * string
        (** a declared constant: position of the declaration, and name *)
    | String of string
    | Decimal of string * string
    | Builtin of Builtin.builtin
    | Product
    | Arrow
    | Records of string list  (** the set of records with these fields *)
    | Record of string list
    | Field of string
    | Except of point list list
    | Case of int * bool  (** number of arms, `OTHER` *)
    | Forall of bool list
        (** a binder: for each identifier, whether it has a domain *)
    | Exists of bool list
    | Choose of bool list
    | Subset  (** `{x \in S : P}` *)
    | Image of bool list  (** `{e : x \in S, y \in T}` *)
    | Function of bool list

  (** Injective; the result has only ASCII characters, like the strings of
      Isabelle. *)
  val name : t -> string
end

val nat : int -> C.nat
