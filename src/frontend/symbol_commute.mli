(** Moving unary operators inwards.

    Coalescing (`Coalesce`) replaces a modal expression by a symbol, about
    which nothing is known. So a modal operator is first moved as close as
    possible to the variables: `(x = y)'` becomes `x' = y'`.

    Copyright (C) 2014  INRIA and Microsoft Corporation
*)
open Expr.T


(** Operators, given by their applications to no argument. *)
module OrderedSymbol :
  sig type t = expr val compare : expr -> expr -> int
end
module SymbolMap : Map.S with type key = OrderedSymbol.t

(** For each application of an operator in the map to an expression [e], visit
    the expression that the second function extracts (usually [e]) with the
    first one, which returns the result of moving the operator inwards. The
    state of this visitor is the size of the context of the application. *)
val symbol_commute :
    (int Expr.Visit.map * (expr -> expr)) SymbolMap.t -> expr -> expr
