(** Constant expressions: a mark on the expressions that contain no variable
    and no modal operator applied to a variable, for the values of their
    parameters that are constant.

    Copyright (C) 2008-2010  INRIA and Microsoft Corporation
*)

(** Whether an expression has been marked. The answer is [false] if it has not
    been visited. *)
val is_const : 'a Property.wrapped -> bool

(** The visitor marks the expressions. *)
class virtual const_visitor : [unit] E_visit.map
