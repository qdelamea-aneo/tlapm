(** The rules for auxiliary variables, `EEHistory`, `EEClock`, `EEPace` and
    `EEProphecy`. See the documentation of these pragmas in the module
    `TLAPS`. *)
open E_t

exception Refuse of string
exception Too_large

(** [check rule sq] returns how the rule [rule] proves the obligation [sq].
    @raise Refuse with the condition that fails *)
val check : Method.tquant_rule -> sequent -> string
