---- MODULE instance_wrapper_autouse_stest ----
(* ENABLED under two levels of INSTANCE; ExpandENABLED with AutoUSE, which
   expands definitions by itself: it must not expand the ENABLED of the
   instantiated module to anything but its meaning.
   The theorem is false: R!I(v)!En is true when x = TRUE. *)
EXTENDS TLAPS
VARIABLES x, v
R == INSTANCE WrapMidT
THEOREM NotEn == ~R!I(v)!En
BY ExpandENABLED, AutoUSE DEF R!I!En
====
