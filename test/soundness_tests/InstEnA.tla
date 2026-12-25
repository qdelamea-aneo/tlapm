---- MODULE InstEnA ----
(* Used by the tests instance_enabled_primed_*_stest and others.
   En is equivalent to x = 0. *)
VARIABLE x
En == ENABLED (x' # x /\ x = 0)
====
