---- MODULE new_bound_temporal_domain_time_stest ----
(* The domain of the constant c is a temporal formula.  The value of
   [](x = 0) is TRUE or FALSE, and c \in TRUE, c \in FALSE are not
   specified.  Take x = 1 in the first state and x = 0 later, and an
   interpretation in which c \in FALSE is true and c \in TRUE is false:
   the assumption holds and the conclusion does not.

   PTL gave the hypothesis c \in [](x = 0) the time of its domain.  A
   formula that is closed under suffixes holds always if it holds now;
   that says nothing about membership in its value. *)
EXTENDS TLAPS, Integers
VARIABLES x, y
THEOREM ASSUME NEW c \in [](x = 0) PROVE [](c \in [](x = 0))
  BY PTL
====
sany-rejects: Temporal formula used as set
