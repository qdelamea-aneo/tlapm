---------------------------- MODULE HiddenSpecs ----------------------------
(* Three specifications of a buffer between the channels in and out, each  *)
(* with its internal variables hidden, in the style of "Specifying         *)
(* Systems".  Only in and out are visible.                                  *)
EXTENDS Naturals, Sequences, TLAPS
CONSTANTS Message, N
ASSUME NPos == N \in Nat /\ N > 0
VARIABLES in, out

High(q)                 == INSTANCE InnerFIFO WITH N <- N + 1
Mid(reg, buf)           == INSTANCE InnerTwoStage
Low(reg, arr, hd, cnt)  == INSTANCE InnerRing

FIFO     == \EE q : High(q)!Spec
TwoStage == \EE reg, buf : Mid(reg, buf)!Spec
Ring     == \EE reg, arr, hd, cnt : Low(reg, arr, hd, cnt)!Spec

Chan == [val : Message, rdy : {0, 1}, ack : {0, 1}]
=============================================================================
