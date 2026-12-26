------------------------ MODULE HistoryExample ------------------------
(* A history variable: the specification remembers what the implementation
   has forgotten.  See module AuxHistory. *)
EXTENDS Naturals, Sequences, TLAPS
VARIABLES n, s
Impl == n = 0 /\ s = 0 /\ [][n' \in Nat /\ s' = s + n']_<<n, s>>
Spec(all) == /\ n = 0 /\ s = 0 /\ all = << >>
             /\ [][/\ n' \in Nat /\ s' = s + n'
                   /\ all' = Append(all, n')]_<<n, s, all>>

H == INSTANCE AuxHistory WITH
       Init   <- LAMBDA u : << >>,
       Update <- LAMBDA u, w, h : Append(h, w[1])

THEOREM Impl => \EE all : Spec(all)
<1>1. \EE h : H!History(<<n, s>>, h)   BY H!HistoryExists, AAElim
<1>2. ASSUME NEW VARIABLE h
      PROVE  H!History(<<n, s>>, h) => (Impl => \EE all : Spec(all))
  <2>1. /\ [n' \in Nat /\ s' = s + n']_<<n, s>>
        /\ [H!HistoryNext(<<n, s>>, h)]_<<h, <<n, s>>>>
        => [/\ n' \in Nat /\ s' = s + n'
            /\ h' = Append(h, n')]_<<n, s, h>>
    BY DEF H!HistoryNext
  <2>2. H!HistoryInit(<<n, s>>, h) => h = << >>
    BY DEF H!HistoryInit
  <2>3. Impl /\ H!History(<<n, s>>, h) => Spec(h)
    BY <2>1, <2>2, PTL DEF Impl, Spec, H!History
  <2>. QED  BY <2>3, EEIntro
<1>. QED  BY <1>1, <1>2, EEElim
=======================================================================
