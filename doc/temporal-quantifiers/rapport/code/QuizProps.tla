------------------------------ MODULE QuizProps ------------------------------
(* Une propriete visible, prouvee sur la specification et transferee a la     *)
(* realisation : un nombre deja affiche ne l'est plus jamais.                 *)
EXTENDS QuizRefine

JamaisDeux(n) == [](x = n /\ x # 0 => [](x = 0 => [](x # n)))

LEMMA Interne ==
  ASSUME NEW n, NEW VARIABLE shown, NEW VARIABLE secret
  PROVE  High(shown, secret)!Spec => JamaisDeux(n)
<1>. DEFINE N == [High(shown, secret)!Next]_<<x, shown, secret>>
            I == x # 0 => x \in shown
            K == n \in shown /\ n # 0
<1>. USE DEF High!Next, High!Choose, High!Show, High!Clear
<1>1. High(shown, secret)!Init => I     BY DEF High!Init
<1>2. I /\ N => I'                       OBVIOUS
<1>3. I /\ x = n /\ x # 0 => K           OBVIOUS
<1>4. K /\ N => K'                       OBVIOUS
<1>5. K /\ x = 0 => x # n                OBVIOUS
<1>6. K /\ x # n /\ N => (x # n)'        OBVIOUS
<1>. HIDE DEF I, K
<1>. QED BY <1>1, <1>2, <1>3, <1>4, <1>5, <1>6, PTL DEF High!Spec, JamaisDeux

THEOREM Haut ==
  ASSUME NEW n
  PROVE  (\EE shown, secret : High(shown, secret)!Spec) => JamaisDeux(n)
<1>1. ASSUME NEW VARIABLE shown, NEW VARIABLE secret
      PROVE  High(shown, secret)!Spec => JamaisDeux(n)
  BY Interne, PTL
<1>. QED BY <1>1, EEElim

THEOREM Bas ==
  ASSUME NEW n
  PROVE  (\EE last : Low(last)!Spec) => JamaisDeux(n)
BY Implements, Haut, PTL
==============================================================================
