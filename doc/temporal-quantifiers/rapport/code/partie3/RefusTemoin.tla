----------------------------- MODULE RefusTemoin -----------------------------
(* The last step of QuizRefine, with an incomplete fact: Init is missing.     *)
EXTENDS QuizRefine
THEOREM ASSUME NEW VARIABLE h, NEW VARIABLE p, NEW VARIABLE s,
               [][High(h, secretBar(p, s))!Next]_<<x, h, secretBar(p, s)>>
        PROVE  \EE shown, secret : High(shown, secret)!Spec
BY EEIntro
================================================================================
