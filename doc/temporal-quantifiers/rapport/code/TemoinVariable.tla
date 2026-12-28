------------------------- MODULE TemoinVariable ------------------------------
(* Section 3.5 : une variable declaree est un temoin accepte sous ENABLED,    *)
(* sauf si elle est elle-meme primee dans la meme action.                     *)
EXTENDS TLAPS
VARIABLES y, z
\* le corps ne contient pas y : temoin y accepte
THEOREM A == ASSUME []ENABLED (y' # y) PROVE \EE x : []ENABLED (x' # x)
BY EEIntro
\* le corps contient y' : temoin y refuse
THEOREM B == ASSUME []~ENABLED (y' # y /\ y' = y) PROVE \EE x : []~ENABLED (x' # x /\ y' = y)
BY EEIntro
\* le corps contient y' : temoin z accepte
THEOREM C == ASSUME []ENABLED (z' # z /\ y' = y) PROVE \EE x : []ENABLED (x' # x /\ y' = y)
BY EEIntro
=============================================================================
