--------------------------- MODULE CounterExport ---------------------------
(***************************************************************************)
(* Export of the SMT translation of Counter's Init and Next by TLAPS.      *)
(* These "theorems" are not meant to be provable: stating Init (resp.      *)
(* Next) as a goal makes tlapm emit its SMT-LIB encoding as a formula over *)
(* the free variables x (and x'), which export_tla.py lambda-abstracts     *)
(* into (define-fun TLA.Init ((x Idv)) Bool ..) / TLA.Next.                *)
(* Nothing here mentions Verus.                                            *)
(***************************************************************************)
EXTENDS Counter, TLAPS

THEOREM ExportInit == Init
  BY SMT DEF Init
THEOREM ExportNext == Next
  BY SMT DEF Next
=============================================================================
