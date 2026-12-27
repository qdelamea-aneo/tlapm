---- MODULE fingerprint_order_edit_test ----
(* The results for v1 are kept when the file is changed to v2, of which the
theorem is false.
*)
====================================
command: cp v1.tla temp.tla
command: ${TLAPM} --cleanfp --toolbox 0 0 temp.tla
stderr: obligations proved
command: cp v2.tla temp.tla
command: ${TLAPM} --toolbox 0 0 temp.tla
stderr: 1/3 obligations failed
command: rm -rf temp.tla .tlacache
