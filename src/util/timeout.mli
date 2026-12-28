(** A limit for the time that a computation of tlapm takes. *)

(** Raised at any place of the computation when its time is over.  It is raised
    again and again until {!run_with_timeout} receives it, also in a handler of
    exceptions, except in the functions below. *)
exception Internal_timeout

(** [run_with_timeout tmo f x] runs [f] with argument [x], with a time limit of
    [tmo]. Return [Some result] if [f] managed to finish before the timeout, or
    [None] if it didn't. *)
val run_with_timeout: float -> ('a -> 'b) -> 'a -> 'b option

(** Like [Fun.protect], but [finally] is not interrupted when the time is over.
    [Fun.protect] would then raise [Fun.Finally_raised], which ends tlapm.
    [finally] must not raise an exception. *)
val protect: finally:(unit -> unit) -> (unit -> 'a) -> 'a

(** [uninterrupted f] is [f ()], which is not interrupted when the time is
    over. *)
val uninterrupted: (unit -> 'a) -> 'a
