(** Results that belong to the declarations of a context.

    What a definition means depends on the declarations before it. So the key
    of a result is the declaration together with the context in front of it,
    compared by physical equality of the declarations. *)
open E_t


type 'a t

val create : unit -> 'a t

(** [find memo cx n compute]: the result for the declaration `Ix n` of [cx],
    computed at the first call. *)
val find : 'a t -> ctx -> int -> (unit -> 'a) -> 'a
