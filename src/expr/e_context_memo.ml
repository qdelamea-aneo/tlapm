(* Results that belong to the declarations of a context. See the interface. *)
open E_t


(* From the position of the declaration to the contexts that end with it. *)
type 'a t = (int, (ctx * 'a) list) Hashtbl.t

let create () = Hashtbl.create 16

let find memo cx n compute =
    let cx = cx_front cx (n - 1) in
    let pos = Deque.size cx in
    let known = Option.value ~default:[] (Hashtbl.find_opt memo pos) in
    match List.find_opt (fun (cx', _) -> Deque.equal (==) cx cx') known with
    | Some (_, x) -> x
    | None ->
        let x = compute () in
        let known = Option.value ~default:[] (Hashtbl.find_opt memo pos) in
        Hashtbl.replace memo pos ((cx, x) :: known);
        x
