(* The symbol for a primed identifier. See the interface. *)

let suffix = "#prime"

let symbol x = x ^ suffix

let base s =
  if String.ends_with ~suffix s then
    Some (String.sub s 0 (String.length s - String.length suffix))
  else
    None


let%test "base is the inverse of symbol" =
  base (symbol "x") = Some "x"
  && base "x" = None
  && base "x#prime1" = None
