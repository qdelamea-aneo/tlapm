exception Internal_timeout

(* Whether the signal of the timer raises an exception.  It is delivered at a
place where the program allocates memory or calls a function, and never between
an assignment to `raising` and what precedes it. *)
let raising = ref false

let handler _ = if !raising then raise Internal_timeout

(* Note: we are using SIGALRM and the real-time alarm system because
   SIGVTALRM and the virtual-time alarm system are not available on Cygwin *)

let set_timer t =
  Sys.set_signal Sys.sigalrm (Sys.Signal_handle handler);
  raising := true;
  (* The timer is repeated, because some functions ignore all exceptions. *)
  ignore (Unix.setitimer Unix.ITIMER_REAL
    {Unix.it_interval = 0.02; Unix.it_value = t})

(* To be called when `raising` is false.  The handler remains, for a signal
that is still to be delivered. *)
let clear_timer () =
  ignore (Unix.setitimer Unix.ITIMER_REAL
    {Unix.it_interval = 0.; Unix.it_value = 0.})

let run_with_timeout tmo f x =
  match set_timer tmo; f x with
  | result -> raising := false; clear_timer (); Some result
  | exception Internal_timeout -> raising := false; clear_timer (); None
  | exception e ->
      raising := false;
      let backtrace = Printexc.get_raw_backtrace () in
      clear_timer ();
      Printexc.raise_with_backtrace e backtrace

let protect ~finally f =
  let before = !raising in
  match f () with
  | result -> raising := false; finally (); raising := before; result
  | exception e ->
      raising := false;
      let backtrace = Printexc.get_raw_backtrace () in
      finally ();
      raising := before;
      Printexc.raise_with_backtrace e backtrace

let uninterrupted f =
  let before = !raising in
  raising := false;
  match f () with
  | result -> raising := before; result
  | exception e -> raising := before; raise e

let%test_module "timeout" = (module struct
  let wait t =
    let stop = Unix.gettimeofday () +. t in
    while Unix.gettimeofday () < stop do ignore (Sys.opaque_identity (ref 0)) done

  (* The time is over in `protect`, whose `finally` takes a while. *)
  let%test "finally" =
    let finished = ref 0 in
    let visit () =
      protect ~finally:(fun () -> wait 0.1; incr finished) (fun () -> wait 5.) in
    run_with_timeout 0.02 (fun () ->
      protect ~finally:(fun () -> incr finished) visit) () = None
    && !finished = 2

  let%test "other exception" =
    match run_with_timeout 0.05 (fun () -> failwith "error") () with
    | _ -> false
    | exception Failure _ -> wait 0.1; true

  let%test "uninterrupted" =
    let finished = ref false in
    run_with_timeout 0.02 (fun () ->
      uninterrupted (fun () -> wait 0.1; finished := true); wait 5.) () = None
    && !finished

  let%test "in time" = run_with_timeout 5. succ 1 = Some 2
end)
