(*
 * Copyright (C) 2012  INRIA and Microsoft Corporation
 *)

(** A few system-related functions *)


(* Stop the process tree rooted at the given PID.  This is done by parsing the
   output of "ps x" (or "ps -l").  We don't use process groups because they
   don't seem to be available on Cygwin.
*)

module Intmap = Map.Make (struct type t = int let compare = compare end)

(* The running processes: the parent of each PID, and the PID to be given to
   the function that stops it, which differs only on Cygwin.  A process that has
   ended and still has an entry (a zombie) does not count. *)
type processes = (int * int) Intmap.t

let win_kill ~force:_ pid =
  ignore (Sys.command (Printf.sprintf "taskkill /PID %d /F" pid))


(* Not SIGHUP: a prover that is started by `nohup tlapm` ignores it. *)
let unix_kill ~force pid =
  try Unix.kill pid (if force then Sys.sigkill else Sys.sigterm)
  with Unix.Unix_error _ -> ()


let ps_list = [
  "cygwin", "LINES=200 COLUMNS=200 ps -l",
    format_of_string " PID PPID PGID WINPID",
    (fun line -> Scanf.sscanf line "%_c %d %d %_d %d"
                   (fun pid ppid winpid -> Some (pid, ppid, winpid))),
    win_kill;

  "unix", "LINES=200 COLUMNS=200 ps x -o pid,ppid,stat",
    format_of_string " PID PPID STAT",
    (fun line -> Scanf.sscanf line " %d %d %c"
                   (fun pid ppid state ->
                      if state = 'Z' then None else Some (pid, ppid, pid))),
    unix_kill;
]


let (_, ps_cmd, _, ps_line, kill_fn) =
  let test (_, cmd, hd, _, _) =
    let psout = Unix.open_process_in cmd in
    let l = input_line psout in
    let result =
      try Scanf.sscanf l hd (); true
      with Scanf.Scan_failure _ -> false
    in
    ignore (Unix.close_process_in psout);
    result
  in
  List.find test ps_list


let running_processes () : processes =
  let psout = Unix.open_process_in ps_cmd in
  let _ = input_line psout in
  let rec read ps =
    match input_line psout with
    | exception End_of_file -> ps
    | line ->
        match ps_line line with
        | Some (pid, ppid, kpid) -> read (Intmap.add pid (ppid, kpid) ps)
        | None -> read ps
  in
  let ps = read Intmap.empty in
  ignore (Unix.close_process_in psout);
  ps


(* The processes of `roots` that run, and all their descendants, parents
   first. *)
let rec with_descendants (ps : processes) roots =
  let running = List.filter (fun pid -> Intmap.mem pid ps) roots in
  if running = [] then [] else
    let children =
      Intmap.fold
        (fun pid (ppid, _) pids ->
           if List.mem ppid running && not (List.mem pid running)
           then pid :: pids else pids)
        ps [] in
    running @ List.filter (fun pid -> not (List.mem pid running))
                (with_descendants ps children)


(* seconds *)
let grace_period = 0.5

let kill_tree pid =
  (* Ask the processes to stop until the time `until`, then force them.  The
  processes seen before are searched again, because those whose parent has
  ended are not descendants of `pid` any more. *)
  let rec stop ~force ~until asked known =
    let ps = running_processes () in
    match with_descendants ps known with
    | [] -> ()
    | running ->
        let ask pid =
          if force || not (List.mem pid asked) then
            kill_fn ~force (snd (Intmap.find pid ps)) in
        List.iter ask running;
        Unix.sleepf 0.01;
        let now = Unix.gettimeofday () in
        if now < until then stop ~force ~until running running
        else if not force then
          stop ~force:true ~until:(now +. grace_period) [] running
  in
  try stop ~force:false ~until:(Unix.gettimeofday () +. grace_period) [] [pid]
  with _ -> kill_fn ~force:true pid


(* The processes that were launched and not harvested.  Nothing else can have
   one of these PIDs. *)
let launched = ref []

let forget pid = launched := List.filter (( <> ) pid) !launched

let () = at_exit (fun () -> List.iter kill_tree !launched)


(* Use the wait system call to harvest the dead children processes. *)
let harvest_zombies () =
  let rec spin () =
    let (pid, _) = Unix.waitpid [Unix.WNOHANG] (-1) in
    forget pid;
    if pid <> 0 then spin ();
  in
  try spin () with Unix.Unix_error _ -> ()


let wait pid =
  (* A signal can interrupt the wait: on macOS, the SIGCHLD of this very
     process does if a handler is installed, as Eio's POSIX backend does
     in the LSP server. *)
  let rec wait () =
    try Unix.waitpid [] pid with Unix.Unix_error (EINTR, _, _) -> wait ()
  in
  let (_, status) = wait () in
  forget pid;
  status


let launch_process cmd =
  let (out_read, out_write) = Unix.pipe () in
  let (in_read, in_write) = Unix.pipe () in
  let pid = Unix.create_process "/bin/sh" [| "/bin/sh"; "-c"; cmd |]
                                in_read out_write out_write
  in
  launched := pid :: !launched;
  Unix.close out_write;
  Unix.close in_read;
  Unix.close in_write;
  (pid, out_read)


(*****************************************)

type line =
  | Line of string
  | Leof


type line_buffer = {
  desc : Unix.file_descr;
  buf : Buffer.t;
}

let make_line_buffer fd = {desc = fd; buf = Buffer.create 100}

let rawbuf = Bytes.create 1000

let read_lines buf =
  let n = Unix.read buf.desc rawbuf 0 (Bytes.length rawbuf) in
  if n = 0 then begin
    let last = Buffer.contents buf.buf in
    Buffer.reset buf.buf;
    if last = "" then [Leof] else [Line last; Leof]
  end else begin
    Buffer.add_subbytes buf.buf rawbuf 0 n;
    let data = Buffer.contents buf.buf in
    let lines = Ext.split data '\n' in
    match List.rev lines with
    | [] -> assert false;
    | last :: rest ->
       Buffer.clear buf.buf;
       Buffer.add_string buf.buf last;
       List.map (fun x -> Line (x ^ "\n")) (List.rev rest)
  end


type toolbox_command =
  | Kill of int
  | Killall
  | Eof


let parse_command l =
  match l with
  | Line line ->
     if Ext.is_prefix "stop" line then
       try Scanf.sscanf line "stop %d" (fun id -> [Kill id]) with _ -> []
     else if Ext.is_prefix "kill" line then
       [Killall]
     else
       []  (* ignore unknown input *)
  | Leof -> [Eof]


let read_toolbox_commands buf =
  List.flatten (List.map parse_command (read_lines buf))
