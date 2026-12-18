(* KrakenASL slicer.

   Reads ASL files, keeps every declaration reachable from the given roots
   (through asllib's own dependency analysis, the one its type-checker uses
   to order declarations), and writes the kept declarations as their
   original source text, in their original order. asllib's printer is not
   used: it does not print ASL that parses back, and copying the text keeps
   the slice a verbatim subset of the input.

   - A name listed as replaced is left out: our replacements file
     (translate/asl/replacements.asl) declares it instead. Trusted.
   - A function listed as cut keeps its signature, with the body replaced by
     [unreachable]. In the Lean translation [unreachable] is a model
     failure, so every theorem must prove the cut is not reached; a wrong
     cut makes a proof fail, never a theorem false. Not trusted.

   Usage:
     slicer -o OUT --roots FILE [--replaced FILE] [--cuts FILE]
            [--report FILE] ASL_FILES...
   FILE lists one name per line; '#' starts a comment. *)

open Asllib
open AST
module SMap = Map.Make (String)
module SSet = Set.Make (String)

let read_names file =
  In_channel.with_open_text file In_channel.input_lines
  |> List.filter_map (fun l ->
         let l =
           match String.index_opt l '#' with
           | Some i -> String.sub l 0 i
           | None -> l
         in
         match String.trim l with "" -> None | s -> Some s)

let name_string = function
  | DependencyAnalysis.Name.Subprogram s | DependencyAnalysis.Name.Other s -> s

(** Every declaration, indexed by name; overloads and accessor halves share
    a name and are kept or cut together. *)
let index (ast : t) =
  List.fold_left
    (fun m d ->
      let n = ASTUtils.identifier_of_decl d in
      SMap.update n (fun l -> Some (d :: Option.value l ~default:[])) m)
    SMap.empty ast

let reachable idx roots cuts =
  let rec go seen = function
    | [] -> seen
    | n :: rest when SSet.mem n seen || not (SMap.mem n idx) -> go seen rest
    | n :: rest ->
        let seen = SSet.add n seen in
        if SSet.mem n cuts then go seen rest
        else
          let deps =
            List.fold_left
              (fun acc d ->
                DependencyAnalysis.NameSet.fold
                  (fun x acc -> name_string x :: acc)
                  (DependencyAnalysis.used_identifiers_decl d)
                  acc)
              [] (SMap.find n idx)
          in
          go seen (deps @ rest)
  in
  go SSet.empty roots

let file_text =
  let cache = Hashtbl.create 8 in
  fun f ->
    match Hashtbl.find_opt cache f with
    | Some s -> s
    | None ->
        let s = In_channel.with_open_bin f In_channel.input_all in
        Hashtbl.add cache f s;
        s

(** The source span of [d]. asllib desugars an accessor into a getter and a
    setter whose positions cover only their bodies; for those the span is
    the enclosing [accessor ... end;] block, which starts at the beginning of
    a line and ends with [end;] at the beginning of a line in every input. *)
let span (d : decl) =
  let s = file_text d.pos_start.Lexing.pos_fname in
  let a = d.pos_start.pos_cnum and b = d.pos_end.pos_cnum in
  match d.desc with
  | D_Func { subprogram_type = ST_Getter | ST_Setter; _ } ->
      let a = Str.search_backward (Str.regexp "^accessor ") s a in
      let b = Str.search_forward (Str.regexp "^end;") s b + 4 in
      (s, a, b)
  | _ -> (s, a, b)

(** The source text of [d]. *)
let text (d : decl) =
  let s, a, b = span d in
  String.sub s a (b - a)

(** [d]'s signature with an [unreachable] body. Only plain functions can be
    cut: an accessor has two bodies and would need both stubbed. *)
let stub (d : decl) =
  match d.desc with
  | D_Func { subprogram_type = ST_Function | ST_Procedure; _ } ->
      let t = text d in
      let i =
        try Str.search_forward (Str.regexp "[ \t\n]begin[ \t\n]") t 0
        with Not_found -> failwith ("no body in " ^ t)
      in
      (* A cut [impdef] function is no longer one: the lowering would make
         it an oracle rather than a model failure. *)
      let sg = Str.global_replace (Str.regexp "\\bimpdef ") "" (String.sub t 0 (i + 1)) in
      sg ^ "begin\n    unreachable;\nend;"
  | _ ->
      failwith
        ("cannot cut " ^ ASTUtils.identifier_of_decl d
       ^ ": only functions and procedures can be cut")

let () =
  let out = ref "" and roots = ref "" and cuts = ref "" and report = ref "" in
  let replaced = ref "" in
  let files = ref [] in
  Arg.parse
    [
      ("-o", Arg.Set_string out, "output ASL file");
      ("--roots", Arg.Set_string roots, "file of root names");
      ("--cuts", Arg.Set_string cuts, "file of functions to cut");
      ("--replaced", Arg.Set_string replaced, "file of names we replace");
      ("--report", Arg.Set_string report, "file for the slice report");
    ]
    (fun f -> files := f :: !files)
    "slicer -o OUT --roots FILE [--cuts FILE] ASL_FILES...";
  let parser_config = { Builder.default_parser_config with version_eac1 = true } in
  let ast =
    List.concat_map
      (fun f -> Builder.from_file ~parser_config `ASLv1 f)
      (List.rev !files)
  in
  let idx = index ast in
  let roots = if !roots = "" then [] else read_names !roots in
  let missing = List.filter (fun r -> not (SMap.mem r idx)) roots in
  if missing <> [] then (
    Printf.eprintf "unknown roots: %s\n" (String.concat " " missing);
    exit 2);
  let names f = if f = "" then SSet.empty else SSet.of_list (read_names f) in
  let cuts = names !cuts and replaced = names !replaced in
  let unknown =
    SSet.elements (SSet.filter (fun n -> not (SMap.mem n idx)) (SSet.union cuts replaced))
  in
  if unknown <> [] then (
    Printf.eprintf "unknown cut or replaced names: %s\n" (String.concat " " unknown);
    exit 2);
  let stop = SSet.union cuts replaced in
  let keep = reachable idx roots stop in
  let sliced =
    List.filter
      (fun d ->
        let n = ASTUtils.identifier_of_decl d in
        SSet.mem n keep && not (SSet.mem n replaced))
      ast
  in
  (* An accessor's getter and setter share one source span: print it once. *)
  let seen = Hashtbl.create 1024 in
  Out_channel.with_open_text !out (fun oc ->
      List.iter
        (fun d ->
          let _, start, _ = span d in
          let key = (d.pos_start.Lexing.pos_fname, start) in
          if not (Hashtbl.mem seen key) then (
            Hashtbl.add seen key ();
            let n = ASTUtils.identifier_of_decl d in
            output_string oc (if SSet.mem n cuts then stub d else text d);
            output_string oc "\n\n"))
        sliced);
  if !report <> "" then
    Out_channel.with_open_text !report (fun oc ->
        let impdefs =
          List.filter_map
            (fun d ->
              match d.desc with
              | D_Func { name; override = Some Impdef; _ }
                when not (SSet.mem name cuts) ->
                  Some name
              | _ -> None)
            sliced
          |> List.sort_uniq compare
        in
        let by_file = Hashtbl.create 8 in
        List.iter
          (fun d ->
            let f = d.pos_start.Lexing.pos_fname in
            Hashtbl.replace by_file f
              (1 + Option.value (Hashtbl.find_opt by_file f) ~default:0))
          sliced;
        Printf.fprintf oc "declarations kept: %d (of %d)\n"
          (List.length sliced) (List.length ast);
        Printf.fprintf oc "names kept: %d; cut: %d; replaced: %d\n"
          (SSet.cardinal keep)
          (SSet.cardinal (SSet.inter keep cuts))
          (SSet.cardinal (SSet.inter keep replaced));
        Hashtbl.iter (Printf.fprintf oc "  %s: %d\n") by_file;
        Printf.fprintf oc "impdef reached (%d):\n" (List.length impdefs);
        List.iter (Printf.fprintf oc "  %s\n") impdefs;
        Printf.fprintf oc "names kept:\n";
        SSet.iter (Printf.fprintf oc "  %s\n") keep)
