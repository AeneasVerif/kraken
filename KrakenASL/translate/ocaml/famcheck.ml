(* KrakenASL register-family check (ASL_FINDINGS.md, finding 3).

   Arm's release uses register-family types (`SCTLRType`, `ESRType`, ...)
   without declaring them; translate/asl/interface.asl gives each the layout
   of one member register. A field read or written through a family value
   therefore uses that layout, whichever register the value came from. This
   program lists every such field access in the slice and our replacements,
   and compares the field's position in every member register's own type,
   as declared in the bundled registers.asl.

   Method:
   - Field accesses: the type-checker rewrites a bit-field access into a
     slice and drops the field name, so the names come from the parsed
     (untyped) files and the types from the type-checked ones, joined on
     source position. Every field access (`x.F`, `x.(F, G)`, as a value or
     as an assignment target) must find its type-checked node; one that
     does not stops the program.
   - Every slice of a family value with no field access at its position (a
     positional slice, `x[3]`) is listed as such: it does not depend on a
     layout.
   - Family values: a family is a type declared in interface.asl. A value
     of a family type may be made from another type (a conversion: a
     declaration, assignment, return, argument or `as` whose source has
     another type) only inside an accessor whose value is of that family;
     elsewhere the program stops. The members of a family are the
     registers whose accessors those family accessors call. A conversion
     out of a family into another type with fields also stops it, as do
     globals, fields and tuples of a family type.
   - Any construct not handled stops the program, naming it.

   Usage: famcheck --registers registers.asl --interface interface.asl
                   FILES...
   Prints the report on standard output. *)

open Asllib
open AST
module SMap = Map.Make (String)
module SSet = Set.Make (String)

let die fmt =
  Printf.ksprintf (fun s -> prerr_endline ("famcheck: " ^ s); exit 1) fmt

let pos_str : 'a 't. ('a, 't) t_annotated -> string =
 fun a ->
  Printf.sprintf "%s:%d"
    (Filename.basename a.pos_start.Lexing.pos_fname)
    a.pos_start.pos_lnum

module Config = struct
  let check = Typing.TypeCheck
  let output_format = Error.HumanReadable
  let print_typed = false
  let use_field_getter_extension = false
  let fine_grained_side_effects = false
  let use_conflicting_side_effects_extension = false
  let override_mode = Typing.Permissive
  let err_buffer = None
  let asl1_revision = EAC1
end

module T = Typing.Annotate (Config)

let parser_config = { Builder.default_parser_config with version_eac1 = true }
let parse f = Builder.from_file ~parser_config `ASLv1 f

(* ------------------------------------------------------------------------ *)
(* Layouts                                                                  *)

(* A field's position: its slices, each (lo, width), most significant
   first. *)
type layout = (int * int) list

let int_of (e : expr) =
  match e.desc with
  | E_Literal (L_Int z) -> Z.to_int z
  | _ -> die "%s: non-constant bit position" (pos_str e)

let slice_pos (s : slice) =
  match s with
  | Slice_Single i -> (int_of i, 1)
  | Slice_Range (j, i) ->
      let j = int_of j and i = int_of i in
      (i, j - i + 1)
  | Slice_Length (i, n) -> (int_of i, int_of n)
  | Slice_Star (f, n) ->
      let f = int_of f and n = int_of n in
      (f * n, n)

let layout_str (l : layout) =
  String.concat ","
    (List.map
       (fun (lo, w) ->
         if w = 1 then Printf.sprintf "[%d]" lo
         else Printf.sprintf "[%d:%d]" (lo + w - 1) lo)
       l)

(* The fields of a bit-vector type: name -> layout. Nested fields are
   named `F.G`, with absolute positions. *)
let rec fields_of_bitfields ~prefix ~base (bfs : bitfield list) =
  List.concat_map
    (fun bf ->
      let abs ss =
        (* Positions inside an enclosing field: [base] maps a relative bit
           to an absolute one. *)
        List.concat_map
          (fun s ->
            let lo, w = slice_pos s in
            base lo w)
          ss
      in
      match bf with
      | BitField_Simple (n, ss) | BitField_Type (n, ss, _) ->
          [ (prefix ^ n, abs ss) ]
      | BitField_Nested (n, ss, inner) ->
          let outer = abs ss in
          (* Relative bit k of the nested value is bit k of the
             concatenation of [outer], least significant last. *)
          let bits =
            List.concat_map
              (fun (lo, w) -> List.init w (fun k -> lo + w - 1 - k))
              outer
            |> List.rev |> Array.of_list
          in
          let base' lo w =
            if lo + w > Array.length bits then die "nested field %s too wide" n;
            List.init w (fun k -> (bits.(lo + w - 1 - k), 1))
          in
          (prefix ^ n, outer)
          :: fields_of_bitfields ~prefix:(prefix ^ n ^ ".") ~base:base' inner)
    bfs

let identity lo w = [ (lo, w) ]

(* Normalise a layout to a list of single bits, most significant first, so
   that layouts written differently compare equal. *)
let bits_of (l : layout) =
  List.concat_map (fun (lo, w) -> List.init w (fun k -> lo + w - 1 - k)) l

(* ------------------------------------------------------------------------ *)
(* Generic walks                                                            *)

let rec iter_expr fe fle (e : expr) =
  fe e;
  let ie = iter_expr fe fle in
  match e.desc with
  | E_Literal _ | E_Var _ | E_GetCollectionFields _ -> ()
  | E_ATC (e1, t) -> ie e1; iter_ty fe fle t
  | E_Binop (_, a, b) -> ie a; ie b
  | E_Unop (_, a) -> ie a
  | E_Call c -> List.iter ie c.params; List.iter ie c.args
  | E_Slice (e1, ss) -> ie e1; List.iter (iter_slice fe fle) ss
  | E_Cond (a, b, c) -> ie a; ie b; ie c
  | E_GetArray (a, b) -> ie a; ie b
  | E_GetField (e1, _) | E_GetFields (e1, _) | E_GetItem (e1, _) -> ie e1
  | E_Record (t, fs) -> iter_ty fe fle t; List.iter (fun (_, x) -> ie x) fs
  | E_Tuple es -> List.iter ie es
  | E_Array { length; value } -> ie length; ie value
  | E_Arbitrary t -> iter_ty fe fle t
  | E_Pattern (e1, (ps, _)) -> ie e1; List.iter (iter_pattern fe fle) ps

and iter_pattern fe fle (p : pattern) =
  match p.desc with
  | Pattern_All | Pattern_Mask _ -> ()
  | Pattern_Geq e | Pattern_Leq e | Pattern_Single e -> iter_expr fe fle e
  | Pattern_Range (a, b) -> iter_expr fe fle a; iter_expr fe fle b

and iter_slice fe fle (s : slice) =
  let ie = iter_expr fe fle in
  match s with
  | Slice_Single a -> ie a
  | Slice_Range (a, b) | Slice_Length (a, b) | Slice_Star (a, b) -> ie a; ie b

and iter_ty fe fle (t : ty) =
  let ie = iter_expr fe fle in
  match t.desc with
  | T_Int (WellConstrained (cs, _)) ->
      List.iter
        (function
          | Constraint_Exact a -> ie a
          | Constraint_Range (a, b) -> ie a; ie b)
        cs
  | T_Int _ | T_Real | T_String | T_Bool | T_Enum _ | T_Named _ -> ()
  | T_Bits (w, _) -> ie w
  | T_Tuple ts -> List.iter (iter_ty fe fle) ts
  | T_Array (a, t1) -> ie a; iter_ty fe fle t1
  | T_Record fs | T_Exception fs | T_Collection fs ->
      List.iter (fun (_, t1) -> iter_ty fe fle t1) fs

and iter_lexpr fe fle (le : lexpr) =
  fle le;
  let il = iter_lexpr fe fle in
  match le.desc with
  | LE_Discard | LE_Var _ | LE_SetCollectionFields _ -> ()
  | LE_Slice (l, ss) -> il l; List.iter (iter_slice fe fle) ss
  | LE_SetArray (l, i) -> il l; iter_expr fe fle i
  | LE_SetField (l, _) | LE_SetFields (l, _, _) -> il l
  | LE_Destructuring ls -> List.iter il ls

let rec iter_stmt fe fle fs (s : stmt) =
  fs s;
  let is = iter_stmt fe fle fs and ie = iter_expr fe fle in
  let io = Option.iter ie in
  match s.desc with
  | S_Pass | S_Unreachable -> ()
  | S_Seq (a, b) -> is a; is b
  | S_Decl (_, _, t, e) -> Option.iter (iter_ty fe fle) t; io e
  | S_Assign (le, e) -> iter_lexpr fe fle le; ie e
  | S_Call c -> List.iter ie c.params; List.iter ie c.args
  | S_Return e -> io e
  | S_Cond (c, a, b) -> ie c; is a; is b
  | S_Assert e -> ie e
  | S_For { start_e; end_e; body; limit; _ } ->
      ie start_e; ie end_e; is body; io limit
  | S_While (c, l, b) -> ie c; io l; is b
  | S_Repeat (b, c, l) -> is b; ie c; io l
  | S_Throw (e, _) -> ie e
  | S_Try (b, cs, o) ->
      is b;
      List.iter (fun (_, _, s1) -> is s1) cs;
      Option.iter is o
  | S_Print { args; _ } -> List.iter ie args
  | S_Pragma (_, es) -> List.iter ie es

let iter_decl fe fle fs (d : decl) =
  match d.desc with
  | D_Func f ->
      List.iter (fun (_, t) -> Option.iter (iter_ty fe fle) t) f.parameters;
      List.iter (fun (_, t) -> iter_ty fe fle t) f.args;
      Option.iter (iter_ty fe fle) f.return_type;
      Option.iter (iter_expr fe fle) f.recurse_limit;
      (match f.body with
      | SB_ASL s -> iter_stmt fe fle fs s
      | SB_Primitive _ -> ())
  | D_GlobalStorage g ->
      Option.iter (iter_ty fe fle) g.ty;
      Option.iter (iter_expr fe fle) g.initial_value
  | D_TypeDecl (_, t) -> iter_ty fe fle t
  | D_Pragma (_, es) -> List.iter (iter_expr fe fle) es

(* ------------------------------------------------------------------------ *)
(* Main                                                                     *)

type key = string * int * int

let key_of : 'a 't. ('a, 't) t_annotated -> key =
 fun a ->
  (a.pos_start.Lexing.pos_fname, a.pos_start.pos_cnum, a.pos_end.pos_cnum)

type access = {
  fields : string list;
  write : bool;
  where : string;
}

let () =
  let registers = ref "" and interface = ref "" and files = ref [] in
  let verbose = ref false in
  Arg.parse
    [ ("--registers", Arg.Set_string registers, "bundled registers.asl");
      ("--interface", Arg.Set_string interface, "interface.asl");
      ("--sites", Arg.Set verbose, "also list each access site") ]
    (fun f -> files := f :: !files)
    "famcheck --registers R --interface I FILES...";
  let files = List.rev !files in
  if !registers = "" || !interface = "" || files = [] then
    die "usage: famcheck --registers R --interface I FILES...";
  (* Register types, from Arm's bundled XML: name -> fields. *)
  let reg_types =
    List.fold_left
      (fun m (d : decl) ->
        match d.desc with
        | D_TypeDecl (n, { desc = T_Bits (_, bfs); _ }) ->
            SMap.add n (fields_of_bitfields ~prefix:"" ~base:identity bfs) m
        | _ -> m)
      SMap.empty (parse !registers)
  in
  (* Families: the types interface.asl declares. *)
  let families =
    List.filter_map
      (fun (d : decl) ->
        match d.desc with D_TypeDecl (n, _) -> Some n | _ -> None)
      (parse !interface)
    |> SSet.of_list
  in
  let raw = List.concat_map parse files in
  let typed =
    fst
      (T.type_check_ast
         (Builder.with_stdlib raw
         |> Builder.with_primitives Native.DeterministicBackend.primitives))
  in
  let ours (d : decl) = List.mem d.pos_start.Lexing.pos_fname files in
  let typed = List.filter ours typed in
  let types = Hashtbl.create 1024 and funcs = Hashtbl.create 4096 in
  List.iter
    (fun (d : decl) ->
      match d.desc with
      | D_TypeDecl (n, t) -> Hashtbl.replace types n t
      | D_Func f -> Hashtbl.replace funcs f.name f
      | _ -> ())
    typed;
  (* The family a type belongs to, following named types. *)
  let rec family_of (t : ty) =
    match t.desc with
    | T_Named n when SSet.mem n families -> Some n
    | T_Named n -> (
        match Hashtbl.find_opt types n with
        | Some t' -> family_of t'
        | None -> None)
    | _ -> None
  in
  let rec has_fields (t : ty) =
    match t.desc with
    | T_Named n -> (
        match Hashtbl.find_opt types n with Some t' -> has_fields t' | None -> false)
    | T_Bits (_, _ :: _) | T_Record _ | T_Exception _ | T_Collection _ -> true
    | _ -> false
  in
  let rec mentions_family (t : ty) =
    family_of t <> None
    ||
    match t.desc with
    | T_Tuple ts -> List.exists mentions_family ts
    | T_Array (_, t1) -> mentions_family t1
    | T_Record fs | T_Exception fs | T_Collection fs ->
        List.exists (fun (_, t1) -> mentions_family t1) fs
    | _ -> false
  in
  let ety (e : expr) =
    match e.ty_opt with
    | Some t -> t
    (* Literals the type-checker inserts (default arguments) carry no
       annotation; their type has no fields. *)
    | None when (match e.desc with E_Literal _ -> true | _ -> false) ->
        ASTUtils.integer
    | None ->
        die "%s: expression without a type annotation: %s" (pos_str e)
          (Format.asprintf "%a" PP.pp_expr e)
  in
  let lty (le : lexpr) =
    match le.ty_opt with
    | Some t -> t
    | None -> die "%s: assignment target without a type annotation" (pos_str le)
  in
  (* The family's own layout: the type it is declared of. *)
  let family_fields fam =
    let rec go (t : ty) =
      match t.desc with
      | T_Named n -> (
          match Hashtbl.find_opt types n with
          | Some t' -> go t'
          | None -> die "unknown type %s" n)
      | T_Bits (_, bfs) -> fields_of_bitfields ~prefix:"" ~base:identity bfs
      | _ -> die "family %s is not a bit vector" fam
    in
    go (Hashtbl.find types fam)
  in
  (* 1. Field accesses in the parsed files. *)
  let accesses = Hashtbl.create 256 in
  let add_access k a =
    if Hashtbl.mem accesses k then die "%s: two field accesses at one position" a.where;
    Hashtbl.replace accesses k a
  in
  List.iter
    (iter_decl
       (fun e ->
         match e.desc with
         | E_GetField (_, f) ->
             add_access (key_of e) { fields = [ f ]; write = false; where = pos_str e }
         | E_GetFields (_, fs) ->
             add_access (key_of e) { fields = fs; write = false; where = pos_str e }
         | E_GetCollectionFields _ -> die "%s: unexpected parsed form" (pos_str e)
         | _ -> ())
       (fun le ->
         match le.desc with
         | LE_SetField (_, f) ->
             add_access (key_of le) { fields = [ f ]; write = true; where = pos_str le }
         | LE_SetFields (_, fs, _) ->
             add_access (key_of le) { fields = fs; write = true; where = pos_str le }
         | LE_SetCollectionFields _ -> die "%s: unexpected parsed form" (pos_str le)
         | _ -> ())
       (fun _ -> ()))
    raw;
  (* 2. Their type-checked forms, with the type of the accessed value. A
     position may be checked more than once; each must give one base type
     class (family or not). *)
  let bases : (key, string option) Hashtbl.t = Hashtbl.create 256 in
  let positional = ref [] in
  let note k base where slices =
    let fam = family_of base in
    (match Hashtbl.find_opt bases k with
    | Some f when f <> fam -> die "%s: inconsistent types at one position" where
    | _ -> Hashtbl.replace bases k fam);
    match (fam, Hashtbl.find_opt accesses k, slices) with
    | Some f, None, Some ss ->
        positional := (f, where, layout_str (List.map slice_pos ss)) :: !positional
    | Some _, None, None -> die "%s: field of a family value with no field access" where
    | _ -> ()
  in
  let cur_func = ref None in
  let in_family_accessor () =
    match !cur_func with
    | None -> None
    | Some (f : func) -> (
        match f.subprogram_type with
        | ST_Getter -> Option.bind f.return_type family_of
        | ST_Setter -> (
            match f.args with (_, t) :: _ -> family_of t | [] -> None)
        | _ -> None)
  in
  let conversions = ref [] in
  let convert ~where ~(src : ty) ~(dst : ty) =
    let fs = family_of src and fd = family_of dst in
    if fs <> fd then (
      (match fd with
      | Some f -> (
          match in_family_accessor () with
          | Some g when g = f -> conversions := (f, where) :: !conversions
          | _ -> die "%s: a value converted into family %s outside its accessors" where f)
      | None -> ());
      match fs with
      | Some f when has_fields dst ->
          die "%s: a %s value converted into a type with other fields" where f
      | _ -> ())
  in
  let members = Hashtbl.create 16 in
  let add_member fam r =
    let s = Option.value ~default:SSet.empty (Hashtbl.find_opt members fam) in
    Hashtbl.replace members fam (SSet.add r s)
  in
  let reg_of (t : ty) =
    match t.desc with
    | T_Named n when SMap.mem n reg_types && String.ends_with ~suffix:"_Type" n ->
        Some (String.sub n 0 (String.length n - 5))
    | _ -> None
  in
  let check_call where (c : call) =
    match Hashtbl.find_opt funcs c.name with
    | None ->
        (* Standard library and primitives: none takes a family value. *)
        List.iter
          (fun a ->
            if family_of (ety a) <> None then
              die "%s: family value passed to %s" where c.name)
          c.args
    | Some (f : func) ->
        if List.length f.args <> List.length c.args then
          die "%s: call to %s with an unexpected argument count" where c.name;
        List.iter2 (fun (_, dst) a -> convert ~where ~src:(ety a) ~dst) f.args c.args;
        (match in_family_accessor () with
        | Some fam -> (
            let r =
              match (c.call_type, f.return_type, f.args) with
              | ST_Getter, Some t, _ -> reg_of t
              | ST_Setter, _, (_, t) :: _ -> reg_of t
              | _ -> None
            in
            match r with Some r -> add_member fam r | None -> ())
        | None -> ())
  in
  List.iter
    (fun (d : decl) ->
      cur_func := None;
      (match d.desc with
      | D_GlobalStorage g ->
          Option.iter
            (fun t -> if mentions_family t then die "%s: global %s of a family type" (pos_str d) g.name)
            g.ty
      | D_TypeDecl (n, t) when not (SSet.mem n families) ->
          if mentions_family t then die "%s: type %s contains a family type" (pos_str d) n
      | D_Func f ->
          cur_func := Some f;
          List.iter
            (fun (_, t) ->
              match t.desc with
              | T_Tuple _ | T_Array _ when mentions_family t ->
                  die "%s: %s: aggregate of a family type" (pos_str d) f.name
              | _ -> ())
            f.args
      | _ -> ());
      iter_decl
        (fun e ->
          let where = pos_str e in
          (match e.ty_opt with
          | Some ({ desc = T_Tuple _ | T_Array _; _ } as t) when mentions_family t ->
              die "%s: aggregate of a family type" where
          | _ -> ());
          match e.desc with
          | E_Slice (b, ss) -> note (key_of e) (ety b) where (Some ss)
          | E_GetField (b, _) | E_GetFields (b, _) -> note (key_of e) (ety b) where None
          | E_GetCollectionFields _ ->
              (* A field of a global collection: no global is of a family
                 type (checked above). *)
              note (key_of e) ASTUtils.integer where None
          | E_ATC (b, t) -> convert ~where ~src:(ety b) ~dst:t
          | E_Call c -> check_call where c
          | _ -> ())
        (fun le ->
          let where = pos_str le in
          match le.desc with
          | LE_Slice (b, ss) -> note (key_of le) (lty b) where (Some ss)
          | LE_SetField (b, _) | LE_SetFields (b, _, _) -> note (key_of le) (lty b) where None
          | LE_SetCollectionFields _ -> note (key_of le) ASTUtils.integer where None
          | LE_Destructuring _ ->
              if mentions_family (lty le) then die "%s: family value destructured" where
          | _ -> ())
        (fun s ->
          let where = pos_str s in
          match s.desc with
          | S_Decl (_, LDI_Var _, Some t, Some e) -> convert ~where ~src:(ety e) ~dst:t
          | S_Decl (_, LDI_Tuple _, _, Some e) ->
              if mentions_family (ety e) then die "%s: family value in a tuple" where
          | S_Decl (_, _, Some t, None) ->
              if family_of t <> None then
                die "%s: family variable declared without a value" where
          | S_Assign (le, e) -> convert ~where ~src:(ety e) ~dst:(lty le)
          | S_Return (Some e) -> (
              match !cur_func with
              | Some { return_type = Some t; _ } -> convert ~where ~src:(ety e) ~dst:t
              | _ -> ())
          | S_Call c -> check_call where c
          | _ -> ())
        d)
    typed;
  (* 3. Every field access must have its type-checked form. *)
  let fam_fields = Hashtbl.create 64 in
  let sites = ref [] in
  Hashtbl.iter
    (fun k a ->
      match Hashtbl.find_opt bases k with
      | None -> die "%s: field access with no type-checked form" a.where
      | Some None -> ()
      | Some (Some fam) ->
          List.iter
            (fun f ->
              let r, w =
                Option.value ~default:(0, 0) (Hashtbl.find_opt fam_fields (fam, f))
              in
              Hashtbl.replace fam_fields (fam, f)
                (if a.write then (r, w + 1) else (r + 1, w));
              sites :=
                Printf.sprintf "site %s.%s %s %s" fam f
                  (if a.write then "write" else "read") a.where
                :: !sites)
            a.fields)
    accesses;
  (* 4. Report. *)
  let mismatches = ref 0 in
  SSet.iter
    (fun fam ->
      let base =
        match Hashtbl.find_opt types fam with
        | Some { desc = T_Named n; _ } -> n
        | Some { desc = T_Bits (w, []); _ } ->
            Format.asprintf "bits(%a)" PP.pp_expr w
        | Some _ -> "?"
        | None -> ""
      in
      if base = "" then Printf.printf "family %s: not in the slice\n" fam
      else (
        let ms = Option.value ~default:SSet.empty (Hashtbl.find_opt members fam) in
        let convs = List.length (List.filter (fun (f, _) -> f = fam) !conversions) in
        Printf.printf "family %s of %s: members %s; %d conversion(s) in its accessors\n"
          fam base
          (if SSet.is_empty ms then "(none)" else String.concat " " (SSet.elements ms))
          convs;
        let fields =
          Hashtbl.fold (fun (f', n) c acc -> if f' = fam then (n, c) :: acc else acc) fam_fields []
          |> List.sort compare
        in
        if fields <> [] && SSet.is_empty ms then
          die "family %s: fields accessed but no member registers found" fam;
        let own = family_fields fam in
        List.iter
          (fun (f, (r, w)) ->
            let l =
              match List.assoc_opt f own with
              | Some l -> l
              | None -> die "family %s has no field %s" fam f
            in
            Printf.printf "  field %s %s (reads %d, writes %d)\n" f (layout_str l) r w;
            SSet.iter
              (fun m ->
                let mfs =
                  match SMap.find_opt (m ^ "_Type") reg_types with
                  | Some x -> x
                  | None -> die "no type for member register %s" m
                in
                match List.assoc_opt f mfs with
                | Some l' when bits_of l' = bits_of l ->
                    Printf.printf "    %s %s same\n" m (layout_str l')
                | Some l' ->
                    incr mismatches;
                    Printf.printf "    %s %s MISMATCH %s.%s\n" m (layout_str l') fam f
                | None ->
                    incr mismatches;
                    Printf.printf "    %s absent MISMATCH %s.%s\n" m fam f)
              ms)
          fields;
        List.iter
          (fun (f, where, l) ->
            if f = fam then Printf.printf "  positional slice %s %s\n" l where)
          (List.sort compare !positional)))
    families;
  if !verbose then List.iter print_endline (List.sort compare !sites);
  Printf.printf "mismatches: %d\n" !mismatches
