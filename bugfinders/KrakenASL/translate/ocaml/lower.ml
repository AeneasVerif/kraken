(* KrakenASL lowering: type-checked ASL to Lean.

   Reads the slice (and our replacements), type-checks it with asllib exactly
   as `aslref --version-eac1` does, and prints Lean that runs on the runtime
   in bugfinders/KrakenASL/Asl/Runtime.lean. The type-checker resolves overloads,
   desugars accessors into getter and setter functions, makes width
   parameters explicit, fills base values and annotates every expression with
   its type; this program relies on all of that and translates construct by
   construct. Anything it does not handle stops it, naming the construct.

   Trusted (TRUST.md): a mistake here can make the Lean model differ from the
   ASL. The aslref differential test runs both on the same inputs.

   Representation:
   - integer -> Int; boolean -> Bool; bits(n) -> Asl.Bits (width and value);
     string -> String; enumeration -> an inductive; record and exception ->
     a structure; tuple -> a product; array -> Asl.Arr (a function of Int).
   - Global storage: `var` and `config` are fields of the structure St;
     `constant` and `let` are definitions.
   - Every subprogram is a Lean function into M = StateT St (Outcome (Exn x St)):
     the state, ASL exceptions (with the state at the throw), model failures
     and ARBITRARY.
   - An `impdef` function returning a value reads an oracle, a field of St:
     a function of its arguments, fixed for the run and quantified over by the
     theorems. `IsFeatureImplemented` is one. One with width parameters has
     no oracle (its result type varies): it must be cut, and is lowered as an
     ordinary function with its cut body (a model failure); the lowering
     fails if such a function is not cut.

   Usage: lower -o OUT.lean FILES... *)

open Asllib
open AST
module SMap = Map.Make (String)
module SSet = Set.Make (String)

let die fmt = Printf.ksprintf (fun s -> prerr_endline ("lower: " ^ s); exit 1) fmt

let pos_str : 'a 't. ('a, 't) t_annotated -> string =
 fun a ->
  Printf.sprintf "%s:%d" (Filename.basename a.pos_start.Lexing.pos_fname) a.pos_start.pos_lnum

(* ------------------------------------------------------------------------ *)
(* Loading                                                                  *)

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

let load files =
  let parser_config = { Builder.default_parser_config with version_eac1 = true } in
  let ast = List.concat_map (Builder.from_file ~parser_config `ASLv1) files in
  let ast =
    Builder.with_stdlib ast
    |> Builder.with_primitives Native.DeterministicBackend.primitives
  in
  fst (T.type_check_ast ast)

(* ------------------------------------------------------------------------ *)
(* Names                                                                    *)

let lean_keywords =
  SSet.of_list
    [ "abbrev"; "at"; "by"; "do"; "else"; "end"; "for"; "from"; "fun"; "have";
      "if"; "import"; "in"; "instance"; "let"; "match"; "mut"; "namespace";
      "open"; "return"; "show"; "structure"; "then"; "theorem"; "try"; "catch";
      "unless"; "where"; "with"; "inductive"; "def"; "variable"; "section";
      "universe"; "macro"; "syntax"; "deriving"; "class"; "break"; "continue";
      "finally"; "local"; "private"; "public"; "protected"; "noncomputable";
      "partial"; "mutual"; "axiom"; "example"; "Type"; "Prop"; "Sort"; "this";
      "true"; "false"; "fail"; "repeat"; "while"; "nomatch"; "nofun"; "calc";
      "suffices"; "obtain"; "set_option"; "export"; "attribute"; "opaque";
      "St"; "M"; "Exn"; "Asl"; "pure"; "get"; "set"; "modify"; "default" ]

let plain s =
  s <> ""
  && (match s.[0] with 'a' .. 'z' | 'A' .. 'Z' -> true | _ -> false)
  && String.for_all
       (function 'a' .. 'z' | 'A' .. 'Z' | '0' .. '9' | '_' -> true | _ -> false)
       s

(** A Lean identifier for an ASL one. *)
let id s = if plain s && not (SSet.mem s lean_keywords) then s else "«" ^ s ^ "»"

(** A Lean identifier for an ASL local: locals get a prefix so that they never
    shadow a generated or runtime name. *)
let local s = id ("l_" ^ s)

let lean_string s =
  let b = Buffer.create (String.length s + 2) in
  Buffer.add_char b '"';
  String.iter
    (function
      | '"' -> Buffer.add_string b "\\\""
      | '\\' -> Buffer.add_string b "\\\\"
      | '\n' -> Buffer.add_string b "\\n"
      | c -> Buffer.add_char b c)
    s;
  Buffer.add_char b '"';
  Buffer.contents b

(* ------------------------------------------------------------------------ *)
(* The program                                                              *)

type env = {
  types : ty SMap.t;  (** named types *)
  labels : string SMap.t;  (** enumeration label -> its type *)
  globals : global_decl SMap.t;
  funcs : func SMap.t;
  oracles : SSet.t;  (** impdef functions read from St *)
}

let lean_prims =
  (* Primitives and our own replacements implemented in Lean, by name: the
     Lean term to call (with the parameters, then the arguments). *)
  SMap.of_seq
    (List.to_seq
       [ (* aslref's primitives, which ignore their parameters *)
         ("UInt", (`Pure "Asl.Bits.UInt", false));
         ("SInt", (`Monadic "Asl.Bits.SInt", false));
         ("FloorLog2", (`Monadic "Asl.FloorLog2", false));
         (* our memory (translate/asl/replacements.asl, Asl/Env.lean) *)
         ("KrakenMemMapped", (`Monadic "krakenMemMapped", false));
         ("KrakenMemRead", (`Monadic "krakenMemRead", true));
         ("KrakenMemWrite", (`Monadic "krakenMemWrite", true)) ])

let build_env (ast : t) =
  let types = ref SMap.empty and labels = ref SMap.empty in
  let globals = ref SMap.empty and funcs = ref SMap.empty in
  List.iter
    (fun d ->
      match d.desc with
      | D_TypeDecl (n, ty) ->
          types := SMap.add n ty !types;
          (match ty.desc with
          | T_Enum ls -> List.iter (fun l -> labels := SMap.add l n !labels) ls
          | _ -> ())
      | D_GlobalStorage g -> (
          (* A global of an anonymous record or collection type (PSTATE)
             gets a named type, `<name>_Type`. *)
          match g.ty with
          | Some ({ desc = T_Record _ | T_Collection _ | T_Enum _; _ } as t) ->
              let n = g.name ^ "_Type" in
              types := SMap.add n t !types;
              (match t.desc with
              | T_Enum ls -> List.iter (fun l -> labels := SMap.add l n !labels) ls
              | _ -> ());
              globals :=
                SMap.add g.name { g with ty = Some { t with desc = T_Named n } } !globals
          | _ -> globals := SMap.add g.name g !globals)
      | D_Func f -> funcs := SMap.add f.name f !funcs
      | D_Pragma _ -> ())
    ast;
  (* A width-parameterised impdef has no oracle (its result type varies with
     the parameters). Lowering its body would silently fix an
     implementation-defined result to the spec's example, so it must be cut:
     anything but the cut stub ([unreachable]) is an error. *)
  SMap.iter
    (fun n (f : func) ->
      if f.override = Some Impdef && f.return_type <> None && f.parameters <> []
         && not (SMap.mem n lean_prims)
      then
        match f.body with
        | SB_ASL { desc = S_Unreachable; _ } -> ()
        | _ ->
            die "%s: implementation-defined with width parameters: add it to cuts.txt" n)
    !funcs;
  let oracles =
    SMap.fold
      (fun n (f : func) acc ->
        if f.override = Some Impdef && f.return_type <> None && f.parameters = []
           && f.qualifier <> Some Noreturn && not (SMap.mem n lean_prims)
        then SSet.add n acc
        else acc)
      !funcs SSet.empty
  in
  { types = !types; labels = !labels; globals = !globals; funcs = !funcs; oracles }

let rec resolve env (ty : ty) =
  match ty.desc with
  | T_Named n -> (
      match SMap.find_opt n env.types with
      | Some t -> resolve env t
      | None -> die "%s: unknown type %s" (pos_str ty) n)
  | _ -> ty

(* ------------------------------------------------------------------------ *)
(* Types                                                                    *)

let rec lty env (ty : ty) =
  match ty.desc with
  | T_Int _ -> "Int"
  | T_Bits _ -> "Asl.Bits"
  | T_Bool -> "Bool"
  | T_String -> "String"
  | T_Real -> die "%s: real numbers are not supported" (pos_str ty)
  | T_Named n -> id n
  | T_Tuple [] -> "Unit"
  | T_Tuple ts -> "(" ^ String.concat " × " (List.map (lty env) ts) ^ ")"
  | T_Array (_, t) -> "(Asl.Arr " ^ lty env t ^ ")"
  | T_Enum _ | T_Record _ | T_Exception _ | T_Collection _ -> (
      (* A named type the type-checker has expanded: find it by the
         position of its declaration. *)
      let same (t : ty) = t.pos_start = ty.pos_start && t.pos_end = ty.pos_end in
      match SMap.choose_opt (SMap.filter (fun _ t -> same t) env.types) with
      | Some (n, _) -> id n
      | None -> die "%s: anonymous enumeration or record type" (pos_str ty))

(* ------------------------------------------------------------------------ *)
(* Output                                                                   *)

let buf = Buffer.create (1 lsl 20)
let out fmt = Printf.bprintf buf fmt

(** A do-block under construction: lines at an indentation. *)
type block = { mutable lines : (int * string) list }

let emit b ind s = b.lines <- (ind, s) :: b.lines

let print_block b =
  List.iter
    (fun (i, s) -> out "%s%s\n" (String.make (2 * i) ' ') s)
    (List.rev b.lines)

(* ------------------------------------------------------------------------ *)
(* Expressions                                                              *)

(** Lowering context of one subprogram. *)
type ctx = {
  env : env;
  mutable locals : SSet.t;  (** ASL locals in scope *)
  mutable ltypes : ty SMap.t;  (** their declared types *)
  mutable fresh : int;
  group : group option;  (** the recursive group being defined, if any *)
}

(** A recursive group: subprograms that call each other. Exactly one member,
    [lim], carries a [recurselimit]; every cycle passes through it (checked
    in [emit]). *)
and group = {
  lim : string;  (** the member with the limit *)
  lim_type : string;  (** its Lean type, as a function *)
  members : SSet.t;  (** the others *)
  lim_call : string;
      (** the Lean term the body being lowered calls [lim] through: in
          [lim]'s own body, [lim_rec room]; in another member's, its
          parameter [lim_param lim] *)
}

(** The type of [e], from the type-checker's annotation. Expressions it
    synthesizes itself (widths of base values, normalized bounds) may have
    none: then a variable has its declared type, and arithmetic is on
    integers. *)
let ty_of c (e : expr) =
  match e.ty_opt with
  | Some t -> t
  | None -> (
      match e.desc with
      | E_Literal (L_Int _)
      | E_Binop ((`ADD | `SUB | `MUL | `DIV | `DIVRM | `MOD | `POW | `SHL | `SHR), _, _)
        ->
          ASTUtils.integer
      | E_Var x when SMap.mem x c.ltypes -> SMap.find x c.ltypes
      | E_Var x when SMap.mem x c.env.globals -> (
          match (SMap.find x c.env.globals).ty with
          | Some t -> t
          | None -> die "global %s without a type" x)
      | _ ->
          die "%s: expression without a type annotation: %s" (pos_str e)
            (Format.asprintf "%a" PP.pp_expr e))

let declare c x t =
  c.locals <- SSet.add x c.locals;
  c.ltypes <- SMap.add x t c.ltypes

let fresh c base =
  c.fresh <- c.fresh + 1;
  Printf.sprintf "t%d_%s" c.fresh base

(** Whether a global is a field of St (as opposed to a definition). *)
let is_state_global c x =
  match SMap.find_opt x c.env.globals with
  | Some { keyword = GDK_Var | GDK_Config; _ } -> true
  | _ -> false

(** Typed registers: a register of the register file (a state global whose
    name starts with `_`) declared as a bitvector of a literal width [n] is a
    field of type `BitVec n`, so that no state has it at another width. A read
    gives the `Asl.Bits` of width [n]; a write checks the width
    (`Asl.Bits.toReg`, a model failure otherwise, which the type-checker
    excludes); the initial value's width is proved (`Asl.Bits.toBV`).

    Every register is typed except those of [untyped_regs], each with its
    reason; any other register that cannot be typed (a width that is not a
    literal, or not bits) stops the lowering. [typed_globals] are the other
    state globals typed the same way. [typed_count] pins how many are typed,
    so that a new release or slice that changes the set is noticed. *)
let untyped_regs =
  [
    ("_PC", "Rel pins its width; its write also sets krakenBranched");
    ("_SP_EL0", "Rel pins its width (Kraken's SP)");
    ("_R", "array of the GPRs; Rel pins the width of X0..X30");
    ("_Z", "SVE array of width MAX_VL; no instruction in scope uses it");
  ]

let typed_globals =
  SSet.of_list [ "PMU_EVENT_BRB_FILTRATE"; "SPESamplePreviousBranchAddress" ]

let typed_count = 56

let decl_width env (g : global_decl) =
  match g.ty with
  | Some t -> (
      match (resolve env t).desc with
      | T_Bits ({ desc = E_Literal (L_Int z); _ }, _) -> Some (Z.to_int z)
      | _ -> None)
  | None -> None

let typed_reg env x =
  match SMap.find_opt x env.globals with
  | Some ({ keyword = GDK_Var | GDK_Config; _ } as g)
    when String.length x > 1 && x.[0] = '_' ->
      if List.mem_assoc x untyped_regs then None
      else (
        match decl_width env g with
        | Some n -> Some n
        | None ->
            die
              "register %s is not bits of a literal width: type it, or add \
               it to untyped_regs with a reason"
              x)
  | Some ({ keyword = GDK_Var | GDK_Config; _ } as g)
    when SSet.mem x typed_globals -> (
      match decl_width env g with
      | Some n -> Some n
      | None -> die "typed global %s is not bits of a literal width" x)
  | _ -> None

let read_global env x =
  match typed_reg env x with
  | Some n -> Printf.sprintf "(⟨%d, (← getThe St).%s⟩ : Asl.Bits)" n (id x)
  | None -> "(← getThe St)." ^ id x

let has_bind s =
  let n = String.length s in
  let rec go i = i + 1 < n && ((s.[i] = '(' && s.[i + 1] = '\xe2') || go (i + 1)) in
  (* "(←" is '(' followed by the UTF-8 bytes of '←' (E2 86 90). *)
  go 0

let bind s = "(← " ^ s ^ ")"

let bv_lit (b : Bitvector.t) =
  let w = Bitvector.length b in
  Printf.sprintf "(Asl.Bits.lit %d %s)" w (Z.to_string (Bitvector.to_z_unsigned b))

let rec int_constraint_test c (cs : int_constraint list) v =
  (* A Lean Bool: whether the Int [v] satisfies [cs]. *)
  match cs with
  | [] -> "true"
  | _ ->
      String.concat " || "
        (List.map
           (function
             | Constraint_Exact e -> Printf.sprintf "(%s == %s)" v (expr c e)
             | Constraint_Range (a, b) ->
                 Printf.sprintf "(%s ≤ %s && %s ≤ %s)" (expr c a) v v (expr c b))
           cs)

and lower_bound c (cs : int_constraint list) =
  match cs with
  | Constraint_Exact e :: _ -> expr c e
  | Constraint_Range (a, _) :: _ -> expr c a
  | [] -> "0"

(** The slices of [e], as (lo, length) Lean terms. *)
and slice_bounds c (s : slice) =
  match s with
  | Slice_Length (lo, n) -> (expr c lo, expr c n)
  | Slice_Single i -> (expr c i, "1")
  | Slice_Range (hi, lo) ->
      let lo = expr c lo in
      (lo, Printf.sprintf "(%s - %s + 1)" (expr c hi) lo)
  | Slice_Star (f, w) ->
      let w = expr c w in
      (Printf.sprintf "(%s * %s)" (expr c f) w, w)

and slices c (base : string) (is_int : bool) (ss : slice list) =
  let one s =
    let lo, n = slice_bounds c s in
    if is_int then bind (Printf.sprintf "Asl.Int.slice %s %s %s" base lo n)
    else bind (Printf.sprintf "Asl.Bits.slice %s %s %s" base lo n)
  in
  match List.map one ss with
  | [] -> die "empty slice list"
  | [ x ] -> x
  | x :: xs -> List.fold_left (fun a b -> Printf.sprintf "(Asl.Bits.concat %s %s)" a b) x xs

(** Field [f] of a bitvector type with bitfields [bfs]: its slices, and its
    own type if it has one (nested or typed field). *)
and bitfield _c (bfs : bitfield list) f =
  match
    List.find_opt
      (function
        | BitField_Simple (n, _) | BitField_Nested (n, _, _) | BitField_Type (n, _, _) -> n = f)
      bfs
  with
  | Some (BitField_Simple (_, ss)) -> (ss, None)
  | Some (BitField_Nested (_, ss, inner)) -> (ss, Some (`Fields inner))
  | Some (BitField_Type (_, ss, t)) -> (ss, Some (`Ty t))
  | None -> die "no bitfield %s" f

and field_access c (e : expr) (base : string) f =
  let t = resolve c.env (ty_of c e) in
  match t.desc with
  | T_Record fs | T_Exception fs | T_Collection fs ->
      if List.mem_assoc f fs then Printf.sprintf "%s.%s" base (id f)
      else die "%s: no field %s" (pos_str e) f
  | T_Bits (_, bfs) ->
      let ss, _ = bitfield c bfs f in
      slices c base false ss
  | _ -> die "%s: field %s of a value that has none" (pos_str e) f

and literal c (e : expr) (l : literal) =
  match l with
  | L_Int z -> Printf.sprintf "(%s : Int)" (Z.to_string z)
  | L_Bool b -> if b then "true" else "false"
  | L_BitVector b -> bv_lit b
  | L_String s -> lean_string s
  | L_Label l -> (
      match SMap.find_opt l c.env.labels with
      | Some t -> Printf.sprintf "%s.%s" (id t) (id l)
      | None -> die "%s: unknown label %s" (pos_str e) l)
  | L_Real _ -> die "%s: real literal" (pos_str e)

and binop c (e : expr) op a b =
  let ta = resolve c.env (ty_of c a) and tb = resolve c.env (ty_of c b) in
  let x = expr c a in
  let y () = expr c b in
  let p fmt = Printf.sprintf fmt in
  match (op, ta.desc, tb.desc) with
  (* Short-circuit operators: the right operand runs only when needed. *)
  | `BAND, _, _ ->
      let y = y () in
      if has_bind y then bind (p "if %s then do pure %s else pure false" x y)
      else p "(%s && %s)" x y
  | `BOR, _, _ ->
      let y = y () in
      if has_bind y then bind (p "if %s then pure true else do pure %s" x y)
      else p "(%s || %s)" x y
  | `IMPL, _, _ ->
      let y = y () in
      if has_bind y then bind (p "if %s then do pure %s else pure true" x y)
      else p "(!%s || %s)" x y
  | `BEQ, _, _ -> p "(%s == %s)" x (y ())
  | (`EQ | `NE), T_Bits _, _ ->
      let r = p "(Asl.Bits.eq %s %s)" x (y ()) in
      if op = `EQ then r else p "(!%s)" r
  | `EQ, _, _ -> p "(%s == %s)" x (y ())
  | `NE, _, _ -> p "(%s != %s)" x (y ())
  | `LT, _, _ -> p "(decide (%s < %s))" x (y ())
  | `LE, _, _ -> p "(decide (%s ≤ %s))" x (y ())
  | `GT, _, _ -> p "(decide (%s > %s))" x (y ())
  | `GE, _, _ -> p "(decide (%s ≥ %s))" x (y ())
  | `ADD, T_Int _, _ -> p "(%s + %s)" x (y ())
  | `SUB, T_Int _, _ -> p "(%s - %s)" x (y ())
  | `MUL, T_Int _, _ -> p "(%s * %s)" x (y ())
  | `DIV, T_Int _, _ -> bind (p "Asl.div %s %s" x (y ()))
  | `DIVRM, T_Int _, _ -> bind (p "Asl.divrm %s %s" x (y ()))
  | `MOD, T_Int _, _ -> bind (p "Asl.mod %s %s" x (y ()))
  | `POW, T_Int _, _ -> bind (p "Asl.pow %s %s" x (y ()))
  | `SHL, T_Int _, _ -> bind (p "Asl.shl %s %s" x (y ()))
  | `SHR, T_Int _, _ -> bind (p "Asl.shr %s %s" x (y ()))
  | `ADD, T_Bits _, T_Int _ -> p "(Asl.Bits.addInt %s %s)" x (y ())
  | `SUB, T_Bits _, T_Int _ -> p "(Asl.Bits.subInt %s %s)" x (y ())
  | `ADD, T_Bits _, _ -> p "(Asl.Bits.add %s %s)" x (y ())
  | `SUB, T_Bits _, _ -> p "(Asl.Bits.sub %s %s)" x (y ())
  | `AND, T_Bits _, _ -> p "(Asl.Bits.and %s %s)" x (y ())
  | `OR, T_Bits _, _ -> p "(Asl.Bits.or %s %s)" x (y ())
  | `XOR, T_Bits _, _ -> p "(Asl.Bits.xor %s %s)" x (y ())
  | `BIC, T_Bits _, _ -> p "(Asl.Bits.bic %s %s)" x (y ())
  | `BV_CONCAT, _, _ -> p "(Asl.Bits.concat %s %s)" x (y ())
  | `STR_CONCAT, _, _ -> p "(toString %s ++ toString %s)" x (y ())
  | _ ->
      die "%s: unsupported operator %s" (pos_str e)
        (PP.binop_to_string op)

and call : 'a 't. ctx -> ('a, 't) t_annotated -> call -> string =
 fun c e cl ->
  let app params f =
    let args = List.map (expr c) ((if params then cl.params else []) @ cl.args) in
    String.concat " " (f :: List.map (fun a -> "(" ^ a ^ ")") args)
  in
  match SMap.find_opt cl.name lean_prims with
  | Some (`Pure f, params) -> "(" ^ app params f ^ ")"
  | Some (`Monadic f, params) -> bind (app params f)
  | None ->
      if not (SMap.mem cl.name c.env.funcs) then
        die "%s: call to unknown subprogram %s" (pos_str e) cl.name;
      match c.group with
      | Some g when cl.name = g.lim -> bind (app true g.lim_call)
      | Some g when SSet.mem cl.name g.members ->
          bind (app true (id (cl.name ^ "_with") ^ " " ^ g.lim_call))
      | _ -> bind (app true (id cl.name))

and arbitrary c (e : expr) (ty : ty) =
  let t = resolve c.env ty in
  match t.desc with
  | T_Bits (n, _) -> bind ("Asl.arbBits " ^ expr c n)
  | T_Bool -> bind "Asl.arbBool"
  | T_Int (WellConstrained (cs, _)) ->
      bind
        (Printf.sprintf "Asl.arbInt (fun v => %s) %s"
           (int_constraint_test c cs "v")
           (lower_bound c cs))
  | T_Int _ -> bind "Asl.arbInt (fun _ => true) 0"
  | T_Enum ls ->
      let n = lty c.env ty in
      bind
        (Printf.sprintf "Asl.arbEnum [%s]"
           (String.concat ", " (List.map (fun l -> n ^ "." ^ id l) ls)))
  | T_Record fs | T_Exception fs | T_Collection fs ->
      Printf.sprintf "({ %s } : %s)"
        (String.concat ", "
           (List.map (fun (f, ft) -> id f ^ " := " ^ arbitrary c e ft) fs))
        (lty c.env ty)
  | T_Tuple ts -> "(" ^ String.concat ", " (List.map (arbitrary c e) ts) ^ ")"
  | T_Array (n, et) ->
      (* Every element independently. *)
      let n = expr c n in
      let v = fresh c "arr" in
      bind
        (Printf.sprintf
           "do let mut %s : Asl.Arr %s := fun _ => default\n\
           \  for i in List.range (%s).toNat do %s := fun j => if j = i then %s else %s j\n\
           \  pure %s"
           v (lty c.env et) n v (arbitrary c e et) v v)
  | _ -> die "%s: ARBITRARY of an unsupported type" (pos_str e)

and pattern c (v : string) (vty : ty) (p : pattern) =
  match p.desc with
  | Pattern_All -> "true"
  | Pattern_Single e -> (
      match (resolve c.env vty).desc with
      | T_Bits _ -> Printf.sprintf "(Asl.Bits.eq %s %s)" v (expr c e)
      | _ -> Printf.sprintf "(%s == %s)" v (expr c e))
  | Pattern_Geq e -> Printf.sprintf "(decide (%s ≥ %s))" v (expr c e)
  | Pattern_Leq e -> Printf.sprintf "(decide (%s ≤ %s))" v (expr c e)
  | Pattern_Range (a, b) ->
      Printf.sprintf "(decide (%s ≤ %s) && decide (%s ≤ %s))" (expr c a) v v (expr c b)
  | Pattern_Mask m ->
      (* asllib prints a mask as an ASL literal, quoted ('01x'); matchMask takes the bare digits. *)
      let s = Bitvector.mask_to_canonical_string m in
      let n = String.length s in
      let s = if n >= 2 && s.[0] = '\'' && s.[n - 1] = '\'' then String.sub s 1 (n - 2) else s in
      if String.exists (fun ch -> not (ch = '0' || ch = '1' || ch = 'x')) s then
        die "unexpected mask literal %s" s;
      Printf.sprintf "(Asl.Bits.matchMask %s %s)" v (lean_string s)

and expr c (e : expr) : string =
  match e.desc with
  | E_Literal l -> literal c e l
  | E_Var x ->
      if SSet.mem x c.locals then local x
      else if is_state_global c x then read_global c.env x
      else if SMap.mem x c.env.globals then id x
      else die "%s: unknown variable %s" (pos_str e) x
  | E_ATC (e', ty) -> (
      let v = expr c e' in
      match (resolve c.env ty).desc with
      | T_Int (WellConstrained (cs, _)) ->
          let t = fresh c "atc" in
          bind
            (Printf.sprintf "do let %s := %s; Asl.checkInt %s (%s)" t v t
               (int_constraint_test c cs t))
      | T_Bits (n, _) ->
          let t = fresh c "atc" in
          bind
            (Printf.sprintf
               "do let %s := %s; if (%s.w : Int) = %s then pure %s else Asl.fail \"width\""
               t v t (expr c n) t)
      | _ -> v)
  | E_Binop (op, a, b) -> binop c e op a b
  | E_Unop (BNOT, a) -> "(!" ^ expr c a ^ ")"
  | E_Unop (NEG, a) -> "(-" ^ expr c a ^ ")"
  | E_Unop (NOT, a) -> "(Asl.Bits.not " ^ expr c a ^ ")"
  | E_Call cl -> call c e cl
  | E_Slice (e', ss) ->
      let is_int =
        match (resolve c.env (ty_of c e')).desc with T_Int _ -> true | _ -> false
      in
      slices c (expr c e') is_int ss
  | E_Cond (k, a, b) ->
      let k = expr c k and a = expr c a and b = expr c b in
      if has_bind a || has_bind b then
        bind (Printf.sprintf "if %s then do pure %s else do pure %s" k a b)
      else Printf.sprintf "(if %s then %s else %s)" k a b
  | E_GetArray (a, i) ->
      let n =
        match (resolve c.env (ty_of c a)).desc with
        | T_Array (n, _) -> expr c n
        | _ -> die "%s: indexing a non-array" (pos_str e)
      in
      bind (Printf.sprintf "Asl.Arr.get %s %s %s" (expr c a) n (expr c i))
  | E_GetField (e', f) -> field_access c e' (expr c e') f
  | E_GetFields (e', fs) ->
      let base = expr c e' in
      let parts = List.map (field_access c e' base) fs in
      List.fold_left
        (fun a b -> Printf.sprintf "(Asl.Bits.concat %s %s)" a b)
        (List.hd parts) (List.tl parts)
  | E_GetItem (e', i) ->
      let n =
        match (resolve c.env (ty_of c e')).desc with
        | T_Tuple ts -> List.length ts
        | _ -> die "%s: item of a non-tuple" (pos_str e)
      in
      (* Lean tuples nest to the right: (a, b, c) = (a, (b, c)). *)
      let rec proj k i = if i = 0 then (if k = 1 then "" else ".1") else ".2" ^ proj (k - 1) (i - 1) in
      "(" ^ expr c e' ^ ")" ^ proj n i
  | E_Record (ty, fs) ->
      Printf.sprintf "({ %s } : %s)"
        (String.concat ", " (List.map (fun (f, v) -> id f ^ " := " ^ expr c v) fs))
        (lty c.env ty)
  | E_Tuple es -> "(" ^ String.concat ", " (List.map (expr c) es) ^ ")"
  | E_Array { length = _; value } -> "(fun _ => " ^ expr c value ^ ")"
  | E_Arbitrary ty -> arbitrary c e ty
  | E_Pattern (e', (ps, kind)) ->
      let v = expr c e' in
      let v, wrap =
        if has_bind v then
          let t = fresh c "pat" in
          (t, fun body -> bind (Printf.sprintf "do let %s := %s; pure (%s)" t v body))
        else (v, fun body -> body)
      in
      let any =
        match ps with
        | [] -> "false"
        | _ -> "(" ^ String.concat " || " (List.map (pattern c v (ty_of c e')) ps) ^ ")"
      in
      wrap (match kind with Positive -> any | Negative -> "(!" ^ any ^ ")")
  | E_GetCollectionFields (x, fs) ->
      let base = "(← getThe St)." ^ id x in
      let parts = List.map (fun f -> base ^ "." ^ id f) fs in
      List.fold_left
        (fun a b -> Printf.sprintf "(Asl.Bits.concat %s %s)" a b)
        (List.hd parts) (List.tl parts)

(** The base value of a type (ASL reference: the value of a storage element
    declared without one), as a pure Lean term; [None] if computing it can
    fail (a width not known to be non-negative). *)
let rec base_value c (ty : ty) : string =
  let t = resolve c.env ty in
  match t.desc with
  | T_Bits (n, _) -> Printf.sprintf "(⟨(%s).toNat, 0⟩ : Asl.Bits)" (expr c n)
  | T_Bool -> "false"
  | T_Int (WellConstrained (cs, _)) -> lower_bound c cs
  | T_Int _ -> "(0 : Int)"
  | T_String -> "\"\""
  | T_Enum (l :: _) -> lty c.env ty ^ "." ^ id l
  | T_Record fs | T_Exception fs | T_Collection fs ->
      Printf.sprintf "({ %s } : %s)"
        (String.concat ", " (List.map (fun (f, ft) -> id f ^ " := " ^ base_value c ft) fs))
        (lty c.env ty)
  | T_Tuple ts -> "(" ^ String.concat ", " (List.map (base_value c) ts) ^ ")"
  | T_Array (_, et) -> "(fun _ => " ^ base_value c et ^ ")"
  | _ -> die "%s: no base value for this type" (pos_str ty)

(* ------------------------------------------------------------------------ *)
(* Statements                                                               *)

(** Assignment of the Lean term [v] (already bound to a name or pure) to [le]. *)
let rec assign c b ind (le : lexpr) (v : string) =
  match le.desc with
  | LE_Discard -> ()
  | LE_Var x ->
      if SSet.mem x c.locals then emit b ind (Printf.sprintf "%s := %s" (local x) v)
      else if x = "_PC" then
        (* Writing the PC is a branch: the step does not then advance it
           (Asl/Step.lean). In the slice only `BranchTo` writes it. *)
        emit b ind
          (Printf.sprintf "modifyThe St (fun s => { s with «_PC» := %s, krakenBranched := true })" v)
      else if is_state_global c x then (
        match typed_reg c.env x with
        | Some n ->
            let t = fresh c "reg" in
            emit b ind (Printf.sprintf "let %s ← Asl.Bits.toReg %d %s" t n v);
            emit b ind (Printf.sprintf "modifyThe St (fun s => { s with %s := %s })" (id x) t)
        | None -> emit b ind (Printf.sprintf "modifyThe St (fun s => { s with %s := %s })" (id x) v))
      else die "%s: assignment to %s" (pos_str le) x
  | LE_Slice (inner, ss) ->
      let cur = read_lexpr c inner in
      let t = fresh c "sl" in
      emit b ind (Printf.sprintf "let %s := %s" t cur);
      let acc = ref t in
      (* Several slices take consecutive bits of [v], the first slice the
         highest. *)
      let widths = List.map (fun s -> slice_bounds c s) ss in
      let total = String.concat " + " (List.map snd widths) in
      let off = ref (Printf.sprintf "(%s)" total) in
      List.iter
        (fun (lo, n) ->
          off := Printf.sprintf "(%s - %s)" !off n;
          let piece =
            if List.length ss = 1 then v
            else bind (Printf.sprintf "Asl.Bits.slice %s %s %s" v !off n)
          in
          let t' = fresh c "sl" in
          emit b ind
            (Printf.sprintf "let %s ← Asl.Bits.setSlice %s %s %s %s" t' !acc lo n piece);
          acc := t')
        widths;
      assign c b ind inner !acc
  | LE_SetArray (inner, i) ->
      let n =
        match le.ty_opt with
        | _ -> (
            match inner.ty_opt with
            | Some t -> (
                match (resolve c.env t).desc with
                | T_Array (n, _) -> expr c n
                | _ -> die "%s: indexing a non-array" (pos_str le))
            | None -> die "%s: untyped array" (pos_str le))
      in
      let cur = read_lexpr c inner in
      let t = fresh c "arr" in
      emit b ind (Printf.sprintf "let %s ← Asl.Arr.set %s %s %s %s" t cur n (expr c i) v);
      assign c b ind inner t
  | LE_SetField (inner, f) -> (
      let ity =
        match inner.ty_opt with
        | Some t -> resolve c.env t
        | None -> die "%s: untyped field assignment" (pos_str le)
      in
      match ity.desc with
      | T_Record _ | T_Exception _ | T_Collection _ ->
          let cur = read_lexpr c inner in
          let t = fresh c "rec" in
          emit b ind (Printf.sprintf "let %s := { %s with %s := %s }" t cur (id f) v);
          assign c b ind inner t
      | T_Bits (_, bfs) ->
          let ss, _ = bitfield c bfs f in
          assign c b ind { le with desc = LE_Slice (inner, ss) } v
      | _ -> die "%s: field %s of a value that has none" (pos_str le) f)
  | LE_SetFields (inner, fs, offs) -> (
      let ity =
        match inner.ty_opt with
        | Some t -> resolve c.env t
        | None -> die "%s: untyped field assignment" (pos_str le)
      in
      match ity.desc with
      | T_Bits (_, bfs) ->
          let ss = List.concat_map (fun f -> fst (bitfield c bfs f)) fs in
          assign c b ind { le with desc = LE_Slice (inner, ss) } v
      | T_Record _ | T_Exception _ ->
          (* Field i takes bits [start +: len] of the value (offs, from the
             type-checker). *)
          let cur = read_lexpr c inner in
          let ups =
            List.map2
              (fun f (st, ln) ->
                Printf.sprintf "%s := %s" (id f)
                  (bind (Printf.sprintf "Asl.Bits.slice %s %d %d" v st ln)))
              fs offs
          in
          let t = fresh c "rec" in
          emit b ind (Printf.sprintf "let %s := { %s with %s }" t cur (String.concat ", " ups));
          assign c b ind inner t
      | _ -> die "%s: multiple fields of an unsupported value" (pos_str le))
  | LE_Destructuring les ->
      let names = List.map (fun _ -> fresh c "d") les in
      emit b ind (Printf.sprintf "let (%s) := %s" (String.concat ", " names) v);
      List.iter2 (fun le n -> assign c b ind le n) les names
  | LE_SetCollectionFields (x, fs, offs) ->
      let ups =
        List.map2
          (fun f (st, ln) ->
            Printf.sprintf "%s := %s" (id f)
              (bind (Printf.sprintf "Asl.Bits.slice %s %d %d" v st ln)))
          fs offs
      in
      let t = fresh c "coll" in
      emit b ind
        (Printf.sprintf "let %s := { (← getThe St).%s with %s }" t (id x) (String.concat ", " ups));
      emit b ind (Printf.sprintf "modifyThe St (fun s => { s with %s := %s })" (id x) t)

(** The current value of an lexpr (for read-modify-write). *)
and read_lexpr c (le : lexpr) =
  match le.desc with
  | LE_Var x ->
      if SSet.mem x c.locals then local x
      else if is_state_global c x then read_global c.env x
      else die "%s: read of %s" (pos_str le) x
  | LE_SetField (inner, f) -> (
      let cur = read_lexpr c inner in
      match inner.ty_opt with
      | Some t -> (
          match (resolve c.env t).desc with
          | T_Record _ | T_Exception _ | T_Collection _ -> Printf.sprintf "(%s).%s" cur (id f)
          | T_Bits (_, bfs) -> slices c cur false (fst (bitfield c bfs f))
          | _ -> die "%s: field of a value that has none" (pos_str le))
      | None -> die "%s: untyped lexpr" (pos_str le))
  | LE_SetArray (inner, i) -> (
      match inner.ty_opt with
      | Some t -> (
          match (resolve c.env t).desc with
          | T_Array (n, _) ->
              bind (Printf.sprintf "Asl.Arr.get %s %s %s" (read_lexpr c inner) (expr c n) (expr c i))
          | _ -> die "%s: indexing a non-array" (pos_str le))
      | None -> die "%s: untyped lexpr" (pos_str le))
  | LE_Slice (inner, ss) -> slices c (read_lexpr c inner) false ss
  | _ -> die "%s: unsupported nested assignment" (pos_str le)

let rec stmt c b ind (s : stmt) =
  match s.desc with
  | S_Pass -> ()
  | S_Seq (a, b') ->
      stmt c b ind a;
      stmt c b ind b'
  | S_Decl (kw, item, _, init) -> (
      let v =
        match init with
        | Some e -> expr c e
        | None -> die "%s: declaration without an initial value" (pos_str s)
      in
      let m = match kw with LDK_Var -> "let mut " | LDK_Let -> "let " in
      let dty = match (s.desc, init) with
        | S_Decl (_, _, Some t, _), _ -> Some t
        | _, Some e -> e.ty_opt
        | _ -> None
      in
      match item with
      | LDI_Var x ->
          emit b ind (Printf.sprintf "%s%s := %s" m (local x) v);
          (match dty with Some t -> declare c x t | None -> c.locals <- SSet.add x c.locals)
      | LDI_Tuple xs ->
          let names =
            List.map (fun x -> if x = "-" then "_" else local x) xs
          in
          emit b ind (Printf.sprintf "%s(%s) := %s" m (String.concat ", " names) v);
          List.iter (fun x -> c.locals <- SSet.add x c.locals) xs)
  | S_Assign (le, e) ->
      let v = expr c e in
      let v =
        if has_bind v then (
          let t = fresh c "v" in
          emit b ind (Printf.sprintf "let %s := %s" t v);
          t)
        else v
      in
      assign c b ind le v
  | S_Call cl ->
      let callee = call c s cl in
      let returns =
        match SMap.find_opt cl.name c.env.funcs with
        | Some { return_type = Some _; _ } -> true
        | _ -> false
      in
      (* Drop the "(← " ... ")" wrapper of a monadic call. *)
      let n = String.length callee in
      if n > 5 && String.sub callee 0 4 = "(\xe2\x86\x90" then
        let m = String.sub callee 5 (n - 6) in
        emit b ind (if returns then "let _ ← " ^ m else m)
      else emit b ind ("let _ := " ^ callee)
  | S_Return None -> emit b ind "return ()"
  | S_Return (Some e) -> emit b ind ("return " ^ expr c e)
  | S_Cond (k, a, b') ->
      emit b ind ("if " ^ expr c k ^ " then");
      block c b (ind + 1) a;
      emit b ind "else";
      block c b (ind + 1) b'
  | S_Assert e ->
      emit b ind
        (Printf.sprintf "Asl.assert %s %s" (expr c e)
           (lean_string ("assertion at " ^ pos_str s)))
  | S_For { index_name; start_e; dir; end_e; body; limit = _ } ->
      let lo = expr c start_e and hi = expr c end_e in
      let range =
        match dir with
        | Up -> Printf.sprintf "(List.range ((%s) - (%s) + 1).toNat).map (fun k => (%s) + Int.ofNat k)" hi lo lo
        | Down -> Printf.sprintf "(List.range ((%s) - (%s) + 1).toNat).map (fun k => (%s) - Int.ofNat k)" lo hi lo
      in
      let saved = c.locals in
      declare c index_name ASTUtils.integer;
      emit b ind (Printf.sprintf "for %s in %s do" (local index_name) range);
      block c b (ind + 1) body;
      c.locals <- saved
  | S_While (k, limit, body) ->
      (* At most [limit] iterations (the loop's own limit, else a global
         bound); a loop that has not ended by then is a model failure. *)
      let lim = match limit with Some l -> expr c l | None -> "Asl.loopFuel" in
      let d = fresh c "done" in
      emit b ind (Printf.sprintf "let mut %s := false" d);
      emit b ind (Printf.sprintf "for _ in List.range ((%s : Int) + 1).toNat do" lim);
      emit b (ind + 1) (Printf.sprintf "if !%s then" (expr c k));
      emit b (ind + 2) (Printf.sprintf "%s := true" d);
      emit b (ind + 2) "break";
      block c b (ind + 1) body;
      emit b ind (Printf.sprintf "if !%s then Asl.fail \"loop limit\"" d)
  | S_Repeat (body, k, limit) ->
      let lim = match limit with Some l -> expr c l | None -> "Asl.loopFuel" in
      let d = fresh c "done" in
      emit b ind (Printf.sprintf "let mut %s := false" d);
      emit b ind (Printf.sprintf "for _ in List.range ((%s : Int) + 1).toNat do" lim);
      block c b (ind + 1) body;
      emit b (ind + 1) (Printf.sprintf "if %s then" (expr c k));
      emit b (ind + 2) (Printf.sprintf "%s := true" d);
      emit b (ind + 2) "break";
      emit b ind (Printf.sprintf "if !%s then Asl.fail \"loop limit\"" d)
  | S_Throw (e, Some tname) ->
      emit b ind (Printf.sprintf "throwExn (Exn.%s %s)" (id tname) (expr c e))
  | S_Throw (_, None) -> die "%s: rethrow is not supported" (pos_str s)
  | S_Try (body, catchers, otherwise) ->
      let e = fresh c "exn" in
      emit b ind "tryCatchExn (do";
      block c b (ind + 1) body;
      emit b (ind + 1) "pure ())";
      emit b (ind + 1) (Printf.sprintf "(fun %s => do" e);
      emit b (ind + 2) (Printf.sprintf "match %s with" e);
      List.iter
        (fun (name, tname, cs) ->
          let v = match name with Some n -> local n | None -> "_" in
          emit b (ind + 2) (Printf.sprintf "| Exn.%s %s =>" (id tname) v);
          let saved = c.locals in
          (match name with Some n -> c.locals <- SSet.add n c.locals | None -> ());
          block c b (ind + 3) cs;
          emit b (ind + 3) "pure ()";
          c.locals <- saved)
        catchers;
      (match otherwise with
      | Some o ->
          emit b (ind + 2) "| _ =>";
          block c b (ind + 3) o;
          emit b (ind + 3) "pure ()"
      | None -> emit b (ind + 2) (Printf.sprintf "| _ => throwExn %s" e));
      emit b (ind + 1) ")"
  | S_Print _ -> ()
  | S_Unreachable ->
      emit b ind (Printf.sprintf "Asl.unreachable %s" (lean_string ("unreachable at " ^ pos_str s)))
  | S_Pragma _ -> ()

(** A nested block, with at least one statement. *)
and block c b ind (s : stmt) =
  let saved = c.locals in
  let before = List.length b.lines in
  stmt c b ind s;
  if List.length b.lines = before then emit b ind "pure ()";
  c.locals <- saved

(* ------------------------------------------------------------------------ *)
(* Declarations                                                             *)

(** Dependencies of a declaration, by name. *)
let deps (d : decl) =
  DependencyAnalysis.NameSet.fold
    (fun n acc ->
      match n with
      | DependencyAnalysis.Name.Subprogram s | DependencyAnalysis.Name.Other s -> SSet.add s acc)
    (DependencyAnalysis.used_identifiers_decl d)
    SSet.empty

(** Strongly connected components of a graph, in dependency order (Tarjan). *)
let sccs (nodes : string list) (succ : string -> string list) =
  let index = Hashtbl.create 64 and low = Hashtbl.create 64 in
  let on = Hashtbl.create 64 and stack = ref [] and n = ref 0 and res = ref [] in
  let rec visit v =
    Hashtbl.replace index v !n;
    Hashtbl.replace low v !n;
    incr n;
    stack := v :: !stack;
    Hashtbl.replace on v ();
    List.iter
      (fun w ->
        if not (Hashtbl.mem index w) then (
          visit w;
          Hashtbl.replace low v (min (Hashtbl.find low v) (Hashtbl.find low w)))
        else if Hashtbl.mem on w then
          Hashtbl.replace low v (min (Hashtbl.find low v) (Hashtbl.find index w)))
      (succ v);
    if Hashtbl.find low v = Hashtbl.find index v then (
      let rec pop acc =
        match !stack with
        | w :: rest ->
            stack := rest;
            Hashtbl.remove on w;
            if w = v then w :: acc else pop (w :: acc)
        | [] -> acc
      in
      res := pop [] :: !res)
  in
  List.iter (fun v -> if not (Hashtbl.mem index v) then visit v) nodes;
  List.rev !res

let emit_type env n (ty : ty) =
  match ty.desc with
  | T_Enum ls ->
      out "inductive %s where\n" (id n);
      List.iter (fun l -> out "  | %s\n" (id l)) ls;
      out "  deriving DecidableEq, Repr, Inhabited\n\n";
      out "/-- Every label of `%s`. -/\ndef %s.all : List %s := [%s]\n\n" n (id n) (id n)
        (String.concat ", " (List.map (fun l -> id n ^ "." ^ id l) ls))
  | T_Record fs | T_Exception fs | T_Collection fs ->
      out "structure %s where\n" (id n);
      List.iter (fun (f, t) -> out "  %s : %s\n" (id f) (lty env t)) fs;
      out "  deriving Inhabited\n\n"
  | _ -> out "abbrev %s := %s\n\n" (id n) (lty env ty)

(** The binders of [f]'s parameters and arguments, and its result type. *)
let signature env (f : func) =
  let binders =
    List.map (fun p -> Printf.sprintf "(%s : Int)" (local (fst p))) f.parameters
    @ List.map (fun (a, t) -> Printf.sprintf "(%s : %s)" (local a) (lty env t)) f.args
  in
  let ret = match f.return_type with Some t -> lty env t | None -> "Unit" in
  (binders, ret)

(** The type of [f] as a function. *)
let fun_type env (f : func) =
  let _, ret = signature env f in
  String.concat ""
    (List.map (fun _ -> "Int → ") f.parameters
    @ List.map (fun (_, t) -> lty env t ^ " → ") f.args)
  ^ "M " ^ ret

(** The parameter through which a group's other members call [lim]. *)
let lim_param lim = id ("lim_" ^ lim)

(** [f]'s [recurselimit], which must be a positive literal. *)
let recurse_limit (f : func) =
  match f.recurse_limit with
  | Some { desc = E_Literal (L_Int z); _ } when Z.gt z Z.zero -> Z.to_int z
  | Some _ -> die "%s: recurselimit is not a positive literal" f.name
  | None -> die "%s: no recurselimit" f.name

(** [f] as a Lean definition. In a recursive group [g] (the spec's
    subprograms that call each other; ASL_FINDINGS.md, finding 9), the member
    with the [recurselimit], [lim], becomes [lim_rec room]: [room] is how
    many more activations of [lim] may start, so each activation takes one
    and a call with none left is a model failure, as in [aslref]. Every other
    member [f] becomes [f_with], which takes the current [lim_rec room] as a
    parameter. The members other than [lim] call each other without a cycle
    (checked in [emit]), so [lim_rec] is structurally recursive on [room]
    and needs no other bound. *)
let emit_func ?group env (f : func) =
  let c = { env; locals = SSet.empty; ltypes = SMap.empty; fresh = 0; group } in
  let params = List.map fst f.parameters in
  let args = f.args in
  List.iter (fun p -> declare c p ASTUtils.integer) params;
  List.iter (fun (a, t) -> declare c a t) args;
  let binders, ret = signature env f in
  let head = String.concat " " (id f.name :: binders) in
  (* The body as a block, its statements at [indent]. *)
  let lower_body indent body =
    let b = { lines = [] } in
    stmt c b indent body;
    if b.lines = [] then emit b indent "pure ()";
    b
  in
  if SSet.mem f.name env.oracles then
    out "def %s : M %s := do\n  return (← getThe St).%s%s\n\n" head ret
      (id ("oracle_" ^ f.name))
      (String.concat "" (List.map (fun (a, _) -> " " ^ local a) args))
  else
    match (f.body, group) with
    | SB_Primitive _, _ -> ()
    | SB_ASL body, None ->
        (* An ordinary subprogram. *)
        out "def %s : M %s := do\n" head ret;
        print_block (lower_body 1 body);
        out "\n"
    | SB_ASL body, Some g when f.name = g.lim ->
        (* The member with the limit: one activation per unit of [room]. *)
        out "def %s : M %s :=\n"
          (String.concat " " ((id (f.name ^ "_rec") ^ " (room : Nat)") :: binders)) ret;
        out "  match room with\n";
        out "  | 0 => StateT.lift (Asl.fail %s)\n" (lean_string ("recursion limit in " ^ f.name));
        out "  | room + 1 => do\n";
        print_block (lower_body 2 body);
        out "\n"
    | SB_ASL body, Some g ->
        (* Another member: not recursive; calls [lim] through its parameter. *)
        out "def %s : M %s := do\n"
          (String.concat " "
             ((id (f.name ^ "_with") ^ Printf.sprintf " (%s : %s)" (lim_param g.lim) g.lim_type)
             :: binders))
          ret;
        print_block (lower_body 1 body);
        out "\n"

(** The entry point of a member of a recursive group. No activation of
    [lim] is live when the group is entered from outside it, so [limit] of
    them may start. *)
let emit_rec_entry env ~lim ~limit (f : func) =
  let binders, ret = signature env f in
  let call =
    if f.name = lim then Printf.sprintf "%s %d" (id (f.name ^ "_rec")) limit
    else Printf.sprintf "%s (%s %d)" (id (f.name ^ "_with")) (id (lim ^ "_rec")) limit
  in
  out "def %s : M %s :=\n  %s\n\n"
    (String.concat " " (id f.name :: binders)) ret
    (String.concat " " (call :: List.map local (List.map fst f.parameters @ List.map fst f.args)))

let emit ?(classes = []) env (ast : t) =
  out "module\n\npublic import KrakenASL.Asl.Env\n\n";
  out "/-! Generated by bugfinders/KrakenASL/translate/ocaml/lower.ml from Arm's ASL; do not edit. -/\n\n";
  out "set_option linter.unusedVariables false\n\n";
  out "@[expose] public section\n\nnamespace KrakenASL.Spec\n\nopen KrakenASL\n\n";
  (* Types, in dependency order. *)
  let tdecls = SMap.bindings env.types |> List.map fst in
  (* The named types a type refers to (widths and constraints need no
     types, only constants, which are definitions). *)
  let rec names (t : ty) acc =
    match t.desc with
    | T_Named m -> SSet.add m acc
    | T_Tuple ts -> List.fold_left (fun acc t -> names t acc) acc ts
    | T_Array (_, t) -> names t acc
    | T_Record fs | T_Exception fs | T_Collection fs ->
        List.fold_left (fun acc (_, t) -> names t acc) acc fs
    | T_Bits (_, bfs) ->
        let rec bf acc = function
          | BitField_Simple _ -> acc
          | BitField_Nested (_, _, inner) -> List.fold_left bf acc inner
          | BitField_Type (_, _, t) -> names t acc
        in
        List.fold_left bf acc bfs
    | _ -> acc
  in
  let tdeps n =
    SSet.elements (SSet.remove n (names (SMap.find n env.types) SSet.empty))
  in
  List.iter
    (function
      | [ n ] -> emit_type env n (SMap.find n env.types)
      | ns -> die "recursive types: %s" (String.concat " " ns))
    (sccs tdecls tdeps);
  (* Exceptions. *)
  let excs =
    SMap.filter (fun _ (t : ty) -> match t.desc with T_Exception _ -> true | _ -> false) env.types
  in
  out "inductive Exn where\n";
  SMap.iter (fun n _ -> out "  | %s (e : %s)\n" (id n) (id n)) excs;
  out "  deriving Inhabited\n\n";
  (* The state. *)
  out "structure St where\n";
  let typed = ref 0 in
  SMap.iter
    (fun _ (g : global_decl) ->
      match (g.keyword, g.ty) with
      | (GDK_Var | GDK_Config), Some t -> (
          match typed_reg env g.name with
          | Some n ->
              incr typed;
              out "  %s : BitVec %d\n" (id g.name) n
          | None -> out "  %s : %s\n" (id g.name) (lty env t))
      | (GDK_Var | GDK_Config), None -> die "global %s without a type" g.name
      | _ -> ())
    env.globals;
  let is_state x =
    match SMap.find_opt x env.globals with
    | Some { keyword = GDK_Var | GDK_Config; _ } -> true
    | _ -> false
  in
  List.iter
    (fun (x, _) ->
      if not (is_state x) then die "untyped register %s is not in the slice" x)
    untyped_regs;
  SSet.iter
    (fun x -> if not (is_state x) then die "typed global %s is not in the slice" x)
    typed_globals;
  if !typed <> typed_count then
    die "%d typed registers and globals, expected %d (typed_count)" !typed
      typed_count;
  SSet.iter
    (fun n ->
      let f = SMap.find n env.funcs in
      let args = List.map (fun (_, t) -> lty env t ^ " → ") f.args in
      out "  %s : %s%s\n" (id ("oracle_" ^ n)) (String.concat "" args)
        (lty env (Option.get f.return_type)))
    env.oracles;
  out "  /-- Kraken's data memory (bugfinders/KrakenASL/Asl/Env.lean). -/\n  mem : Asl.Mem := ∅\n";
  out "  /-- Whether the instruction has written the PC (a branch); set by every write of `_PC`. -/\n";
  out "  krakenBranched : Bool := false\n";
  out "  deriving Inhabited\n\n";
  (* The state the spec starts in: each global's initial value, else its
     base value; each oracle answers its result type's base value. The
     theorems quantify over all states; this one serves the aslref
     differential test, whose harness supplies the same oracle answers. *)
  let c0 = { env; locals = SSet.empty; ltypes = SMap.empty; fresh = 0; group = None } in
  out "/-- The state the spec starts in (`aslref`'s initial global values). -/\n";
  out "def St.init : St where\n";
  SMap.iter
    (fun _ (g : global_decl) ->
      match (g.keyword, g.ty) with
      | (GDK_Var | GDK_Config), Some t ->
          let v =
            match g.initial_value with
            | Some e ->
                let v = expr c0 e in
                if has_bind v then base_value c0 t else v
            | None -> base_value c0 t
          in
          let v =
            match typed_reg env g.name with
            | Some n -> Printf.sprintf "(Asl.Bits.toBV %d %s (by decide))" n v
            | None -> v
          in
          out "  %s := %s\n" (id g.name) v
      | _ -> ())
    env.globals;
  SSet.iter
    (fun n ->
      let f = SMap.find n env.funcs in
      let ret = base_value c0 (Option.get f.return_type) in
      out "  %s := %s\n" (id ("oracle_" ^ n))
        (String.concat "" (List.map (fun _ -> "fun _ => ") f.args) ^ ret))
    env.oracles;
  out "\n";
  out "abbrev M := Asl.M St Exn\n\n";
  out "def throwExn {α} (e : Exn) : M α := Asl.throwExn e\n";
  out "def tryCatchExn {α} (x : M α) (h : Exn → M α) : M α := Asl.tryCatchExn x h\n";
  out "def krakenMemMapped (a : Asl.Bits) (n : Int) : M Bool := Asl.memMapped St.mem a n\n";
  out "def krakenMemRead (n : Int) (a : Asl.Bits) : M Asl.Bits := Asl.memRead St.mem n a\n";
  out "def krakenMemWrite (n : Int) (a v : Asl.Bits) : M Unit :=\n";
  out "  Asl.memWrite St.mem (fun s m => { s with mem := m }) n a v\n\n";
  (* Constants, then functions, in dependency order. *)
  let fdecls =
    List.filter_map
      (fun d ->
        match d.desc with
        | D_Func f -> Some (f.name, d)
        | D_GlobalStorage { keyword = GDK_Constant | GDK_Let; name; _ } -> Some (name, d)
        | _ -> None)
      ast
  in
  let ftable = Hashtbl.create 1024 in
  List.iter (fun (n, d) -> Hashtbl.replace ftable n d) fdecls;
  let fdeps0 n =
    SSet.elements (SSet.filter (fun m -> Hashtbl.mem ftable m) (deps (Hashtbl.find ftable n)))
  in
  let fdeps n = List.filter (fun m -> m <> n) (fdeps0 n) in
  let names = List.sort_uniq compare (List.map fst fdecls) in
  List.iter
    (fun scc ->
      let emit_one n =
        match (Hashtbl.find ftable n).desc with
        | D_Func f -> emit_func env f
        | D_GlobalStorage { name; ty; initial_value = Some e; _ } ->
            let c = { env; locals = SSet.empty; ltypes = SMap.empty; fresh = 0; group = None } in
            let t = match ty with Some t -> t | None -> ty_of c e in
            let v = expr c e in
            if has_bind v then die "constant %s needs computation: %s" name v;
            out "def %s : %s := %s\n\n" (id name) (lty env t) v
        | _ -> die "global %s without a value" n
      in
      match scc with
      | [ n ] when not (List.mem n (fdeps0 n)) -> emit_one n
      | ns -> (
          let fs =
            List.map
              (fun n ->
                match (Hashtbl.find ftable n).desc with
                | D_Func f -> f
                | _ -> die "recursive constant %s" n)
              ns
          in
          match List.filter (fun (f : func) -> f.recurse_limit <> None) fs with
          | [] -> die "recursion without a recurselimit: %s" (String.concat " " ns)
          | _ :: _ :: _ as l ->
              die "several recurselimits in one recursive group: %s"
                (String.concat " " (List.map (fun (f : func) -> f.name) l))
          | [ lf ] ->
              let lim = lf.name and limit = recurse_limit lf in
              let members = SSet.remove lim (SSet.of_list ns) in
              (* Without [lim] the group must have no cycle: then every
                 cycle passes through [lim], and its limit bounds them all.
                 The members are emitted callees first. *)
              let order =
                List.map
                  (function
                    | [ n ] when not (List.mem n (fdeps0 n)) -> n
                    | ms ->
                        die "recursion that avoids %s's recurselimit: %s" lim
                          (String.concat " " ms))
                  (sccs (SSet.elements members) (fun n ->
                       List.filter (fun m -> SSet.mem m members) (fdeps0 n)))
              in
              let find n = List.find (fun (f : func) -> f.name = n) fs in
              let group lim_call = { lim; lim_type = fun_type env lf; members; lim_call } in
              (* The other members, callees first, each taking [lim] as a parameter;
                 then [lim], which passes itself with one less room; then the
                 entry points. *)
              List.iter (fun n -> emit_func ~group:(group (lim_param lim)) env (find n)) order;
              emit_func ~group:(group (Printf.sprintf "(%s room)" (id (lim ^ "_rec")))) env lf;
              List.iter (fun n -> emit_rec_entry env ~lim ~limit (find n)) (lim :: order)))
    (sccs names fdeps);
  (* The instruction classes: one constructor each, with its function. *)
  if classes <> [] then (
    out "/-- The instruction classes KrakenASL covers (`translate/roots.txt`). -/\n";
    out "inductive Cls where\n";
    List.iter (fun n -> out "  | %s\n" (id n)) classes;
    out "  deriving DecidableEq, Repr, Inhabited\n\n";
    out "/-- The class's function: decode the fields of the word, then execute. -/\n";
    out "def Cls.run : Cls → Asl.Bits → M Unit\n";
    List.iter
      (fun n ->
        if not (SMap.mem n env.funcs) then die "class %s has no function" n;
        out "  | .%s => KrakenASL.Spec.%s\n" (id n) (id n))
      classes;
    out "\n";
    out "/-- The class's function name. -/\ndef Cls.name : Cls → String\n";
    List.iter (fun n -> out "  | .%s => %s\n" (id n) (lean_string n)) classes;
    out "\n";
    out "/-- Every class. -/\ndef Cls.all : List Cls := [";
    out "%s" (String.concat ", " (List.map (fun n -> "." ^ id n) classes));
    out "]\n\n");
  (* The instruction functions by name, for the differential test. *)
  out "/-- Each instruction class's function (`instr_<page>[_<class>]`), by name. -/\n";
  out "def instrTable : List (String × (Asl.Bits → M Unit)) := [\n";
  let instrs =
    List.filter
      (fun n -> String.length n > 6 && String.sub n 0 6 = "instr_")
      (List.map fst (SMap.bindings env.funcs))
  in
  out "%s]\n\n"
    (String.concat ",\n" (List.map (fun n -> Printf.sprintf "  (%s, %s)" (lean_string n) (id n)) instrs));
  out "end KrakenASL.Spec\n"

(** The declarations reachable from those of [files]: the standard library
    and the primitives are added whole by the type-checker, and only the
    parts the input uses are translated. *)
let reachable files (ast : t) =
  let by_name = Hashtbl.create 4096 in
  List.iter (fun d -> Hashtbl.add by_name (ASTUtils.identifier_of_decl d) d) ast;
  let seen = Hashtbl.create 4096 in
  let rec go n =
    if not (Hashtbl.mem seen n) then (
      Hashtbl.replace seen n ();
      List.iter (fun d -> SSet.iter go (deps d)) (Hashtbl.find_all by_name n))
  in
  List.iter
    (fun d -> if List.mem d.pos_start.Lexing.pos_fname files then go (ASTUtils.identifier_of_decl d))
    ast;
  List.filter (fun d -> Hashtbl.mem seen (ASTUtils.identifier_of_decl d)) ast

let () =
  let o = ref "" and files = ref [] and roots = ref "" in
  Arg.parse
    [ ("-o", Arg.Set_string o, "output Lean file");
      ("--roots", Arg.Set_string roots, "instruction classes: one function name per line") ]
    (fun f -> files := f :: !files) "lower -o OUT.lean [--roots FILE] FILES...";
  let files = List.rev !files in
  let ast = reachable files (load files) in
  let env = build_env ast in
  let classes =
    if !roots = "" then []
    else
      In_channel.with_open_text !roots In_channel.input_lines
      |> List.filter_map (fun l ->
             let l = match String.index_opt l '#' with Some i -> String.sub l 0 i | None -> l in
             match String.trim l with "" -> None | s -> Some s)
  in
  emit ~classes env ast;
  Out_channel.with_open_text !o (fun oc -> Buffer.output_buffer oc buf)
