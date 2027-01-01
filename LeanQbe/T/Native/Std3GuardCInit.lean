/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public meta import Lean
public meta import LeanQbe.T.Native.Std3GuardC
/-!
# `@[init]`, CAF, Pure Callback, and Attribute Callback `.c` Verifier (`Std3GuardCInit`)

Companion TCB module to `LeanQbe.T.Native.Std3GuardC` (`Lean` + `Std3GuardC` imports only, zero
`unsafe`, zero `@[extern]`, zero custom axioms). Enforces:
1. Strict positive C-body allowlist (`chkSafeInitC`) on every `@[init]` function and helper.
2. Hardened flow-sensitive exclusivity/bounds/del checks on `chkPureCbC` (matching `Std3GuardC`).
3. Exact per-declaration positive allowlist for non-pure-data `Lean.*` modules in `buildStdIrSymsC`
   (`[R7-P0-1]`: zero module-wide denylists on `Lean.Attributes`, `Lean.ScopedEnvExtension`,
   `Lean.Environment`, `Lean.MonadEnv`, `Lean.CoreM`, `Lean.Meta.*`, `Lean.Elab.*`, etc.).
4. All loaded modules (including cross-module attribute/pure callbacks) undergo full `chkModCSrc`
   verification (`stepFnLineC` + `IR.Decl` mutation cross-check — zero callback exemption).
-/
set_option autoImplicit false
namespace LeanQbe.T.Native.Std3GuardCInit
public meta section
open Lean Std LeanQbe.T.Native.Std3GuardC
abbrev HN := HashSet Name
abbrev MN (α : Type) := HashMap Name α
private abbrev SS := HashSet String
private abbrev MS (α : Type) := HashMap String α
private initialize modCCa : Mutex (HashMap (System.FilePath × UInt64 × Int × UInt32 × Name)
    (Option Name × Option MCData × Array Name × Array Name)) ← Mutex.new {}
private def collectStaticFunsC (dC : MCData) (rootSym : String) : Array String := Id.run do
  let mut (stk, seen, out) : Array String × SS × Array String := (#[rootSym], {}, #[])
  while !stk.isEmpty do
    let x := stk.back!; stk := stk.pop; if seen.contains x then continue else seen := seen.insert x
    if let some t := dC.pM[x]? then if !seen.contains t then stk := stk.push t
    if let some f := dC.vFun[x]? then if !out.contains f then out := out.push f
    if let some rs := dC.vRef[x]? then for r in rs do if !seen.contains r then stk := stk.push r
  return out
private partial def collectInitFnCbsCGo (dC : MCData) (isMR : String → Bool) (fuel : Nat)
    (fnS : String) (act : SS) : StateM (MS (Array String × Bool))
      (Option (Array String × Bool × Bool)) := do
  if act.contains fnS then return some (#[], false, true)
  if let some hit := (← get)[fnS]? then return some (hit.1, hit.2, false)
  let some bd := if fuel == 0 then none else dC.fM[fnS]? | return none
  let (act', pA) := (act.insert fnS, fun (a xs : Array String) =>
    xs.foldl (fun r x => if r.contains x then r else r.push x) a)
  let mut (out, hasR, cyc) : Array String × Bool × Bool := (#[], false, false)
  for l0 in bd.splitOn "\n" do match stripConstCast dC (tokC l0.trimAscii.toString) with
    | #[_, "=", lt, ";"] =>
      if dC.pM.contains lt then out := pA out (collectStaticFunsC dC lt)
      else if isMR lt then hasR := true
    | #[_, "=", "lean_alloc_closure", "(", "(", "void", "*", ")", "(", f, ")", ",", _, ",", _, ")",
        ";"] => if isCId f && !out.contains f then out := out.push f
    | #[_, "=", _, "(", "&", s1, ",", "&", _, ",", _, ")", ";"] =>
      let some (cs, r, c) ← collectInitFnCbsCGo dC isMR (fuel - 1) ("_init_" ++ s1) act'
        | return none
      out := pA out cs; hasR := hasR || r; cyc := cyc || c
    | ts => if ts.size >= 6 && ts[0]!.startsWith "v_" && ts[1]! == "=" && ts[3]! == "(" &&
        ts[ts.size - 2]! == ")" && ts[ts.size - 1]! == ";" && !ts[2]!.startsWith "_init_" &&
        dC.fM.contains ts[2]! then
      let some (cs, r, c) ← collectInitFnCbsCGo dC isMR (fuel - 1) ts[2]! act' | return none
      out := pA out cs; hasR := hasR || r; cyc := cyc || c
  if !cyc then modify (·.insert fnS (out, hasR))
  return some (out, hasR, cyc)
private def collectInitFnCbsC (dC : MCData) (isMR : String → Bool) (fuel : Nat) (fnS : String) :=
  ((collectInitFnCbsCGo dC isMR fuel fnS {}).run' {}).map fun (a, b, _) => (a, b)
private def propCbsC (dC : MCData) (isMR : String → Bool) (pToks : Array (Array String))
    (vCbs0 : MS (Array String)) (vRefT0 : SS) : Option (MS (Array String) × SS) := do
  let mC (m : MS (Array String)) (k : String) (xs : Array String) :=
    if xs.isEmpty then (m, false) else let cur := m[k]?.getD #[]
      let nxt := xs.foldl (fun a x => if a.contains x then a else a.push x) cur
      if nxt.size == cur.size then (m, false) else (m.insert k nxt, true)
  let aT (s : SS) (k : String) := if s.contains k then (s, false) else (s.insert k, true)
  let prop (dst src : String) (m : MS (Array String)) (s : SS) (c : Bool) :=
    let (m1, c1) := (m[src]?).elim (m, c) fun cs => let (m', c') := mC m dst cs; (m', c || c')
    let (s1, c2) := if s.contains src then let (s', c') := aT s dst; (s', c1 || c') else (s, c1)
    (m1, s1, c2)
  let mut (vCbs, vRefT, chg) := (vCbs0, vRefT0, true); while chg do
    chg := false; for ts in pToks do match ts with
      | #[v, "=", lt, ";"] => if v.startsWith "v_" then
        if dC.pM.contains lt then
          let (m', c) := mC vCbs v (collectStaticFunsC dC lt); vCbs := m'; chg := chg || c
        if isMR lt then let (s', c) := aT vRefT v; vRefT := s'; chg := chg || c
        let (m', s', c) := prop v lt vCbs vRefT chg; vCbs := m'; vRefT := s'; chg := c
      | #[v, "=", _, "(", "&", s1, ",", "&", _, ",", _, ")", ";"] => if v.startsWith "v_" then
        let some (cs, rt) := collectInitFnCbsC dC isMR 256 ("_init_" ++ s1) | none
        let (m', c1) := mC vCbs v cs; vCbs := m'; chg := chg || c1
        if rt then let (s', c2) := aT vRefT v; vRefT := s'; chg := chg || c2
      | #[v, "=", "lean_alloc_closure", "(", "(", "void", "*", ")", "(", f, ")", ",", _, ",", _,
          ")", ";"] => if v.startsWith "v_" then
        let (m', c) := mC vCbs v #[f]; vCbs := m'; chg := chg || c
      | #["lean_ctor_set", "(", r0, ",", _, ",", fv, ")", ";"]
      | #["lean_closure_set", "(", r0, ",", _, ",", fv, ")", ";"] =>
        let (m', s', c) := prop r0 fv vCbs vRefT chg; vCbs := m'; vRefT := s'; chg := c
      | #[v, "=", "lean_ctor_get", "(", a, ",", _, ")", ";"] => if v.startsWith "v_" then
        let (m', s', c) := prop v a vCbs vRefT chg; vCbs := m'; vRefT := s'; chg := c
      | #[v, "=", "lean_array_push", "(", a, ",", b, ")", ";"] => if v.startsWith "v_" then
        let (m1, s1, c1) := prop v a vCbs vRefT chg
        let (m2, s2, c2) := prop v b m1 s1 c1; vCbs := m2; vRefT := s2; chg := c2
      | #[v, "=", op, "(", a, ")", ";"] =>
        if v.startsWith "v_" &&
            #["lean_st_mk_ref", "lean_st_ref_take", "lean_st_ref_get"].contains op then
          let (m1, s1, c1) := prop v a vCbs vRefT chg; let (s2, c2) := aT s1 v
          vCbs := m1; vRefT := s2; chg := c1 || c2
      | #[v, "=", op, "(", r, ",", a, ")", ";"] =>
        if v.startsWith "v_" &&
            #["lean_st_ref_put", "lean_st_ref_set", "lean_st_ref_swap"].contains op then
          let (m1, s1, c1) := prop r a vCbs vRefT chg; let (s2, c2) := aT s1 v
          let (s3, c3) := aT s2 r; let (m2, s4, c4) := if op == "lean_st_ref_swap" then
            prop v r m1 s3 (c1 || c2 || c3) else (m1, s3, c1 || c2 || c3)
          vCbs := m2; vRefT := s4; chg := c4
      | _ => if ts.size >= 6 && ts[0]!.startsWith "v_" && ts[1]! == "=" && ts[3]! == "(" &&
          ts[ts.size - 2]! == ")" && ts[ts.size - 1]! == ";" &&
          #["lean_mk_array", "l_Std_Mutex_new___redArg",
            "l___private_Init_ShareCommon_0__ShareCommon_Internal_mkStateImpl"].contains ts[2]! then
        let (v, op, inn) := (ts[0]!, ts[2]!, ts.extract 4 (ts.size - 2))
        if op == "l_Std_Mutex_new___redArg" then
          let (s', c) := aT vRefT v; vRefT := s'; chg := chg || c
        for k in [:inn.size] do if k % 2 == 0 then
          let (m', s', c) := prop v inn[k]! vCbs vRefT chg; vCbs := m'; vRefT := s'; chg := c
  return (vCbs, vRefT)
private partial def isPureTrivC (dC : MCData) (fuel : Nat) (allowHelpers : Bool) (fnS : String)
    (ps : Array String) (allowExtGlob : Bool := true) (isMR : String → Bool := fun _ => false) :
    StateM (MS (Option Bool)) (Option Bool) := do
  if let some h := (← get)[fnS]? then return h
  let some bd := if fuel == 0 then none else dC.fM[fnS]? | return none
  modify (·.insert fnS none); let (eS, eM, eC) : SS × MS Nat × MS (Nat × Nat × Nat) := ({}, {}, {})
  let mut (vs, gV, ct, cl, ar, rO, rA) := (eS, eS, eC, eM, eM, false, false)
  for p in ps do vs := vs.insert p; gV := gV.insert p
  let hP (o p w : String) := o.startsWith p && (w.splitOn " ").contains (o.drop p.length).toString
  let pA (v : SS) a := isNumLitC a || v.contains a || (a.startsWith "\"" && a.endsWith "\"")
  let uA (m : MS Nat) a := (m[a]?).elim m fun r => if r >= 999999 then m else m.insert a (r - 1)
  let op1 (op : String) := hP op "lean_" ("box box_uint32 box_uint64 box_usize box_float" ++
    " box_float32 unsigned_to_nat cstr_to_nat nat_to_int int_neg int8_of_nat int16_of_nat" ++
    " int32_of_nat int64_of_nat isize_of_nat uint8_of_nat uint16_of_nat uint32_of_nat" ++
    " uint64_of_nat usize_of_nat float_of_nat float32_of_nat uint32_of_nat_mk uint64_of_nat_mk" ++
    " mk_io_user_error") || hP op "l_Lean_" ("Name_mkStr1 mkAtom mkIdent mkNatLit mkBVar" ++
    " Level_ofNat Level_succ___override Expr_sort___override MessageData_ofFormat") ||
    op == "l_String_toRawSubstring_x27" || op == "l_Array_mkArray1___redArg"
  let opN (op : String) := hP op "lean_" ("nat_add nat_sub nat_mul nat_pow nat_shiftl mk_array" ++
    " uint32_lor uint32_land uint32_shift_left uint64_lor uint64_land uint64_shift_left" ++
    " float_of_scientific mk_string_unchecked") || hP op "l_Lean_" ("mkConst mkApp mkAppB mkApp3"
    ++ " Expr_const___override Expr_app___override mkApp4 mkApp5 mkApp6 mkLambda mkForall" ++
    " Name_str___override Name_num___override") || hP op "l_Lean_Name_mkStr" "2 3 4 5 6 7 8" ||
    hP op "l_Lean_Syntax_node" "1 2 3 4 5 6 7 8 9 10" || op == "l_BitVec_ofNat" ||
    op == "l_List_appendTR___redArg" || (op.startsWith "l_Array_mkArray" &&
      op.endsWith "___redArg" && ("2 3 4 5 6 7 8".splitOn " ").contains
        ((op.drop 15).dropEnd 9).toString)
  for l0 in bd.splitOn "\n" do
    let ln := l0.trimAscii.toString; if isDeclLineC ln then continue
    if let some (op, rv, rk) := parseRcLineC ln then
      if gV.contains rv && op.startsWith "lean_dec" then return none
      if op.startsWith "lean_inc" then ct := ct.erase rv; cl := cl.erase rv
      if let some rc := ar[rv]? then if rc < 999999 then
        if op == "lean_inc" || op == "lean_inc_ref" then ar := ar.insert rv (rc + 1)
        else if op == "lean_inc_n" || op == "lean_inc_ref_n" then
          if let some k := rk.toNat? then ar := ar.insert rv (rc + k)
        else if op.startsWith "lean_dec" then ar := ar.insert rv (rc - 1)
      continue
    if ln == "{" || ln == "}" then cl := {}; continue
    if ["", "_start:"].elem ln || ["static ", "LEAN_EXPORT "].any (ln.startsWith ·) then continue
    if rO then return none
    let ts := stripConstCast dC (tokC ln); if ts.size >= 4 && ts[1]! == "=" then
      let v := ts[0]!; if !v.startsWith "v_" || vs.contains v then return none
      ct := ct.erase v; cl := cl.erase v; ar := ar.erase v; gV := gV.erase v
    match ts with
    | #[v, "=", lt, ";"] =>
      if !v.startsWith "v_" then return none
      cl := cl.erase lt; ct := ct.erase lt
      if isNumLitC lt || dC.pM.contains lt || vs.contains lt then
        vs := vs.insert v; if gV.contains lt then gV := gV.insert v
        if let some rc := ar[lt]? then if rc >= 1 then ar := (uA ar lt).insert v 1
        if (dC.pM[lt]?.bind (dC.vTy[·]?)) == some "lean_array_object" then ar := ar.insert v 999999
      else if isCId lt && (allowExtGlob || isMR lt ||
          #["l_Lean_NameSet_empty", "l_Lean_ShareCommon_objectFactory"].contains lt) then
        vs := vs.insert v; gV := gV.insert v
      else return none
    | #[v, "=", "-", lt, ";"] =>
      if !v.startsWith "v_" || !isNumLitC lt then return none else vs := vs.insert v
    | #[v, "=", op, "(", "&", s1, ",", "&", sO, ",", iS, ")", ";"] =>
      if !v.startsWith "v_" || !op.startsWith "lean_" || !op.endsWith "_once" ||
          sO != s1 ++ "_once" || iS != "_init_" ++ s1 then return none
      let some iA ← isPureTrivC dC (fuel - 1) allowHelpers ("_init_" ++ s1) #[] allowExtGlob isMR
        | return none
      vs := vs.insert v; if iA then ar := ar.insert v 999999
    | #[v, "=", "l_Array_mkArray0___redArg", "(", ")", ";"] =>
      if !v.startsWith "v_" then return none else vs := vs.insert v; ar := ar.insert v 1
    | #[v, "=", op, "(", a, ")", ";"] =>
      if !v.startsWith "v_" then return none else cl := cl.erase a; ct := ct.erase a
      if op1 op && pA vs a then
        vs := vs.insert v; ar := uA ar a
        if op == "l_Array_mkArray1___redArg" then ar := ar.insert v 1
      else if op == "lean_mk_empty_array_with_capacity" && (isNumLitC a || vs.contains a) then
        vs := vs.insert v; ar := ar.insert v 1
      else if allowHelpers && !op.startsWith "_init_" && pA vs a && dC.fM.contains op then
        let some q := parseFnParamsC dC.fM[op]! | return none
        if q.size != 1 then return none
        let some iA ← isPureTrivC dC (fuel - 1) true op q allowExtGlob isMR | return none
        vs := vs.insert v; ar := uA ar a; if iA then ar := ar.insert v 1
      else return none
    | #[v, "=", "lean_array_push", "(", a, ",", b, ")", ";"] =>
      if !v.startsWith "v_" || !vs.contains b || (ar[a]?.getD 0) == 0 then return none
      cl := (cl.erase a).erase b; ct := (ct.erase a).erase b
      ar := (uA (uA ar a) b).insert v 1; vs := vs.insert v
    | #["lean_ctor_set", "(", rv, ",", ix, ",", fv, ")", ";"] =>
      let (some (nN, _, _), some iN) := (ct[rv]?, ix.toNat?) | return none
      if iN >= nN || !vs.contains fv || rv == fv then return none
      cl := cl.erase fv; ct := ct.erase fv; ar := uA ar fv
    | #["lean_ctor_set", "(", rv, ",", ix, ",", "lean_box", "(", "0", ")", ")", ";"] =>
      if !(ct[rv]?.any fun (nN, _, _) => ix.toNat?.any (· < nN)) then return none
    | #["lean_ctor_set_usize", "(", rv, ",", ix, ",", fv, ")", ";"] =>
      if !(vs.contains fv || isNumLitC fv) || !(ct[rv]?.any fun (nN, nU, _) =>
          ix.toNat?.any fun i => nN <= i && i < nN + nU) then return none
    | #[v, "=", "lean_alloc_closure", "(", "(", "void", "*", ")", "(", f, ")", ",", a0, ",", nf,
        ")", ";"] =>
      let (some _, some nfN) := (a0.toNat?, nf.toNat?) | return none
      if !v.startsWith "v_" || !isCId f then return none
      vs := vs.insert v; cl := cl.insert v nfN
    | #["lean_closure_set", "(", rv, ",", ix, ",", fv, ")", ";"] =>
      if !vs.contains fv || rv == fv || !(cl[rv]?.any fun n => ix.toNat?.any (· < n)) then
        return none
      cl := cl.erase fv; ct := ct.erase fv; ar := uA ar fv
    | #["lean_closure_set", "(", rv, ",", ix, ",", "lean_box", "(", lt, ")", ")", ";"] =>
      if !isNumLitC lt || !(cl[rv]?.any fun n => ix.toNat?.any (· < n)) then return none
    | #["return", v, ";"] =>
      if !vs.contains v then return none else cl := cl.erase v; rO := true; rA := ar.contains v
    | _ =>
      if ts.size >= 10 && ts[0]!.startsWith "v_" && ts[1]! == "=" && ts[2]! == "lean_alloc_ctor"
        then
        let some (_, nN, nU, scN) := parseCtorAllocArgsC (ts.extract 2 ts.size) | return none
        vs := vs.insert ts[0]!; ct := ct.insert ts[0]! (nN, nU, scN)
      else if ts.size >= 8 && ts[0]!.startsWith "v_" && ts[1]! == "=" && ts[3]! == "(" &&
          ts[ts.size - 2]! == ")" && ts[ts.size - 1]! == ";" then
        let (op, inn) := (ts[2]!, ts.extract 4 (ts.size - 2))
        if inn.size % 2 != 1 || !(List.range inn.size).all (fun k =>
            if k % 2 == 0 then pA vs inn[k]! else inn[k]! == ",") then return none
        cl := eraseUsedClosesC cl inn
        for k in [:inn.size] do if k % 2 == 0 then ct := ct.erase inn[k]!
        if opN op then
          for k in [:inn.size] do if k % 2 == 0 then ar := uA ar inn[k]!
          vs := vs.insert ts[0]!
          if op == "lean_mk_array" || op.startsWith "l_Array_mkArray" then ar := ar.insert ts[0]! 1
        else if allowHelpers && !op.startsWith "_init_" && dC.fM.contains op then
          let some q := parseFnParamsC dC.fM[op]! | return none
          if q.size != (inn.size + 1) / 2 then return none
          let some iA ← isPureTrivC dC (fuel - 1) true op q allowExtGlob isMR | return none
          for k in [:inn.size] do if k % 2 == 0 then ar := uA ar inn[k]!
          vs := vs.insert ts[0]!; if iA then ar := ar.insert ts[0]! 1
        else return none
      else if ts.size >= 8 && ts[0]!.startsWith "lean_ctor_set_" && ts[1]! == "(" && ts[3]! == ","
          && ts[ts.size - 4]! == "," && ts[ts.size - 2]! == ")" && ts[ts.size - 1]! == ";" then
        let (some (nN, nU, scN), w) := (ct[ts[2]!]?, scalarSetWidth ts[0]!) | return none
        let some off := if w > 0 then parseScalarOffC (nN + nU) (ts.extract 4 (ts.size - 4))
          else none | return none
        if off + w > scN || !(vs.contains ts[ts.size - 3]! || isNumLitC ts[ts.size - 3]!) then
          return none
      else return none
  let res := if rO then some rA else none; modify (·.insert fnS res); return res
private def lookupSymModC (symM : MS (Name × Name)) (s : String) : Option (Name × Name) :=
  symM[s]? <|> (if s.endsWith "___boxed" then let b := (s.dropEnd 8).toString
    symM[b]? <|> (if b.endsWith "___redArg" then symM[(b.dropEnd 9).toString]? else none)
  else if s.endsWith "___redArg" then symM[(s.dropEnd 9).toString]? else none)
private def pureCbOpsC (op : String) : Bool := (op.startsWith "lean_" && (("box unbox box_uint32"
    ++ " box_uint64 box_usize unbox_uint32 unbox_uint64 unbox_usize unsigned_to_nat name_eq" ++
    " array_mk mk_string_unchecked string_append string_dec_eq string_hash array_fget array_fset" ++
    " array_fget_borrowed array_get_size array_propagate_mark array_push array_uget_borrowed" ++
    " array_uset mk_array mk_empty_array_with_capacity nat_add nat_sub nat_mul nat_div nat_mod" ++
    " nat_dec_eq nat_dec_le nat_dec_lt uint64_mix_hash uint64_of_nat uint64_shift_right uint64_xor"
    ++ " uint64_to_usize usize_add usize_sub usize_land usize_dec_eq usize_dec_lt usize_of_nat"
    ).splitOn " ").contains (op.drop 5).toString) || (op.startsWith "l_Lean_Name_mkStr" &&
    ("1 2 3 4 5 6 7 8".splitOn " ").contains (op.drop 17).toString) ||
  #["l_Array_append___redArg", "l_Lean_NameSet_insert", "l_Lean_Name_str___override",
    "l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_NameMap_find_x3f_spec__0___redArg",
    "l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_NameMap_insert_spec__0___redArg",
    "l_Lean_Name_num___override", "l_Lean_Name_getString_x21"].contains op
private structure PureCbStC where
  (vs fnReset fnResetPois curKilled curFreed curReuse closedLbls lblHadTok lblOuterMut backTgts
    startFreed mutOrExclVars : SS := {}) (closes fnShv fnExAl : MS Nat := {})
  (freshCtors : MS (Nat × Nat × Nat) := {}) (killedToks mutatedToks : HashSet Nat := {})
  (gotoKilled : MS (SS × SS × HashSet Nat) := {}) (gotoReuse aliases : MS SS := {})
  (fnStk : Array BlkFrameC := #[]) (fnPend : Option Nat := none) (fnTok : Nat := 0)
  (terminated expectBrace sawStart : Bool := false) (openLbls : Array (String × Nat) := #[])
  (lblEdges : MS (Array String) := {}) (curLbl : Option String := none)
  (aliasExcl gotoMutToks : MS (HashSet Nat) := {}) (gotoAliasExcl : MS (MS (HashSet Nat)) := {})
  (pendEM lastEnd : Option ElseEndC := none) (lastPre : Option BlkFrameC := none)
private def pcbUnlinkC (al : MS SS) (v : String) :=
  al[v]?.elim al fun ps => ps.fold (init := al.erase v) fun m p => match m[p]? with
    | some s => let s' := s.erase v; if s'.isEmpty then m.erase p else m.insert p s' | none => m
private def pcbLinkC (al0 : MS SS) (lhs src : String) :=
  if lhs == src then al0 else let al := pcbUnlinkC al0 lhs; let grp := (al[src]?.getD {}).insert src
  grp.fold (init := al.insert lhs grp) fun m p => m.insert p ((m[p]?.getD {}).insert lhs)
private def pcbMrgMC {α : Type} [BEq α] [Hashable α] (a b : MS (HashSet α)) :=
  if a.isEmpty then b else if b.isEmpty then a else b.fold (init := a) fun m k s =>
    m.insert k (s.fold (·.insert ·) (m[k]?.getD {}))
private def pcbIsExC (s : PureCbStC) (v : String) : Bool := !s.curKilled.contains v &&
  !s.curFreed.contains v && (s.fnExAl[v]?.any fun t => !s.killedToks.contains t &&
    s.fnStk.any (·.tok == some t))
private def pcbIsReC (s : PureCbStC) (v : String) : Bool := !s.curKilled.contains v &&
  !s.curFreed.contains v && s.curReuse.contains v && (s.fnExAl[v]?.all (!s.killedToks.contains ·))
private def pcbKillC (s : PureCbStC) (v : String) (killT isFr : Bool) : PureCbStC :=
  let kt' := s.fnExAl[v]?.elim s.killedToks fun t =>
    if killT || s.fnStk.any (·.tok == some t) || s.fnReset.contains v then s.killedToks.insert t
    else s.killedToks
  { s with
    freshCtors := s.freshCtors.erase v, closes := s.closes.erase v, killedToks := kt',
    curKilled := s.curKilled.insert v, curReuse := s.curReuse.erase v,
    curFreed := if isFr then s.curFreed.insert v else s.curFreed }
private def pcbReadAlC (s : PureCbStC) (v : String) : Option PureCbStC :=
  s.aliasExcl[v]?.elim (some s) fun tks => if tks.any s.mutatedToks.contains then none
    else some { s with killedToks := tks.fold (·.insert ·) s.killedToks }
private def pcbClrAssignC (s : PureCbStC) (v : String) (keepEx : Bool := false) : PureCbStC :=
  { s with
    vs := s.vs.insert v, closes := s.closes.erase v, freshCtors := s.freshCtors.erase v,
    curReuse := s.curReuse.erase v, fnShv := s.fnShv.erase v, curKilled := s.curKilled.erase v,
    curFreed := s.curFreed.erase v, aliases := pcbUnlinkC s.aliases v,
    aliasExcl := s.aliasExcl.erase v, fnExAl := if keepEx then s.fnExAl else s.fnExAl.erase v,
    fnReset := if keepEx then s.fnReset else s.fnReset.erase v,
    fnResetPois := if keepEx then s.fnResetPois else s.fnResetPois.insert v }
private def pcbMarkMutC (s : PureCbStC) (v : String) : PureCbStC :=
  { s with
    lblOuterMut := s.openLbls.foldl (init := s.lblOuterMut) fun a (lb, _) => a.insert lb,
    mutOrExclVars := s.mutOrExclVars.insert v,
    mutatedToks := s.fnExAl[v]?.elim s.mutatedToks s.mutatedToks.insert }
private def pcbStepCtrlC (ln : String) (s : PureCbStC) : Option (Option PureCbStC) := do
  let needB := s.fnPend.isSome || s.expectBrace || s.pendEM.isSome; if needB && ln != "{" then none
  if ln == "{" then
    let fr : BlkFrameC := ⟨if needB then s.fnPend else none, s.freshCtors, s.curReuse, s.curKilled,
      s.curFreed, 0, 0, 0, true, s.killedToks, s.aliases, s.aliasExcl, s.mutatedToks, s.pendEM⟩
    return some { s with
      fnStk := s.fnStk.push fr, fnPend := if needB then none else s.fnPend,
      expectBrace := if needB then false else s.expectBrace, pendEM := none, lastPre := none,
      lastEnd := none, closes := {}, terminated := false }
  if ln == "}" then
    let some fr := s.fnStk.back? | return some { s with closes := {} }
    let (stk', ol', cl') := Id.run do
      let mut (ol, cl) := (s.openLbls, s.closedLbls); let st := s.fnStk.pop
      while !ol.isEmpty && ol.back!.2 == st.size do cl := cl.insert ol.back!.1; ol := ol.pop
      return (st, ol, cl)
    let curL' := ol'.back?.map (·.1); let (endAl, endAE, endMT, endK, endF, endKT) :=
      if s.terminated then (fr.savedAliases, fr.savedAliasExcl, fr.savedMutToks, fr.savedKilled,
        fr.savedFreed, fr.savedKillToks)
      else (pcbMrgMC fr.savedAliases s.aliases, pcbMrgMC fr.savedAliasExcl s.aliasExcl,
        s.mutatedToks.fold (·.insert ·) fr.savedMutToks,
        s.curKilled.fold (·.insert ·) fr.savedKilled,
        s.curFreed.fold (·.insert ·) fr.savedFreed, s.killedToks.fold (·.insert ·) fr.savedKillToks)
    let endR := if s.terminated then fr.savedReuse else fr.savedReuse.fold (init := ({} : SS))
      fun a v => if s.curReuse.contains v && !endK.contains v && !endF.contains v then a.insert v
        else a
    let endFr : MS (Nat × Nat × Nat) := if s.terminated then fr.savedFresh else fr.savedFresh.fold
      (init := {}) fun m v i => if !endK.contains v && !endF.contains v &&
        s.freshCtors[v]? == some i then m.insert v i else m
    let mkEnd (k f : SS) (kt : HashSet Nat) (r : SS) (fc : MS (Nat × Nat × Nat)) (al : MS SS)
        (ae : MS (HashSet Nat)) (mt : HashSet Nat) (tm : Bool) (lp : Option BlkFrameC)
        (le : Option ElseEndC) := { s with
      fnStk := stk', openLbls := ol', closedLbls := cl', curLbl := curL', curKilled := k,
      curFreed := f, killedToks := kt, curReuse := r, freshCtors := fc, aliases := al,
      aliasExcl := ae, mutatedToks := mt, terminated := tm, lastPre := lp, lastEnd := le,
      closes := {} }
    match fr.elseMerge with
    | some (ifFr, ifR, ifK, ifF, _, _, ifKT, ifAl, ifAE, ifMT, ifTerm) =>
      let (k', f', kt', term') := (ifK.fold (·.insert ·) endK, ifF.fold (·.insert ·) endF,
        ifKT.fold (·.insert ·) endKT, ifTerm && s.terminated)
      let (al', ae', mt') := if term' then (fr.savedAliases, fr.savedAliasExcl, fr.savedMutToks)
        else if ifTerm then (endAl, endAE, endMT) else if s.terminated then (ifAl, ifAE, ifMT)
        else (pcbMrgMC ifAl endAl, pcbMrgMC ifAE endAE, endMT.fold (·.insert ·) ifMT)
      let r' := if ifTerm then endR else if s.terminated then ifR else ifR.fold (init := ({} : SS))
        fun a v => if endR.contains v && !k'.contains v && !f'.contains v then a.insert v else a
      let fc' : MS (Nat × Nat × Nat) := if ifTerm then endFr else if s.terminated then ifFr
        else ifFr.fold (init := ({} : MS (Nat × Nat × Nat))) fun m v info =>
          if !k'.contains v && !f'.contains v && endFr[v]? == some info then m.insert v info else m
      return some (mkEnd k' f' kt' r' fc' al' ae' mt' term' none none)
    | none => return some (mkEnd endK endF endKT endR endFr endAl endAE endMT s.terminated (some fr)
        (some (endFr, endR, endK, endF, #[], true, endKT, endAl, endAE, endMT, s.terminated)))
  if ln == "else" then
    let s1 := match s.lastPre, s.lastEnd with
      | some fr, some ei => { s with
          freshCtors := fr.savedFresh, curReuse := fr.savedReuse, curKilled := fr.savedKilled,
          curFreed := fr.savedFreed, killedToks := fr.savedKillToks, aliases := fr.savedAliases,
          aliasExcl := fr.savedAliasExcl, mutatedToks := fr.savedMutToks, pendEM := some ei }
      | _, _ => { s with pendEM := none }
    return some { s1 with
      expectBrace := true, lastPre := none, lastEnd := none, closes := {}, terminated := false }
  let s := { s with lastPre := none, lastEnd := none, pendEM := none }
  if isDeclLineC ln then return some s
  if let some (rcOp, rcV, _) := parseRcLineC ln then
    let s1 ← pcbReadAlC s rcV; let killT := rcOp.startsWith "lean_inc"
    return some (pcbKillC s1 rcV killT (!killT))
  if ln == "_start:" || ln == "default:" ||
      (ln.endsWith ":" && isCId (ln.dropEnd 1).toString && ln.startsWith "v_") ||
      (ln.startsWith "case " && ln.endsWith ":" &&
        ((ln.drop 5).dropEnd 1).toString.trimAscii.toString.toNat?.isSome) then
    let isCD := ln == "default:" || ln.startsWith "case "; let mut s1 := s
    if ln == "_start:" then
      if !s1.fnStk.isEmpty || s1.sawStart then none else s1 := { s1 with sawStart := true }
    if s1.terminated then s1 := if isCD then match s1.fnStk.back? with
      | some fr => { s1 with
          curReuse := fr.savedReuse, curKilled := fr.savedKilled, curFreed := fr.savedFreed,
          killedToks := fr.savedKillToks, aliases := fr.savedAliases,
          aliasExcl := fr.savedAliasExcl, mutatedToks := fr.savedMutToks }
      | none => { s1 with
          curReuse := {}, curKilled := {}, curFreed := {}, killedToks := {}, aliases := {},
          aliasExcl := {}, mutatedToks := {} }
      else { s1 with curReuse := {}, curKilled := {}, curFreed := {}, killedToks := {} }
    if ln.endsWith ":" && ln.startsWith "v_" then
      let lbl := (ln.dropEnd 1).toString
      if s1.openLbls.any (·.1 == lbl) || s1.closedLbls.contains lbl then none
      let ht' := if s1.fnStk.any (·.tok.isSome) then s1.lblHadTok.insert lbl else s1.lblHadTok
      let (gv, gf, gt) := s1.gotoKilled[lbl]?.getD ({}, {}, {})
      let ae' := s1.gotoAliasExcl[lbl]?.elim (if s1.terminated then {} else s1.aliasExcl) fun gae =>
        if s1.terminated then gae else pcbMrgMC s1.aliasExcl gae
      let mt' := s1.gotoMutToks[lbl]?.elim (if s1.terminated then {} else s1.mutatedToks) fun gmt =>
        if s1.terminated then gmt else s1.mutatedToks.fold (·.insert ·) gmt
      let cr' := if s1.terminated then s1.gotoReuse[lbl]?.getD {}
        else s1.gotoReuse[lbl]?.elim s1.curReuse fun gr =>
          s1.curReuse.fold (init := ({} : HashSet String)) fun a x =>
            if gr.contains x then a.insert x else a
      s1 := { s1 with
        openLbls := s1.openLbls.push (lbl, s1.fnStk.size), curLbl := some lbl, lblHadTok := ht',
        curKilled := gv.fold (·.insert ·) s1.curKilled, aliasExcl := ae',
        curFreed := gf.fold (·.insert ·) s1.curFreed, mutatedToks := mt',
        killedToks := gt.fold (·.insert ·) s1.killedToks, curReuse := cr' }
    return some { s1 with expectBrace := true, freshCtors := {}, closes := {}, terminated := false }
  if ln == "break;" then return some { s with closes := {}, terminated := true } else return none
private def pcbStepStmtC (dC' : MCData) (symM : HashMap String (Name × Name)) (ln : String)
    (s0 : PureCbStC) (noNonFreshMut : Bool := false) : Option (PureCbStC × Array String) := do
  let s := { s0 with lastPre := none, lastEnd := none, pendEM := none }
  let ts := stripConstCast dC' (tokC ln); if ts[0]? == some "(" then none
  let pA (v : HashSet String) (a : String) :=
    isNumLitC a || v.contains a || (a.startsWith "\"" && a.endsWith "\"")
  let isFr (st : PureCbStC) (r : String) := !st.curKilled.contains r && !st.curFreed.contains r &&
    st.freshCtors.contains r
  let chkMut (st : PureCbStC) (r : String) (okFr : Nat × Nat × Nat → Bool) : Option PureCbStC :=
    if isFr st r then if okFr st.freshCtors[r]! then some st else none
    else if !noNonFreshMut && (pcbIsExC st r || pcbIsReC st r) then some (pcbMarkMutC st r)
    else none
  match ts with
  | #["goto", lb, ";"] =>
    let s1 := { s with closes := {}, terminated := true }
    if !(lb == "_start" || lb.startsWith "v_") then none
    if lb == "_start" then
      return ({ s1 with startFreed := s1.curFreed.fold (·.insert ·) s1.startFreed }, #[])
    if s1.openLbls.any (·.1 == lb) then none
    let bt' := if s1.closedLbls.contains lb then s1.backTgts.insert lb else s1.backTgts
    let src := s1.curLbl.getD "_start"; let es := s1.lblEdges[src]?.getD #[]
    let le' := s1.lblEdges.insert src (if es.contains lb then es else es.push lb)
    let (pv, pf, pt) := s1.gotoKilled[lb]?.getD ({}, {}, {})
    let gk' := s1.gotoKilled.insert lb (s1.curKilled.fold (·.insert ·) pv,
      s1.curFreed.fold (·.insert ·) pf, s1.killedToks.fold (·.insert ·) pt)
    let gae' := s1.gotoAliasExcl.insert lb (pcbMrgMC (s1.gotoAliasExcl[lb]?.getD {}) s1.aliasExcl)
    let gmt' := s1.gotoMutToks.insert lb
      (s1.mutatedToks.fold (·.insert ·) (s1.gotoMutToks[lb]?.getD {}))
    let lr := s1.curReuse.fold (init := {}) fun a x => if pcbIsReC s1 x then a.insert x else a
    let gr' := (s1.gotoReuse[lb]?).elim lr fun pr =>
      pr.fold (init := {}) fun a x => if lr.contains x then a.insert x else a
    return ({ s1 with
      backTgts := bt', lblEdges := le', gotoKilled := gk', gotoAliasExcl := gae',
      gotoMutToks := gmt', gotoReuse := s1.gotoReuse.insert lb gr' }, #[])
  | #["switch", "(", "lean_obj_tag", "(", v, ")", ")"] | #["switch", "(", v, ")"] =>
    if !s.vs.contains v then none else return ({ s with closes := {}, expectBrace := true }, #[])
  | #["if", "(", "lean_obj_tag", "(", v, ")", "=", "=", n, ")"] | #["if", "(", v, "!", "=", n, ")"]
    => if !s.vs.contains v || !isNumLitC n then none
       else return ({ s with closes := {}, expectBrace := true }, #[])
  | #["if", "(", v, "=", "=", n, ")"] => if !s.vs.contains v || !isNumLitC n then none else
    let fp := if n == "0" then s.fnShv[v]? <|> s.fnPend else s.fnPend
    return ({ s with closes := {}, expectBrace := true, fnPend := fp }, #[])
  | #["if", "(", "lean_is_exclusive", "(", v, ")", ")"] =>
    if !s.vs.contains v then none
    let (tk, ck') :=
      (s.fnTok + 1, if s.curFreed.contains v then s.curKilled else s.curKilled.erase v)
    let ae' := (s.aliases[v]?).elim s.aliasExcl fun psA => psA.fold (init := s.aliasExcl) fun m a =>
      if a == v then m else m.insert a ((m[a]?.getD {}).insert tk)
    return ({ s with
      closes := {}, expectBrace := true, curKilled := ck', fnTok := tk, fnPend := some tk,
      fnExAl := s.fnExAl.insert v tk, aliasExcl := ae',
      mutOrExclVars := s.mutOrExclVars.insert v }, #[])
  | #["lean_del_object", "(", v, ")", ";"] =>
    if !s.vs.contains v || s.curKilled.contains v || s.curFreed.contains v then none
    let isFrDel := s.freshCtors.contains v
    if (noNonFreshMut && !isFrDel) || !(isFrDel || pcbIsExC s v || pcbIsReC s v ||
        (s.fnReset.contains v && !s.fnResetPois.contains v &&
          s.fnExAl[v]?.all (!s.killedToks.contains ·))) then none
    return (pcbKillC (if isFrDel then s else pcbMarkMutC s v) v true true, #[])
  | #["return", v, ";"] =>
    if !s.vs.contains v then none
    return ({ pcbKillC (← pcbReadAlC s v) v true false with terminated := true }, #[])
  | #[v, "=", "(", "(", "size_t", ")", n, ")", ";"] =>
    if !v.startsWith "v_" || !isNumLitC n then none else return (pcbClrAssignC s v, #[])
  | #[v, "=", lt, ";"] =>
    if !v.startsWith "v_" then none
    let s1 ← pcbReadAlC s lt; let s2 := { s1 with
      closes := (s1.closes.erase v).erase lt, fnShv := s1.fnShv.erase v,
      fnExAl := s1.fnExAl.erase v, curKilled := s1.curKilled.erase v,
      curFreed := s1.curFreed.erase v }
    if isNumLitC lt || s2.vs.contains lt || lt == "l_Lean_NameSet_empty" then
      if s2.vs.contains lt then
        let shv' := (s1.fnShv[lt]?).elim s2.fnShv (s2.fnShv.insert v)
        let (tOk, srcFr, srcRe) := (pcbIsExC s1 lt, !s1.curKilled.contains lt &&
          !s1.curFreed.contains lt && s1.freshCtors.contains lt, pcbIsReC s1 lt)
        let (ex', rst', rp') := if tOk && !s2.fnResetPois.contains v then
            (s2.fnExAl.insert v s1.fnExAl[lt]!, s2.fnReset.insert v, s2.fnResetPois)
          else (s2.fnExAl, s2.fnReset.erase v, s2.fnResetPois.insert v)
        let fc' := if srcFr then (s2.freshCtors.erase lt).insert v s1.freshCtors[lt]!
          else s2.freshCtors.erase v
        let cr' := if tOk || srcFr || srcRe then s2.curReuse.insert v else s2.curReuse.erase v
        let (al', ae0) := (pcbLinkC s2.aliases v lt, s2.aliasExcl.erase v)
        let ae' := if tOk && v != lt then ae0.insert lt ((ae0[lt]?.getD {}).insert s1.fnExAl[lt]!)
          else (ae0[lt]?).elim ae0 (ae0.insert v)
        return ({ s2 with
          vs := s2.vs.insert v, fnShv := shv', fnExAl := ex', fnReset := rst', fnResetPois := rp',
          freshCtors := fc', curReuse := cr', aliases := al', aliasExcl := ae' }, #[])
      else return (pcbClrAssignC s2 v, #[])
    else if dC'.pM.contains lt then return (pcbClrAssignC s2 v, collectStaticFunsC dC' lt) else none
  | #[v, "=", op, "(", "&", s1, ",", "&", sO, ",", iS, ")", ";"] =>
    if !v.startsWith "v_" || !op.startsWith "lean_" || !op.endsWith "_once" ||
        sO != s1 ++ "_once" || iS != "_init_" ++ s1 then none
    if (Id.run (StateT.run (s := ({} : HashMap String (Option Bool)))
        (isPureTrivC dC' 256 true ("_init_" ++ s1) #[] false))).1.isNone then none
    let some (cbs, _) := collectInitFnCbsC dC' (fun _ => false) 256 ("_init_" ++ s1) | none
    return (pcbClrAssignC s v, cbs)
  | #[v, "=", "!", "lean_is_exclusive", "(", a, ")", ";"] =>
    if !v.startsWith "v_" || !s.vs.contains a then none
    let (tk, s1) := (s.fnTok + 1, pcbClrAssignC { s with closes := s.closes.erase a } v)
    let ck' := if s.curFreed.contains a then s1.curKilled else s1.curKilled.erase a
    let ae' := (s1.aliases[a]?).elim s1.aliasExcl fun psA => psA.fold (init := s1.aliasExcl)
      fun m x => if x == a then m else m.insert x ((m[x]?.getD {}).insert tk)
    return ({ s1 with
      curKilled := ck', fnTok := tk, fnShv := s1.fnShv.insert v tk,
      fnExAl := s1.fnExAl.insert a tk, mutOrExclVars := s1.mutOrExclVars.insert a,
      aliasExcl := ae' }, #[])
  | #[v, "=", "lean_ctor_get", "(", a, ",", ix, ")", ";"] =>
    if !v.startsWith "v_" || !s.vs.contains a || ix.toNat?.isNone then none
    let s1 ← pcbReadAlC s a; return (pcbClrAssignC { s1 with closes := s1.closes.erase a } v, #[])
  | #[v, "=", "lean_obj_tag", "(", a, ")", ";"] | #[v, "=", "lean_is_exclusive", "(", a, ")", ";"]
    => if !v.startsWith "v_" || !s.vs.contains a then none
       let s1 ← pcbReadAlC s a
       return (pcbClrAssignC { s1 with closes := s1.closes.erase a } v, #[])
  | #[v, "=", "lean_alloc_closure", "(", "(", "void", "*", ")", "(", f, ")", ",", a0, ",", nf, ")",
      ";"] =>
    let (some _, some nfN) := (a0.toNat?, nf.toNat?) | none
    if !v.startsWith "v_" || !isCId f then none
    return ({ pcbClrAssignC s v with closes := (pcbClrAssignC s v).closes.insert v nfN }, #[f])
  | #["lean_closure_set", "(", r0, ",", ix, ",", fv, ")", ";"] =>
    let (some nfN, some iN) := (s.closes[r0]?, ix.toNat?) | none
    if iN >= nfN || !s.vs.contains fv || r0 == fv then none
    else return (pcbKillC (← pcbReadAlC s fv) fv true false, #[])
  | #["lean_closure_set", "(", r0, ",", ix, ",", "lean_box", "(", lt, ")", ")", ";"] =>
    let (some nfN, some iN) := (s.closes[r0]?, ix.toNat?) | none
    if iN >= nfN || !isNumLitC lt then none else return (s, #[])
  | #["lean_ctor_set", "(", r0, ",", ix, ",", fv, ")", ";"] =>
    let some iN := ix.toNat? | none
    if !s.vs.contains r0 || !s.vs.contains fv || r0 == fv then none
    return (pcbKillC (← chkMut (← pcbReadAlC s fv) r0 (iN < ·.1)) fv true false, #[])
  | #["lean_ctor_set", "(", r0, ",", ix, ",", "lean_box", "(", "0", ")", ")", ";"] =>
    let some iN := ix.toNat? | none
    if !s.vs.contains r0 then none else return (← chkMut s r0 (iN < ·.1), #[])
  | #["lean_ctor_set_usize", "(", r0, ",", ix, ",", fv, ")", ";"] =>
    let some iN := ix.toNat? | none
    if !s.vs.contains r0 || !(s.vs.contains fv || isNumLitC fv) then none
    return (← chkMut s r0 fun (nO, nU, _) => nO <= iN && iN < nO + nU, #[])
  | #["lean_ctor_set_tag", "(", r0, ",", tg, ")", ";"] =>
    if !s.vs.contains r0 || !(tg.toNat?.any (· < 244)) then none
    return (← chkMut s r0 (fun _ => true), #[])
  | _ =>
    if ts.size >= 10 && ts[0]!.startsWith "v_" && ts[1]! == "=" && ts[2]! == "lean_alloc_ctor" then
      let some (_, nO, nU, scN) := parseCtorAllocArgsC (ts.extract 2 ts.size) | none
      let s1 := pcbClrAssignC s ts[0]!
      return ({ s1 with freshCtors := s1.freshCtors.insert ts[0]! (nO, nU, scN) }, #[])
    else if ts.size >= 8 && ts[0]!.startsWith "lean_ctor_set_" && ts[1]! == "(" && ts[3]! == ","
        && ts[ts.size - 4]! == "," && ts[ts.size - 2]! == ")" && ts[ts.size - 1]! == ";" then
      let (r0, w) := (ts[2]!, scalarSetWidth ts[0]!)
      if !s.vs.contains r0 || !(s.vs.contains ts[ts.size - 3]! || isNumLitC ts[ts.size - 3]!)
        then none
      let some (wOff, bOff) :=
        if w > 0 then parseSsetOffPairC (ts.extract 4 (ts.size - 4)) else none | none
      return (← chkMut s r0 fun (nO, nU, scN) => wOff == nO + nU && bOff + w <= scN, #[])
    else if ts.size >= 6 && ts[0]!.startsWith "v_" && ts[1]! == "=" &&
        ts[2]!.startsWith "lean_ctor_get_" && ts[3]! == "(" && ts[ts.size - 2]! == ")" &&
        ts[ts.size - 1]! == ";" then
      if !s.vs.contains ts[4]! then none
      let s1 ← pcbReadAlC s ts[4]!
      return (pcbClrAssignC { s1 with closes := s1.closes.erase ts[4]! } ts[0]!, #[])
    else if ts.size >= 6 && ts[0]!.startsWith "v_" && ts[1]! == "=" && ts[3]! == "(" &&
        ts[ts.size - 2]! == ")" && ts[ts.size - 1]! == ";" then
      let (v, op, inn) := (ts[0]!, ts[2]!, ts.extract 4 (ts.size - 2))
      if !(inn.isEmpty || (inn.size % 2 == 1 && (List.range inn.size).all fun k =>
          if k % 2 == 0 then pA s.vs inn[k]! else inn[k]! == ",")) then none
      let mut s1 := s; for k in [:inn.size] do if k % 2 == 0 then
        let a := inn[k]!; s1 ← pcbReadAlC s1 a
        if a.startsWith "v_" && !#["lean_array_get_size", "lean_array_fget_borrowed",
            "lean_array_uget_borrowed"].contains op then s1 := pcbKillC s1 a true false
      s1 := { s1 with closes := eraseUsedClosesC s1.closes inn }
      if pureCbOpsC op then return (pcbClrAssignC s1 v (op == "lean_box" && inn == #["0"]), #[])
      else if !op.startsWith "_init_" && (dC'.fM.contains op || (lookupSymModC symM op).isSome) then
        return (pcbClrAssignC s1 v, #[op]) else none
    else none
private def pcbHasCycC (edges : MS (Array String)) : Bool := Id.run do
  if edges.isEmpty then return false
  let mut (st, stk) : MS UInt8 × Array (String × Nat) := ({}, #[])
  for (u0, _) in edges do
    if u0 == "_start" || st.contains u0 then continue
    st := st.insert u0 1; stk := stk.push (u0, 0); while !stk.isEmpty do
      let (u, k) := stk.back!; stk := stk.pop; let ns := edges[u]?.getD #[]
      if h : k < ns.size then
        stk := stk.push (u, k + 1); let w := ns[k]; if w == "_start" then continue
        match st[w]? with
        | some 1 => return true | some 2 => continue
        | _ => st := st.insert w 1; stk := stk.push (w, 0)
      else st := st.insert u 2
  return false
private def metaOwnerOfC (cP : Kernel.Environment) (nm : Name) : Name :=
  let rec rO : Name → Name
    | n@(.str p _) | n@(.num p _) => if (cP.find? n).isSome then n else rO p | n => n
  let rec atT : Name → List (Sum String Nat) → Option Name
    | .str _ "_at_", a => some (a.foldl (init := .anonymous) fun r s => s.elim (.str r) (.num r))
    | .str p s, a => atT p (.inl s :: a) | .num p k, a => atT p (.inr k :: a) | _, _ => none
  let u := match nm with
    | .str (.str p "_redArg") "_boxed" | .str p "_redArg" | .str p "_boxed" => p | u => u
  if (cP.find? u).isSome then u else let b := (atT nm []).getD nm; let r := rO b
    if r != .anonymous then r else rO (Std3GuardCEmit.stripHygAuxE b)
private def isBadUnsafePrimC (u : Name) : Bool := #[`unsafeCast, `unsafeIO, `unsafeBaseIO,
  `unsafeEIO, `unsafeST, `ptrAddrUnsafe].contains u
private partial def parseNameLitC (e0 : Expr) : Option Name :=
  let e := e0.consumeMData; let (fn, as) := (e.getAppFn.consumeMData, e.getAppArgs)
  if fn.isConstOf ``Name.anonymous && as.isEmpty then some .anonymous
  else if fn.isConstOf ``Name.str && as.size == 2 then
    match parseNameLitC as[0]!, as[1]!.consumeMData with
    | some p, .lit (.strVal s) => some (.str p s) | _, _ => none
  else if fn.isConstOf ``Name.num && as.size == 2 then
    match parseNameLitC as[0]!, as[1]!.consumeMData with
    | some p, .lit (.natVal k) => some (.num p k) | _, _ => none
  else match fn.constName? with
    | some (.str (.str (.str .anonymous "Lean") "Name") s) =>
      if s.startsWith "mkStr" && (s.drop 5).toString.toNat? == some as.size && as.size > 0 then
        as.foldlM (init := Name.anonymous) fun acc a => match a.consumeMData with
          | .lit (.strVal seg) => some (.str acc seg) | _ => none
      else none | _ => none
private def isSafeKeyedInitDefC (cP : Kernel.Environment) (dv : DefinitionVal) : Bool :=
  let ki := ``KeyedDeclsAttribute.init; let noK (e : Expr) := !e.getUsedConstants.contains ki
  dv.levelParams.isEmpty && dv.type.isAppOfArity ``IO 1 && dv.type.appArg!.isAppOfArity
    ``KeyedDeclsAttribute 1 && match dv.type.appArg!.appArg!.consumeMData with
  | .const vtNm [] => (cP.find? vtNm).isSome && (dv.value.getUsedConstants.all fun u =>
      !isBadUnsafePrimC u && (u == ki || !(cP.find? u).any (·.isUnsafe))) &&
  let rec okE : Nat → Expr → Bool
    | 0, _ => false
    | d + 1, e0 => let e := e0.consumeMData; let (fn, as) := (e.getAppFn.consumeMData, e.getAppArgs)
      if fn.isConstOf ki then as.size == 3 && as[0]!.consumeMData == .const vtNm [] && noK as[2]!
        && (let df := as[1]!.consumeMData; let dfAs := df.getAppArgs
          df.getAppFn.consumeMData.isConstOf ``KeyedDeclsAttribute.Def.mk && dfAs.size == 7 &&
          dfAs[0]!.consumeMData == .const vtNm [] && parseNameLitC dfAs[1]! == some .anonymous &&
          parseNameLitC dfAs[4]! == some vtNm && noK dfAs[5]! && noK dfAs[6]!)
      else if noK e then true else match e with
        | .letE _ _ v b _ => noK v && okE d (b.instantiate1 v)
        | .lam _ _ b _ => okE d b | _ => false
    !noK dv.value && okE 32 dv.value
  | _ => false
private def isOkUnsafeRecC (eP : Environment) (cP : Kernel.Environment) (c : Name) (ty : Expr)
    (lps : List Name) : Bool := let ur := c.str "_unsafe_rec"; match cP.find? ur with
  | some (.defnInfo uv) => uv.safety != .unsafe && uv.type == ty && uv.levelParams == lps &&
      !isExtern eP ur && (Compiler.getImplementedBy? eP ur).isNone &&
      !uv.value.getUsedConstants.any isBadUnsafePrimC | _ => false
private def hasURecC : Name → Bool
  | .str p "_boxed" | .str p "_redArg" => hasURecC p | .str _ "_unsafe_rec" => true | _ => false
private def recMetaVisC (eP : Environment) (symM : MS (Name × Name)) (visM : IO.Ref (MN HN))
    (fnS : String) : IO Bool := do
  let key := if fnS.startsWith "_init_" then (fnS.drop 6).toString else fnS
  let some (mj, nm) := lookupSymModC symM key | return true
  let cP := eP.checked.get; let c := metaOwnerOfC cP nm; let ib? := Compiler.getImplementedBy? eP c
  let okCtorIb := ib?.any (Std3GuardCEmit.isGenCtorIdxImplE eP cP c ·)
  if hasURecC nm || hasURecC c || c == .anonymous || isExtern eP c ||
      (ib?.isSome && !okCtorIb) then return false
  let addV (m c : Name) := visM.modify fun mp => mp.insert m ((mp[m]?.getD {}).insert c)
  if okCtorIb then
    if #[c, c.str "_redArg", c.str "_boxed"].any (IR.findEnvDecl eP · |>.isSome) then return false
    addV mj (c.str "_impl"); return true
  match cP.find? c with
  | some (.defnInfo dv) =>
    if (dv.safety == .unsafe && !Std3GuardCEmit.isGenCtorIdxImplTargetE eP cP c &&
        !isSafeKeyedInitDefC cP dv) || dv.value.getUsedConstants.any isBadUnsafePrimC then
      return false
    addV mj c; return true
  | some (.opaqueInfo ov) =>
    if ov.isUnsafe || !isOkUnsafeRecC eP cP c ov.type ov.levelParams then return false
    addV mj c; return true
  | some (.ctorInfo cv) =>
    let some d := IR.findEnvDecl eP nm | return false
    let (isB, uD?) := match nm with
      | .str p "_boxed" => (true, IR.findEnvDecl eP p) | _ => (false, none)
    let sB? := (Compiler.LCNF.getSigCore? eP Compiler.LCNF.impureSigExt d.name).map
      (·.params.map (·.borrow))
    if !Std3GuardCEmit.verifyCtorIrE cP c isB d uD? none sB? then return false
    addV mj cv.induct; return true
  | some (.inductInfo _) =>
    if (IR.findEnvDecl eP nm).isSome then return false else addV mj c; return true
  | _ => return false
private partial def chkPureCbC (sp : SearchPath) (eP : Environment)
    (getModIR : Nat → Array IR.Decl) (getModInits : Nat → Array (Name × Name))
    (isAllowedInitMod : Name → Bool) (symM : MS (Name × Name)) (visM : IO.Ref (MN HN))
    (dC : MCData) (fuel : Nat) (fnS : String) (vis : SS) (noNonFreshMut : Bool := false) :
    IO Bool := do
  if #["l_Lean_ScopedEnvExtension_addImportedGlobals___boxed", "l_Lean_NameSet_insert",
      "l_Lean_NameSet_insert___boxed", "l_Array_push", "l_Array_push___boxed",
      "l_Lean_mkStateFromImportedEntries___boxed"].contains fnS || vis.contains fnS then return true
  if fuel == 0 || !(← recMetaVisC eP symM visM fnS) then return false
  let (dC', bd) ← match dC.fM[fnS]? with
    | some b => pure (dC, b)
    | none => match lookupSymModC symM fnS with
      | some (cM, _) =>
        let some d2 ← loadVerifiedModC sp eP getModIR getModInits isAllowedInitMod cM | return false
        match d2.fM[fnS]? with | some b => pure (d2, b) | none => return false
      | none => return false
  let some ps := parseFnParamsC bd | return false
  let vis := vis.insert fnS; let mut st : PureCbStC := { vs := ps.foldl (·.insert ·) {} }
  for l0 in (bd.splitOn "\n").drop 1 do
    let ln := l0.trimAscii.toString; if ln.isEmpty then continue
    match pcbStepCtrlC ln st with
    | none => return false | some (some st') => st := st'
    | some none =>
      let some (st', cbs) := pcbStepStmtC dC' symM ln st noNonFreshMut | return false
      st := st'; for cb in cbs do if !(← chkPureCbC sp eP getModIR getModInits isAllowedInitMod
          symM visM dC' (fuel - 1) cb vis noNonFreshMut) then return false
  let badBack := st.backTgts.any fun lb => st.lblHadTok.contains lb || st.lblOuterMut.contains lb
  let badStartF := st.startFreed.any fun v => ps.contains v && st.mutOrExclVars.contains v
  return st.fnPend.isNone && !st.expectBrace && st.pendEM.isNone && !badBack && !badStartF &&
    !pcbHasCycC st.lblEdges
private def isSafeAttrLeanPrimC (op : String) : Bool := op.startsWith "lean_" &&
  let r := (op.drop 5).toString
  let hP p (w : String) := r.startsWith p && (w.splitOn " ").contains (r.drop p.length).toString
  (r.startsWith "apply_" && ((r.drop 6).toString.toNat?.any fun n => 1 <= n && n <= 16)) ||
  (("inc inc_ref inc_n inc_ref_n dec dec_ref dec_ref_known del_object is_exclusive is_scalar" ++
    " mark_persistent obj_tag obj_tag_nat alloc_ctor ctor_set ctor_set_tag ctor_release ctor_get"
    ++ " alloc_closure closure_set closure_get box unbox unsigned_to_nat uint64_to_nat cstr_to_nat"
    ++ " mk_string_unchecked float_of_nat float32_of_nat mk_array mk_empty_byte_array name_eq whnf"
    ++ " mk_empty_array_with_capacity name_hash_ptr find_expr replace_expr local_ctx_find" ++
    " infer_type kernel_whnf kernel_is_def_eq kernel_check st_mk_ref mk_io_user_error" ++
    " internal_panic_unreachable").splitOn " ").contains r || hP "array_" ("get_size size fget" ++
    " fget_borrowed get get_borrowed uget uget_borrowed fset set uset push pop mk to_list" ++
    " propagate_mark") || hP "byte_array_" "get size push mk" || hP "st_ref_" ("get set put" ++
    " take reset swap ptr_eq") || hP "io_result_" "is_ok is_error get_value mk_ok mk_error" ||
  hP "string_" ("append dec_eq dec_lt hash length utf8_byte_size utf8_get utf8_get_fast" ++
    " utf8_next utf8_next_fast utf8_prev utf8_at_end utf8_extract push data mk") || hP "expr_"
    ("eqv equal hash has_loose_bvar consume_type_annotations instantiate1 instantiate" ++
    " instantiate_rev abstract abstract_range lift_loose_bvars lower_loose_bvars") ||
  #["usize", "uint8", "uint16", "uint32", "uint64", "float", "float32"].any (fun t =>
    r == "ctor_get_" ++ t || r == "ctor_set_" ++ t || r == t ++ "_once" || r == "obj_once" ||
    (t != "uint8" && t != "uint16" && (r == "box_" ++ t || r == "unbox_" ++ t))) ||
  hP "nat_" ("add sub mul div mod pow gcd log2 shiftl shiftr lor land lxor dec_eq dec_le dec_lt" ++
    " to_int") || hP "usize_" ("add sub mul div mod land lor xor shift_left shift_right dec_eq" ++
    " dec_lt dec_le of_nat to_nat mix_hash") || #["uint8_", "uint16_", "uint32_", "uint64_"].any
    (hP · ("of_nat of_nat_mk to_nat to_usize add sub mul dec_eq dec_lt dec_le land lor xor" ++
      " shift_left shift_right mix_hash"))
private def isExactAllowLeanModC (m : Name) : Bool := m.toString.startsWith "Lean." &&
  (("Attributes ScopedEnvExtension Environment MonadEnv ResolveName ReservedNameAction CoreM Log" ++
    " Elab.InfoTree.Main Meta.Basic Meta.WHNF Meta.InferType Util.Recognizers ReducibilityAttrs" ++
    " Structure ProjFns").splitOn " ").contains (m.toString.drop 5).toString
private def isExplicitSafeLeanDeclC (mj uOwn : Name) : Bool :=
  let (s, hasP) := (uOwn.toString, fun (p w : String) =>
    uOwn.toString.startsWith p && (w.splitOn " ").contains (uOwn.toString.drop p.length).toString)
  if mj == `Lean.Environment then s.startsWith "Lean.ConstantInfo." || s == "Lean.isPrivateName" ||
    hasP "Lean.Environment." ("contains find? getModuleIdxFor? header isProjectionFn setExporting"
      ++ " setRecordingDeps mainModule imports allImportedModuleNames isModule")
  else if mj == `Lean.Attributes then #[`Lean.instBEqAttributeKind.beq, `Lean.AttributeKind.beq
    ].contains uOwn else if mj == `Lean.ScopedEnvExtension then false
  else if #[`Lean.CoreM, `Lean.MonadEnv, `Lean.ResolveName, `Lean.ReservedNameAction,
      `Lean.Elab.InfoTree.Main, `Lean.Log].contains mj then
    hasP "Lean." ("Elab.realizeGlobalConstNoOverloadWithInfo realizeGlobalConstNoOverload getRef"
      ++ " throwError throwErrorAt throwUnknownConstant throwUnknownConstantAt replaceRef getEnv"
      ++ " throwUnknownIdentifierAt modifyEnv getOptions getCurrNamespace getOpenDecls withRef"
      ++ " withOptions Core.checkSystem logWarning logWarningAt logInfo logInfoAt logError"
      ++ " logErrorAt Exception.isRuntime")
  else if #[`Lean.Meta.Basic, `Lean.Meta.WHNF, `Lean.Meta.InferType].contains mj then
    hasP "Lean.Meta." ("Config.toKey forallTelescopeReducingAuxAux forallTelescopeReducingImp" ++
      " withLocalDeclImp forallTelescope forallTelescopeReducing withLocalDecl isProp whnfR whnf"
      ++ " inferType") else if mj == `Lean.Util.Recognizers then
    hasP "Lean.Expr." "isEq eq? iff? not? and? arrow? app1? app2? app3? app4? nat?"
  else if mj == `Lean.ReducibilityAttrs then #[`Lean.getReducibilityStatusCore,
      `Lean.instBEqReducibilityStatus.beq].contains uOwn
  else (mj == `Lean.Structure && uOwn == `Lean.getStructureInfo?) ||
    (mj == `Lean.ProjFns && uOwn == `Lean.Environment.isProjectionFn)
private def isSafeAttrStdModC (m : Name) : Bool := let s := m.toString
  let hP p (w : String) := s.startsWith p && (w.splitOn " ").contains (s.drop p.length).toString
  if m.getRoot == `Init then #["Data.", "Control.", "Grind."].any (s.startsWith <| "Init." ++ ·) ||
    hP "Init." "Prelude Core GetElem Classical Coe SizeOf WF Meta Meta.Defs"
  else if m.getRoot == `Std then
    m == `Std || #["Data.", "Classes.", "Internal.List."].any (s.startsWith <| "Std." ++ ·)
  else m.getRoot == `Lean && (isExactAllowLeanModC m || #["Name", "Persistent", "Json"].any
    (s.startsWith <| "Lean.Data." ++ ·) || hP "Lean.Data." ("Options Format Position LBool KVMap"
    ++ " Trie HashMap HashSet RBMap RBTree SMap OpenDecl") || hP "Lean." ("Expr Level Syntax" ++
      " Message Exception Declaration LocalContext MetavarContext Modifiers PrivateName"))
private def isBadAttrStdTypeConstC (d : Name) : Bool := d == `System.FilePath || d == `Lean.Dynlib
  || #[`IO, `BaseIO, `Task, `ShareCommon, `Lake].contains d.getRoot || (("Std.Internal.UV." ++
    " Std.Net. Std.Sync. Std.Http. Std.Async. Std.Time. Lean.Compiler. Lean.Server. Lean.Widget."
    ++ " Lean.Elab.Frontend Lean.Elab.Command").splitOn " ").any (d.toString.startsWith ·)
private def isSpec4OverrideC (eP : Environment) (own : Name) : Bool := match own with
  | .str b "_override" =>
    let mOf d := (eP.getModuleIdxFor? d).bind (eP.header.moduleNames[·.toNat]?)
    mOf b == mOf own && ((mOf b == some `Lean.Expr && (("bvar fvar mvar sort const app lam" ++
      " forallE letE lit mdata proj").splitOn " ").any (b == `Lean.Expr ++ ·.toName)) ||
      (mOf b == some `Lean.Level && ("zero succ max imax param mvar".splitOn " ").any
        (b == `Lean.Level ++ ·.toName)) ||
      (mOf b == some `Init.Prelude && #[`Lean.Name.str, `Lean.Name.num].contains b))
  | _ => false
private def isSafeLeanZeroArgC (uOwn : Name) : Bool := uOwn.toString.startsWith "Lean." &&
  (("Options.empty instInhabitedExpr unknownIdentifierMessageTag NameSet.empty NameMap.empty" ++
    " Level.zero MessageData.nil Syntax.missing SourceInfo.none" ++
    " PersistentHashMap.mkEmptyEntriesArray").splitOn " ").contains (uOwn.toString.drop 5).toString
private def isSafeAttrStdDeclC (eP : Environment) (cP : Kernel.Environment) (mj : Name)
    (d : IR.Decl) : Bool :=
  let rec atG : Name → List (Sum String Nat) → Option Name
    | .str _ "_at_", a => some (a.foldl (init := .anonymous) fun r s => s.elim (.str r) (.num r))
    | .str p s, a => atG p (.inl s :: a) | .num p k, a => atG p (.inr k :: a) | _, _ => none
  let rec rO : Name → Name
    | n@(.str p _) | n@(.num p _) => if (cP.find? n).isSome then n else rO p | n => n
  let rec stA : Name → Name | .str p "_boxed" | .str p "_redArg" => stA p | n => n
  let (nm, base) := (d.name, (atG d.name []).getD d.name)
  let own0 := if (cP.find? nm).isSome then nm else rO base
  let (own, uNm) := (if own0 == .anonymous then stA base else own0, privateToUserName nm)
  let (uOwn, badRoot) := (privateToUserName own, fun (n : Name) =>
    #[`IO, `BaseIO, `EIO, `ST, `Task, `System, `Lake, `ShareCommon].contains n.getRoot)
  if badRoot nm || badRoot own || badRoot uNm || badRoot uOwn ||
      (mj.getRoot == `Lean && d.params.isEmpty && !isSafeLeanZeroArgC uOwn) then false else
    let hasBadSub (s : String) := (("dbgTrace dbgSleep dbgStackTrace profileit loadDynlib" ++
      " loadPlugin writeModule readModule importModules runFrontend addDecl addAndCompile" ++
      " compileDecl evalConst evalExpr evalDecl enableInitializers setImplementedBy setExtern" ++
      " unsafe Unsafe initFn panic").splitOn " ").any fun k => (s.splitOn k).length > 1
    let badName := (("sorryAx Lean.ofReduceBool Lean.trustCompiler ptrAddrUnsafe withPtrAddr" ++
      " withPtrEq withPtrEqDecEq timeit allocprof withIsExclusive Lean.Order.fix").splitOn " "
      ).contains own.toString || hasBadSub nm.toString || hasBadSub own.toString ||
      hasBadSub uOwn.toString
    if badName then false else if isExactAllowLeanModC mj then isExplicitSafeLeanDeclC mj uOwn
    else match cP.find? own with
      | none => #[(`Lean.Expr, `Lean.Expr.getAppArgsAux)].contains (mj, uOwn)
      | some ci => let okAx := #[``propext, ``Classical.choice, ``Quot.sound].contains own
        if (ci.isUnsafe && !isSpec4OverrideC eP own) || (ci.isAxiom && !okAx &&
            (getOriginalConstKind? eP own).all (fun k => k != .defn && k != .thm && k != .opaque))
          then false else !ci.type.foldConsts false (fun d b => b || isBadAttrStdTypeConstC d)
private def buildStdIrSymsC (eP : Environment) (getModIR : Nat → Array IR.Decl)
    (srE : HashSet Name) : SS × MS UInt64 :=
  let st : SS := Id.run do
    let (cP, ms) := (eP.checked.get, eP.header.moduleNames); let mut st : SS := {}
    for j in [:ms.size] do
      if srE.contains ms[j]! && isSafeAttrStdModC ms[j]! then for d in getModIR j do
        if isSafeAttrStdDeclC eP cP ms[j]! d then st := st.insert (cSymOf eP d.name)
    return st
  (st, buildStdApMaskC eP getModIR srE isSafeAttrStdModC st)
private def isSafeAttrStdGlobC (g : String) : Bool := g.startsWith "l_Lean_" && (("Options_empty"
    ++ " instInhabitedExpr unknownIdentifierMessageTag NameSet_empty ShareCommon_objectFactory" ++
    " Level_zero").splitOn " ").contains (g.drop 7).toString
private def isAttrLocalOrKwC (tk : String) : Bool := tk.startsWith "v_" || tk.startsWith "_tmp_" ||
  (("if else switch case default goto return break sizeof void double float uint8_t uint16_t" ++
    " uint32_t uint64_t size_t lean_object _start _args").splitOn " ").contains tk
private def betaAppC (v : Expr) (as : Array Expr) (i : Nat) : Expr :=
  if h : i < as.size then match v.consumeMData with
    | .lam _ _ b _ => betaAppC (b.instantiate1 as[i]) as (i + 1)
    | _ => mkAppN v (as.extract i as.size) else v
private def isSortDomC (cP : Kernel.Environment) : Nat → Expr → Bool
  | 0, _ => true
  | f + 1, e0 => match e0.consumeMData with
    | .forallE _ _ b _ => isSortDomC cP f b
    | e => e.isSort || e.getAppFn.consumeMData.constName?.any fun nm => match cP.find? nm with
      | some (.defnInfo dv) => isSortDomC cP f (betaAppC dv.value e.getAppArgs 0) | _ => false
private partial def isSafeExtTyC (cP : Kernel.Environment) (seen : HashSet Expr) :
    Nat → Expr → Bool → Bool
  | 0, _, _ => false
  | fuel + 1, e0, inRec =>
    let e := e0.consumeMData; if seen.contains e || e.isLit || (inRec && e.isBVar) then true
    else if inRec && e.isApp && e.getAppFn.consumeMData.isLambda then
      isSafeExtTyC cP seen fuel (betaAppC e.getAppFn.consumeMData e.getAppArgs 0) true
    else if inRec && e.isProj then isSafeExtTyC cP seen fuel e.projExpr! true
    else if inRec && e.isLambda then
      !isSortDomC cP 8 e.bindingDomain! && isSafeExtTyC cP seen fuel e.bindingBody! true
    else if !(e.isConst || e.isApp) then false
    else match e.getAppFn.consumeMData with
      | .const nm _ =>
        let (as, s, sn) := (e.getAppArgs, nm.toString, seen.insert e)
        let has (w : String) := (w.splitOn " ").contains s
        let p0 := "Nat Int Bool Char String Substring ByteArray Unit PUnit Empty PEmpty Ordering" ++
          " UInt8 UInt16 UInt32 UInt64 USize Int8 Int16 Int32 Int64 ISize Float Float32 BitVec Fin"
          ++ " Lean.Name Lean.NameSet Lean.NameHashSet Lean.Expr Lean.Level Lean.Syntax Lean.KVMap"
          ++ " Lean.SourceInfo Lean.Position Lean.Options Lean.Format Lean.OpenDecl Lean.LBool" ++
          " Lean.AttributeKind Lean.ReducibilityStatus Lean.BinderInfo Lean.Literal Lean.MVarId" ++
          " Lean.FVarId Lean.LMVarId Lean.DataValue System.FilePath"
        let p1 := "Array List Option Vector Lean.NameMap Lean.NameHashMap Lean.PersistentArray" ++
          " Lean.PHashSet Lean.PersistentHashSet Std.HashSet Std.ExtHashSet Std.TreeSet Lean.RBTree"
        let p2 := "Prod PProd Sum PSum Except Std.HashMap Std.ExtHashMap Std.TreeMap Lean.RBMap" ++
          " Lean.SMap Lean.PHashMap Lean.PersistentHashMap"
        let rec isS : Nat → Expr → Bool
          | k + 1, x => match x.consumeMData with | .lam _ _ b _ => isS k b | _ => false
          | 0, x => x.consumeMData.isSort
        if has ("Lean.Environment Lean.Kernel.Environment Lean.VisibilityMap Lean.Core.State IO" ++
            " Lean.Core.Context Lean.Meta.State Lean.Meta.Context ST.Ref IO.Ref Std.Mutex Task" ++
            " Std.BaseMutex Std.RecursiveMutex IO.Promise BaseIO EIO EST StateRefT' ReaderT StateT"
            ++ " Dynamic Lean.Dynlib Thunk Lean.MessageData Lean.Exception Lean.Message" ++
            " Lean.MessageLog Lean.MessageDataContext Lean.PPContext Lean.Elab.InfoState" ++
            " Lean.Elab.InfoTree Lean.Elab.ContextInfo Lean.TraceState") then false
        else if has p0 || (nm == `ShareCommon.State && as.size == 1 &&
            as[0]!.consumeMData.isConstOf `Lean.ShareCommon.objectFactory) then true
        else if has p1 then as.size >= 1 && isSafeExtTyC cP sn fuel as[0]! inRec
        else if has p2 then as.size >= 2 && isSafeExtTyC cP sn fuel as[0]! inRec &&
          isSafeExtTyC cP sn fuel as[1]! inRec
        else if s.endsWith ".brecOn" then match cP.find? nm.getPrefix with
          | some (.inductInfo v) => !v.isUnsafe && v.numIndices == 0 && as.size == v.numParams + 3
            && isSafeExtTyC cP sn fuel (mkAppN (mkConst nm.getPrefix) (as.extract 0 v.numParams))
              false && isS 1 as[v.numParams]! && isSafeExtTyC cP sn fuel as.back! true
          | _ => false
        else match cP.find? nm with
          | some (.defnInfo dv) => dv.safety != .unsafe &&
              isSafeExtTyC cP sn fuel (betaAppC dv.value as 0) inRec
          | some (.inductInfo iv) => !iv.isUnsafe && as.size >= iv.numParams &&
            iv.ctors.all fun cn => match cP.find? cn with
            | some (.ctorInfo cv) =>
              let rec inst (i : Nat) (t : Expr) : Option Expr := if i < iv.numParams then
                match t.consumeMData with
                | .forallE _ _ b _ => inst (i + 1) (b.instantiate1 as[i]!) | _ => none else some t
              let rec chkF (t : Expr) : Bool := match t.consumeMData with
                | .forallE _ d b _ => isSafeExtTyC cP sn fuel d false && chkF b
                | t' => t'.getAppFn.consumeMData.isConstOf nm
              (inst 0 cv.type).any chkF | _ => false
          | some (.recInfo rv) => let (m0, m1) := (rv.numParams + rv.numMotives,
              rv.numParams + rv.numMotives + rv.numMinors); let t0 := m1 + 1
            !rv.isUnsafe && rv.numIndices == 0 && as.size >= t0 && isSafeExtTyC cP sn fuel
              (mkAppN (mkConst nm.getPrefix) (as.extract 0 rv.numParams)) false &&
              (as.extract m0 m1 ++ as.extract t0 as.size).all (isSafeExtTyC cP sn fuel · true)
          | _ => false
      | _ => false
private def extKindArC : Option Name → UInt8 × Nat
  | some `Lean.EnvExtension => (1, 1) | some `Lean.PersistentEnvExtension => (2, 3)
  | some `Lean.SimplePersistentEnvExtension => (2, 2) | some `Lean.ScopedEnvExtension => (3, 3)
  | some `Lean.SimpleScopedEnvExtension => (3, 2) | _ => (0, 0)
private def isPureRetTyC (cP : Kernel.Environment) (nPs : Nat) (t0 : Expr) : UInt8 :=
  let ok (e : Expr) := isSafeExtTyC cP {} 48 e false
  let rec cod : Nat → Nat → Expr → Nat × Expr
    | k + 1, p, e => match e.consumeMData with | .forallE _ _ b _ => cod k (p + 1) b | e' => (p, e')
    | 0, p, e => (p, e.consumeMData)
  let chk (e0 : Expr) : Bool := let e := e0.consumeMData
    let (fn, as) := (e.getAppFn.consumeMData.constName?, e.getAppArgs)
    if fn == some `EST.Out && as.size == 3 then
      ok as[0]! && (as[1]!.consumeMData.isConstOf ``IO.RealWorld || ok as[1]!) && ok as[2]!
    else if fn == some `EStateM.Result && as.size == 3 then ok as[0]! && ok as[1]! && ok as[2]!
    else if fn == some `EIO && as.size == 2 then ok as[0]! && ok as[1]!
    else if fn.any (#[`IO, `BaseIO].contains ·) && as.size == 1 then ok as[0]! else ok e
  let (pl, c) := cod nPs 0 t0; let (fn, as) := (c.getAppFn.consumeMData.constName?, c.getAppArgs)
  if fn.any (#[`Lean.Meta.MetaM, `Lean.Core.CoreM, `Lean.AttrM].contains ·) && as.size == 1 &&
      nPs >= pl + (if fn == some `Lean.Meta.MetaM then 4 else 2) && ok as[0]! then 1
  else if chk c then 2 else 0
private partial def hasBadEnvExtDeclC (cP : Kernel.Environment) (nm : Name) : Bool :=
  let p0 := Expr.sort .zero; let skip (fn : Name) := let s := fn.toString
    (s.startsWith "Lean." && (("KeyedDeclsAttribute AttributeImpl Environment Meta.SimpExtension" ++
      " Meta.Simp.SimprocExtension Meta.Sym.Simp.SymSimpExtension Core.State Meta.State Expr" ++
      " Core.Context Meta.Context Syntax MessageData Name NameSet").splitOn " ").contains
      (s.drop 5).toString) || (("Nat Int Bool Char String ByteArray Unit PUnit Empty UInt8 UInt16"
      ++ " UInt32 UInt64 USize Float Float32 BitVec Fin").splitOn " ").contains s
  let rec codT (e : Expr) : Expr := match e.consumeMData with | .forallE _ _ b _ => codT b | e => e
  let rec hT (e : Expr) : Bool := match e.consumeMData with
    | .sort l => !l.isZero | .app f x | .lam _ f x _ | .forallE _ f x _ => hT f || hT x | _ => false
  let rec go (f : Nat) (e0 : Expr) : StateM (HashSet Expr) Bool := let e := e0.consumeMData; do
    if (← get).contains e then return false else if f == 0 then return true
    modify (·.insert e); let f' := f - 1; match e with
    | .forallE _ d b _ | .lam _ d b _ => go f' d <||> go f' (b.instantiate1 p0)
    | .letE _ t v b _ => go f' t <||> go f' v <||> go f' (b.instantiate1 v) | .proj _ _ b => go f' b
    | _ =>
      let (g, a) := (e.getAppFn.consumeMData.constName?, e.getAppArgs); let (k, r) := extKindArC g
      if k > 0 then return !(a.size == r && a.all (isSafeExtTyC cP {} 48 · false))
      for x in a do if ← go f' x then return true
      if g.any skip then return false
      match g.bind cP.find? with
      | some (.defnInfo dv) => if isSortDomC cP 8 dv.type || hT (codT dv.type) then
          go f' (betaAppC dv.value a 0) else pure false
      | some (.inductInfo iv) => if a.size < iv.numParams || codT iv.type == p0 then pure false else
        iv.ctors.anyM fun cn => match cP.find? cn with
        | some (.ctorInfo cv) =>
          let rec inst (i : Nat) (t : Expr) := if i < iv.numParams then match t.consumeMData with
            | .forallE _ _ b _ => inst (i + 1) (b.instantiate1 a[i]!) | _ => none else some t
          let rec chkF (t : Expr) : StateM (HashSet Expr) Bool := match t.consumeMData with
            | .forallE _ d b _ => go f' d <||> chkF (b.instantiate1 p0) | _ => pure false
          (inst 0 cv.type).elim (pure false) chkF
        | _ => pure false
      | _ => pure false
  (cP.find? nm).any fun ci => (go 64 ci.type).run' {}
private def envExtKindC (eP : Environment) (nm : Name) : UInt8 := if !isMarkedMeta eP nm then 0
  else let cP := eP.checked.get; (cP.find? nm).elim 0 fun ci => let t := ci.type.consumeMData
    let ((kd, ar), as) := (extKindArC t.getAppFn.consumeMData.constName?, t.getAppArgs)
    if kd > 0 && as.size == ar && as.all (isSafeExtTyC cP {} 48 · false) then kd else 0
private def splitCallArgsC (ts : Array String) : Option (Array (Array String)) := Id.run do
  if ts.size < 6 || ts[1]? != some "=" || ts[3]? != some "(" || ts[ts.size - 2]? != some ")" ||
      ts[ts.size - 1]? != some ";" then return none
  let mut (d, cur, out) : Nat × Array String × Array (Array String) := (0, #[], #[])
  for k in [4 : ts.size - 2] do
    let tk := ts[k]!; if tk == "(" then d := d + 1; cur := cur.push tk
    else if tk == ")" then if d == 0 then return none else d := d - 1; cur := cur.push tk
    else if tk == "," && d == 0 then out := out.push cur; cur := #[] else cur := cur.push tk
  return if d != 0 then none else some (if !cur.isEmpty || !out.isEmpty then out.push cur else out)
private def nthCallArgC (ts : Array String) (idx : Nat) : Option String := (splitCallArgsC ts).bind
  fun args => args[idx]?.bind fun a => if a.size == 1 && isCId a[0]! then some a[0]! else none
/-- Exact `(extArgIdx, requiredKind)` for allowed `*EnvExtension*` ops (`[R8-P0-4]`). -/
private def gatedEnvExtOpInfoC (s : String) : Option (Nat × UInt8) :=
  let mP (p : String) (xs : Array (String × Nat × UInt8)) := xs.findSome? fun (k, v) =>
    if p ++ k == s then some v else none; let mk p := mP ("l_Lean_" ++ p)
  mP "l___private_Lean_Environment_0__Lean_EnvExtension_" #[("modifyStateCore", (1, 1)),
    ("modifyStateCore___redArg", (0, 1)), ("panicUnloggedWrite", (1, 1)), ("getState", (2, 1)),
    ("panicUnloggedWrite___redArg", (0, 1)), ("getStateUnsafe___redArg", (1, 1)),
    ("getStateUnsafe", (2, 1))] <|> mk "EnvExtension_" #[("setState___redArg", (0, 1)),
    ("setState", (1, 1))] <|> mk "PersistentEnvExtension_" #[("addEntry___redArg", (0, 2)),
    ("addEntry", (3, 2)), ("getState___redArg", (1, 2)), ("getState", (4, 2))] <|>
  mk "SimplePersistentEnvExtension_" #[("addEntry___redArg", (0, 2)), ("addEntry", (2, 2)),
    ("getState___redArg", (1, 2)), ("getState", (3, 2))] <|> mk "ScopedEnvExtension_"
    #[("addEntry___redArg", (0, 3)), ("addEntry", (3, 3)), ("addCore___redArg", (1, 3)),
    ("addCore", (4, 3)), ("getState___redArg", (1, 3)), ("getState", (4, 3))] <|>
  mk "SimpleScopedEnvExtension_" #[("getState___redArg", (1, 3)), ("getState", (3, 3))]
private partial def fnRetExtKindC (dC : MCData) (fnSym : String) (fuel : Nat) : UInt8 := Id.run do
  let some (bd, ps) := dC.fM[fnSym]?.bind fun b => (parseFnParamsC b).map (b, ·) | return 0
  let mut (bad, cnt, tokLs) : SS × MS Nat × Array (Array String) := ({}, {}, #[])
  for p in ps do bad := bad.insert p; cnt := cnt.insert p 1
  for ln0 in (bd.splitOn "\n").drop 1 do
    let ln := ln0.trimAscii.toString
    if isDeclLineC ln || (parseRcLineC ln).isSome || ln.isEmpty ||
        #["_start:", "{", "}"].contains ln then continue
    if ln == "else" || ln.endsWith ":" then return 0
    let ts := stripConstCast dC (tokC ln)
    if ts[0]? == some "(" || (ts.filter (· == ";")).size > 1 || ts.any (#["{", "}", "if", "else",
        "goto", "switch", "while", "for", "?", ":", "lean_ctor_release", "lean_del_object"].contains
        ·) then return 0
    for k in [:ts.size] do if ts[k]! == "=" then
      let (prev, nxt) := (ts[k - 1]?.getD "", ts[k + 1]?.getD "")
      if !#["=", "!", "<", ">"].contains prev && nxt != "=" then
        if k != 1 || !isCId prev then return 0
        let n := cnt[prev]?.getD 0 + 1
        cnt := cnt.insert prev n; if n > 1 then bad := bad.insert prev
    tokLs := tokLs.push ts
  let mut (regKd, fresh, alias, retKd?) : MS UInt8 × SS × MS SS × Option UInt8 := ({}, {}, {}, none)
  let grpOf (al : MS SS) (x : String) : SS := (al[x]?.getD {}).insert x
  for ts in tokLs do match ts with
    | #[v, "=", src, ";"] =>
      if v.startsWith "v_" && src.startsWith "v_" && !bad.contains v && !bad.contains src then
        let g := (grpOf alias v).fold (·.insert ·) (grpOf alias src)
        alias := g.fold (fun m x => m.insert x g) alias
        if let some k := regKd[src]? then regKd := regKd.insert v k else bad := bad.insert v
        if fresh.contains src then fresh := fresh.insert v
      else if v.startsWith "v_" then bad := bad.insert v
    | #["return", v, ";"] =>
      if bad.contains v then return 0
      let some k := regKd[v]? | return 0
      match retKd? with | none => retKd? := some k | some k0 => if k0 != k then return 0
    | _ =>
      if ts[0]? == some "return" then return 0
      let isSet := ts.any fun t => t.startsWith "lean_ctor_set" || t == "lean_closure_set"
      if isSet && (ts.size < 6 || ts[1]! != "(" || !fresh.contains ts[2]! || regKd.contains ts[2]!
          || (grpOf alias ts[2]!).any regKd.contains ||
          !(ts[0]!.startsWith "lean_ctor_set" || ts[0]! == "lean_closure_set")) then return 0
      let mut inC := false; for k in [:ts.size] do
        let t := ts[k]!; if t == "(" then inC := true
        else if inC && t.startsWith "v_" && (!isSet || k > 2) then for a in grpOf alias t do
          regKd := regKd.erase a; fresh := fresh.erase a; bad := bad.insert a
      if ts.size >= 6 && ts[0]!.startsWith "v_" && ts[1]! == "=" && ts[3]! == "(" &&
          ts[ts.size - 2]! == ")" && ts[ts.size - 1]! == ";" then
        let (v, op) := (ts[0]!, ts[2]!)
        if (op == "lean_alloc_ctor" || op == "lean_alloc_closure") && !bad.contains v then
          fresh := fresh.insert v
        let hasR (w : String) := (w.splitOn " ").any ("l_Lean_register" ++ · == op)
        let k : UInt8 := if hasR "EnvExtension___redArg EnvExtension" then 1
          else if hasR ("SimplePersistentEnvExtension___redArg SimplePersistentEnvExtension" ++
              " PersistentEnvExtension___redArg PersistentEnvExtension") then 2
          else if hasR ("SimpleScopedEnvExtension___redArg SimpleScopedEnvExtension" ++
              " ScopedEnvExtension___redArg ScopedEnvExtension") then 3
          else if fuel > 0 && dC.fM.contains op then fnRetExtKindC dC op (fuel - 1) else 0
        if k != 0 && !bad.contains v then regKd := regKd.insert v k else bad := bad.insert v
      else if ts.size >= 3 && ts[0]!.startsWith "v_" && ts[1]! == "=" then bad := bad.insert ts[0]!
  return retKd?.getD 0
private def verifiedExtInitKindC (dC : MCData) (l : String) : UInt8 :=
  (dC.iValFn[l]?).elim 0 (fnRetExtKindC dC · 8)
private def envParamKindC (t0 : Expr) : UInt8 := match t0.consumeMData with
  | .forallE .. => 0
  | e1 => let (fn, as) := (e1.getAppFn.consumeMData.constName?, e1.getAppArgs)
    let has (xs : Array Name) (x : Expr) := x.getUsedConstants.any xs.contains
    let (hE, hR) := (has #[`Lean.Environment, `Lean.Kernel.Environment, `Lean.VisibilityMap,
      `Lean.Core.State], has #[`ST.Ref, `IO.Ref, `Std.Mutex])
    if fn.any (#[`ST.Ref, `IO.Ref, `Std.Mutex].contains ·) then 7
    else if fn == some `Lean.Core.State then 4 else if fn.any (#[`Lean.Environment,
      `Lean.Kernel.Environment, `Lean.VisibilityMap].contains ·) then 5
    else if fn == some ``Prod && as.size == 2 then match hE as[0]!, hE as[1]! with
      | true, false => 16 | false, true => 17 | true, true => 6
      | false, false => if hR e1 then 7 else 0
    else if hE e1 then 6 else if hR e1 then 7 else 0
private def seedEnvParamsC (eP : Environment) (symM : MS (Name × Name)) (fnS : String)
    (nPs : Nat) : Array (Nat × UInt8) := Id.run do
  let some (_, nm0) := lookupSymModC symM fnS | return #[]
  let nm := match nm0 with
    | .str (.str p "_redArg") "_boxed" | .str p "_redArg" | .str p "_boxed" => p | u => u
  let rec doms : Expr → Array Expr → Array Expr
    | .forallE _ d b _, a => doms b (a.push d) | _, a => a
  let isEr t := let u := Expr.consumeMData t; u.isSort || #[``lcVoid, ``lcErased].any u.isConstOf
  let ts : Array Expr := match Compiler.LCNF.getDeclCore? eP Compiler.LCNF.baseExt nm with
    | some d => if d.params.size == nPs then d.params.map (·.type) else
        let f := (d.params.map (·.type)).filter (!isEr ·); if f.size == nPs then f else #[]
    | none => (eP.checked.get.find? nm).elim #[] (doms ·.type #[])
  return if ts.size != nPs then #[] else (Array.range nPs).foldl (init := #[]) fun a i =>
    let k := envParamKindC ts[i]!; if k > 0 then a.push (i, k) else a
private def isStdEnvGetC (fn : String) : Bool := fn.startsWith "l_Lean_getEnv" || fn == "l_get" ||
  (fn.splitOn "_getEnv").length > 1 || fn.startsWith "l_get___" || (("l_Lean_Core_instMonadEnv" ++
    " l_ST_Prim_Ref_get l_ST_Prim_Ref_take l_ST_Prim_Ref_swap l_getThe l_IO_Ref_get l_IO_Ref_take"
    ++ " l_IO_Ref_swap l_StateRefT_x27_get l_StateRefT_x27_modifyGet l_StateT_get" ++
    " l_StateT_modifyGet l_MonadState l_Lean_Core_State_env").splitOn " ").any (fn.startsWith ·)
private def stdModClosKC (op : String) : Option UInt8 := if (("l_Lean_modifyEnv l_Lean_MonadEnv_"
    ++ " l_Lean_modifyGetEnv l_Lean_Core_instMonadEnv").splitOn " ").any (op.startsWith ·) then
    some 5 else if op == "l_modify" || op.startsWith "l_modify___" || (("l_ST_Prim_Ref_modify" ++
      " l_IO_Ref_modify l_StateRefT_x27_modify l_StateT_modify l_MonadState").splitOn " ").any
      (op.startsWith ·) then some 4 else none
private def isPureEnvReadOpC (op : String) : Bool := (op.startsWith "lean_" && (("ctor_get" ++
    " is_exclusive is_scalar obj_tag array_get_size array_size st_ref_set st_ref_put alloc_ctor"
    ++ " alloc_closure").splitOn " ").contains (op.drop 5).toString) || (op.startsWith
    "l_Lean_Environment_" && (("find_x3f contains getModuleIdxFor_x3f header isProjectionFn" ++
      " mainModule imports allImportedModuleNames isModule").splitOn " ").any
      ((op.drop 19).toString.startsWith ·)) || (op.startsWith "l_Lean_" &&
    (op.splitOn "_getState").length > 1) || (("l_Lean_getStructureInfo_x3f" ++
    " l_Lean_instantiateMVarsCore l_Lean_getReducibilityStatusCore" ++
    " l___private_Lean_Environment_0__Lean_EnvExtension_getState").splitOn " ").any
    (op.startsWith ·)
private def isPureMetaDataOpC (op : String) : Bool := (("lean_infer_type lean_whnf l_Lean_log" ++
    " l_Lean_Elab_realizeGlobalConstNoOverload l_Lean_Meta_whnf l_Lean_realizeGlobalConstNoOverload"
    ++ " l_Lean_Meta_inferType l_Lean_Meta_isProp l_Lean_Core_checkSystem l_Lean_throw").splitOn " "
    ).any (op.startsWith ·)
private def isMetaHoOpC (op : String) : Bool := (("l_Lean_Meta_forallTelescope l_Lean_withRef" ++
    " l___private_Lean_Meta_Basic_0__Lean_Meta_forallTelescope l_Lean_Meta_withLocalDecl" ++
    " l___private_Lean_Meta_Basic_0__Lean_Meta_withLocalDecl l_Lean_withOptions").splitOn " "
    ).any (op.startsWith ·)
private def isStdMsgFnC (eP : Environment) (symM : MS (Name × Name)) (fnS : String) (nPs : Nat) :
    Bool × UInt8 :=
  let stripB : Name → Name
    | .str (.str p "_redArg") "_boxed" | .str p "_redArg" | .str p "_boxed" => p | u => u
  let rec cod : Expr → Expr | .forallE _ _ b _ => cod b | e => e.consumeMData
  let (cP, fn?) := (eP.checked.get, lookupSymModC symM fnS)
  let okExc (e0 : Expr) : Bool := let e := cod e0; let as := e.getAppArgs
    e.getAppFn.consumeMData.isConstOf `EST.Out && as.size == 3 &&
    as[0]!.consumeMData.isConstOf `Lean.Exception && (as[1]!.consumeMData.isConstOf ``lcAny ||
      as[1]!.consumeMData.isConstOf ``IO.RealWorld) && (as[2]!.isBVar ||
      as[2]!.consumeMData.isConstOf ``lcErased || isSafeExtTyC cP {} 48 as[2]! false) &&
    !e.getUsedConstants.any (#[`Lean.Environment, `Std.Mutex, `Lean.Kernel.Environment,
      `Lean.Core.State, `Lean.VisibilityMap, `ST.Ref, `IO.Ref, `Lean.Core.Context].contains ·)
  let isStdThrow := fn?.any fun (_, nm) => let (u, own) := (stripB nm, metaOwnerOfC cP nm)
    let p? := ("throwError throwErrorAt throwUnknownConstant throwUnknownConstantAt" ++
      " throwUnknownIdentifierAt").splitOn " " |>.find?
        (nm.toString.startsWith <| "Lean." ++ · ++ "._at_")
    (cP.find? nm).isNone && (cP.find? u).isNone && own != .anonymous && (cP.find? own).isSome &&
    !own.toString.startsWith "Lean." && p?.any (fun p => (cP.find? (.str `Lean p)).isSome) &&
    (Compiler.LCNF.getDeclCore? eP Compiler.LCNF.baseExt u).any (okExc ·.type)
  (isStdThrow, fn?.elim 0 fun (_, nm) => (cP.find? (stripB nm)).elim 0 (isPureRetTyC cP nPs ·.type))
private structure AttrScanC where
  (badAssign mkRefs stTakeVars ctxRefVars knownClos nonLoc tag1Ctors retagged : SS)
  (assignCnt : MS Nat) (stTakeSrc : MS String) (closNf : MS (Nat × Nat)) (localClos : MS SS)
  (extSrcs copySrcs : Array (String × String)) (projSrcs : Array (String × String × Nat × Bool))
  (storeSrcs : Array (String × String × Nat)) (setTargets : Array String)
  (callSrcs : Array (String × String × Array (Array String)))
  (applySites : Array (String × Array (Array String)))
private def scanAttrLinesC (allLines : List (Array String)) (bad0 nonLoc0 : SS) (cnt0 : MS Nat)
    (st0 ctx0 kc0 : SS) : Option AttrScanC := do
  let (eS, eA2) : SS × Array (String × String) := ({}, #[])
  let mut (badAssign, assignCnt, extSrcs, copySrcs, projSrcs, storeSrcs, stTakeVars, mkRefs,
    ctxRefVars, knownClos, nonLoc, tag1Ctors, retagged) := (bad0, cnt0, eA2, eA2, #[], #[], st0, eS,
      ctx0, kc0, nonLoc0, eS, eS)
  let mut (callSrcs, setTargets, applySites, closNf, localClos, stTakeSrc, tag0Stk, pendTag0) :=
    (#[], #[], #[], ({} : MS (Nat × Nat)), ({} : MS SS), ({} : MS String), #[], (none : Option _))
  for ts in allLines do
    match ts with
    | #["if", "(", "lean_obj_tag", "(", v, ")", "=", "=", "0", ")"] => pendTag0 := some v
    | #["{"] => tag0Stk := tag0Stk.push pendTag0; pendTag0 := none
    | #["}"] => tag0Stk := tag0Stk.pop; pendTag0 := none | #["else"] => pendTag0 := none
    | _ => if ts.size == 2 && ts[1]! == ":" then tag0Stk := tag0Stk.map fun _ => none
           pendTag0 := none
    if ts[0]? == some "(" || (ts.size >= 10 && ts[1]? == some "=" &&
        ts[2]? == some "lean_alloc_ctor" && (ts[6]?.bind String.toNat?).any (· >= 13)) then none
    if ts.size >= 6 && ts[0]!.startsWith "lean_ctor_set" && ts[1]? == some "(" && isCId ts[2]! then
      setTargets := setTargets.push ts[2]!
    if ts.size >= 6 && isCId ts[0]! && ts[1]? == some "=" && ts[3]? == some "(" then
      if let some args := splitCallArgsC ts then
        callSrcs := callSrcs.push (ts[0]!, ts[2]!, args)
        if ts[2]!.startsWith "lean_apply_" && args.size >= 2 && args[0]!.size == 1 then
          applySites := applySites.push (args[0]![0]!, args.extract 1 args.size)
    match ts with
    | #[v, "=", "lean_alloc_ctor", "(", "1", ",", "1", ",", "0", ")", ";"] =>
      tag1Ctors := tag1Ctors.insert v
    | #["lean_ctor_set_tag", "(", c, ",", _, ")", ";"] => retagged := retagged.insert c
    | #[v, "=", "lean_st_mk_ref", "(", _, ")", ";"] =>
      mkRefs := mkRefs.insert v; ctxRefVars := ctxRefVars.insert v
    | #[v, "=", "lean_st_ref_take", "(", r, ")", ";"]
    | #[v, "=", "lean_st_ref_get", "(", r, ")", ";"]
    | #[v, "=", "lean_st_ref_swap", "(", r, ",", _, ")", ";"] =>
      stTakeVars := stTakeVars.insert v; stTakeSrc := stTakeSrc.insert v r
      ctxRefVars := ctxRefVars.insert r
    | #[_, "=", "lean_st_ref_set", "(", r, ",", _, ")", ";"]
    | #[_, "=", "lean_st_ref_put", "(", r, ",", _, ")", ";"] => ctxRefVars := ctxRefVars.insert r
    | #[clV, "=", "lean_alloc_closure", "(", "(", "void", "*", ")", "(", _, ")", ",", arS, ",",
        nfS, ")", ";"] =>
      knownClos := knownClos.insert clV
      localClos := localClos.insert clV ((localClos[clV]?.getD {}).insert clV)
      if let (some a, some n) := (arS.toNat?, nfS.toNat?) then closNf := closNf.insert clV (a, n)
    | #["lean_ctor_set", "(", c, ",", iS, ",", val, ")", ";"]
    | #["lean_closure_set", "(", c, ",", iS, ",", val, ")", ";"] =>
      if isCId c && isCId val then if let some i := iS.toNat? then
        storeSrcs := storeSrcs.push (c, val, i)
    | _ => pure ()
    for k in [:ts.size] do if ts[k]! == "=" then
      let (prev, nxt) := (ts[k - 1]?.getD "", ts[k + 1]?.getD "")
      if prev != "=" && prev != "!" && prev != "<" && prev != ">" && nxt != "=" then
        if k >= 1 && isCId prev then
          let n := assignCnt[prev]?.getD 0 + 1; assignCnt := assignCnt.insert prev n
          if n > 1 || k != 1 then badAssign := badAssign.insert prev
        if k != 1 then
          let okT := (k == 3 && ts.size == 9 && ts[0]! == "lean_object" && ts[1]! == "*" &&
              ts[2]!.startsWith "v_" && ts[4]! == "_args" && ts[5]! == "[" &&
              ts[6]!.toNat?.isSome && ts[7]! == "]" && ts[8]! == ";") ||
            (k == 3 && ts[0]! == "lean_object" && ts[1]! == "*" && ts[2]!.startsWith "_tmp_") ||
            (k == 2 && isScalarCTyC ts[0]! && ts[1]!.startsWith "_tmp_")
          if !okT then none else if k >= 1 && isCId prev then nonLoc := nonLoc.insert prev
        else match ts with
        | #[v, "=", g, ";"] =>
          if isCId g && !isAttrLocalOrKwC g then
            extSrcs := extSrcs.push (v, g); nonLoc := nonLoc.insert v
          else if g.startsWith "v_" then copySrcs := copySrcs.push (v, g)
          else badAssign := badAssign.insert v; nonLoc := nonLoc.insert v
        | #[v, "=", "lean_ctor_get", "(", w, ",", iS, ")", ";"] =>
          nonLoc := nonLoc.insert v
          if isCId w then if let some fi := iS.toNat? then
            projSrcs := projSrcs.push (v, w, fi, fi == 0 && tag0Stk.any (· == some w))
          else badAssign := badAssign.insert v
        | _ =>
          badAssign := badAssign.insert prev
          if !(ts matches #[_, "=", "lean_alloc_closure", "(", "(", "void", "*", ")", "(", _, ")",
            ",", _, ",", _, ")", ";"]) then nonLoc := nonLoc.insert prev
  return ⟨badAssign, mkRefs, stTakeVars, ctxRefVars, knownClos, nonLoc, tag1Ctors, retagged,
    assignCnt, stTakeSrc, closNf, localClos, extSrcs, copySrcs, projSrcs, storeSrcs, setTargets,
    callSrcs, applySites⟩
private partial def chkAttrCbC (sp : SearchPath) (eP : Environment)
    (getModIR : Nat → Array IR.Decl) (getModInits : Nat → Array (Name × Name))
    (isAllowedInitMod : Name → Bool) (symM : MS (Name × Name)) (stdIrSyms : SS × MS UInt64)
    (visM : IO.Ref (MN HN)) (cycRef : IO.Ref (HashSet (String × Array (Nat × UInt8)) ×
      HashMap (String × Array (Nat × UInt8)) (UInt8 × UInt64))) (dC : MCData) (fuel : Nat)
    (fnS : String) (vis : HashMap (String × Array (Nat × UInt8)) (UInt8 × UInt64 × Bool))
    (goodParams : Array (Nat × UInt8) := #[]) : IO (Option (UInt8 × UInt64)) := do
  let visKey := (fnS, goodParams); let (curA, curOM) : UInt8 × UInt64 ← match vis[visKey]? with
    | some (a, om, true) => cycRef.modify fun (c, m) => (c.insert visKey, m); return some (a, om)
    | some (a, om, false) => pure (a, om)
    | none => if let some r := (← cycRef.get).2[visKey]? then return some r else pure (0, 0)
  if fuel == 0 || !(← recMetaVisC eP symM visM fnS) then return none
  let (dC', bd) ← match dC.fM[fnS]? with
    | some b => pure (dC, b)
    | none =>
      let some (cM, _) := lookupSymModC symM fnS | return none
      let some d2 ← loadVerifiedModC sp eP getModIR getModInits isAllowedInitMod cM | return none
      match d2.fM[fnS]? with | some b => pure (d2, b) | none => return none
  let some fnPs := parseFnParamsC bd | return none
  let vis := vis.insert visKey (curA, curOM, true)
  let chkFn (tDC : MCData) (fn : String) (gPs : Array (Nat × UInt8) := #[]) :=
    if tDC.fM.contains fn || (lookupSymModC symM fn).isSome then
      chkAttrCbC sp eP getModIR getModInits isAllowedInitMod symM stdIrSyms visM cycRef tDC
        (fuel - 1) fn vis gPs
    else pure (if stdIrSyms.1.contains fn then some (if isStdEnvGetC fn then 2 else 0, 0) else none)
  let allLines := ((bd.splitOn "\n").drop 1).map (stripConstCast dC' <| tokC ·.trimAscii.toString)
  let e0 : SS := {}; let mut (bad0, nonLoc0, st0, ctx0, kc0, envVars, wrapEnvVars, excOutVars,
    goodExt, cnt0, wrapIdx) := (e0, e0, e0, e0, e0, e0, e0, e0, ({} : MS UInt8), ({} : MS Nat),
      ({} : MS (HashSet Nat)))
  let seeded := seedEnvParamsC eP symM fnS fnPs.size; for idx in [:fnPs.size] do
    let p := fnPs[idx]!; cnt0 := cnt0.insert p 1; bad0 := bad0.insert p; nonLoc0 := nonLoc0.insert p
    let mut (hasEnvP, extK?) : Bool × Option UInt8 := (false, none)
    for (i, k) in goodParams ++ seeded do if i == idx then match k with
      | 4 => st0 := st0.insert p; hasEnvP := true
      | 5 => envVars := envVars.insert p; hasEnvP := true
      | 6 => wrapEnvVars := wrapEnvVars.insert p; hasEnvP := true | 7 => ctx0 := ctx0.insert p
      | 8 => kc0 := kc0.insert p | 10 => excOutVars := excOutVars.insert p; hasEnvP := true
      | 9 => envVars := envVars.insert p; wrapEnvVars := wrapEnvVars.insert p; hasEnvP := true
      | _ =>
        if k >= 16 then
          wrapIdx := wrapIdx.insert p ((wrapIdx[p]?.getD {}).insert (k.toNat - 16)); hasEnvP := true
        else if k > 0 then if extK?.any (· != k) then hasEnvP := true else extK? := some k
    if !hasEnvP then if let some k := extK? then goodExt := goodExt.insert p k; bad0 := bad0.erase p
  let some sc := scanAttrLinesC allLines bad0 nonLoc0 cnt0 st0 ctx0 kc0 | return none
  let (badAssign, assignCnt, extSrcs, copySrcs, projSrcs, storeSrcs, callSrcs, setTargets,
    applySites, closNf, tag1Ctors) := (sc.badAssign, sc.assignCnt, sc.extSrcs, sc.copySrcs,
      sc.projSrcs, sc.storeSrcs, sc.callSrcs, sc.setTargets, sc.applySites, sc.closNf, sc.tag1Ctors)
  let mut (stTakeVars, mkRefs, ctxRefVars, knownClos, nonLoc, mutRefVars, stFieldVars, excValVars,
    pureOkVars, retagged, localClos, stTakeSrc) := (sc.stTakeVars, sc.mkRefs, sc.ctxRefVars,
      sc.knownClos, sc.nonLoc, e0, e0, e0, e0, sc.retagged, sc.localClos, sc.stTakeSrc)
  for (v, g) in extSrcs do if !badAssign.contains v then
    if let some (cM, nm) := lookupSymModC symM g then
      let k0 := envExtKindC eP nm; if k0 > 0 then
        let d2? ← if dC'.iVals.contains g then pure (some dC')
          else loadVerifiedModC sp eP getModIR getModInits isAllowedInitMod cM
        if d2?.any fun d => d.iVals.contains g && verifiedExtInitKindC d g == k0 then
          goodExt := goodExt.insert v k0
  let (isUserFn, cpS, insM, mSrc) := (
    fun (op : String) => dC'.fM.contains op || (lookupSymModC symM op).isSome,
    fun (s : SS) (v w : String) => if s.contains w then s.insert v else s,
    fun (m w : SS) (x : String) => (m.insert x, w.insert x),
    fun (m : MS String) (k sr : String) => m.insert k (match m[k]? with
      | none => sr | some s0 => if s0 == sr then sr else ""))
  let mut (retCalls, stdHoTaint, doneOnce, converged) := (({} : MS _), ({} : MS _), false, false)
  let chkFnC (tDC : MCData) (fn : String) (gPs0 : Array (Nat × UInt8) := #[]) :=
    chkFn tDC fn ((gPs0.qsort fun a b => a.1 < b.1 || (a.1 == b.1 && a.2 < b.2)).foldl (init := #[])
      fun a x => if a.back? == some x then a else a.push x)
  for _ in [:16] do
    let mut (inConv, prevSz) : Bool × Nat := (false, 0)
    for it in [:max 64 (allLines.length + 1)] do
      for (v, rk) in retCalls do
        let aB (b : UInt8) (s : SS) := if (rk &&& b) != 0 then s.insert v else s
        envVars := aB 1 envVars; wrapEnvVars := aB 2 wrapEnvVars; pureOkVars := aB 16 pureOkVars
        ctxRefVars := aB 4 ctxRefVars; excOutVars := aB 8 excOutVars
      for (v, w) in copySrcs do
        stTakeVars := cpS stTakeVars v w; envVars := cpS envVars v w; mkRefs := cpS mkRefs v w
        wrapEnvVars := cpS wrapEnvVars v w; ctxRefVars := cpS ctxRefVars v w
        knownClos := cpS knownClos v w; nonLoc := cpS nonLoc v w; mutRefVars := cpS mutRefVars v w
        stFieldVars := cpS stFieldVars v w; excOutVars := cpS excOutVars v w
        excValVars := cpS excValVars v w; retagged := cpS retagged v w
        if !setTargets.contains w && assignCnt[w]? == some 1 then pureOkVars := cpS pureOkVars v w
        if retagged.contains v then retagged := retagged.insert w
        if mutRefVars.contains v then (mutRefVars, wrapEnvVars) := insM mutRefVars wrapEnvVars w
        if let some sr := stTakeSrc[w]? then stTakeSrc := mSrc stTakeSrc v sr
        if let some lcs := localClos[w]? then
          localClos := localClos.insert v (lcs.fold (·.insert ·) (localClos[v]?.getD {}))
        if let some fs := wrapIdx[w]? then
          wrapIdx := wrapIdx.insert v (fs.fold (·.insert ·) (wrapIdx[v]?.getD {}))
        if !badAssign.contains v && !badAssign.contains w then
          if let some kd := goodExt[w]? then goodExt := goodExt.insert v kd
      for r in retagged do
        pureOkVars := pureOkVars.erase r
        if excOutVars.contains r then wrapEnvVars := wrapEnvVars.insert r
      for s in setTargets do pureOkVars := pureOkVars.erase s
      for (v, w, fIdx, isT0) in projSrcs do
        if fIdx == 0 && stTakeVars.contains w then envVars := envVars.insert v
        else if fIdx != 0 && stTakeVars.contains w then
          stFieldVars := stFieldVars.insert v
          if let some sr := stTakeSrc[w]? then stTakeSrc := mSrc stTakeSrc v sr
        if ctxRefVars.contains v then ctxRefVars := ctxRefVars.insert w
        let okT0 := isT0 && assignCnt[w]? == some 1 && !setTargets.contains w
        if ctxRefVars.contains w && !(okT0 && pureOkVars.contains w) then
          ctxRefVars := ctxRefVars.insert v
        if mutRefVars.contains v then (mutRefVars, wrapEnvVars) := insM mutRefVars wrapEnvVars w
        else if wrapEnvVars.contains v && ctxRefVars.contains v then
          wrapEnvVars := wrapEnvVars.insert w
        if wrapEnvVars.contains w || (wrapIdx[w]?.getD {}).contains fIdx ||
            stFieldVars.contains w || excValVars.contains w then
          (envVars, wrapEnvVars) := insM envVars wrapEnvVars v
        else if excOutVars.contains w && !okT0 then
          if fIdx == 0 then excValVars := excValVars.insert v
          else (envVars, wrapEnvVars) := insM envVars wrapEnvVars v
        if !badAssign.contains v && !badAssign.contains w then match goodExt[w]?, fIdx with
          | some 3, 1 => goodExt := goodExt.insert v 2 | some 2, 0 => goodExt := goodExt.insert v 1
          | _, _ => pure ()
      for (c, val, fi) in storeSrcs do
        if ctxRefVars.contains val then
          ctxRefVars := ctxRefVars.insert c
          if !stFieldVars.contains val then stTakeSrc := stTakeSrc.insert c ""
        if mutRefVars.contains c then (mutRefVars, wrapEnvVars) := insM mutRefVars wrapEnvVars val
        else if wrapEnvVars.contains c && ctxRefVars.contains val then
          wrapEnvVars := wrapEnvVars.insert val
        let isT1 := fi == 0 && tag1Ctors.contains c && assignCnt[c]? == some 1 &&
          !retagged.contains c
        if stTakeVars.contains val then wrapEnvVars := wrapEnvVars.insert c
        else if excOutVars.contains val then
          if knownClos.contains val && knownClos.contains c then excOutVars := excOutVars.insert c
          else wrapEnvVars := wrapEnvVars.insert c
        else if excValVars.contains val then
          if isT1 then excOutVars := excOutVars.insert c else wrapEnvVars := wrapEnvVars.insert c
        else if stFieldVars.contains val then
          stFieldVars := stFieldVars.insert c
          stTakeSrc := mSrc stTakeSrc c (stTakeSrc[val]?.getD "")
        else if (envVars.contains val || wrapEnvVars.contains val || wrapIdx.contains val) &&
            !(fi == 0 && stTakeVars.contains c) then
          if wrapEnvVars.contains val && !envVars.contains val && isT1 then
            excOutVars := excOutVars.insert c
          else if wrapEnvVars.contains val || wrapIdx.contains val then
            wrapEnvVars := wrapEnvVars.insert c
          else wrapIdx := wrapIdx.insert c ((wrapIdx[c]?.getD {}).insert fi)
      for (v, op, args) in callSrcs do
        if op == "lean_st_ref_set" || op == "lean_st_ref_put" || op == "lean_st_ref_swap" then
          if let (some #[r], some #[x]) := (args[0]?, args[1]?) then
            if mutRefVars.contains r && isCId x then
              (mutRefVars, wrapEnvVars) := insM mutRefVars wrapEnvVars x
            else if wrapEnvVars.contains r && ctxRefVars.contains x then
              wrapEnvVars := wrapEnvVars.insert x
            if op == "lean_st_ref_swap" then
              if mutRefVars.contains v then
                (mutRefVars, wrapEnvVars) := insM mutRefVars wrapEnvVars r
              if ctxRefVars.contains r then ctxRefVars := ctxRefVars.insert v
            if envVars.contains x || wrapEnvVars.contains x || excOutVars.contains x ||
                excValVars.contains x || ((stTakeVars.contains x || stFieldVars.contains x ||
                  ctxRefVars.contains x) && (op == "lean_st_ref_swap" || mkRefs.contains r ||
                  stTakeSrc[x]? != some r)) || (wrapIdx.contains x && (mkRefs.contains r ||
                  op != "lean_st_ref_put" || (wrapIdx[x]?.getD {}).any (· != 0))) then
              (mutRefVars, wrapEnvVars) := insM mutRefVars wrapEnvVars r
          if op == "lean_st_ref_swap" && args[0]?.any (·.any fun r => wrapEnvVars.contains r ||
              wrapIdx.contains r) then (envVars, wrapEnvVars) := insM envVars wrapEnvVars v
        else
          if !isPureEnvReadOpC op then
            if op.startsWith "lean_array_" && (op.splitOn "get").length > 1 && ctxRefVars.contains v
                then for tsA in args.extract 0 2 do for a in tsA do
                  if isCId a then ctxRefVars := ctxRefVars.insert a
            if !isUserFn op && !isStdEnvGetC op && !isPureMetaDataOpC op &&
                (gatedEnvExtOpInfoC op).isNone then
              if isMetaHoOpC op then
                let am := stdIrSyms.2[op]?.getD 0; if (Array.range args.size).any (fun j =>
                    (j >= 64 || ((am >>> j.toUInt64) &&& 1) == 1) &&
                    args[j]!.any ctxRefVars.contains) then ctxRefVars := ctxRefVars.insert v
              else if args.any (·.any ctxRefVars.contains) then ctxRefVars := ctxRefVars.insert v
            if mutRefVars.contains v then for tsA in args do for a in tsA do
              if isCId a && (a.startsWith "v_" || a.startsWith "_tmp_" || fnPs.contains a) then
                (mutRefVars, wrapEnvVars) := insM mutRefVars wrapEnvVars a
          if !isUserFn op && (isPureMetaDataOpC op || (isMetaHoOpC op &&
              args.any (·.any ctxRefVars.contains))) then excOutVars := excOutVars.insert v
          let hasHardEnv (a : String) := envVars.contains a || wrapEnvVars.contains a ||
            wrapIdx.contains a || stTakeVars.contains a || stFieldVars.contains a ||
            excValVars.contains a
          if retCalls.contains v || isUserFn op then pure ()
          else if isStdEnvGetC op then
            wrapEnvVars := wrapEnvVars.insert v
            if op.startsWith "l_Lean_Core_State_env" || args.any (·.any fun r =>
                wrapEnvVars.contains r || wrapIdx.contains r) then envVars := envVars.insert v
          else if !isPureEnvReadOpC op && ((isMetaHoOpC op &&
              args.any (·.any excOutVars.contains) && !args.any (·.any hasHardEnv)) ||
              (op.startsWith "lean_apply_" && args[0]?.any (·.any fun f =>
                knownClos.contains f && excOutVars.contains f && !hasHardEnv f) &&
                !(args.extract 1 args.size).any (·.any fun a =>
                  hasHardEnv a || excOutVars.contains a))) then excOutVars := excOutVars.insert v
          else if !isPureEnvReadOpC op && (args.any (·.any fun a =>
              hasHardEnv a || excOutVars.contains a) ||
              (op.startsWith "lean_apply_" && args[0]?.any (·.any (!knownClos.contains ·)) &&
                args.any (·.any ctxRefVars.contains))) then
            if #["l_ST_Ref_", "l_ST_Prim_Ref_", "l_IO_Ref_", "l_StateRefT_x27_set", "l_set"
                ].any (op.startsWith ·) then for tsA in args do for a in tsA do
              if ctxRefVars.contains a || mkRefs.contains a then
                (mutRefVars, wrapEnvVars) := insM mutRefVars wrapEnvVars a
                ctxRefVars := ctxRefVars.insert a
            if op.startsWith "l_Lean_Environment_setExporting" ||
                op.startsWith "l_Lean_Environment_setRecordingDeps" ||
                (gatedEnvExtOpInfoC op).isSome then envVars := envVars.insert v
            else
              wrapEnvVars := wrapEnvVars.insert v
              if op.startsWith "lean_apply_" || (op.startsWith "lean_array_" &&
                  (op.splitOn "get").length > 1) || ((op == "lean_st_ref_get" ||
                  op == "lean_st_ref_take") && args[0]?.any (·.any fun r =>
                    wrapEnvVars.contains r || wrapIdx.contains r)) then envVars := envVars.insert v
      let curSz := stTakeVars.size + envVars.size + wrapEnvVars.size + mkRefs.size + pureOkVars.size
        + ctxRefVars.size + knownClos.size + nonLoc.size + mutRefVars.size + goodExt.size +
        stFieldVars.size + excOutVars.size + excValVars.size + retagged.size +
        stTakeSrc.fold (fun a _ s => a + if s == "" then 2 else 1) 0 +
        localClos.fold (fun a _ s => a + s.size) 0 + wrapIdx.fold (fun a _ s => a + s.size) 0
      if it > 0 && curSz == prevSz then inConv := true; break else prevSz := curSz
    if !inConv then return none
    if projSrcs.any (envVars.contains ·.2.1) || setTargets.any envVars.contains then return none
    let hasHardEnv (a : String) : Bool := envVars.contains a || wrapEnvVars.contains a ||
      wrapIdx.contains a || stTakeVars.contains a || stFieldVars.contains a || excValVars.contains a
    let (isMustLocal, hasClos, isCR, hasEnvT, hasArgEnvT, hasER) := (
      fun (v : String) => localClos.contains v && !nonLoc.contains v,
      fun (x clV : String) => (localClos[x]?.getD {}).contains clV, ctxRefVars.contains,
      fun (a : String) => hasHardEnv a || excOutVars.contains a,
      fun (a : String) => hasHardEnv a || (excOutVars.contains a && !knownClos.contains a),
      fun (a : String) => hasHardEnv a || excOutVars.contains a || ctxRefVars.contains a)
    for (apCl, apAs) in applySites do
      if (!isMustLocal apCl && (hasArgEnvT apCl || apAs.any (·.any hasEnvT))) ||
          (!knownClos.contains apCl && (isCR apCl || apAs.any (·.any isCR))) then return none
    let isStdHO (am : UInt64) (j : Nat) := j >= 64 || ((am >>> j.toUInt64) &&& 1) == 1
    for (_, op, args) in callSrcs do if !isUserFn op then
      if let some (extIdx, _) := gatedEnvExtOpInfoC op then
        if (op.splitOn "getState").length == 1 then
          let envIdx := if (op.splitOn "addCore").length > 1 then extIdx - 1 else extIdx + 1
          for j in [:args.size] do
            if j != extIdx && j != envIdx && args[j]!.any hasER then return none
      let (am, mk?) := (stdIrSyms.2[op]?.getD 0, stdModClosKC op)
      if (am != 0 && args.any (·.any hasER)) || mk?.isSome then
          for j in [:args.size] do if isStdHO am j then
            if !(args[j]!.size == 1 && isMustLocal args[j]![0]!) then return none
          if mk?.isSome && !args.any (fun a => a.size == 1 && isMustLocal a[0]!) then return none
    let addTs (out0 : Array (Nat × UInt8)) (j : Nat) (a : String) : Array (Nat × UInt8) :=
      let o1 := if envVars.contains a && wrapEnvVars.contains a then out0.push (j, 9)
        else if envVars.contains a then out0.push (j, 5)
        else if wrapEnvVars.contains a || stFieldVars.contains a || excValVars.contains a then
          out0.push (j, 6)
        else if let some fs := wrapIdx[a]? then let arr := fs.toArray
          out0.push (j, if arr.size == 1 && arr[0]! < 200 then (16 + arr[0]!).toUInt8 else 6)
        else out0
      let addIf (b : Bool) (k : UInt8) (o : Array (Nat × UInt8)) := if b then o.push (j, k) else o
      o1 |> addIf (stTakeVars.contains a) 4 |> addIf (excOutVars.contains a) 10 |>
        addIf (ctxRefVars.contains a) 7 |> addIf (knownClos.contains a) 8
    let updTk (o : Option UInt8) (t : UInt8) : Option UInt8 := match o with
      | some 6 => some 6 | some 5 => some (if t == 6 then 6 else 5) | _ => some t
    let mut newRet := false; for ts in allLines do
      match ts with
      | #[lhs, "=", op, "(", "&", s1, ",", "&", sO, ",", iS, ")", ";"] =>
        if !isSafeAttrLeanPrimC op || !op.endsWith "_once" || sO != s1 ++ "_once" ||
            iS != "_init_" ++ s1 then return none
        if !doneOnce then
          let some (rk, _) ← chkAttrCbC sp eP getModIR getModInits isAllowedInitMod symM stdIrSyms
            visM cycRef dC' (fuel - 1) iS vis | return none
          let prev := retCalls[lhs]?.getD 0; let nxt := prev ||| rk
          if nxt != prev && isCId lhs then retCalls := retCalls.insert lhs nxt; newRet := true
        continue
      | #[clV, "=", "lean_alloc_closure", "(", "(", "void", "*", ")", "(", f, ")", ",", _, ",",
          _, ")", ";"] =>
        let mut (gPs, clTk?) : Array (Nat × UInt8) × Option UInt8 := (#[], stdHoTaint[clV]?)
        for (c, val, fi) in storeSrcs do if c == clV then gPs := addTs gPs fi val
        let escSR := storeSrcs.any (fun (_, v, _) => hasClos v clV) ||
          allLines.any (fun | #["return", rv, ";"] => hasClos rv clV | _ => false)
        if let some (ar, nf) := closNf[clV]? then
          for (apCl, apAs) in applySites do if hasClos apCl clV then
            if apAs.any (·.any hasER) then
              clTk? := updTk clTk? (if apAs.any (·.any hasEnvT) then 6 else 7)
            for j in [:apAs.size] do if apAs[j]!.size == 1 then
              gPs := addTs gPs (nf + j) apAs[j]![0]!
          for (_, op, args) in callSrcs do if !isUserFn op then
            let (am, mk?) := (stdIrSyms.2[op]?.getD 0, stdModClosKC op)
            if (am != 0 && args.any (·.any hasER)) || mk?.isSome then
              let tk : UInt8 := mk?.getD (if args.any (·.any hasArgEnvT) then 6 else 7)
              for j in [:args.size] do if (mk?.isSome || isStdHO am j) &&
                  args[j]!.size == 1 && hasClos args[j]![0]! clV then
                clTk? := updTk clTk? tk
                for pIdx in [nf : max (nf + 1) ar] do gPs := gPs.push (pIdx, tk)
          if let some tk := stdHoTaint[clV]? then
            for pIdx in [nf : max (nf + 1) ar] do gPs := gPs.push (pIdx, tk)
          if isUserFn f && (escSR || callSrcs.any (fun (_, op, as) =>
              isUserFn op && as.any (·.any (hasClos · clV)))) then
            let pts := ((lookupSymModC symM f).bind fun (_, nm) => Compiler.LCNF.getDeclCore? eP
              Compiler.LCNF.monoExt (match nm with | .str p "_boxed" => p | n => n))
            for pIdx in [nf : max (nf + 1) ar] do if !(pts.any fun d => d.params.size == ar &&
                (d.params[pIdx]?).any fun p => let t := p.type.consumeMData
                  #[``lcVoid, ``IO.RealWorld, `Lean.Core.Context, `Lean.Meta.Context].any
                    t.isConstOf || isSafeExtTyC eP.checked.get {} 48 t false) then
              gPs := gPs.push (pIdx, 7)
        if !isUserFn f then
          let (am, mk?) := (stdIrSyms.2[f]?.getD 0, stdModClosKC f); if am != 0 || mk?.isSome then
            let okPap := closNf[clV]?.any fun (ar, nf) => ar <= 64 && am != 0 &&
              !(Array.range ar).any (fun j => j >= nf && isStdHO am j) &&
              (Array.range nf).all fun j => !isStdHO am j ||
                (storeSrcs.any (fun (c, _, fi) => c == clV && fi == j) &&
                 storeSrcs.all fun (c, v, fi) => !(c == clV && fi == j) || isMustLocal v)
            if !okPap then if !nonLoc.contains clV then nonLoc := nonLoc.insert clV; newRet := true
            else
              if let some tk := mk? then clTk? := updTk clTk? tk
              for (c, val, fi) in storeSrcs do if c == clV && !isStdHO am fi && hasER val then
                clTk? := updTk clTk? (if hasEnvT val then 6 else 7)
              if let some tk := clTk? then for (c, val, fi) in storeSrcs do
                if c == clV && isStdHO am fi then for rt in (localClos[val]?.getD {}).toArray do
                  let nt := (updTk stdHoTaint[rt]? tk).getD tk; if stdHoTaint[rt]? != some nt then
                    stdHoTaint := stdHoTaint.insert rt nt; newRet := true
        let some (rk, om) ← chkFnC dC' f gPs | return none
        if om != 0 then
          let mut outVs : Array String := #[]
          for (c, val, fi) in storeSrcs do if c == clV && isStdHO om fi then outVs := outVs.push val
          if let some (_, nf) := closNf[clV]? then
            for (apCl, apAs) in applySites do if hasClos apCl clV then
              for j in [:apAs.size] do if isStdHO om (nf + j) then outVs := outVs ++ apAs[j]!
            if nf >= 64 || (om >>> nf.toUInt64) != 0 then
              if escSR then return none
              for (_, _, args) in callSrcs do
                if args.any (fun a => a.size == 1 && hasClos a[0]! clV) then
                  for a in args do for x in a do if !hasClos x clV then outVs := outVs.push x
          for x in outVs do if !wrapEnvVars.contains x || !ctxRefVars.contains x ||
              !mutRefVars.contains x then
            (mutRefVars, wrapEnvVars) := insM mutRefVars wrapEnvVars x
            ctxRefVars := ctxRefVars.insert x; newRet := true
        if (!isUserFn f || (rk &&& 3) != 0) && knownClos.contains clV then
          knownClos := knownClos.erase clV; newRet := true
        if rk != 0 then
          let nxt := retCalls[clV]?.getD 0 ||| ((if (rk &&& 3) != 0 then 2 else 0) ||| (rk &&& 12))
          if nxt != retCalls[clV]?.getD 0 then retCalls := retCalls.insert clV nxt; newRet := true
        continue
      | _ => pure ()
      let okGatedOp := (ts[2]?.bind gatedEnvExtOpInfoC).any fun (argIdx, reqK) =>
        (nthCallArgC ts argIdx).any fun ev => !badAssign.contains ev && goodExt[ev]? == some reqK
      let directCallGood : Array (Nat × UInt8) :=
        if ts.size >= 6 && ts[1]? == some "=" && ts[3]? == some "(" then
          (splitCallArgsC ts).elim #[] fun args => (Array.range args.size).foldl (init := #[])
            fun out j => if args[j]!.size != 1 then out else let a := args[j]![0]!
              addTs (if !badAssign.contains a then
                (goodExt[a]?).elim out fun k => out.push (j, k) else out) j a else #[]
      for k in [:ts.size] do
        let tk := ts[k]!; if tk == ")" && k + 1 < ts.size && ts[k + 1]! == "(" then return none
        if k == 2 && okGatedOp || !isCId tk || isAttrLocalOrKwC tk then continue
        if tk.startsWith "lean_" then if !isSafeAttrLeanPrimC tk then return none
        else if tk.endsWith "_once" then return none
        else
          let inLoc := dC'.pM.contains tk || dC'.fM.contains ("_init_" ++ tk) ||
            dC'.fM.contains tk || dC'.iVals.contains tk
          if inLoc || (lookupSymModC symM tk).isSome then
            let (tDC, nm?) ← if inLoc then pure (dC', (lookupSymModC symM tk).map (·.2))
              else
                let some (cM, nm) := lookupSymModC symM tk | return none
                let some d2 ← loadVerifiedModC sp eP getModIR getModInits isAllowedInitMod cM
                  | return none
                pure (d2, some nm)
            let setR (v : String) (rk : UInt8) :=
              let prev := retCalls[v]?.getD 0; let nxt := prev ||| rk
              if nxt != prev && ts.size >= 3 && ts[1]? == some "=" && isCId v
              then (retCalls.insert v nxt, true) else (retCalls, newRet)
            if tDC.pM.contains tk then
              if !doneOnce then for cb in collectStaticFunsC tDC tk do
                let some (rk, om) ← chkFn tDC cb | return none
                if om != 0 then return none
                (retCalls, newRet) :=
                  setR ts[0]! ((if (rk &&& 11) != 0 then 2 else 0) ||| (rk &&& 4))
            else if tDC.fM.contains ("_init_" ++ tk) then if !doneOnce then
              let some (rk, _) ← chkAttrCbC sp eP getModIR getModInits isAllowedInitMod symM
                stdIrSyms visM cycRef tDC (fuel - 1) ("_init_" ++ tk) vis | return none
              (retCalls, newRet) := setR ts[0]! rk
            else if tDC.fM.contains tk then
              let some (rk, om) ← chkFnC tDC tk (if k == 2 then directCallGood else #[])
                | return none
              if k == 2 then
                (retCalls, newRet) := setR ts[0]! rk
                if om != 0 then if let some args := splitCallArgsC ts then
                  for j in [:args.size] do if j >= 64 || ((om >>> j.toUInt64) &&& 1) == 1 then
                    for a in args[j]! do if !wrapEnvVars.contains a || !ctxRefVars.contains a ||
                        !mutRefVars.contains a then
                      (mutRefVars, wrapEnvVars) := insM mutRefVars wrapEnvVars a
                      ctxRefVars := ctxRefVars.insert a; newRet := true
            else
              let k0 := nm?.elim 0 (envExtKindC eP ·); if !(tDC.iVals.contains tk && k0 > 0 &&
                  verifiedExtInitKindC tDC tk == k0) then return none
          else if stdIrSyms.1.contains tk || isSafeAttrStdGlobC tk then pure () else return none
    doneOnce := true; if !newRet then converged := true; break
  if !converged then return none
  let (isStdThrow, pureK) := isStdMsgFnC eP symM fnS fnPs.size
  let noRefArg := !goodParams.any fun p => p.2 == 7 && !seeded.any (· == p)
  let mut (retK, outM) : UInt8 × UInt64 := (0, 0)
  for ts in allLines do if let #["return", rv, ";"] := ts then
    if isStdThrow && noRefArg && !envVars.contains rv then retK := retK ||| 8 else
      if wrapEnvVars.contains rv || wrapIdx.contains rv || stTakeVars.contains rv ||
          stFieldVars.contains rv || excValVars.contains rv then retK := retK ||| 2
      else if envVars.contains rv then retK := retK ||| 1
      else if excOutVars.contains rv then retK := retK ||| 8
      if ctxRefVars.contains rv && pureK != 2 then retK := retK ||| 4
      if pureK == 1 then retK := retK ||| 16
  for j in [:fnPs.size] do if mutRefVars.contains fnPs[j]! || (wrapEnvVars.contains fnPs[j]! &&
      !(goodParams ++ seeded).any (fun p => p.1 == j && (p.2 == 6 || p.2 == 9))) then
    outM := outM ||| (if j < 64 then (1 : UInt64) <<< j.toUInt64 else ~~~0)
  if ((retK &&& ~~~curA) != 0 || (outM &&& ~~~curOM) != 0) && (← cycRef.get).1.contains visKey then
    cycRef.modify fun (c, m) => (c.erase visKey, m)
    return ← chkAttrCbC sp eP getModIR getModInits isAllowedInitMod symM stdIrSyms visM cycRef dC'
      (fuel - 1) fnS (vis.insert visKey (retK ||| curA, outM ||| curOM, false)) goodParams
  if !(← cycRef.get).1.any (fun k => k != visKey && vis.contains k) then
    cycRef.modify fun (c, m) => (c, m.insert visKey (retK, outM))
  return some (retK, outM)
private partial def chkSafeInitC (sp : SearchPath) (eP : Environment)
    (getModIR : Nat → Array IR.Decl) (getModInits : Nat → Array (Name × Name))
    (isAllowedInitMod : Name → Bool) (symM : MS (Name × Name)) (getStdSyms : IO (SS × MS UInt64))
    (visM : IO.Ref (MN HN)) (dC : MCData) (fuel : Nat) (fnS : String) (ps : Array String) (vis : SS)
    (inCb : Bool := false) (argCbs : MS (Array String) := {}) (argRefT : SS := {}) :
    IO (Option (Array String × Bool)) := do
  if fuel == 0 || vis.contains fnS || !(← recMetaVisC eP symM visM fnS) then return none
  let some bd := dC.fM[fnS]? | return none
  let (vis, isMR) := (vis.insert fnS, fun (nm : Name) => if !isMarkedMeta eP nm then (false, false)
    else match eP.checked.get.find? nm with
      | some ci => let r := ci.type.isAppOf ``IO.Ref || ci.type.isAppOf ``ST.Ref
        (r, r && ci.type.getAppArgs.back?.any (·.isAppOf ``Array)) | none => (false, false))
  let (isMRSym, ioExtOps, pureExtOps, attrExtOps, noCbRegOps, stdG, pA) := (
    fun (s : String) => (symM[s]?).any fun (_, nm) => (isMR nm).1,
    ("EnvExtension___redArg PersistentEnvExtension___redArg ScopedEnvExtension___redArg" ++
      " ParametricAttribute TagAttribute").splitOn " " |>.map ("l_Lean_register" ++ ·) |>.toArray
      |>.push "l_Lean_mkTagAttribute" |>.push "l_Lean_Elab_registerDerivingHandler",
    #["l_Lean_registerSimplePersistentEnvExtension___redArg",
      "l_Lean_registerSimpleScopedEnvExtension___redArg"],
    #["l_Lean_registerBuiltinAttribute", "l_Lean_KeyedDeclsAttribute_init___redArg",
      "l_Lean_KeyedDeclsAttribute_addBuiltin___redArg"],
    ("lean_register_option l_Lean_Meta_registerSimpAttr l_Lean_Meta_mkSimpExt" ++
      " l_Lean_Meta_Simp_registerSimprocAttr l_Lean_Meta_Sym_Simp_registerSymSimpAttr" ++
      " l_Lean_registerTraceClass l_Lean_Parser_registerParserAlias" ++
      " l_Lean_Parser_registerParserCategory").splitOn " ",
    #["l_Lean_NameSet_empty", "l_Lean_ShareCommon_objectFactory"],
    fun (v : SS) (a : String) => isNumLitC a || v.contains a ||
      (a.startsWith "\"" && a.endsWith "\""))
  let okReg op := op == "l___private_Init_ShareCommon_0__ShareCommon_Internal_mkStateImpl" ||
    (!inCb && (op == "l_Std_Mutex_new___redArg" || ioExtOps.contains op || pureExtOps.contains op ||
      attrExtOps.contains op || noCbRegOps.contains op))
  let nmOps (op : String) := (op.startsWith "lean_" && (("box unbox unsigned_to_nat name_eq" ++
    " mk_string_unchecked string_append string_dec_eq nat_dec_lt nat_dec_le nat_dec_eq" ++
    " usize_of_nat").splitOn " ").contains (op.drop 5).toString) || (op.startsWith "l_Lean_Name_" &&
    (#["str___override", "num___override"].contains (op.drop 12).toString || (op.startsWith
      "l_Lean_Name_mkStr" && ("1 2 3 4 5 6 7 8".splitOn " ").contains (op.drop 17).toString)))
  let (bdLs, addC) := (bd.splitOn "\n", fun (m : MS (Array String)) (k : String) (xs : Array String)
      => if xs.isEmpty then m else m.insert k
        (xs.foldl (fun a x => if a.contains x then a else a.push x) (m[k]?.getD #[])))
  let pToks : Array (Array String) := bdLs.foldl (init := #[]) fun o l0 =>
    let ln := l0.trimAscii.toString
    if isDeclLineC ln || (parseRcLineC ln).isSome || ln.isEmpty || ln == "_start:" || ln == "{" ||
        ln == "}" || ln == "else" || ln.startsWith "static " || ln.startsWith "LEAN_EXPORT " ||
        (ln.endsWith ":" && isCId (ln.dropEnd 1).toString && ln.startsWith "v_") then o
    else o.push (stripConstCast dC (tokC ln))
  let (nF, nR, nA) : SS × SS × SS := Id.run do
    let eS : SS := {}; let mut (nf, nr, nar, na, cS, chg) := (eS, eS, eS, eS, eS, true)
    for p in ps do nf := nf.insert p; nr := nr.insert p; nar := nar.insert p; na := na.insert p
    for ts in pToks do if ts.size >= 6 && ts[0]!.startsWith "v_" && ts[1]! == "=" &&
        ((ts.size >= 10 && ts[2]! == "lean_alloc_ctor") || ts[2]! == "lean_register_option") then
      if cS.contains ts[0]! then nf := nf.insert ts[0]! else cS := cS.insert ts[0]!
    let ins (s : SS) (x : String) := if s.contains x then (s, false) else (s.insert x, true)
    let add4 (v : String) (bF bR bAr bA : Bool) (s : SS × SS × SS × SS × Bool) :=
      let ((_, r, ar, a, c), (f, c1)) := (s, if bF then ins s.1 v else (s.1, false))
      let ((r, c2), (ar, c3), (a, c4)) := (if bR then ins r v else (r, false),
        if bAr then ins ar v else (ar, false), if bA then ins a v else (a, false))
      (f, r, ar, a, c || c1 || c2 || c3 || c4)
    while chg do
      chg := false; for ts in pToks do
        let st0 := (nf, nr, nar, na, chg); let (f', r', ar', a', c') := match ts with
          | #[v, "=", lt, ";"] => if !v.startsWith "v_" then st0 else
            let iPA := (dC.pM[lt]?).any (dC.vTy[·]? == some "lean_array_object")
            let (iRG, iAG) := (symM[lt]?).elim (false, false) fun (_, nm) => isMR nm
            add4 v (!lt.startsWith "v_" || nf.contains lt)
              (!(iRG || (lt.startsWith "v_" && !nr.contains lt)))
              (!(iAG || (lt.startsWith "v_" && !nar.contains lt)))
              (!(iPA || (lt.startsWith "v_" && !na.contains lt))) st0
          | #[v, "=", "lean_box", "(", "0", ")", ";"] => add4 v false true true true st0
          | #[v, "=", "lean_st_mk_ref", "(", _, ")", ";"] => add4 v true false true true st0
          | #[v, "=", "lean_st_ref_take", "(", r, ")", ";"] =>
            add4 v true true true (nr.contains r || nar.contains r) st0
          | #[v, "=", "lean_mk_empty_array_with_capacity", "(", _, ")", ";"]
          | #[v, "=", "lean_array_push", "(", _, ",", _, ")", ";"] =>
            add4 v true true true false st0
          | #[v, "=", op, "(", "&", s1, ",", "&", _, ",", _, ")", ";"] =>
            let iA := (Id.run (StateT.run (s := ({} : HashMap String (Option Bool)))
              (isPureTrivC dC 256 true ("_init_" ++ s1) #[] false isMRSym))).1 == some true
            add4 v true true true (!iA || !op.endsWith "_once") st0
          | _ => if ts.size >= 4 && ts[0]!.startsWith "v_" && ts[1]! == "=" then
              let a := ts[2]! == "lean_alloc_ctor" && ts.size >= 10
              add4 ts[0]! (!a && ts[2]! != "lean_register_option") true true
                (a || ts[2]! != "lean_mk_array") st0 else st0
        nf := f'; nr := r'; nar := ar'; na := a'; chg := c'
    return (nf, nr, na)
  let eS : SS := {}; let mut (vs, ct, cl, ar, fr, rv, av, lbls) :=
    (ps.foldl (·.insert ·) eS, ({} : MS (Nat × Nat × Nat)), ({} : MS Nat), eS, eS, eS, eS, eS)
  let some (vCbs0, vRefT0) := propCbsC dC isMRSym pToks argCbs argRefT | return none
  let mut (vCbs, vRefT, retCbs, retRefT) := (vCbs0, vRefT0, (#[] : Array String), false)
  let loadFn (f : String) : IO (Option (MCData × String × Bool)) := do
    if let some b := dC.fM[f]? then return some (dC, b, true)
    let some (cM, _) := lookupSymModC symM f | return none
    return (← loadVerifiedModC sp eP getModIR getModInits isAllowedInitMod cM).bind
      fun d2 => d2.fM[f]?.map (d2, ·, false)
  for l0 in bdLs do
    let ln := l0.trimAscii.toString
    if isDeclLineC ln || (parseRcLineC ln).isSome || ln.isEmpty || ln == "_start:" ||
        ln.startsWith "static " || ln.startsWith "LEAN_EXPORT " then continue
    if ln == "{" || ln == "}" || ln == "else" then cl := {}; continue
    if ln.endsWith ":" && isCId (ln.dropEnd 1).toString && ln.startsWith "v_" then
      cl := {}; lbls := lbls.insert (ln.dropEnd 1).toString; continue
    let ts := stripConstCast dC (tokC ln); let isAsgn := ts.size >= 4 && ts[1]! == "="
    if isAsgn && !ts[0]!.startsWith "v_" then return none
    let wF := isAsgn && fr.contains ts[0]!; if isAsgn then
      ct := ct.erase ts[0]!; cl := cl.erase ts[0]!; fr := fr.erase ts[0]!; ar := ar.erase ts[0]!
      rv := rv.erase ts[0]!; av := av.erase ts[0]!
    match ts with
    | #["goto", lb, ";"] => cl := {}; if !lb.startsWith "v_" || lbls.contains lb then return none
    | #["if", "(", "lean_obj_tag", "(", v, ")", "=", "=", n, ")"]
    | #["if", "(", v, "=", "=", n, ")"] | #["if", "(", v, "!", "=", n, ")"] =>
      cl := {}; if !vs.contains v || !isNumLitC n then return none
    | #["if", "(", "lean_is_exclusive", "(", v, ")", ")"] =>
      cl := {}; if !vs.contains v then return none
    | #["lean_ctor_set_tag", "(", r0, ",", tg, ")", ";"] =>
      if nF.contains r0 || !(ct.contains r0 || fr.contains r0) || !(tg.toNat?.any (· < 244))
        then return none
    | #[v, "=", lt, ";"] =>
      cl := cl.erase lt; if isNumLitC lt || dC.pM.contains lt || vs.contains lt then
        vs := vs.insert v
        let cp (s n : HashSet String) := if s.contains lt && !n.contains v then s.insert v else s
        ar := cp ar nA; fr := cp fr nF; rv := cp rv nR; av := cp av nR
        if dC.pM.contains lt then vCbs := addC vCbs v (collectStaticFunsC dC lt)
        if let some cs := vCbs[lt]? then vCbs := addC vCbs v cs
        if vRefT.contains lt then vRefT := vRefT.insert v
        if let some g0 := dC.pM[lt]? then
          if dC.vTy[g0]? == some "lean_array_object" && !nA.contains v then ar := ar.insert v
      else if isCId lt then match symM[lt]? with
        | some (_, nm) =>
          let (isR, isA) := isMR nm; if inCb || !isR then return none
          vs := vs.insert v; vRefT := vRefT.insert v
          if !nR.contains v then do rv := rv.insert v; if isA then av := av.insert v
        | none => if !stdG.contains lt then return none else vs := vs.insert v
      else return none
    | #[v, "=", op, "(", "&", s1, ",", "&", sO, ",", iS, ")", ";"] =>
      if !op.startsWith "lean_" || !op.endsWith "_once" || sO != s1 ++ "_once" ||
          iS != "_init_" ++ s1 then return none
      let some iA := (Id.run (StateT.run (s := ({} : HashMap String (Option Bool)))
        (isPureTrivC dC 256 true ("_init_" ++ s1) #[] false isMRSym))).1 | return none
      vs := vs.insert v; if iA && !nA.contains v then ar := ar.insert v
      let some (cs, rt) := collectInitFnCbsC dC isMRSym 256 ("_init_" ++ s1) | return none
      vCbs := addC vCbs v cs; if rt then vRefT := vRefT.insert v
    | #[v, "=", "lean_st_mk_ref", "(", a, ")", ";"] =>
      cl := cl.erase a; if inCb || !pA vs a then return none else vs := vs.insert v
      vRefT := vRefT.insert v; if let some cs := vCbs[a]? then vCbs := addC vCbs v cs
      if !nR.contains v then rv := rv.insert v
    | #[v, "=", "lean_st_ref_take", "(", r, ")", ";"]
    | #[v, "=", "lean_st_ref_get", "(", r, ")", ";"] =>
      if nR.contains r || !rv.contains r then return none
      vs := vs.insert v; vRefT := vRefT.insert v
      if let some cs := vCbs[r]? then vCbs := addC vCbs v cs
      if ts[2]! == "lean_st_ref_take" && av.contains r && !nA.contains v then ar := ar.insert v
    | #[v, "=", "lean_st_ref_put", "(", r, ",", a, ")", ";"]
    | #[v, "=", "lean_st_ref_set", "(", r, ",", a, ")", ";"]
    | #[v, "=", "lean_st_ref_swap", "(", r, ",", a, ")", ";"] =>
      cl := cl.erase a; if nR.contains r || !rv.contains r || !pA vs a then return none
      vs := vs.insert v; vRefT := (vRefT.insert v).insert r
      if let some cs := vCbs[a]? then vCbs := addC vCbs r cs
      if ts[2]! == "lean_st_ref_swap" then if let some cs := vCbs[r]? then vCbs := addC vCbs v cs
    | #[v, "=", "lean_ctor_get", "(", a, ",", ix, ")", ";"] =>
      cl := cl.erase a; if !vs.contains a || ix.toNat?.isNone then return none
      vs := vs.insert v; if let some cs := vCbs[a]? then vCbs := addC vCbs v cs
      if vRefT.contains a then vRefT := vRefT.insert v
    | #[v, "=", "lean_obj_tag", "(", a, ")", ";"] | #[v, "=", "lean_is_exclusive", "(", a, ")", ";"]
    | #[v, "=", "!", "lean_is_exclusive", "(", a, ")", ";"] =>
      cl := cl.erase a; if !vs.contains a then return none else vs := vs.insert v
    | #[v, "=", "(", "(", "size_t", ")", n, ")", ";"] =>
      if !isNumLitC n then return none else vs := vs.insert v
    | #[v, "=", "lean_array_get_size", "(", a, ")", ";"] =>
      cl := cl.erase a; if nA.contains a || !ar.contains a then return none
      vs := vs.insert v; if vRefT.contains a then vRefT := vRefT.insert v
    | #[v, "=", "lean_mk_empty_array_with_capacity", "(", a, ")", ";"] =>
      if !(isNumLitC a || vs.contains a) then return none
      vs := vs.insert v; if !nA.contains v then ar := ar.insert v
    | #[v, "=", "lean_array_push", "(", a, ",", b, ")", ";"] =>
      cl := (cl.erase a).erase b
      if nA.contains a || !ar.contains a || !vs.contains b then return none
      vCbs := addC vCbs v ((vCbs[a]?.getD #[]) ++ (vCbs[b]?.getD #[]))
      if vRefT.contains a || vRefT.contains b then vRefT := vRefT.insert v
      vs := vs.insert v; if !nA.contains v then ar := ar.insert v
    | #["lean_ctor_set", "(", r0, ",", ix, ",", fv, ")", ";"] =>
      let some iN := ix.toNat? | return none
      if nF.contains r0 || !vs.contains fv || r0 == fv ||
          !(ct[r0]?.elim (fr.contains r0 && iN == 0) fun (nN, _, _) => iN < nN) then return none
      cl := cl.erase fv; if let some cs := vCbs[fv]? then vCbs := addC vCbs r0 cs
      if vRefT.contains fv then vRefT := vRefT.insert r0
    | #["lean_ctor_set", "(", r0, ",", ix, ",", "lean_box", "(", "0", ")", ")", ";"] =>
      if nF.contains r0 || !(ix.toNat?.any fun iN =>
          ct[r0]?.elim (fr.contains r0 && iN == 0) (iN < ·.1)) then return none
    | #["lean_ctor_set_usize", "(", r0, ",", ix, ",", fv, ")", ";"] =>
      if nF.contains r0 || !(vs.contains fv || isNumLitC fv) || !(ct[r0]?.any fun (nN, nU, _) =>
          ix.toNat?.any fun iN => nN <= iN && iN < nN + nU) then return none
    | #[v, "=", "lean_alloc_closure", "(", "(", "void", "*", ")", "(", f, ")", ",", a0, ",",
        nf, ")", ";"] =>
      let (some _, some nfN) := (a0.toNat?, nf.toNat?) | return none
      if !isCId f then return none
      vs := vs.insert v; cl := cl.insert v nfN; vCbs := addC vCbs v #[f]
    | #["lean_closure_set", "(", r0, ",", ix, ",", fv, ")", ";"] =>
      if !vs.contains fv || r0 == fv || !(cl[r0]?.any fun nfN => ix.toNat?.any (· < nfN)) then
        return none
      cl := cl.erase fv; if let some cs := vCbs[fv]? then vCbs := addC vCbs r0 cs
      if vRefT.contains fv then vRefT := vRefT.insert r0
    | #["lean_closure_set", "(", r0, ",", ix, ",", "lean_box", "(", lt, ")", ")", ";"] =>
      if !isNumLitC lt || !(cl[r0]?.any fun nfN => ix.toNat?.any (· < nfN)) then return none
    | #["return", v, ";"] =>
      cl := cl.erase v; if !vs.contains v then return none
      for c in vCbs[v]?.getD #[] do if !retCbs.contains c then retCbs := retCbs.push c
      if vRefT.contains v then retRefT := true
    | _ =>
      if isAsgn && ts.size >= 10 && ts[2]! == "lean_alloc_ctor" then
        let some (_, nN, nU, scN) := parseCtorAllocArgsC (ts.extract 2 ts.size) | return none
        vs := vs.insert ts[0]!
        if !nF.contains ts[0]! then ct := ct.insert ts[0]! (nN, nU, scN); fr := fr.insert ts[0]!
      else if isAsgn && ts.size >= 6 && ts[3]! == "(" && ts[ts.size - 2]! == ")" &&
          ts[ts.size - 1]! == ";" then
        let (v, op, inn) := (ts[0]!, ts[2]!, ts.extract 4 (ts.size - 2))
        if !(inn.isEmpty || (inn.size % 2 == 1 && (List.range inn.size).all fun k =>
            if k % 2 == 0 then pA vs inn[k]! else inn[k]! == ",")) then return none
        cl := eraseUsedClosesC cl inn
        let cArgs : Array String := (Array.range ((inn.size + 1) / 2)).map (inn[· * 2]!)
        let mut (aCbs, aRefT) : Array String × Bool := (#[], false); for ca in cArgs do
          for c in vCbs[ca]?.getD #[] do if !aCbs.contains c then aCbs := aCbs.push c
          if vRefT.contains ca then aRefT := true
        if okReg op then
          if ioExtOps.contains op then
            if aRefT || aCbs.isEmpty || (op == "l_Lean_registerEnvExtension___redArg" &&
                !(cArgs.size >= 1 && !(vCbs[cArgs[0]!]?.getD #[]).isEmpty)) then return none
            for cb in aCbs do
              let some (cbDC, cbQ) := (← loadFn cb).bind fun (d, b, _) =>
                (parseFnParamsC b).map (d, ·) | return none
              let some (cbC, cbR) ← chkSafeInitC sp eP getModIR getModInits isAllowedInitMod symM
                getStdSyms visM cbDC (fuel - 1) cb cbQ vis true | return none
              if cbR || !cbC.isEmpty then return none
          else if pureExtOps.contains op then if aRefT || aCbs.isEmpty then return none else
            for cb in aCbs do if !(← chkPureCbC sp eP getModIR getModInits isAllowedInitMod symM
                visM dC 32 cb {}) then return none
          else if attrExtOps.contains op then if aRefT || aCbs.isEmpty then return none else
            let (stdIrSyms, cycRef) := (← getStdSyms, ← IO.mkRef ({}, {}))
            for cb in aCbs do if (← chkAttrCbC sp eP getModIR getModInits isAllowedInitMod symM
                stdIrSyms visM cycRef dC 24 cb {}).isNone then return none
          else if noCbRegOps.contains op || op == "l_Std_Mutex_new___redArg" ||
              op == "l___private_Init_ShareCommon_0__ShareCommon_Internal_mkStateImpl" then
            if aRefT || !aCbs.isEmpty then return none
            if op == "l_Std_Mutex_new___redArg" then vRefT := vRefT.insert v
            else if op == "l___private_Init_ShareCommon_0__ShareCommon_Internal_mkStateImpl" then
              let okF a := a.startsWith "v_" && !ps.contains a &&
                pToks.any (· == #[a, "=", "l_Lean_ShareCommon_objectFactory", ";"]) && pToks.all
                fun t => t[0]? != some a || t[1]? != some "=" ||
                  t == #[a, "=", "l_Lean_ShareCommon_objectFactory", ";"]
              if !(cArgs.size == 1 && okF cArgs[0]!) then return none
          vs := vs.insert v
          if op == "lean_register_option" && !nF.contains v then fr := fr.insert v
        else if nmOps op || op == "lean_mk_array" then
          vs := vs.insert v; if aRefT then vRefT := vRefT.insert v
          if op == "lean_box" && inn == #["0"] && wF && !nF.contains v then fr := fr.insert v
          if op == "lean_mk_array" then
            vCbs := addC vCbs v aCbs; if !nA.contains v then ar := ar.insert v
        else if !op.startsWith "_init_" && dC.fM.contains op || (lookupSymModC symM op).isSome then
          let some (tDC, bdOp, isLoc) ← (if op.startsWith "_init_" && dC.fM.contains op then
            pure none else loadFn op) | return none
          let some q := parseFnParamsC bdOp | return none
          if q.size != cArgs.size then return none
          let mut (sCbs, sRefT) : MS (Array String) × SS := ({}, {})
          for k in [:q.size] do
            if let some cs := vCbs[cArgs[k]!]? then sCbs := sCbs.insert q[k]! cs
            if vRefT.contains cArgs[k]! then sRefT := sRefT.insert q[k]!
          match ← chkSafeInitC sp eP getModIR getModInits isAllowedInitMod symM getStdSyms visM
              tDC (fuel - 1) op q vis inCb sCbs sRefT with
          | some (rC, rT) =>
            vs := vs.insert v; if !rC.isEmpty || rT then
              let some (m', t') := propCbsC dC isMRSym pToks (addC vCbs v rC)
                (if rT then vRefT.insert v else vRefT) | return none
              vCbs := m'; vRefT := t'
          | none =>
            let isBoolRet := isLoc &&
              (bdOp.startsWith "LEAN_EXPORT uint8_t " || bdOp.startsWith "static uint8_t ")
            if isBoolRet && aCbs.isEmpty && (← chkPureCbC sp eP getModIR getModInits
                isAllowedInitMod symM visM dC 32 op {} true) then
              vs := vs.insert v; if aRefT then vRefT := vRefT.insert v else pure ()
            else return none
        else return none
      else if ts.size >= 8 && ts[0]!.startsWith "lean_ctor_set_" && ts[1]! == "(" &&
          ts[3]! == "," && ts[ts.size - 4]! == "," && ts[ts.size - 2]! == ")" &&
          ts[ts.size - 1]! == ";" then
        if nF.contains ts[2]! then return none
        let (some (nN, nU, scN), w) := (ct[ts[2]!]?, scalarSetWidth ts[0]!) | return none
        let some off := if w > 0 then parseScalarOffC (nN + nU) (ts.extract 4 (ts.size - 4))
          else none | return none
        if off + w > scN || !(vs.contains ts[ts.size - 3]! || isNumLitC ts[ts.size - 3]!) then
          return none
      else return none
  return some (retCbs, retRefT)
private def chkModC (sp : SearchPath) (eP : Environment) (getModIR : Nat → Array IR.Decl)
    (getModInits : Nat → Array (Name × Name)) (isAllowedInitMod : Name → Bool) (i : Nat)
    (m : Name) : IO (Option Name × Option MCData × Array Name × Array Name) := do
  let some p ← findModCPath sp m | return (some m, none, #[], #[])
  let md ← p.metadata; let key := (p, md.byteSize, md.modified.sec, md.modified.nsec, m)
  if let some hit ← modCCa.atomically (return (← get)[key]?) then return hit
  let res := match chkModCSrc eP getModIR getModInits isAllowedInitMod i m (← IO.FS.readFile p) with
    | (some b, _) => (some b, none, #[], #[]) | (none, none) => (none, none, #[], #[])
    | (none, some dC) =>
      let scanNT (allowH : Bool) (cs : Array (String × Name)) : Array Name := (Id.run (StateT.run
        (s := ({} : MS (Option Bool))) (cs.foldlM (init := #[]) fun out (s, nm) => do
          return if (← isPureTrivC dC 256 allowH ("_init_" ++ s) #[]).isNone then out.push nm
            else out))).1
      (none, if dC.iCalls.isEmpty then none else some dC, scanNT false dC.rtCafs,
        scanNT true dC.mtCafs)
  modCCa.atomically (modify fun mp => (if mp.size >= 4096 then {} else mp).insert key res)
  return res
abbrev MetaModStampC := Name × Nat × Nat × UInt64 × Int × UInt32 × UInt64 × Int × UInt32
private initialize metaIrOkCaC : Mutex (HashMap (SearchPath × Array MetaModStampC) HN) ←
  Mutex.new {}
private def isAllowMetaExtC (nm : Name) : Bool :=
  #[`reducibilityCore, `reducibilityExtra, `recExt].contains nm || (let s := nm.toString
  let hP (p w : String) := s.startsWith p && (w.splitOn " ").contains (s.drop p.length).toString
  hP "Lean." ("protectedExt auxRecExt sparseCasesOnExt noConfusionExt externAttr noncomputableExt"
    ++ " metaExt declMetaExt classExtension privateConstKindsExt projectionFnInfoExt exportAttr"
    ++ " auxParentProjInfoExt structureExt modPkgExt regularInitAttr builtinInitAttr IR.declMapExt"
    ++ " matchPatternAttr neverExtractAttr Meta.Match.Extension.extension Meta.matcherLikeExt"
    ++ " Meta.structuralRecArgPosExt Meta.instanceExtension Meta.instanceExtension.moduleSummary"
    ++ " Meta.eqnOptionsExt Meta.defaultInstanceExtension Meta.recursorAttribute Meta.congrKindsExt"
    ++ " Meta.congrExtension Meta.sparseCasesOnInfoExt Meta.customEliminatorExt Meta.funIndInfoExt"
    ++ " Elab.Structural.eqnInfoExt Elab.WF.eqnInfoExt Elab.PartialFixpoint.eqnInfoExt"
    ++ " Compiler.inlineAttrs Compiler.nospecializeAttr Compiler.weakSpecializeAttr"
    ++ " Compiler.specializeAttr Compiler.implementedByAttr Compiler.CSimp.ext IR.sorryDepExt"
    ++ " IR.UnboxResult.unboxAttr") || hP "Lean.Compiler.LCNF." ("trivialStructureInfoExt" ++
    " monoTypeExt baseExt monoExt impureSigExt impureTypeExt impureTrivialStructureInfoExt" ++
    " ctorLayoutExt specExtension Simp.ConstantFold.folderExt passManagerExt taggedReturnAttr" ++
    " UnreachableBranches.functionSummariesExt postponedCompileDeclsExt"))
def finMetaExtsC (env : Environment) (srE : HN) (clrNonStd : Bool := true) : IO Environment := do
  let (mns, clrPure) := (env.header.moduleNames, #[`Lean.Compiler.LCNF.baseExt,
    `Lean.Compiler.LCNF.monoExt, `Lean.Compiler.LCNF.impureSigExt,
    `Lean.Compiler.LCNF.UnreachableBranches.functionSummariesExt])
  let env' ← (← persistentEnvExtensionsRef.get).foldlM (init := env.setExporting false) fun a x =>
    do let n := privateToUserName x.name; if !isAllowMetaExtC n then return a
       let ee := x.toEnvExtension; let s := ee.getState (asyncMode := .sync) a
       let xes := if n == `Lean.Compiler.LCNF.passManagerExt then s.importedEntries.map fun _ => #[]
         else if n == `Lean.Compiler.LCNF.Simp.ConstantFold.folderExt ||
           n == `Lean.Compiler.CSimp.ext || (clrNonStd && clrPure.contains n) then
           s.importedEntries.mapIdx fun i v => if mns[i]?.any srE.contains then v else #[]
         else s.importedEntries
       pure <| ee.setState (asyncMode := .sync) (log := .unlogged) a
         ⟨xes, ← x.addImportedFn xes { env := a, opts := {} }⟩
  let eOut ← if clrNonStd then Std3GuardCEmit.filterMonoIndE (← Std3GuardCEmit.filterMetaCompExtsE
      noConfusionExt.toPersistentEnvExtension env' srE) (!mns[·]?.any srE.contains) else pure env'
  return eOut.setMainModule eOut.header.mainModule
private def normMetaTyC (t : IR.IRType) : IR.IRType := if t == .tobject then .object else t
private partial def normMetaBodyC (getD : Name → Option IR.Decl) (isAux : Name → Bool) :
    IR.FnBody → IR.FnBody
  | .vdecl v t (.fap f #[]) (.inc v' 1 _ p k) => let k' := normMetaBodyC getD isAux k
    let pap? := if v == v' && isAux f then match getD f with
      | some (.fdecl _ #[] _ (.vdecl y _ (.pap g #[]) (.ret (.var y'))) _) =>
        if y == y' then some g else none | _ => none else none
    pap?.elim (.vdecl v (normMetaTyC t) (.fap f #[]) (.inc v' 1 false p k')) fun g =>
      .vdecl v (normMetaTyC t) (.pap g #[]) k'
  | .vdecl v1 t1 (.unbox y1) (.vdecl v2 t2 (.unbox y2) k) =>
    if y1 == y2 && normMetaTyC t1 == normMetaTyC t2 && v1 != y1 then normMetaBodyC getD isAux
      (.vdecl v1 t1 (.unbox y1) (k.mapVars fun z => if z == v2 then v1 else z))
    else .vdecl v1 (normMetaTyC t1) (.unbox y1)
      (normMetaBodyC getD isAux (.vdecl v2 t2 (.unbox y2) k))
  | .vdecl v t e k => .vdecl v (normMetaTyC t) e (normMetaBodyC getD isAux k)
  | .inc v n _ p k => .inc v n false p (normMetaBodyC getD isAux k)
  | .dec v n _ p k => .dec v n false p (normMetaBodyC getD isAux k)
  | .jdecl j ps u k => .jdecl j (ps.map fun p => { p with ty := normMetaTyC p.ty })
      (normMetaBodyC getD isAux u) (normMetaBodyC getD isAux k)
  | .case n v t as =>
    .case n v (normMetaTyC t) (as.map fun a => a.setBody (normMetaBodyC getD isAux a.body))
  | b => if b.isTerminal then b else b.setBody (normMetaBodyC getD isAux b.body)
private partial def irStripMetaC (isAux : Name → Bool) (b : IR.FnBody) (acc : Array Name) :
    IR.FnBody × Array Name := match b with
  | .vdecl v t (.fap f xs) k | .vdecl v t (.pap f xs) k =>
    let (k', a') := irStripMetaC isAux k (if isAux f then acc.push f else acc)
    let f' := if isAux f then `_a else f
    (.vdecl v t (if b matches .vdecl _ _ (.fap ..) _ then .fap f' xs else .pap f' xs) k', a')
  | .jdecl j ps u k => let (u', a1) := irStripMetaC isAux u acc
    let (k', a2) := irStripMetaC isAux k a1; (.jdecl j ps u' k', a2)
  | .case n v t as => let (as', a') := as.foldl (init := (#[], acc)) fun (s, a) al =>
      let (u', a1) := irStripMetaC isAux al.body a; (s.push (al.setBody u'), a1)
    (.case n v t as', a')
  | _ => if b.isTerminal then (b, acc) else
    let (k', a') := irStripMetaC isAux b.body acc; (b.setBody k', a')
def modFileStampC (sp : SearchPath) (eP : Environment) (getModIR : Nat → Array IR.Decl)
    (m : Name) : IO MetaModStampC := do
  let stat (p? : Option System.FilePath) : IO (UInt64 × Int × UInt32) := match p? with
    | some p => try let md ← p.metadata; pure (md.byteSize, md.modified.sec, md.modified.nsec)
                catch _ => pure (0, 0, 0) | none => pure (0, 0, 0)
  let (cc, ic) := (eP.getModuleIdx? m).elim (0, 0) fun mi =>
    (eP.header.moduleData[mi.toNat]?.elim 0 (·.constNames.size), (getModIR mi.toNat).size)
  let (cS, oS) := (← stat (← findModCPath sp m), ← stat (← sp.findWithExt "olean" m))
  return (m, cc, ic, oS.1, oS.2.1, oS.2.2, cS.1, cS.2.1, cS.2.2)
abbrev CtorFieldTupleC := UInt8 × Nat × Nat × Expr
abbrev CtorLayoutTupleC := Name × Nat × Nat × Nat × Nat × Array CtorFieldTupleC
private def trivOptEqC : Option Compiler.LCNF.TrivialStructureInfo →
    Option Compiler.LCNF.TrivialStructureInfo → Bool
  | none, none => true | some x, some y => x.ctorName == y.ctorName && x.numParams == y.numParams
    && x.fieldIdx == y.fieldIdx | _, _ => false
section
open Compiler.LCNF
private def impEnumTyC (n : Nat) : Expr := if n == 1 then ImpureType.tagged else if n < 256 then
  ImpureType.uint8 else if n < 65536 then ImpureType.uint16 else if n < 4294967296 then
  ImpureType.uint32 else ImpureType.tagged
private def isAnyProdTyC : Expr → Bool
  | .const ``lcAny _ => true | .forallE _ _ b _ => isAnyProdTyC b | _ => false
private partial def goImpIndC (impTrivM : MN (Option TrivialStructureInfo)) (impTyM : MN Expr)
    (getImpTriv : Name → CoreM (Option TrivialStructureInfo)) (getImpTy : Name → CoreM Expr)
    (getBaseTy : Name → List Level → CoreM Expr) (goMono : Expr → CoreM Expr) (t : Expr) :
    CoreM Expr := do
  let visit (dn : Name) (args : Array Expr) : CoreM Expr := do
    if let some info ← if impTrivM.contains dn then pure impTrivM[dn]! else getImpTriv dn then
      let ps := getParamTypes (← instantiateForall (← getBaseTy info.ctorName [])
        (args.extract 0 info.numParams))
      goImpIndC impTrivM impTyM getImpTriv getImpTy getBaseTy goMono (← goMono ps[info.fieldIdx]!)
    else if let some ty := impTyM[dn]? then return ty else getImpTy dn
  match t with
  | .const dn _ => visit dn #[]
  | .app .. => match t.getAppFn with
    | .const dn _ => visit dn t.getAppArgs | _ => return ImpureType.tobject
  | .forallE _ _ b _ => return if isAnyProdTyC b then ImpureType.tobject else ImpureType.object
  | .mdata _ b => goImpIndC impTrivM impTyM getImpTriv getImpTy getBaseTy goMono b
  | _ => return ImpureType.tobject
def verifyInductiveExtsCoreC (goMonoInd : MN (Option TrivialStructureInfo) →
    (Name → List Level → CoreM Expr) → Expr → CoreM Expr) (getImpTriv : Name → CoreM
    (Option TrivialStructureInfo)) (getImpTy : Name → CoreM Expr)
    (getLayout : Name → CoreM CtorLayoutTupleC) (inds : Array Name) : CoreM (Array Name) := do
  let (env, baseRef) := (← getEnv, ← IO.mkRef ({} : HashMap Name Expr))
  let getBaseTy (n : Name) (us : List Level) : CoreM Expr := do
    let ci ← getConstInfo n; let t ← (← baseRef.get)[n]?.getDM do
      let t ← Meta.MetaM.run' (toLCNFType ci.type); baseRef.modify (·.insert n t); pure t
    return t.instantiateLevelParamsNoCache ci.levelParams us
  let compTriv (isImp : Bool) (dn : Name) : CoreM (Option TrivialStructureInfo) := do
    if isRuntimeBuiltinType dn then return none
    let some (.inductInfo iv) := env.find? dn | return none
    if iv.isUnsafe || iv.isRec then return none
    let [cn] := iv.ctors | return none
    let some (.ctorInfo cv) := env.find? cn | return none
    if (← getBaseTy cn []).isErased then return none
    let trivTy (ty : Expr) : MetaM Bool := do
      let isV : MetaM Bool := if !isImp then pure false else do
        return (← Meta.whnfD ty) matches
          .proj ``Subtype 0 (.app (.const ``ST.Internal.Void.nonemptyType []) _)
      Meta.isProp ty <||> Meta.isTypeFormerType ty <||> isV
    let goM : CoreM (Array Bool) := Meta.MetaM.run' <| Meta.forallTelescopeReducing cv.type fun
        xs _ => (Array.range (xs.size - cv.numParams)).mapM fun k =>
          return !(← trivTy (← Meta.inferType xs[cv.numParams + k]!))
    let some mask ← if !isPrivateName dn && isPrivateName cn then
        try some <$> withExporting goM catch _ => pure none else some <$> goM | return none
    let mut res : Option TrivialStructureInfo := none
    for i in [:mask.size] do if mask[i]! then if res.isSome then return none else
      res := some { ctorName := cn, fieldIdx := i, numParams := iv.numParams }
    return res
  let mut (trivM, impTrivM) : MN (Option TrivialStructureInfo) ×
      MN (Option TrivialStructureInfo) := ({}, {})
  for ia in inds do
    let (a, b) := (← compTriv false ia, ← compTriv true ia)
    trivM := trivM.insert ia a; impTrivM := impTrivM.insert ia b
  let goMono := goMonoInd trivM getBaseTy; let mut impTyM : HashMap Name Expr := {}
  for ia in inds do
    let some (.inductInfo iv) := env.find? ia | continue
    let mut nSc := 0; for cn in iv.ctors do
      let some (.ctorInfo cv) := env.find? cn | continue
      if !(← Meta.MetaM.run' <| Meta.forallTelescope cv.type fun ps _ => do
        for i in [cv.numParams:ps.size] do
          if !(← goMono (← toLCNFType (← ps[i]!.fvarId!.getType))).isErased then return true
        return false) then nSc := nSc + 1
    impTyM := impTyM.insert ia (if nSc == iv.ctors.length then impEnumTyC iv.ctors.length
      else if nSc == 0 then ImpureType.object else ImpureType.tobject)
  let goImp := goImpIndC impTrivM impTyM getImpTriv getImpTy getBaseTy goMono
  let compLayout (cn : Name) : CoreM CtorLayoutTupleC := do
    let some (.ctorInfo cv) := env.find? cn | throwError "not ctor"
    Meta.MetaM.run' <| Meta.forallTelescopeReducing cv.type fun ps _ => do
      let mut (flds, nxt) : Array CtorFieldTupleC × Nat := (#[], 0)
      for i in [cv.numParams:(cv.numParams + cv.numFields)] do
        let irT ← goImp (← goMono (← toLCNFType (← ps[i]!.fvarId!.getType)))
        let cf : CtorFieldTupleC ←
          if #[ImpureType.object, ImpureType.tagged, ImpureType.tobject].contains irT then
            let idx := nxt; nxt := nxt + 1; pure (2, idx, 0, irT)
          else if let some v := #[(ImpureType.usize, (3, 0, 0, .bvar 0)),
              (ImpureType.uint8, (4, 1, 0, irT)), (ImpureType.erased, (0, 0, 0, .bvar 0)),
              (ImpureType.void, (1, 0, 0, .bvar 0)), (ImpureType.uint16, (4, 2, 0, irT)),
              (ImpureType.uint32, (4, 4, 0, irT)), (ImpureType.float32, (4, 4, 0, irT)),
              (ImpureType.uint64, (4, 8, 0, irT)), (ImpureType.float, (4, 8, 0, irT))].findSome?
                (fun (t, v) => if t == irT then some v else none) then pure v
          else throwError "bad ir field"
        flds := flds.push cf
      if nxt > maxCtorNumObjs then
        let sL := maxCtorNumObjs - 1; nxt := sL + 1; flds := flds.map fun f => if f.1 == 2 then
          let d := f.2.1 / sL; if d == 0 then f else (5, d, f.2.1 % sL, f.2.2.2) else f
      let (nObjs, flds2, nxt2) := flds.foldl (init := (nxt, (#[] : Array CtorFieldTupleC), nxt))
        fun (nO, a, n) f =>
          if f.1 == 3 then (nO, a.push (3, n, 0, .bvar 0), n + 1) else (nO, a.push f, n)
      let (nUSize, off, flds2) := (#[8, 4, 2, 1]).foldl (init := (nxt2 - nObjs, 0, flds2))
        fun (nU, o, a) sz => (Array.range a.size).foldl (init := (nU, o, a)) fun (nU, o, a) i =>
          if a[i]!.1 == 4 && a[i]!.2.1 == sz then (nU, o + sz, a.set! i (4, sz, o, a[i]!.2.2.2))
          else (nU, o, a)
      return (cn, cv.cidx, nObjs, nUSize, off, flds2)
  let tryC {α : Type} (x : CoreM α) : CoreM (Option α) := try some <$> x catch _ => pure none
  let mut bad : Array Name := #[]; for ia in inds do
    let some (.inductInfo iv) := env.find? ia | continue
    let (t1?, t2?, m1?, i1?, isPred) := (← tryC (hasTrivialStructure? ia), ← tryC (getImpTriv ia),
      ← tryC (getOtherDeclMonoType ia), ← tryC (getImpTy ia),
      ← Meta.MetaM.run' (Meta.isPropFormerType iv.type))
    if isPred && t1?.isNone && t2?.isNone && m1?.isNone && i1?.isNone &&
        !(← iv.ctors.anyM fun cn => return (← tryC (getOtherDeclMonoType cn)).isSome ||
          (← tryC (getLayout cn)).isSome) then continue
    let mut ok := t1?.any (trivOptEqC · trivM[ia]!) && t2?.any (trivOptEqC · impTrivM[ia]!) &&
      m1? == some (← goMono (← getBaseTy ia [])) && i1? == impTyM[ia]?
    for cn in iv.ctors do
      if (← tryC (getOtherDeclMonoType cn)) != some (← goMono (← getBaseTy cn [])) then ok := false
      let cl? ← tryC (getLayout cn)
      if isPred then ok := ok && cl?.isNone else if cl? != some (← compLayout cn) then ok := false
    if !ok then bad := bad.push ia
  return bad
end
private def verifyMetaInitDeclsC (sp : SearchPath) (eP : Environment) (srE : HN)
    (getModIR : Nat → Array IR.Decl) (visM : MN HN)
    (verInds : Environment → HN → Array Name → IO (Array Name)) : IO (Option Name) := do
  if visM.isEmpty then return none
  let cP := eP.checked.get; let isAux (n : Name) := (cP.find? n).isNone
  let auxNms (c : Name) := #[c, c.str "_redArg", c.str "_boxed", (c.str "_redArg").str "_boxed"]
  let isSelf (m : Name) (mi : ModuleIdx) := eP.getModulePackageByIdx? mi.toNat == some "LeanQbe" &&
    #[`LeanQbe.T.Native.Std3GuardElab, `LeanQbe.T.Native.Std3GuardC,
      `LeanQbe.T.Native.Std3GuardCEmit, `LeanQbe.T.Native.Std3GuardCInit].contains m
  let isNonStd (c : Name) := (eP.getModuleIdxFor? c).any fun mi =>
    eP.header.moduleNames[mi.toNat]?.any fun mn => !srE.contains mn && !isSelf mn mi
  let defValOf (x : Name) : Option DefinitionVal := match cP.find? x with
    | some (.defnInfo dv) => some dv
    | some (.opaqueInfo _) => match cP.find? (x.str "_unsafe_rec") with
      | some (.defnInfo dv) => some dv | _ => none
    | _ => none
  let depsOf (x : Name) : Array Name :=
    let a := match cP.find? x with
      | some (.defnInfo dv) =>
        dv.all.toArray ++ dv.type.getUsedConstants ++ dv.value.getUsedConstants
      | some (.opaqueInfo ov) => ov.type.getUsedConstants ++ ov.value.getUsedConstants | _ => #[]
    let a := match cP.find? (x.str "_unsafe_rec") with
      | some (.defnInfo uv) => a ++ uv.all.toArray ++ uv.value.getUsedConstants | _ => a
    (Compiler.getImplementedBy? eP x).elim a a.push
  let unRec : Name → Name | .str p "_unsafe_rec" => p | n => n
  let unRec? : Name → Option Name
    | .str p "_unsafe_rec" => match cP.find? p with
      | some (.opaqueInfo ov) => if !isNonStd p || isOkUnsafeRecC eP cP p ov.type ov.levelParams
          then some p else none
      | some (.defnInfo dv) => if !isNonStd p || (dv.safety != .unsafe &&
          isOkUnsafeRecC eP cP p dv.type dv.levelParams) then some p else none | _ => none
    | n => some n
  let isDefOrOp (c : Name) := cP.find? c matches some (.defnInfo _) | some (.opaqueInfo _)
  let isCompDef (c : Name) := isNonStd c && !(c matches .str _ "_unsafe_rec") && isDefOrOp c &&
    ((auxNms c).any (IR.findEnvDecl eP · matches some (.fdecl ..)) ||
      (Compiler.LCNF.getDeclCore? eP Compiler.LCNF.baseExt c).isSome ||
      (Compiler.LCNF.getDeclCore? eP Compiler.LCNF.monoExt c).isSome ||
      (Compiler.LCNF.getSigCore? eP Compiler.LCNF.impureSigExt c).isSome)
  let isBadUnsafe (c : Name) := isBadUnsafePrimC c || (isNonStd c && (((Compiler.getImplementedBy?
    eP c).any fun im => !Std3GuardCEmit.isGenCtorIdxImplE eP cP c im) || match cP.find? c with
    | some (.defnInfo dv) => dv.safety == .unsafe &&
        !Std3GuardCEmit.isGenCtorIdxImplTargetE eP cP c && !isSafeKeyedInitDefC cP dv
    | some (.opaqueInfo ov) =>
      (ov.isUnsafe && !(ov.type.isAppOfArity ``KeyedDeclsAttribute 1 && hasInitAttr eP c)) ||
      (cP.find? (c.str "_unsafe_rec")).elim (!hasInitAttr eP c)
        (fun _ => !isOkUnsafeRecC eP cP c ov.type ov.levelParams)
    | some ci => ci.isUnsafe | none => false))
  let (e0, eA) : HN × Array Name := ({}, #[])
  let mut (todoSet, seenK, indSeeds, q, modSet) := (e0, e0, eA, eA, e0)
  for (m, roots) in visM do
    let some mi := eP.getModuleIdx? m | return some m
    if isSelf m mi then continue else modSet := modSet.insert m
    for s in roots do
      if (s matches .str _ "_unsafe_rec") || isBadUnsafe s then return some s
      if !seenK.contains s then
        seenK := seenK.insert s; q := q.push s; if isCompDef s then todoSet := todoSet.insert s
        else if isNonStd s then indSeeds := indSeeds.push s
  while !q.isEmpty do
    let x := q.back!; q := q.pop
    for d0 in depsOf x ++ Std3GuardCEmit.collectForeignClosedOwnersE eP cP x isCompDef
        (metaOwnerOfC cP) do
      if isBadUnsafe d0 then return some d0
      let some d := unRec? d0 | return some d0
      if isBadUnsafe d then return some d
      if isNonStd d then
        if let some mn := (eP.getModuleIdxFor? d).bind (eP.header.moduleNames[·.toNat]?) then
          modSet := modSet.insert mn
        indSeeds := indSeeds.push d; if !seenK.contains d then
          seenK := seenK.insert d; if isCompDef d then todoSet := todoSet.insert d; q := q.push d
          else if isDefOrOp d then q := q.push d
  if todoSet.isEmpty && indSeeds.isEmpty then return none
  let (todoMods, ck) := (modSet.toArray.qsort Name.lt,
    (sp, ← (modSet.toArray.qsort Name.lt).mapM (modFileStampC sp eP getModIR)))
  let okCached := (← metaIrOkCaC.atomically (return (← get)[ck]?)).getD {}
  if todoSet.all okCached.contains && indSeeds.all okCached.contains then return none
  let (eClean0, isNSIdx, bE, mE, sE, fE) := (← finMetaExtsC eP srE true,
    fun i => !(eP.header.moduleNames[i]?.any srE.contains), Compiler.LCNF.baseExt,
    Compiler.LCNF.monoExt, Compiler.LCNF.impureSigExt,
    Compiler.LCNF.UnreachableBranches.functionSummariesExt)
  let eClean := Std3GuardCEmit.prepCleanMetaE eP eClean0 cP isNSIdx bE mE
  if !indSeeds.isEmpty then
    let badInds ← verInds eClean srE indSeeds; if !badInds.isEmpty then return some badInds[0]!
  let todoModIdxs : HashSet Nat := todoMods.foldl (init := {}) fun s m =>
    (eP.getModuleIdx? m).elim s (s.insert ·.toNat)
  let mkOld ext := Std3GuardCEmit.buildOldPureByOwnerE ext eP cP todoModIdxs.contains
    todoSet.contains (metaOwnerOfC cP)
  let ((oldBByOw, oldMByOw), repOf) := ((mkOld bE, mkOld mE),
    fun (c : Name) => (defValOf c).elim c fun dv => unRec (dv.all.headD c))
  let mut (grpMap, allReps) : MN (Array Name) × Array Name := ({}, #[])
  for c in todoSet do
    let r := repOf c; if !grpMap.contains r then
      let ms := (defValOf r).elim #[r] fun dv => (dv.all.toArray.map unRec).filter todoSet.contains
      grpMap := grpMap.insert r (if ms.isEmpty then #[r] else ms); allReps := allReps.push r
  let mut (visD, sortedReps) : MN UInt8 × Array Name := ({}, #[])
  for r0 in allReps do if !visD.contains r0 then
    let mut dfs : Array (Name × Bool) := #[(r0, false)]; while !dfs.isEmpty do
      let (u, done) := dfs.back!; dfs := dfs.pop; if done then if visD[u]? != some 2 then
        visD := visD.insert u 2; if grpMap.contains u then sortedReps := sortedReps.push u
      else if !visD.contains u then
        visD := visD.insert u 1; dfs := dfs.push (u, true); for mc in grpMap[u]?.getD #[u] do
          for d0 in depsOf mc ++ Std3GuardCEmit.collectForeignClosedOwnersE eP cP mc isCompDef
              (metaOwnerOfC cP) do
            let d := unRec d0; let t? := if todoSet.contains d then some (repOf d)
              else if isNonStd d && isDefOrOp d then some d else none
            if let some t := t? then if t != u && !visD.contains t then dfs := dfs.push (t, false)
  let (specReset, spReset) :=
    ((← Std3GuardCEmit.mkExtResetE eClean `Lean.Compiler.LCNF.Specialize.specCacheExt).1,
     (← Std3GuardCEmit.mkExtResetE eClean `Lean.sparseCasesOnExt).1)
  let resetE (e : Environment) (m : Name) : Environment :=
    let setU {α} [Inhabited α] (x : EnvExtension α) (a : Environment) (v : α) :=
      x.setState (asyncMode := .sync) (log := .unlogged) a v
    (setU Compiler.LCNF.impureExt (setU Compiler.LCNF.auxDeclCacheExt.toEnvExtension
      (setU Lean.closedTermCacheExt (specReset e) default) ([], {})) {}).setMainModule m
  let ovWith (eB ePub : Environment) (cM : Option ModuleIdx) : Environment :=
    Std3GuardCEmit.hideForeignPureExtsE bE mE fE (Std3GuardCEmit.overlayExpPureExtsE bE mE fE
      eB ePub cM (fun _ => false) (fun _ => false) isNSIdx) cM (some ePub)
  let pubMetaRef ← IO.mkRef ({} : MN (Option Environment))
  let mut (eCur, ePubMask?, ePubAll?, pubTr, verIr) : Environment × Option Environment ×
      Option Environment × Bool × HN := (eClean, none, none, false, {})
  let loadPubAll : IO (Option Environment) := do
    let mut (imps, snI, mq) : Array Import × HashSet Name × Array Name := (#[], {}, todoMods)
    while !mq.isEmpty do
      let m := mq.back!; mq := mq.pop; if snI.contains m then continue
      snI := snI.insert m; imps := imps.push { module := m }
      if let some md := eP.getModuleIdx? m |>.bind (eP.header.moduleData[·.toNat]?) then
        for imp in md.imports do
          if (imp.isMeta || !srE.contains imp.module) && !snI.contains imp.module then
            mq := mq.push imp.module
    try some <$> importModules imps {} 0 (loadExts := false) (level := .exported)
    catch _ => pure none
  let getPubMeta (gMod : Name) : IO (Option Environment) := do
    if let some hit := (← pubMetaRef.get)[gMod]? then return hit
    let imps := (eP.getModuleIdx? gMod |>.bind (eP.header.moduleData[·.toNat]?)).elim
      #[{ module := gMod }] fun md => md.imports.foldl (init := #[{ module := gMod }]) fun b imp =>
        if imp.isMeta then b.push { module := imp.module } else b
    let ov' ← try some <$> importModules imps {} 0 (loadExts := false) (level := .exported)
      catch _ => pure none
    pubMetaRef.modify (·.insert gMod ov'); return ov'
  let mut modHint : HashMap Name (Bool × Bool × Bool) := {}; for r in sortedReps do
    let grp := grpMap[r]!; let cM := eP.getModuleIdxFor? grp[0]!
    let gMod := cM.bind (eP.header.moduleNames[·.toNat]?) |>.getD eP.header.mainModule
    let gSet : HashSet Name := grp.foldl (·.insert ·) {}
    let keepK (k : Name) : Bool := gSet.contains k || (isAux k && gSet.contains (metaOwnerOfC cP k))
    let mut ows : Array Name := #[]; for c in grp do
      for ow in Std3GuardCEmit.collectForeignClosedOwnersE eP cP c isCompDef (metaOwnerOfC cP) do
        if !ows.contains ow && !gSet.contains ow then ows := ows.push ow
    let tryG (eBase : Environment) (warm : Array Name) (noEC noRe : Bool) :
        IO (Option (Environment × HashSet Name)) := do
      let o1 := if noEC then Compiler.LCNF.compiler.extract_closed.set default false else default
      let opts := if noRe then Compiler.LCNF.compiler.reuse.set o1 false else o1
      let ctx : Core.Context :=
        { fileName := "<meta-init-ir>", fileMap := default, options := opts, maxHeartbeats := 0 }
      let mut eT := resetE eBase gMod; let oldIR := IR.declMapExt.getState eT; for ow in warm do
        try eT := (← (Core.CoreM.toIO (ctx := ctx) (s := { env := eT })) <|
          Compiler.LCNF.CompilerM.run (Compiler.LCNF.PassManager.run #[ow] opts)).2.env
        catch _ => pure ()
      if grp.any (isSparseCasesOn eT ·) then eT := spReset eT
      try
        let (_, st) ← (Core.CoreM.toIO (ctx := ctx) (s := { env := eT })) <|
          Compiler.LCNF.CompilerM.run (Compiler.LCNF.PassManager.run grp opts)
        let irSt := IR.declMapExt.getState st.env
        let irPairVer (r1 r2 : Name) : Option (HashSet Name) := Id.run do
          let mut (stk, vis, chk) : Array (Name × Name) × HashSet (Name × Name) × HN :=
            (#[(r1, r2)], {}, {})
          while !stk.isEmpty do
            let (f1, f2) := stk.back!; stk := stk.pop
            if vis.contains (f1, f2) then continue else vis := vis.insert (f1, f2)
            let isNewF2 := (irSt.find? f2).isSome && (oldIR.find? f2).isNone
            let ow1 := metaOwnerOfC cP f1; if f1 == f2 && f1 != r1 && !isNewF2 then
              if !isNonStd ow1 || (verIr.contains f1 && (irSt.find? f2).isNone) then continue
              else if cP.find? ow1 matches some (.ctorInfo _) then
                let (isB, uD?) := match f1 with
                  | .str p "_boxed" => (true, IR.findEnvDecl eP p) | _ => (false, none)
                let sB? := (Compiler.LCNF.getSigCore? eP Compiler.LCNF.impureSigExt f1).map
                  (·.params.map (·.borrow))
                if (IR.findEnvDecl eP f1).any
                    (Std3GuardCEmit.verifyCtorIrE cP ow1 isB · uD? none sB?) then continue
                else return none
              else return none
            let some (.fdecl _ xs1 r1t b1 _) := IR.findEnvDecl eP f1 | return none
            let d2? := if f2 == r2 then irSt.find? f2 else irSt.find? f2 <|>
              (if !isNonStd (metaOwnerOfC cP f2) || verIr.contains f2 then IR.findEnvDecl eP f2
                else none)
            let some (.fdecl _ xs2 r2t b2 _) := d2? | return none
            if normMetaTyC r1t != normMetaTyC r2t || xs1.size != xs2.size then return none
            let getD2 (x : Name) := irSt.find? x <|> IR.findEnvDecl eP x
            let ((b1', a1), (b2', a2)) :=
              (irStripMetaC isAux (normMetaBodyC (IR.findEnvDecl eP) isAux b1) #[],
               irStripMetaC isAux (normMetaBodyC getD2 isAux b2) #[])
            if a1.size != a2.size || !(IR.addParamsRename ∅ xs1 xs2).any fun ρ =>
                (Std3GuardCEmit.irBodyEqE ρ {} {} b1' b2').isSome then return none
            chk := chk.insert f1; for i in [:a1.size] do stk := stk.push (a1[i]!, a2[i]!)
          return some chk
        let mut newVer : HashSet Name := {}; for c in grp do
          if !isExtern eP c && (Compiler.getImplementedBy? eP c).isNone then for a in auxNms c do
            if IR.findEnvDecl eP a matches some (.fdecl ..) then
              let some vs := irPairVer a a | return none
              newVer := vs.fold (·.insert ·) newVer
          if !Std3GuardCEmit.chkPureExtsMatchE eP st.env isAux (metaOwnerOfC cP) c
              (oldBByOw[c]?.getD #[]) (oldMByOw[c]?.getD #[]) bE mE (irPairVer · · |>.isSome) then
            return none
        return some (st.env, newVer)
      catch _ => return none
    let tryM (e : Environment) (nE nR : Bool) : IO (Option (Environment × HashSet Name)) := do
      if let some r ← tryG e ows nE nR then return some r
      if !ows.isEmpty then tryG e #[] nE nR else return none
    let isMod := (cM.bind (eP.header.moduleData[·.toNat]?)).any (·.isModule)
    let mut okE? : Option (Environment × HashSet Name) := none
    let ord0 := if isMod then #[(true, false, false), (true, true, false), (true, true, true),
        (false, false, false), (false, true, false), (false, true, true)]
      else #[(false, false, false), (true, false, false), (false, true, false),
        (false, true, true), (true, true, false), (true, true, true)]
    let ord := (modHint[gMod]?).elim ord0 fun h => #[h] ++ ord0.filter (· != h)
    for (uO, nE, nR) in ord do if okE?.isNone then
      if uO then
        if !pubTr then pubTr := true; if let some ep ← loadPubAll then
          ePubAll? := some ep; ePubMask? := some (ovWith eCur ep none)
        if let some epm := ePubMask? then
          okE? ← tryM (Std3GuardCEmit.patchSameModOvE bE mE sE fE epm eCur cM) nE nR
      else okE? ← tryM eCur nE nR
      if okE?.isSome then modHint := modHint.insert gMod (uO, nE, nR)
    if okE?.isNone then if let some ep ← getPubMeta gMod then
      let eM := ovWith eCur ep cM; for (nE, nR) in #[(false, false), (true, false), (true, true)] do
        if okE?.isNone then okE? ← tryM eM nE nR
    let some (eNext, vAdd) := okE? | return some gMod
    verIr := vAdd.fold (·.insert ·) verIr
    eCur := Std3GuardCEmit.mergeImpMetaExtsE bE mE sE fE (·.name) (·.name) eCur eNext keepK
    if let some epm := ePubMask? then ePubMask? := some (Std3GuardCEmit.mergeImpMetaExtsE bE mE sE
      fE (·.name) (·.name) epm eNext keepK (Std3GuardCEmit.maskPureDeclE eP ePubAll? bE)
      (Std3GuardCEmit.maskPureDeclE eP ePubAll? mE) true)
  metaIrOkCaC.atomically (modify fun mp => let m0 := if mp.size >= 512 then {} else mp
    m0.insert ck (indSeeds.foldl (·.insert ·) (todoSet.fold (·.insert ·) (m0[ck]?.getD {}))))
  return none
def checkModulesC (sp : SearchPath) (eP : Environment) (srE : HN) (getModIR : Nat → Array IR.Decl)
    (getModInits : Nat → Array (Name × Name)) (isAllowedInitMod : Name → Bool)
    (cJobs : Array (Nat × Name)) (verInds : Environment → HN → Array Name → IO (Array Name)) :
    IO (Except Name (Array (Nat × Name × Array Name × Array Name) × Option Environment)) := do
  let (nW, stepC) := (min 4 cJobs.size, chkModC sp eP getModIR getModInits isAllowedInitMod)
  let runW (w : Nat) := do
    let mut (j, accI, accC) := (w, (#[] : Array (Name × MCData)), #[])
    while j < cJobs.size do
      let (i, m) := cJobs[j]!; j := j + max 1 nW; let (b?, d?, rtNT, mtNT) ← stepC i m
      if let some bC := b? then return (some bC, accI, accC)
      if let some dC := d? then accI := accI.push (m, dC)
      if !rtNT.isEmpty || !mtNT.isEmpty then accC := accC.push (i, m, rtNT, mtNT)
    return (none, accI, accC)
  let mut (initModsC, cafJobs) := ((#[] : Array (Name × MCData)), #[])
  if nW <= 1 then match ← runW 0 with
    | (some bC, _, _) => return .error bC | (none, aI, aC) => initModsC := aI; cafJobs := aC
  else for tk in ← (Array.range nW).mapM (IO.asTask (prio := .dedicated) <| runW ·) do
    let (b?, aI, aC) ← IO.ofExcept tk.get; if let some bC := b? then return .error bC
    initModsC := initModsC ++ aI; cafJobs := cafJobs ++ aC
  if initModsC.isEmpty then return .ok (cafJobs, none)
  let (mN, mD) := (eP.header.moduleNames, eP.header.moduleData); let mut symM : MS _ := {}
  for h : j in [:mN.size] do if !srE.contains mN[j] then
    for nm in mD[j]?.elim #[] (·.constNames) do symM := symM.insert (cSymOf eP nm) (mN[j], nm)
    for d in getModIR j do symM := symM.insert (cSymOf eP d.name) (mN[j], d.name)
  let (stdIrRef, visM) := (← IO.mkRef (none : Option (SS × MS UInt64)), ← IO.mkRef ({} : MN HN))
  let getStdSyms := do (← stdIrRef.get).getDM do
    let s := buildStdIrSymsC eP getModIR srE; stdIrRef.set (some s); pure s
  for (m, dC) in initModsC do
    if let some mi := eP.getModuleIdx? m then for (dNm, _) in getModInits mi.toNat do
      if hasBadEnvExtDeclC eP.checked.get dNm then return .error m
    for fn in dC.iCalls do if (← chkSafeInitC sp eP getModIR getModInits isAllowedInitMod symM
      getStdSyms visM dC 16 fn #[] {}).isNone then return .error m
  return (← verifyMetaInitDeclsC sp eP srE getModIR (← visM.get) verInds).elim
    (.ok (cafJobs, none)) .error
end
end LeanQbe.T.Native.Std3GuardCInit
