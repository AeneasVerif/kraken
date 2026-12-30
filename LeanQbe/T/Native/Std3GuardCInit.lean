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
private initialize modCCa : Mutex (HashMap (System.FilePath × UInt64 × Int × UInt32 × Name)
    (Option Name × Option MCData × Array Name × Array Name)) ← Mutex.new {}
private def collectStaticFunsC (dC : MCData) (rootSym : String) : Array String := Id.run do
  let mut (stk, seen, out) : Array String × HashSet String × Array String := (#[rootSym], {}, #[])
  while !stk.isEmpty do
    let x := stk.back!; stk := stk.pop; if seen.contains x then continue else seen := seen.insert x
    if let some t := dC.pM[x]? then if !seen.contains t then stk := stk.push t
    if let some f := dC.vFun[x]? then if !out.contains f then out := out.push f
    if let some rs := dC.vRef[x]? then for r in rs do if !seen.contains r then stk := stk.push r
  return out
private partial def collectInitFnCbsCGo (dC : MCData) (isMetaRef : String → Bool) (fuel : Nat)
    (fnS : String) (active : HashSet String) :
    StateM (HashMap String (Array String × Bool)) (Option (Array String × Bool × Bool)) := do
  if active.contains fnS then return some (#[], false, true)
  if let some hit := (← get)[fnS]? then return some (hit.1, hit.2, false)
  if fuel == 0 then return none
  let some bd := dC.fM[fnS]? | return none
  let (active', pA) := (active.insert fnS, fun (a xs : Array String) =>
    xs.foldl (fun r x => if r.contains x then r else r.push x) a)
  let mut (out, hasR, hitCyc) : Array String × Bool × Bool := (#[], false, false)
  for l0 in bd.splitOn "\n" do match stripConstCast dC (tokC l0.trimAscii.toString) with
    | #[_, "=", lt, ";"] =>
      if dC.pM.contains lt then out := pA out (collectStaticFunsC dC lt)
      else if isMetaRef lt then hasR := true
    | #[_, "=", "lean_alloc_closure", "(", "(", "void", "*", ")", "(", f, ")", ",", _, ",",
        _, ")", ";"] => if isCId f && !out.contains f then out := out.push f
    | #[_, "=", _, "(", "&", s1, ",", "&", _, ",", _, ")", ";"] =>
      let some (cs, r, c) ← collectInitFnCbsCGo dC isMetaRef (fuel - 1) ("_init_" ++ s1) active'
        | return none
      out := pA out cs; hasR := hasR || r; hitCyc := hitCyc || c
    | ts => if ts.size >= 6 && ts[0]!.startsWith "v_" && ts[1]! == "=" && ts[3]! == "(" &&
        ts[ts.size - 2]! == ")" && ts[ts.size - 1]! == ";" && !ts[2]!.startsWith "_init_" &&
        dC.fM.contains ts[2]! then
      let some (cs, r, c) ← collectInitFnCbsCGo dC isMetaRef (fuel - 1) ts[2]! active' | return none
      out := pA out cs; hasR := hasR || r; hitCyc := hitCyc || c
  if !hitCyc then modify (·.insert fnS (out, hasR))
  return some (out, hasR, hitCyc)
private def collectInitFnCbsC (dC : MCData) (isMetaRef : String → Bool) (fuel : Nat)
    (fnS : String) : Option (Array String × Bool) :=
  ((collectInitFnCbsCGo dC isMetaRef fuel fnS {}).run' {}).map fun (a, b, _) => (a, b)
private def propCbsC (dC : MCData) (isMetaRef : String → Bool) (pToks : Array (Array String))
    (vCbs0 : HashMap String (Array String)) (vRefT0 : HashSet String) :
    Option (HashMap String (Array String) × HashSet String) := do
  let (mC, aT) := (fun (m : HashMap String (Array String)) (k : String) (xs : Array String) =>
      if xs.isEmpty then (m, false) else let cur := m[k]?.getD #[]
        let nxt := xs.foldl (fun a x => if a.contains x then a else a.push x) cur
        if nxt.size == cur.size then (m, false) else (m.insert k nxt, true),
    fun (s : HashSet String) (k : String) =>
      if s.contains k then (s, false) else (s.insert k, true))
  let mut (vCbs, vRefT, chg) := (vCbs0, vRefT0, true)
  let prop (dst src : String) (m : HashMap String (Array String)) (s : HashSet String) (c : Bool) :=
    let (m1, c1) := (m[src]?).elim (m, c) fun cs => let (m', c') := mC m dst cs; (m', c || c')
    let (s1, c2) := if s.contains src then let (s', c') := aT s dst; (s', c1 || c') else (s, c1)
    (m1, s1, c2)
  while chg do
    chg := false
    for ts in pToks do match ts with
      | #[v, "=", lt, ";"] => if v.startsWith "v_" then
        if dC.pM.contains lt then
          let (m', c) := mC vCbs v (collectStaticFunsC dC lt); vCbs := m'; chg := chg || c
        let (m', s', c) := prop v lt vCbs vRefT chg; vCbs := m'; vRefT := s'; chg := c
      | #[v, "=", _, "(", "&", s1, ",", "&", _, ",", _, ")", ";"] => if v.startsWith "v_" then
        let some (cs, rt) := collectInitFnCbsC dC isMetaRef 256 ("_init_" ++ s1) | none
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
      | #[v, "=", "lean_st_ref_take", "(", _, ")", ";"]
      | #[v, "=", "lean_st_ref_get", "(", _, ")", ";"]
      | #[v, "=", "lean_st_ref_put", "(", _, ",", _, ")", ";"]
      | #[v, "=", "lean_st_ref_set", "(", _, ",", _, ")", ";"]
      | #[v, "=", "lean_st_ref_swap", "(", _, ",", _, ")", ";"] => if v.startsWith "v_" then
        let (s', c) := aT vRefT v; vRefT := s'; chg := chg || c
      | _ => if ts.size >= 6 && ts[0]!.startsWith "v_" && ts[1]! == "=" && ts[3]! == "(" &&
          ts[ts.size - 2]! == ")" && ts[ts.size - 1]! == ";" && ts[2]! == "lean_mk_array" then
        let (v, inn) := (ts[0]!, ts.extract 4 (ts.size - 2))
        for k in [:inn.size] do if k % 2 == 0 then
          let (m', s', c) := prop v inn[k]! vCbs vRefT chg; vCbs := m'; vRefT := s'; chg := c
  return (vCbs, vRefT)
private partial def isPureTrivC (dC : MCData) (fuel : Nat) (allowHelpers : Bool) (fnS : String)
    (ps : Array String) (allowExtGlob : Bool := true)
    (isMetaRef : String → Bool := fun _ => false) :
    StateM (HashMap String (Option Bool)) (Option Bool) := do
  if let some h := (← get)[fnS]? then return h
  if fuel == 0 then return none
  let some bd := dC.fM[fnS]? | return none
  modify (·.insert fnS none)
  let mut (vs, gV, ct, cl, ar, rO, rA) : HashSet String × HashSet String × HashMap String
      (Nat × Nat × Nat) × HashMap String Nat × HashMap String Nat × Bool × Bool :=
    ({}, {}, {}, {}, {}, false, false)
  for p in ps do vs := vs.insert p; gV := gV.insert p
  let op1 (op : String) := (op.startsWith "lean_" && #["box", "box_uint32", "box_uint64",
    "box_usize", "box_float", "box_float32", "unsigned_to_nat", "cstr_to_nat", "nat_to_int",
    "int_neg", "int8_of_nat", "int16_of_nat", "int32_of_nat", "int64_of_nat", "isize_of_nat",
    "uint8_of_nat", "uint16_of_nat", "uint32_of_nat", "uint64_of_nat", "usize_of_nat",
    "float_of_nat", "float32_of_nat", "uint32_of_nat_mk", "uint64_of_nat_mk",
    "mk_io_user_error"].contains (op.drop 5).toString) || (op.startsWith "l_Lean_" &&
    #["Name_mkStr1", "mkAtom", "mkIdent", "mkNatLit", "mkBVar", "Level_ofNat",
      "Level_succ___override", "Expr_sort___override", "MessageData_ofFormat"].contains
      (op.drop 7).toString) ||
    #["l_String_toRawSubstring_x27", "l_Array_mkArray1___redArg"].contains op
  let opN (op : String) := (op.startsWith "lean_" && #["nat_add", "nat_sub", "nat_mul", "nat_pow",
    "nat_shiftl", "uint32_lor", "uint32_land", "uint32_shift_left", "uint64_lor", "uint64_land",
    "uint64_shift_left", "float_of_scientific", "mk_string_unchecked",
    "mk_array"].contains (op.drop 5).toString) || (op.startsWith "l_Lean_" &&
    #["Expr_const___override", "mkConst", "Expr_app___override", "mkApp", "mkAppB", "mkApp3",
      "mkApp4", "mkApp5", "mkApp6", "mkLambda", "mkForall", "Name_str___override",
      "Name_num___override"].contains (op.drop 7).toString) ||
    (op.startsWith "l_Lean_Name_mkStr" && #["2", "3", "4", "5", "6", "7", "8"].contains
      (op.drop 17).toString) || (op.startsWith "l_Lean_Syntax_node" &&
      #["1", "2", "3", "4", "5", "6", "7", "8", "9", "10"].contains (op.drop 18).toString) ||
    #["l_BitVec_ofNat", "l_List_appendTR___redArg"].contains op || (op.startsWith "l_Array_mkArray"
      && op.endsWith "___redArg" && #["2", "3", "4", "5", "6", "7", "8"].contains
        ((op.drop 15).dropEnd 9).toString)
  let pA (v : HashSet String) (a : String) :=
    isNumLitC a || v.contains a || (a.startsWith "\"" && a.endsWith "\"")
  let uA (m : HashMap String Nat) (a : String) :=
    (m[a]?).elim m fun r => if r >= 999999 then m else m.insert a (r - 1)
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
    if ln.isEmpty || ln == "_start:" || ln.startsWith "static " ||
        ln.startsWith "LEAN_EXPORT " then continue
    if rO then return none
    let ts := stripConstCast dC (tokC ln)
    if ts.size >= 4 && ts[1]! == "=" then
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
      else if isCId lt && (allowExtGlob || isMetaRef lt ||
          #["l_Lean_NameSet_empty", "l_Lean_ShareCommon_objectFactory"].contains lt) then
        vs := vs.insert v; gV := gV.insert v
      else return none
    | #[v, "=", "-", lt, ";"] =>
      if !v.startsWith "v_" || !isNumLitC lt then return none else vs := vs.insert v
    | #[v, "=", op, "(", "&", s1, ",", "&", sO, ",", iS, ")", ";"] =>
      if !v.startsWith "v_" || !op.startsWith "lean_" || !op.endsWith "_once" ||
          sO != s1 ++ "_once" || iS != "_init_" ++ s1 then return none
      let some iA ← isPureTrivC dC (fuel - 1) allowHelpers ("_init_" ++ s1) #[] allowExtGlob
          isMetaRef | return none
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
        let some iA ← isPureTrivC dC (fuel - 1) true op q allowExtGlob isMetaRef | return none
        vs := vs.insert v; ar := uA ar a; if iA then ar := ar.insert v 1
      else return none
    | #[v, "=", "lean_array_push", "(", a, ",", b, ")", ";"] =>
      if !v.startsWith "v_" || !vs.contains b then return none
      cl := (cl.erase a).erase b; ct := (ct.erase a).erase b
      let some rc := ar[a]? | return none
      if rc == 0 then return none
      ar := (uA (uA ar a) b).insert v 1; vs := vs.insert v
    | #["lean_ctor_set", "(", rv, ",", ix, ",", fv, ")", ";"] =>
      let (some (nN, _, _), some iN) := (ct[rv]?, ix.toNat?) | return none
      if iN >= nN || !vs.contains fv || rv == fv then return none
      cl := cl.erase fv; ct := ct.erase fv; ar := uA ar fv
    | #["lean_ctor_set", "(", rv, ",", ix, ",", "lean_box", "(", "0", ")", ")", ";"] =>
      let (some (nN, _, _), some iN) := (ct[rv]?, ix.toNat?) | return none
      if iN >= nN then return none
    | #["lean_ctor_set_usize", "(", rv, ",", ix, ",", fv, ")", ";"] =>
      let (some (nN, nU, _), some iN) := (ct[rv]?, ix.toNat?) | return none
      if iN < nN || iN >= nN + nU || !(vs.contains fv || isNumLitC fv) then return none
    | #[v, "=", "lean_alloc_closure", "(", "(", "void", "*", ")", "(", f, ")", ",", a0, ",",
        nf, ")", ";"] =>
      let (some _, some nfN) := (a0.toNat?, nf.toNat?) | return none
      if !v.startsWith "v_" || !isCId f then return none
      vs := vs.insert v; cl := cl.insert v nfN
    | #["lean_closure_set", "(", rv, ",", ix, ",", fv, ")", ";"] =>
      let (some nfN, some iN) := (cl[rv]?, ix.toNat?) | return none
      if iN >= nfN || !vs.contains fv || rv == fv then return none
      cl := cl.erase fv; ct := ct.erase fv; ar := uA ar fv
    | #["lean_closure_set", "(", rv, ",", ix, ",", "lean_box", "(", lt, ")", ")", ";"] =>
      let (some nfN, some iN) := (cl[rv]?, ix.toNat?) | return none
      if iN >= nfN || !isNumLitC lt then return none
    | #["return", v, ";"] =>
      if !vs.contains v then return none else cl := cl.erase v; rO := true; rA := ar.contains v
    | _ =>
      if ts.size >= 10 && ts[0]!.startsWith "v_" && ts[1]! == "=" &&
          ts[2]! == "lean_alloc_ctor" then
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
          let some iA ← isPureTrivC dC (fuel - 1) true op q allowExtGlob isMetaRef | return none
          for k in [:inn.size] do if k % 2 == 0 then ar := uA ar inn[k]!
          vs := vs.insert ts[0]!; if iA then ar := ar.insert ts[0]! 1
        else return none
      else if ts.size >= 8 && ts[0]!.startsWith "lean_ctor_set_" && ts[1]! == "(" &&
          ts[3]! == "," && ts[ts.size - 4]! == "," && ts[ts.size - 2]! == ")" &&
          ts[ts.size - 1]! == ";" then
        let (some (nN, nU, scN), w) := (ct[ts[2]!]?, scalarSetWidth ts[0]!) | return none
        let some off := if w > 0 then parseScalarOffC (nN + nU) (ts.extract 4 (ts.size - 4))
          else none | return none
        if off + w > scN || !(vs.contains ts[ts.size - 3]! || isNumLitC ts[ts.size - 3]!) then
          return none
      else return none
  let res := if rO then some rA else none; modify (·.insert fnS res); return res
private def lookupSymModC (symM : HashMap String (Name × Name)) (s : String) :
    Option (Name × Name) := symM[s]? <|> (if s.endsWith "___boxed" then
    let b := (s.dropEnd 8).toString
    symM[b]? <|> (if b.endsWith "___redArg" then symM[(b.dropEnd 9).toString]? else none)
  else if s.endsWith "___redArg" then symM[(s.dropEnd 9).toString]? else none)
private def pureCbOpsC (op : String) : Bool := (op.startsWith "lean_" && #["box", "unbox",
    "box_uint32", "box_uint64", "box_usize", "unbox_uint32", "unbox_uint64", "unbox_usize",
    "unsigned_to_nat", "mk_string_unchecked", "string_append", "string_dec_eq", "string_hash",
    "name_eq", "array_fget", "array_fget_borrowed", "array_fset", "array_get_size", "array_mk",
    "array_propagate_mark", "array_push", "array_uget_borrowed", "array_uset", "mk_array",
    "mk_empty_array_with_capacity", "nat_add", "nat_sub", "nat_mul", "nat_div", "nat_mod",
    "nat_dec_eq", "nat_dec_le", "nat_dec_lt", "uint64_mix_hash", "uint64_of_nat",
    "uint64_shift_right", "uint64_to_usize", "uint64_xor", "usize_add", "usize_sub", "usize_land",
    "usize_dec_eq", "usize_dec_lt", "usize_of_nat"].contains (op.drop 5).toString) ||
  #["l_Array_append___redArg", "l_Lean_NameSet_insert",
    "l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_NameMap_find_x3f_spec__0___redArg",
    "l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_NameMap_insert_spec__0___redArg",
    "l_Lean_Name_str___override", "l_Lean_Name_num___override",
    "l_Lean_Name_getString_x21"].contains op ||
  (op.startsWith "l_Lean_Name_mkStr" && #["1", "2", "3", "4", "5", "6", "7", "8"].contains
    (op.drop 17).toString)
private structure PureCbStC where
  (vs : HashSet String := {}) (closes : HashMap String Nat := {})
  (freshCtors : HashMap String (Nat × Nat × Nat) := {}) (fnShv : HashMap String Nat := {})
  (fnExAl : HashMap String Nat := {}) (fnReset : HashSet String := {})
  (fnResetPois : HashSet String := {}) (curKilled : HashSet String := {})
  (curFreed : HashSet String := {}) (curReuse : HashSet String := {})
  (killedToks : HashSet Nat := {})
  (gotoKilled : HashMap String (HashSet String × HashSet String × HashSet Nat) := {})
  (gotoReuse : HashMap String (HashSet String) := {}) (fnStk : Array BlkFrameC := #[])
  (fnPend : Option Nat := none) (fnTok : Nat := 0) (terminated : Bool := false)
  (expectBrace : Bool := false) (sawStart : Bool := false)
  (openLbls : Array (String × Nat) := #[]) (closedLbls : HashSet String := {})
  (lblHadTok : HashSet String := {}) (lblOuterMut : HashSet String := {})
  (backTgts : HashSet String := {}) (lblEdges : HashMap String (Array String) := {})
  (aliases : HashMap String (HashSet String) := {}) (aliasExcl : HashMap String (HashSet Nat) := {})
  (gotoAliasExcl : HashMap String (HashMap String (HashSet Nat)) := {})
  (mutatedToks : HashSet Nat := {}) (gotoMutToks : HashMap String (HashSet Nat) := {})
  (startFreed : HashSet String := {}) (mutOrExclVars : HashSet String := {})
  (curLbl : Option String := none) (pendEM : Option ElseEndC := none)
  (lastPre : Option BlkFrameC := none) (lastEnd : Option ElseEndC := none)
private def pcbUnlinkC (al : HashMap String (HashSet String)) (v : String) :=
  al[v]?.elim al fun ps => ps.fold (init := al.erase v) fun m p => match m[p]? with
    | some s => let s' := s.erase v; if s'.isEmpty then m.erase p else m.insert p s' | none => m
private def pcbLinkC (al0 : HashMap String (HashSet String)) (lhs src : String) :=
  if lhs == src then al0 else let al := pcbUnlinkC al0 lhs; let grp := (al[src]?.getD {}).insert src
  grp.fold (init := al.insert lhs grp) fun m p => m.insert p ((m[p]?.getD {}).insert lhs)
private def pcbMrgMC {α : Type} [BEq α] [Hashable α] (a b : HashMap String (HashSet α)) :=
  if a.isEmpty then b else if b.isEmpty then a
  else b.fold (init := a) fun m k s => m.insert k (s.fold (·.insert ·) (m[k]?.getD {}))
private abbrev pcbMrgAEC := @pcbMrgMC Nat _ _
private abbrev pcbMrgAlC := @pcbMrgMC String _ _
private def pcbIsExC (s : PureCbStC) (v : String) : Bool := !s.curKilled.contains v &&
  !s.curFreed.contains v && (s.fnExAl[v]?.any fun t => !s.killedToks.contains t &&
    s.fnStk.any (·.tok == some t))
private def pcbIsReC (s : PureCbStC) (v : String) : Bool := !s.curKilled.contains v &&
  !s.curFreed.contains v && s.curReuse.contains v && (s.fnExAl[v]?.all (!s.killedToks.contains ·))
private def pcbKillC (s : PureCbStC) (v : String) (killT isFr : Bool) : PureCbStC :=
  let kt' := s.fnExAl[v]?.elim s.killedToks fun t =>
    if killT || s.fnStk.any (·.tok == some t) || s.fnReset.contains v then s.killedToks.insert t
    else s.killedToks
  { s with freshCtors := s.freshCtors.erase v, closes := s.closes.erase v,
           curKilled := s.curKilled.insert v, curReuse := s.curReuse.erase v, killedToks := kt',
           curFreed := if isFr then s.curFreed.insert v else s.curFreed }
private def pcbReadAlC (s : PureCbStC) (v : String) : Option PureCbStC :=
  s.aliasExcl[v]?.elim (some s) fun tks => if tks.any s.mutatedToks.contains then none
    else some { s with killedToks := tks.fold (·.insert ·) s.killedToks }
private def pcbClrAssignC (s : PureCbStC) (v : String) (keepEx : Bool := false) : PureCbStC :=
  { s with vs := s.vs.insert v, closes := s.closes.erase v, freshCtors := s.freshCtors.erase v,
           curReuse := s.curReuse.erase v, fnShv := s.fnShv.erase v,
           fnExAl := if keepEx then s.fnExAl else s.fnExAl.erase v,
           fnReset := if keepEx then s.fnReset else s.fnReset.erase v,
           fnResetPois := if keepEx then s.fnResetPois else s.fnResetPois.insert v,
           curKilled := s.curKilled.erase v, curFreed := s.curFreed.erase v,
           aliases := pcbUnlinkC s.aliases v, aliasExcl := s.aliasExcl.erase v }
private def pcbMarkMutC (s : PureCbStC) (v : String) : PureCbStC :=
  let om := s.openLbls.foldl (init := s.lblOuterMut) fun a (lb, _) => a.insert lb
  let mt := match s.fnExAl[v]? with | some t => s.mutatedToks.insert t | none => s.mutatedToks
  { s with lblOuterMut := om, mutOrExclVars := s.mutOrExclVars.insert v, mutatedToks := mt }
private def pcbStepCtrlC (ln : String) (s : PureCbStC) : Option (Option PureCbStC) := do
  if s.fnPend.isSome || s.expectBrace || s.pendEM.isSome then
    if ln == "{" then
      let fr : BlkFrameC := ⟨s.fnPend, s.freshCtors, s.curReuse, s.curKilled, s.curFreed,
        0, 0, 0, true, s.killedToks, s.aliases, s.aliasExcl, s.mutatedToks, s.pendEM⟩
      return some { s with fnStk := s.fnStk.push fr, fnPend := none, expectBrace := false,
                           pendEM := none, lastPre := none, lastEnd := none,
                           closes := {}, terminated := false }
    else none
  if ln == "{" then
    let fr : BlkFrameC := ⟨none, s.freshCtors, s.curReuse, s.curKilled, s.curFreed,
      0, 0, 0, true, s.killedToks, s.aliases, s.aliasExcl, s.mutatedToks, s.pendEM⟩
    return some { s with fnStk := s.fnStk.push fr, pendEM := none, lastPre := none,
                         lastEnd := none, closes := {}, terminated := false }
  if ln == "}" then
    let some fr := s.fnStk.back? | return some { s with closes := {} }
    let stk' := s.fnStk.pop
    let (ol', cl') := Id.run do
      let mut (ol, cl) := (s.openLbls, s.closedLbls)
      while !ol.isEmpty && ol.back!.2 == stk'.size do cl := cl.insert ol.back!.1; ol := ol.pop
      return (ol, cl)
    let curL' := ol'.back?.map (·.1)
    let (endAl, endAE, endMT) :=
      if s.terminated then (fr.savedAliases, fr.savedAliasExcl, fr.savedMutToks)
      else (pcbMrgAlC fr.savedAliases s.aliases, pcbMrgAEC fr.savedAliasExcl s.aliasExcl,
            s.mutatedToks.fold (·.insert ·) fr.savedMutToks)
    let (endK, endF, endKT) :=
      if s.terminated then (fr.savedKilled, fr.savedFreed, fr.savedKillToks)
      else (s.curKilled.fold (·.insert ·) fr.savedKilled,
            s.curFreed.fold (·.insert ·) fr.savedFreed,
            s.killedToks.fold (·.insert ·) fr.savedKillToks)
    let endR := if s.terminated then fr.savedReuse
      else fr.savedReuse.fold (init := ({} : HashSet String)) fun a v =>
        if s.curReuse.contains v && !endK.contains v && !endF.contains v then a.insert v else a
    let endFr : HashMap String (Nat × Nat × Nat) := if s.terminated then fr.savedFresh
      else fr.savedFresh.fold (init := ({} : HashMap String (Nat × Nat × Nat))) fun m v info =>
        if !endK.contains v && !endF.contains v && s.freshCtors[v]? == some info then
          m.insert v info else m
    match fr.elseMerge with
    | some (ifFr, ifR, ifK, ifF, _, _, ifKT, ifAl, ifAE, ifMT, ifTerm) =>
      let (k', f', kt', term') := (ifK.fold (·.insert ·) endK, ifF.fold (·.insert ·) endF,
        ifKT.fold (·.insert ·) endKT, ifTerm && s.terminated)
      let (al', ae', mt') := if term' then (fr.savedAliases, fr.savedAliasExcl, fr.savedMutToks)
        else if ifTerm then (endAl, endAE, endMT) else if s.terminated then (ifAl, ifAE, ifMT)
        else (pcbMrgAlC ifAl endAl, pcbMrgAEC ifAE endAE, endMT.fold (·.insert ·) ifMT)
      let r' := if ifTerm then endR else if s.terminated then ifR
        else ifR.fold (init := ({} : HashSet String)) fun a v =>
          if endR.contains v && !k'.contains v && !f'.contains v then a.insert v else a
      let fc' : HashMap String (Nat × Nat × Nat) :=
        if ifTerm then endFr else if s.terminated then ifFr
        else ifFr.fold (init := ({} : HashMap String (Nat × Nat × Nat))) fun m v info =>
          if !k'.contains v && !f'.contains v && endFr[v]? == some info then m.insert v info else m
      return some { s with
        fnStk := stk', openLbls := ol', closedLbls := cl', curLbl := curL', curKilled := k',
        curFreed := f', killedToks := kt', curReuse := r', freshCtors := fc', aliases := al',
        aliasExcl := ae', mutatedToks := mt', terminated := term', lastPre := none,
        lastEnd := none, closes := {} }
    | none => return some { s with
        fnStk := stk', openLbls := ol', closedLbls := cl', curLbl := curL', curKilled := endK,
        curFreed := endF, killedToks := endKT, curReuse := endR, freshCtors := endFr,
        aliases := endAl, aliasExcl := endAE, mutatedToks := endMT, lastPre := some fr,
        lastEnd := some (endFr, endR, endK, endF, #[], true, endKT, endAl, endAE, endMT,
          s.terminated), closes := {} }
  if ln == "else" then
    let s1 := match s.lastPre, s.lastEnd with
      | some fr, some ei => { s with
          freshCtors := fr.savedFresh, curReuse := fr.savedReuse, curKilled := fr.savedKilled,
          curFreed := fr.savedFreed, killedToks := fr.savedKillToks, aliases := fr.savedAliases,
          aliasExcl := fr.savedAliasExcl, mutatedToks := fr.savedMutToks, pendEM := some ei }
      | _, _ => { s with pendEM := none }
    return some { s1 with expectBrace := true, lastPre := none, lastEnd := none,
                          closes := {}, terminated := false }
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
      let ae' := match s1.gotoAliasExcl[lbl]? with
        | some gae => if s1.terminated then gae else pcbMrgAEC s1.aliasExcl gae
        | none => if s1.terminated then {} else s1.aliasExcl
      let mt' := match s1.gotoMutToks[lbl]? with
        | some gmt => if s1.terminated then gmt else s1.mutatedToks.fold (·.insert ·) gmt
        | none => if s1.terminated then {} else s1.mutatedToks
      let cr' := if s1.terminated then s1.gotoReuse[lbl]?.getD {}
        else match s1.gotoReuse[lbl]? with
          | some gr => s1.curReuse.fold (init := ({} : HashSet String)) fun a x =>
              if gr.contains x then a.insert x else a
          | none => s1.curReuse
      s1 := { s1 with
        openLbls := s1.openLbls.push (lbl, s1.fnStk.size), curLbl := some lbl, lblHadTok := ht',
        curKilled := gv.fold (·.insert ·) s1.curKilled,
        curFreed := gf.fold (·.insert ·) s1.curFreed,
        killedToks := gt.fold (·.insert ·) s1.killedToks,
        aliasExcl := ae', mutatedToks := mt', curReuse := cr' }
    return some { s1 with expectBrace := true, freshCtors := {}, closes := {}, terminated := false }
  if ln == "break;" then return some { s with closes := {}, terminated := true } else return none
private def pcbStepStmtC (dC' : MCData) (symM : HashMap String (Name × Name)) (ln : String)
    (s0 : PureCbStC) (noNonFreshMut : Bool := false) : Option (PureCbStC × Array String) := do
  let s := { s0 with lastPre := none, lastEnd := none, pendEM := none }
  let ts := stripConstCast dC' (tokC ln); if ts[0]? == some "(" then none
  let pA (v : HashSet String) (a : String) :=
    isNumLitC a || v.contains a || (a.startsWith "\"" && a.endsWith "\"")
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
    let gae' := s1.gotoAliasExcl.insert lb (pcbMrgAEC (s1.gotoAliasExcl[lb]?.getD {}) s1.aliasExcl)
    let gmt' := s1.gotoMutToks.insert lb
      (s1.mutatedToks.fold (·.insert ·) (s1.gotoMutToks[lb]?.getD {}))
    let lr := s1.curReuse.fold (init := {}) fun a x => if pcbIsReC s1 x then a.insert x else a
    let gr' := match s1.gotoReuse[lb]? with
      | none => lr
      | some pr => pr.fold (init := {}) fun a x => if lr.contains x then a.insert x else a
    return ({ s1 with
      backTgts := bt', lblEdges := le', gotoKilled := gk', gotoAliasExcl := gae',
      gotoMutToks := gmt', gotoReuse := s1.gotoReuse.insert lb gr' }, #[])
  | #["switch", "(", "lean_obj_tag", "(", v, ")", ")"] | #["switch", "(", v, ")"] =>
    if !s.vs.contains v then none else return ({ s with closes := {}, expectBrace := true }, #[])
  | #["if", "(", "lean_obj_tag", "(", v, ")", "=", "=", n, ")"]
  | #["if", "(", v, "!", "=", n, ")"] =>
    if !s.vs.contains v || !isNumLitC n then none
    else return ({ s with closes := {}, expectBrace := true }, #[])
  | #["if", "(", v, "=", "=", n, ")"] =>
    if !s.vs.contains v || !isNumLitC n then none else
    let fp := if n == "0" then s.fnShv[v]? <|> s.fnPend else s.fnPend
    return ({ s with closes := {}, expectBrace := true, fnPend := fp }, #[])
  | #["if", "(", "lean_is_exclusive", "(", v, ")", ")"] =>
    if !s.vs.contains v then none
    let tk := s.fnTok + 1
    let ck' := if s.curFreed.contains v then s.curKilled else s.curKilled.erase v
    let ae' := (s.aliases[v]?).elim s.aliasExcl fun psA => psA.fold (init := s.aliasExcl) fun m a =>
      if a == v then m else m.insert a ((m[a]?.getD {}).insert tk)
    return ({ s with
      closes := {}, expectBrace := true, curKilled := ck', fnTok := tk,
      fnExAl := s.fnExAl.insert v tk, fnPend := some tk,
      mutOrExclVars := s.mutOrExclVars.insert v, aliasExcl := ae' }, #[])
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
    let s1 ← pcbReadAlC s lt
    let s2 := { s1 with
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
          vs := s2.vs.insert v, fnShv := shv', fnExAl := ex', fnReset := rst',
          fnResetPois := rp', freshCtors := fc', curReuse := cr', aliases := al',
          aliasExcl := ae' }, #[])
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
  | #[v, "=", "lean_obj_tag", "(", a, ")", ";"]
  | #[v, "=", "lean_is_exclusive", "(", a, ")", ";"] =>
    if !v.startsWith "v_" || !s.vs.contains a then none
    let s1 ← pcbReadAlC s a; return (pcbClrAssignC { s1 with closes := s1.closes.erase a } v, #[])
  | #[v, "=", "lean_alloc_closure", "(", "(", "void", "*", ")", "(", f, ")", ",", a0, ",",
      nf, ")", ";"] =>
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
    let s1 ← pcbReadAlC s fv
    let s2 ← if !s1.curKilled.contains r0 && !s1.curFreed.contains r0 && s1.freshCtors.contains r0
      then (if iN >= s1.freshCtors[r0]!.1 then none else some s1)
      else if !noNonFreshMut && (pcbIsExC s1 r0 || pcbIsReC s1 r0) then some (pcbMarkMutC s1 r0)
      else none
    return (pcbKillC s2 fv true false, #[])
  | #["lean_ctor_set", "(", r0, ",", ix, ",", "lean_box", "(", "0", ")", ")", ";"] =>
    let some iN := ix.toNat? | none
    if !s.vs.contains r0 then none
    if !s.curKilled.contains r0 && !s.curFreed.contains r0 && s.freshCtors.contains r0 then
      if iN >= s.freshCtors[r0]!.1 then none else return (s, #[])
    else if !noNonFreshMut && (pcbIsExC s r0 || pcbIsReC s r0) then return (pcbMarkMutC s r0, #[])
    else none
  | #["lean_ctor_set_usize", "(", r0, ",", ix, ",", fv, ")", ";"] =>
    let some iN := ix.toNat? | none
    if !s.vs.contains r0 || !(s.vs.contains fv || isNumLitC fv) then none
    if !s.curKilled.contains r0 && !s.curFreed.contains r0 && s.freshCtors.contains r0 then
      let (nO, nU, _) := s.freshCtors[r0]!
      if iN < nO || iN >= nO + nU then none else return (s, #[])
    else if !noNonFreshMut && (pcbIsExC s r0 || pcbIsReC s r0) then return (pcbMarkMutC s r0, #[])
    else none
  | #["lean_ctor_set_tag", "(", r0, ",", tg, ")", ";"] =>
    if !s.vs.contains r0 || !(tg.toNat?.any (· < 244)) then none
    if !s.curKilled.contains r0 && !s.curFreed.contains r0 && s.freshCtors.contains r0 then
      return (s, #[])
    else if !noNonFreshMut && (pcbIsExC s r0 || pcbIsReC s r0) then return (pcbMarkMutC s r0, #[])
    else none
  | _ =>
    if ts.size >= 10 && ts[0]!.startsWith "v_" && ts[1]! == "=" && ts[2]! == "lean_alloc_ctor" then
      let some (_, nO, nU, scN) := parseCtorAllocArgsC (ts.extract 2 ts.size) | none
      let s1 := pcbClrAssignC s ts[0]!
      return ({ s1 with freshCtors := s1.freshCtors.insert ts[0]! (nO, nU, scN) }, #[])
    else if ts.size >= 8 && ts[0]!.startsWith "lean_ctor_set_" && ts[1]! == "(" && ts[3]! == ","
        && ts[ts.size - 4]! == "," && ts[ts.size - 2]! == ")" && ts[ts.size - 1]! == ";" then
      let (r0, w) := (ts[2]!, scalarSetWidth ts[0]!)
      if !s.vs.contains r0 || !(s.vs.contains ts[ts.size - 3]! || isNumLitC ts[ts.size - 3]!) then
        none
      let some (wOff, bOff) :=
        if w > 0 then parseSsetOffPairC (ts.extract 4 (ts.size - 4)) else none | none
      if !s.curKilled.contains r0 && !s.curFreed.contains r0 && s.freshCtors.contains r0 then
        let (nO, nU, scN) := s.freshCtors[r0]!
        if wOff != nO + nU || bOff + w > scN then none else return (s, #[])
      else if !noNonFreshMut && (pcbIsExC s r0 || pcbIsReC s r0) then return (pcbMarkMutC s r0, #[])
      else none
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
      let mut s1 := s
      for k in [:inn.size] do if k % 2 == 0 then
        let a := inn[k]!; s1 ← pcbReadAlC s1 a
        if a.startsWith "v_" && !#["lean_array_get_size", "lean_array_fget_borrowed",
            "lean_array_uget_borrowed"].contains op then s1 := pcbKillC s1 a true false
      s1 := { s1 with closes := eraseUsedClosesC s1.closes inn }
      if pureCbOpsC op then return (pcbClrAssignC s1 v (op == "lean_box" && inn == #["0"]), #[])
      else if !op.startsWith "_init_" && (dC'.fM.contains op || (lookupSymModC symM op).isSome) then
        return (pcbClrAssignC s1 v, #[op])
      else none
    else none
private def pcbHasCycC (edges : HashMap String (Array String)) : Bool := Id.run do
  if edges.isEmpty then return false
  let mut (st, stk) : HashMap String UInt8 × Array (String × Nat) := ({}, #[])
  for (u0, _) in edges do
    if u0 == "_start" || st.contains u0 then continue
    st := st.insert u0 1; stk := stk.push (u0, 0)
    while !stk.isEmpty do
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
    | .str _ "_at_", acc => some (acc.foldl (init := .anonymous) fun r s =>
        match s with | .inl a => .str r a | .inr k => .num r k)
    | .str p s, acc => atT p (.inl s :: acc) | .num p k, acc => atT p (.inr k :: acc) | _, _ => none
  let u := match nm with
    | .str (.str p "_redArg") "_boxed" | .str p "_redArg" | .str p "_boxed" => p | u => u
  if (cP.find? u).isSome then u else
    let b := (atT nm []).getD nm; let r := rO b
    if r != .anonymous then r else rO (Std3GuardCEmit.stripHygAuxE b)
private def isBadUnsafePrimC (u : Name) : Bool :=
  #[`unsafeCast, `unsafeIO, `unsafeBaseIO, `unsafeEIO, `unsafeST, `ptrAddrUnsafe].contains u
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
      else none
    | _ => none
private def isSafeKeyedInitDefC (cP : Kernel.Environment) (dv : DefinitionVal) : Bool :=
  let ki := ``KeyedDeclsAttribute.init; let noK (e : Expr) := !e.getUsedConstants.contains ki
  dv.levelParams.isEmpty && dv.type.isAppOfArity ``IO 1 &&
  dv.type.appArg!.isAppOfArity ``KeyedDeclsAttribute 1 &&
  match dv.type.appArg!.appArg!.consumeMData with
  | .const vtNm [] => (cP.find? vtNm).isSome && (dv.value.getUsedConstants.all fun u =>
      !isBadUnsafePrimC u && (u == ki || !(cP.find? u).any (·.isUnsafe))) &&
    let rec okE : Nat → Expr → Bool
      | 0, _ => false
      | d + 1, e0 =>
        let e := e0.consumeMData; let (fn, as) := (e.getAppFn.consumeMData, e.getAppArgs)
        if fn.isConstOf ki then
          as.size == 3 && as[0]!.consumeMData == .const vtNm [] && noK as[2]! &&
          (let df := as[1]!.consumeMData; let dfAs := df.getAppArgs
           df.getAppFn.consumeMData.isConstOf ``KeyedDeclsAttribute.Def.mk && dfAs.size == 7 &&
           dfAs[0]!.consumeMData == .const vtNm [] && parseNameLitC dfAs[1]! == some .anonymous &&
           parseNameLitC dfAs[4]! == some vtNm && noK dfAs[5]! && noK dfAs[6]!)
        else if noK e then true else match e with
          | .letE _ _ v b _ => noK v && okE d (b.instantiate1 v)
          | .lam _ _ b _ => okE d b | _ => false
    !noK dv.value && okE 32 dv.value
  | _ => false
private def isOkUnsafeRecC (eP : Environment) (cP : Kernel.Environment) (c : Name) (ty : Expr)
    (lps : List Name) : Bool := let ur := c.str "_unsafe_rec"
  match cP.find? ur with
  | some (.defnInfo uv) => uv.safety != .unsafe && uv.type == ty && uv.levelParams == lps &&
      !isExtern eP ur && (Compiler.getImplementedBy? eP ur).isNone &&
      !uv.value.getUsedConstants.any isBadUnsafePrimC
  | _ => false
private def hasUnsafeRecC : Name → Bool
  | .str p "_boxed" | .str p "_redArg" => hasUnsafeRecC p | .str _ "_unsafe_rec" => true
  | _ => false
private def recMetaVisC (eP : Environment) (symM : HashMap String (Name × Name))
    (visM : IO.Ref (HashMap Name (HashSet Name))) (fnS : String) : IO Bool := do
  let key := if fnS.startsWith "_init_" then (fnS.drop 6).toString else fnS
  let some (mj, nm) := lookupSymModC symM key | return true
  let cP := eP.checked.get; let c := metaOwnerOfC cP nm
  if hasUnsafeRecC nm || hasUnsafeRecC c then return false
  let ib? := Compiler.getImplementedBy? eP c
  let okCtorIb := ib?.any fun im => Std3GuardCEmit.isGenCtorIdxImplE eP cP c im
  if c == .anonymous || isExtern eP c || (ib?.isSome && !okCtorIb) then return false
  if okCtorIb then
    if #[c, c.str "_redArg", c.str "_boxed"].any (IR.findEnvDecl eP · |>.isSome) then return false
    visM.modify fun mp => mp.insert mj ((mp[mj]?.getD {}).insert (c.str "_impl")); return true
  match cP.find? c with
  | some (.defnInfo dv) =>
    if (dv.safety == .unsafe && !Std3GuardCEmit.isGenCtorIdxImplTargetE eP cP c &&
        !isSafeKeyedInitDefC cP dv) || dv.value.getUsedConstants.any isBadUnsafePrimC then
      return false
    visM.modify fun mp => mp.insert mj ((mp[mj]?.getD {}).insert c); return true
  | some (.opaqueInfo ov) =>
    if ov.isUnsafe || !isOkUnsafeRecC eP cP c ov.type ov.levelParams then return false
    visM.modify fun mp => mp.insert mj ((mp[mj]?.getD {}).insert c); return true
  | some (.ctorInfo cv) =>
    let some d := IR.findEnvDecl eP nm | return false
    let (isB, uD?) := match nm with
      | .str p "_boxed" => (true, IR.findEnvDecl eP p) | _ => (false, none)
    let sB? := (Compiler.LCNF.getSigCore? eP Compiler.LCNF.impureSigExt d.name).map fun s =>
      s.params.map (·.borrow)
    if !Std3GuardCEmit.verifyCtorIrE cP c isB d uD? none sB? then return false
    visM.modify fun mp => mp.insert mj ((mp[mj]?.getD {}).insert cv.induct); return true
  | some (.inductInfo _) =>
    if (IR.findEnvDecl eP nm).isSome then return false
    visM.modify fun mp => mp.insert mj ((mp[mj]?.getD {}).insert c); return true
  | _ => return false
private partial def chkPureCbC (sp : SearchPath) (eP : Environment)
    (getModIR : Nat → Array IR.Decl) (getModInits : Nat → Array (Name × Name))
    (isAllowedInitMod : Name → Bool) (symM : HashMap String (Name × Name))
    (visM : IO.Ref (HashMap Name (HashSet Name))) (dC : MCData) (fuel : Nat) (fnS : String)
    (vis : HashSet String) (noNonFreshMut : Bool := false) : IO Bool := do
  if #["l_Lean_ScopedEnvExtension_addImportedGlobals___boxed", "l_Lean_NameSet_insert",
      "l_Lean_NameSet_insert___boxed", "l_Array_push", "l_Array_push___boxed",
      "l_Lean_mkStateFromImportedEntries___boxed"].contains fnS || vis.contains fnS then
    return true
  if fuel == 0 || !(← recMetaVisC eP symM visM fnS) then return false
  let (dC', bd) ← match dC.fM[fnS]? with
    | some b => pure (dC, b)
    | none => match lookupSymModC symM fnS with
      | some (cM, _) =>
        let some d2 ← loadVerifiedModC sp eP getModIR getModInits isAllowedInitMod cM | return false
        match d2.fM[fnS]? with | some b => pure (d2, b) | none => return false
      | none => return false
  let some ps := parseFnParamsC bd | return false
  let vis := vis.insert fnS
  let mut st : PureCbStC := { vs := ps.foldl (·.insert ·) {} }
  for l0 in (bd.splitOn "\n").drop 1 do
    let ln := l0.trimAscii.toString; if ln.isEmpty then continue
    match pcbStepCtrlC ln st with
    | none => return false | some (some st') => st := st'
    | some none =>
      let some (st', cbs) := pcbStepStmtC dC' symM ln st noNonFreshMut | return false
      st := st'
      for cb in cbs do if !(← chkPureCbC sp eP getModIR getModInits isAllowedInitMod symM visM dC'
          (fuel - 1) cb vis noNonFreshMut) then return false
  let badBack := st.backTgts.any fun lb => st.lblHadTok.contains lb || st.lblOuterMut.contains lb
  let badStartF := st.startFreed.any fun v => ps.contains v && st.mutOrExclVars.contains v
  return st.fnPend.isNone && !st.expectBrace && st.pendEM.isNone && !badBack && !badStartF &&
    !pcbHasCycC st.lblEdges
private def isSafeAttrLeanPrimC (op : String) : Bool := op.startsWith "lean_" &&
  #["inc", "inc_ref", "inc_n", "inc_ref_n", "dec", "dec_ref", "dec_ref_known", "del_object",
    "is_exclusive", "is_scalar", "mark_persistent", "obj_tag", "obj_tag_nat", "alloc_ctor",
    "ctor_set", "ctor_set_tag", "ctor_release", "ctor_get", "ctor_get_usize", "ctor_get_uint8",
    "ctor_get_uint16", "ctor_get_uint32", "ctor_get_uint64", "ctor_get_float", "ctor_get_float32",
    "ctor_set_usize", "ctor_set_uint8", "ctor_set_uint16", "ctor_set_uint32", "ctor_set_uint64",
    "ctor_set_float", "ctor_set_float32", "alloc_closure", "closure_set", "closure_get", "box",
    "unbox", "box_uint32", "box_uint64", "box_usize", "box_float", "box_float32", "unbox_uint32",
    "unbox_uint64", "unbox_usize", "unbox_float", "unbox_float32", "unsigned_to_nat",
    "uint64_to_nat", "cstr_to_nat", "mk_string_unchecked", "obj_once", "uint8_once", "uint16_once",
    "uint32_once", "uint64_once", "usize_once", "float_once", "float32_once", "apply_1", "apply_2",
    "apply_3", "apply_4", "apply_5", "apply_6", "apply_7", "apply_8", "apply_9", "apply_10",
    "apply_11", "apply_12", "apply_13", "apply_14", "apply_15", "apply_16", "apply_m", "nat_add",
    "nat_sub", "nat_mul", "nat_div", "nat_mod", "nat_pow", "nat_gcd", "nat_log2", "nat_shiftl",
    "nat_shiftr", "nat_lor", "nat_land", "nat_lxor", "nat_dec_eq", "nat_dec_le", "nat_dec_lt",
    "nat_to_int", "usize_add", "usize_sub", "usize_mul", "usize_div", "usize_mod", "usize_land",
    "usize_lor", "usize_xor", "usize_shift_left", "usize_shift_right", "usize_dec_eq",
    "usize_dec_lt", "usize_dec_le", "usize_of_nat", "usize_to_nat", "usize_mix_hash",
    "uint8_of_nat", "uint8_to_nat", "uint8_add", "uint8_sub", "uint8_dec_eq", "uint8_dec_lt",
    "uint8_dec_le", "uint8_land", "uint8_lor", "uint8_xor", "uint16_of_nat", "uint16_to_nat",
    "uint16_dec_eq", "uint16_dec_lt", "uint16_dec_le", "uint32_of_nat", "uint32_of_nat_mk",
    "uint32_to_nat", "uint32_add", "uint32_sub", "uint32_dec_eq", "uint32_dec_lt", "uint32_dec_le",
    "uint32_land", "uint32_lor", "uint32_xor", "uint32_shift_left", "uint32_shift_right",
    "uint64_of_nat", "uint64_of_nat_mk", "uint64_to_nat", "uint64_to_usize", "uint64_add",
    "uint64_sub", "uint64_mul", "uint64_dec_eq", "uint64_dec_lt", "uint64_dec_le", "uint64_land",
    "uint64_lor", "uint64_xor", "uint64_shift_left", "uint64_shift_right", "uint64_mix_hash",
    "float_of_nat", "float32_of_nat", "array_get_size", "array_size", "array_fget",
    "array_fget_borrowed", "array_get", "array_get_borrowed", "array_uget", "array_uget_borrowed",
    "array_fset", "array_set", "array_uset", "array_push", "array_pop", "array_mk",
    "array_to_list", "array_propagate_mark", "mk_array", "mk_empty_byte_array",
    "mk_empty_array_with_capacity", "byte_array_get", "byte_array_size", "byte_array_push",
    "byte_array_mk", "string_append", "string_dec_eq", "string_dec_lt", "string_hash",
    "string_length", "string_utf8_byte_size", "string_utf8_get", "string_utf8_get_fast",
    "string_utf8_next", "string_utf8_next_fast", "string_utf8_prev", "string_utf8_at_end",
    "string_utf8_extract", "string_push", "string_data", "string_mk", "name_eq", "name_hash_ptr",
    "expr_eqv", "expr_equal", "expr_hash", "expr_has_loose_bvar", "expr_consume_type_annotations",
    "expr_instantiate1", "expr_instantiate", "expr_instantiate_rev", "expr_abstract",
    "expr_abstract_range", "expr_lift_loose_bvars", "expr_lower_loose_bvars", "find_expr",
    "replace_expr", "local_ctx_find", "infer_type", "whnf", "kernel_whnf", "kernel_is_def_eq",
    "kernel_check", "st_mk_ref", "st_ref_get", "st_ref_set", "st_ref_put", "st_ref_take",
    "st_ref_reset", "st_ref_swap", "st_ref_ptr_eq", "io_result_is_ok", "io_result_is_error",
    "io_result_get_value", "io_result_mk_ok", "io_result_mk_error", "mk_io_user_error",
    "internal_panic_unreachable"].contains (op.drop 5).toString
private def isPureDataLeanModC (m : Name) : Bool := let s := m.toString
  s.startsWith "Lean.Data.Name" || s.startsWith "Lean.Data.Persistent" ||
  s.startsWith "Lean.Data.Json" || (s.startsWith "Lean.Data." &&
    #["Options", "Format", "Position", "LBool", "KVMap", "Trie", "HashMap", "HashSet", "RBMap",
      "RBTree", "SMap", "OpenDecl"].contains (s.drop 10).toString) ||
  (s.startsWith "Lean." && #["Expr", "Level", "Syntax", "Message", "Exception", "Declaration",
    "LocalContext", "MetavarContext", "Modifiers", "PrivateName"].contains (s.drop 5).toString)
private def isExactAllowLeanModC (m : Name) : Bool :=
  let s := m.toString; s.startsWith "Lean." && #["Attributes", "ScopedEnvExtension", "Environment",
    "MonadEnv", "ResolveName", "ReservedNameAction", "CoreM", "Log", "Elab.InfoTree.Main",
    "Meta.Basic", "Meta.WHNF", "Meta.InferType", "Util.Recognizers", "ReducibilityAttrs",
    "Structure", "ProjFns"].contains (s.drop 5).toString
private def isExplicitSafeLeanDeclC (mj uOwn : Name) : Bool :=
  let (s, hasP) := (uOwn.toString, fun (p : String) (xs : Array String) =>
    uOwn.toString.startsWith p && xs.contains (uOwn.toString.drop p.length).toString)
  if mj == `Lean.Environment then s.startsWith "Lean.ConstantInfo." || s == "Lean.isPrivateName" ||
    hasP "Lean.Environment." #["contains", "find?", "getModuleIdxFor?", "header", "isProjectionFn",
      "setExporting", "setRecordingDeps", "mainModule", "imports", "allImportedModuleNames",
      "isModule"]
  else if mj == `Lean.Attributes then
    #[`Lean.instBEqAttributeKind.beq, `Lean.AttributeKind.beq].contains uOwn
  else if mj == `Lean.ScopedEnvExtension then false
  else if #[`Lean.CoreM, `Lean.MonadEnv, `Lean.ResolveName, `Lean.ReservedNameAction,
      `Lean.Elab.InfoTree.Main, `Lean.Log].contains mj then
    hasP "Lean." #["Elab.realizeGlobalConstNoOverloadWithInfo", "realizeGlobalConstNoOverload",
      "throwError", "throwErrorAt", "throwUnknownConstant", "throwUnknownConstantAt",
      "throwUnknownIdentifierAt", "replaceRef", "getEnv", "modifyEnv", "getRef", "getOptions",
      "getCurrNamespace", "getOpenDecls", "withRef", "withOptions", "Core.checkSystem",
      "logWarning", "logWarningAt", "logInfo", "logInfoAt", "logError", "logErrorAt",
      "Exception.isRuntime"]
  else if #[`Lean.Meta.Basic, `Lean.Meta.WHNF, `Lean.Meta.InferType].contains mj then
    hasP "Lean.Meta." #["Config.toKey", "forallTelescopeReducingAuxAux",
      "forallTelescopeReducingImp", "withLocalDeclImp", "forallTelescope",
      "forallTelescopeReducing", "withLocalDecl", "isProp", "whnfR", "whnf", "inferType"]
  else if mj == `Lean.Util.Recognizers then hasP "Lean.Expr."
    #["isEq", "eq?", "iff?", "not?", "and?", "arrow?", "app1?", "app2?", "app3?", "app4?", "nat?"]
  else if mj == `Lean.ReducibilityAttrs then
    #[`Lean.getReducibilityStatusCore, `Lean.instBEqReducibilityStatus.beq].contains uOwn
  else (mj == `Lean.Structure && uOwn == `Lean.getStructureInfo?) ||
    (mj == `Lean.ProjFns && uOwn == `Lean.Environment.isProjectionFn)
private def isSafeAttrStdModC (m : Name) : Bool := let s := m.toString
  if m.getRoot == `Init then s.startsWith "Init.Data." || s.startsWith "Init.Control." ||
    s.startsWith "Init.Grind." || (s.startsWith "Init." && #["Prelude", "Core", "GetElem",
      "Classical", "Coe", "SizeOf", "WF", "Meta", "Meta.Defs"].contains (s.drop 5).toString)
  else if m.getRoot == `Std then m == `Std || s.startsWith "Std.Data." ||
    s.startsWith "Std.Classes." || s.startsWith "Std.Internal.List."
  else m.getRoot == `Lean && (isPureDataLeanModC m || isExactAllowLeanModC m)
private def isSafeLeanZeroArgC (uOwn : Name) : Bool := let s := uOwn.toString
  s.startsWith "Lean." && #["Options.empty", "instInhabitedExpr", "unknownIdentifierMessageTag",
    "NameSet.empty", "NameMap.empty", "Level.zero", "MessageData.nil", "Syntax.missing",
    "SourceInfo.none", "PersistentHashMap.mkEmptyEntriesArray"].contains (s.drop 5).toString
private def nameAfterLastAtG (n : Name) : Name := (go n []).getD n where
  go : Name → List (Sum String Nat) → Option Name
    | .str _ "_at_", acc => some (acc.foldl (init := .anonymous) fun r seg =>
        match seg with | .inl s => .str r s | .inr k => .num r k)
    | .str p s, acc => go p (.inl s :: acc) | .num p k, acc => go p (.inr k :: acc) | _, _ => none
private def irOwnerOfG (cP : Kernel.Environment) : Name → Name
  | n@(.str p _) | n@(.num p _) => if (cP.find? n).isSome then n else irOwnerOfG cP p | n => n
private def stripAuxSuffixG : Name → Name
  | .str p "_boxed" | .str p "_redArg" => stripAuxSuffixG p | n => n
private def isBadAttrStdTypeConstC (d : Name) : Bool := #[`IO, `BaseIO, `Task, `ShareCommon,
    `Lake].contains d.getRoot || d == `System.FilePath || d == `Lean.Dynlib || #["Std.Internal.UV.",
    "Std.Net.", "Std.Sync.", "Std.Http.", "Std.Async.", "Std.Time.", "Lean.Compiler.",
    "Lean.Server.", "Lean.Widget.", "Lean.Elab.Frontend", "Lean.Elab.Command"].any
    (d.toString.startsWith ·)
private def isSpec4OverrideC (eP : Environment) (own : Name) : Bool := match own with
  | .str b "_override" =>
    let mOf d := (eP.getModuleIdxFor? d).bind (eP.header.moduleNames[·.toNat]?)
    let m? := mOf b; m? == mOf own &&
    ((m? == some `Lean.Expr && (#[`bvar, `fvar, `mvar, `sort, `const, `app, `lam, `forallE, `letE,
        `lit, `mdata, `proj].map (`Lean.Expr ++ ·)).contains b) ||
      (m? == some `Lean.Level && (#[`zero, `succ, `max, `imax, `param, `mvar].map
        (`Lean.Level ++ ·)).contains b) ||
      (m? == some `Init.Prelude && #[`Lean.Name.str, `Lean.Name.num].contains b))
  | _ => false
private def isSafeAttrStdDeclC (eP : Environment) (cP : Kernel.Environment) (mj : Name)
    (d : IR.Decl) : Bool :=
  let (nm, base) := (d.name, nameAfterLastAtG d.name)
  let own0 := if (cP.find? nm).isSome then nm else irOwnerOfG cP base
  let own := if own0 == Name.anonymous then stripAuxSuffixG base else own0
  let (uNm, uOwn) := (privateToUserName nm, privateToUserName own)
  let badRoot (n : Name) := #[`IO, `BaseIO, `EIO, `ST, `Task, `System, `Lake,
    `ShareCommon].contains n.getRoot
  if badRoot nm || badRoot own || badRoot uNm || badRoot uOwn ||
      (mj.getRoot == `Lean && d.params.isEmpty && !isSafeLeanZeroArgC uOwn) then false else
    let hasBadSub (s : String) := #["dbgTrace", "dbgSleep", "dbgStackTrace", "profileit",
        "loadDynlib", "loadPlugin", "writeModule", "readModule", "importModules", "runFrontend",
        "addDecl", "addAndCompile", "compileDecl", "evalConst", "evalExpr", "evalDecl",
        "enableInitializers", "setImplementedBy", "setExtern", "unsafe", "Unsafe", "initFn",
        "panic"].any (fun k => (s.splitOn k).length > 1)
    let badName := #["sorryAx", "Lean.ofReduceBool", "Lean.trustCompiler", "ptrAddrUnsafe",
        "withPtrAddr", "withPtrEq", "withPtrEqDecEq", "timeit", "allocprof", "withIsExclusive",
        "Lean.Order.fix"].contains own.toString ||
      hasBadSub nm.toString || hasBadSub own.toString || hasBadSub uOwn.toString
    if badName then false else if isExactAllowLeanModC mj then isExplicitSafeLeanDeclC mj uOwn
    else match cP.find? own with
      | none => #[(`Lean.Expr, `Lean.Expr.getAppArgsAux)].contains (mj, uOwn)
      | some ci => let okAx := #[``propext, ``Classical.choice, ``Quot.sound].contains own
        if (ci.isUnsafe && !isSpec4OverrideC eP own) || (ci.isAxiom && !okAx &&
            (getOriginalConstKind? eP own).all (fun k => k != .defn && k != .thm && k != .opaque))
          then false else !ci.type.foldConsts false (fun d b => b || isBadAttrStdTypeConstC d)
private def buildStdIrSymsC (eP : Environment) (getModIR : Nat → Array IR.Decl)
    (srE : HashSet Name) : HashSet String × HashMap String UInt64 :=
  let st : HashSet String := Id.run do
    let (cP, ms) := (eP.checked.get, eP.header.moduleNames); let mut st : HashSet String := {}
    for j in [:ms.size] do
      if srE.contains ms[j]! && isSafeAttrStdModC ms[j]! then for d in getModIR j do
        if isSafeAttrStdDeclC eP cP ms[j]! d then st := st.insert (cSymOf eP d.name)
    return st
  (st, buildStdApMaskC eP getModIR srE isSafeAttrStdModC st)
private def isSafeAttrStdGlobC (g : String) : Bool := g.startsWith "l_Lean_" && #["Options_empty",
  "instInhabitedExpr", "unknownIdentifierMessageTag", "NameSet_empty",
  "ShareCommon_objectFactory", "Level_zero"].contains (g.drop 7).toString
private def isAttrLocalOrKwC (tk : String) : Bool := tk.startsWith "v_" || tk.startsWith "_tmp_" ||
  #["if", "else", "switch", "case", "default", "goto", "return", "break", "sizeof", "void",
    "double", "float", "uint8_t", "uint16_t", "uint32_t", "uint64_t", "size_t", "lean_object",
    "_start", "_args", "_aargs"].contains tk
private def envExtKindC (eP : Environment) (nm : Name) : UInt8 := if !isMarkedMeta eP nm then 0
  else match eP.checked.get.find? nm with
  | some ci => match ci.type.getAppFn.constName? with
    | some `Lean.EnvExtension => 1
    | some `Lean.PersistentEnvExtension | some `Lean.SimplePersistentEnvExtension => 2
    | some `Lean.ScopedEnvExtension | some `Lean.SimpleScopedEnvExtension => 3 | _ => 0
  | none => 0
private def splitCallArgsC (ts : Array String) : Option (Array (Array String)) := Id.run do
  if ts.size < 6 || ts[1]? != some "=" || ts[3]? != some "(" || ts[ts.size - 2]? != some ")" ||
      ts[ts.size - 1]? != some ";" then return none
  let mut (depth, cur, out) : Nat × Array String × Array (Array String) := (0, #[], #[])
  for k in [4 : ts.size - 2] do
    let tk := ts[k]!
    if tk == "(" then depth := depth + 1; cur := cur.push tk
    else if tk == ")" then
      if depth == 0 then return none else depth := depth - 1; cur := cur.push tk
    else if tk == "," && depth == 0 then out := out.push cur; cur := #[]
    else cur := cur.push tk
  if depth != 0 then return none
  return some (if !cur.isEmpty || !out.isEmpty then out.push cur else out)
private def nthCallArgC (ts : Array String) (idx : Nat) : Option String := (splitCallArgsC ts).bind
  fun args => args[idx]?.bind fun a => if a.size == 1 && isCId a[0]! then some a[0]! else none
/-- Exact `(extArgIdx, requiredKind)` (`1=EnvExt, 2=PersExt, 3=ScopedExt`) for EVERY allowed
`*EnvExtension*` op in attribute callbacks (`[R8-P0-4]`, `[R313-P0-6]`). -/
private def gatedEnvExtOpInfoC (s : String) : Option (Nat × UInt8) :=
  let mP (p : String) (xs : Array (String × Nat × UInt8)) :=
    xs.findSome? fun (k, v) => if p ++ k == s then some v else none
  mP "l___private_Lean_Environment_0__Lean_EnvExtension_"
    #[("modifyStateCore", (1, 1)), ("modifyStateCore___redArg", (0, 1)),
      ("panicUnloggedWrite", (1, 1)), ("panicUnloggedWrite___redArg", (0, 1)),
      ("getState", (2, 1)), ("getStateUnsafe___redArg", (1, 1)), ("getStateUnsafe", (2, 1))] <|>
  mP "l_Lean_" #[("EnvExtension_setState___redArg", (0, 1)), ("EnvExtension_setState", (1, 1)),
    ("PersistentEnvExtension_addEntry___redArg", (0, 2)),
    ("PersistentEnvExtension_addEntry", (3, 2)),
    ("PersistentEnvExtension_getState___redArg", (1, 2)),
    ("PersistentEnvExtension_getState", (4, 2)),
    ("SimplePersistentEnvExtension_addEntry___redArg", (0, 2)),
    ("SimplePersistentEnvExtension_addEntry", (2, 2)),
    ("SimplePersistentEnvExtension_getState___redArg", (1, 2)),
    ("SimplePersistentEnvExtension_getState", (3, 2)),
    ("ScopedEnvExtension_addEntry___redArg", (0, 3)), ("ScopedEnvExtension_addEntry", (3, 3)),
    ("ScopedEnvExtension_addCore___redArg", (1, 3)), ("ScopedEnvExtension_addCore", (4, 3)),
    ("ScopedEnvExtension_getState___redArg", (1, 3)), ("ScopedEnvExtension_getState", (4, 3)),
    ("SimpleScopedEnvExtension_getState___redArg", (1, 3)),
    ("SimpleScopedEnvExtension_getState", (3, 3))]
private partial def fnRetExtKindC (dC : MCData) (fnSym : String) (fuel : Nat) : UInt8 := Id.run do
  let some bd := dC.fM[fnSym]? | return 0
  let some ps := parseFnParamsC bd | return 0
  let mut (bad, cnt, tokLs) : HashSet String × HashMap String Nat × Array (Array String) :=
    ({}, {}, #[])
  for p in ps do bad := bad.insert p; cnt := cnt.insert p 1
  for ln0 in (bd.splitOn "\n").drop 1 do
    let ln := ln0.trimAscii.toString
    if isDeclLineC ln || (parseRcLineC ln).isSome || ln.isEmpty || ln == "_start:" || ln == "{" ||
        ln == "}" then continue
    if ln == "else" || ln.endsWith ":" then return 0
    let ts := stripConstCast dC (tokC ln)
    if ts[0]? == some "(" || (ts.filter (· == ";")).size > 1 || ts.any (fun t =>
        #["{", "}", "if", "else", "goto", "switch", "while", "for", "?", ":", "lean_ctor_release",
          "lean_del_object"].contains t) then return 0
    for k in [:ts.size] do if ts[k]! == "=" then
      let (prev, nxt) := (if k > 0 then ts[k - 1]! else "",
        if k + 1 < ts.size then ts[k + 1]! else "")
      if prev != "=" && prev != "!" && prev != "<" && prev != ">" && nxt != "=" then
        if k != 1 || !isCId prev then return 0
        let n := cnt[prev]?.getD 0 + 1
        cnt := cnt.insert prev n; if n > 1 then bad := bad.insert prev
    tokLs := tokLs.push ts
  let mut (regKd, fresh, alias, retKd?) : HashMap String UInt8 × HashSet String ×
      HashMap String (HashSet String) × Option UInt8 := ({}, {}, {}, none)
  let grpOf (al : HashMap String (HashSet String)) (x : String) : HashSet String :=
    (al[x]?.getD {}).insert x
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
      let isSetOp := ts.any fun t => t.startsWith "lean_ctor_set" || t == "lean_closure_set"
      if isSetOp && (ts.size < 6 || ts[1]! != "(" || !fresh.contains ts[2]! || regKd.contains ts[2]!
          || (grpOf alias ts[2]!).any regKd.contains ||
          !(ts[0]!.startsWith "lean_ctor_set" || ts[0]! == "lean_closure_set")) then return 0
      let mut inCall := false
      for k in [:ts.size] do
        let t := ts[k]!
        if t == "(" then inCall := true
        else if inCall && t.startsWith "v_" && (!isSetOp || k > 2) then for a in grpOf alias t do
          regKd := regKd.erase a; fresh := fresh.erase a; bad := bad.insert a
      if ts.size >= 6 && ts[0]!.startsWith "v_" && ts[1]! == "=" && ts[3]! == "(" &&
          ts[ts.size - 2]! == ")" && ts[ts.size - 1]! == ";" then
        let (v, op) := (ts[0]!, ts[2]!)
        if (op == "lean_alloc_ctor" || op == "lean_alloc_closure") && !bad.contains v then
          fresh := fresh.insert v
        let k : UInt8 :=
          if #["l_Lean_registerEnvExtension___redArg", "l_Lean_registerEnvExtension"].contains op
            then 1
          else if #["l_Lean_registerSimplePersistentEnvExtension___redArg",
              "l_Lean_registerSimplePersistentEnvExtension",
              "l_Lean_registerPersistentEnvExtension___redArg",
              "l_Lean_registerPersistentEnvExtension"].contains op then 2
          else if #["l_Lean_registerSimpleScopedEnvExtension___redArg",
              "l_Lean_registerSimpleScopedEnvExtension",
              "l_Lean_registerScopedEnvExtension___redArg",
              "l_Lean_registerScopedEnvExtension"].contains op then 3
          else if fuel > 0 && dC.fM.contains op then fnRetExtKindC dC op (fuel - 1) else 0
        if k != 0 && !bad.contains v then regKd := regKd.insert v k else bad := bad.insert v
      else if ts.size >= 3 && ts[0]!.startsWith "v_" && ts[1]! == "=" then bad := bad.insert ts[0]!
  return retKd?.getD 0
private def verifiedExtInitKindC (dC : MCData) (lit : String) : UInt8 :=
  (dC.iValFn[lit]?).elim 0 (fnRetExtKindC dC · 8)
private def envParamKindC (t0 : Expr) : UInt8 := match t0.consumeMData with
  | .forallE .. => 0
  | e1 =>
    let (fn, as) := (e1.getAppFn.consumeMData.constName?, e1.getAppArgs)
    let hasE (x : Expr) := x.getUsedConstants.any fun u => #[`Lean.Environment,
      `Lean.Kernel.Environment, `Lean.VisibilityMap, `Lean.Core.State].contains u
    if fn == some `ST.Ref || fn == some `IO.Ref || fn == some `Lean.Core.Context then 7
    else if fn == some `Lean.Core.State then 4
    else if fn.any fun u => #[`Lean.Environment, `Lean.Kernel.Environment,
        `Lean.VisibilityMap].contains u then 5
    else if fn == some ``Prod && as.size == 2 then match hasE as[0]!, hasE as[1]! with
      | true, false => 16 | false, true => 17 | true, true => 6 | false, false => 0
    else if hasE e1 then 6 else 0
private def seedEnvParamsC (eP : Environment) (symM : HashMap String (Name × Name))
    (fnS : String) (nPs : Nat) : Array (Nat × UInt8) := Id.run do
  let some (_, nm0) := lookupSymModC symM fnS | return #[]
  let nm := match nm0 with | .str p "_boxed" => p | u => u
  let rec doms : Expr → Array Expr → Array Expr
    | .forallE _ d b _, acc => doms b (acc.push d) | _, acc => acc
  let ts : Array Expr := match Compiler.LCNF.getDeclCore? eP Compiler.LCNF.baseExt nm with
    | some d => if d.params.size == nPs then d.params.map (·.type) else #[]
    | none => (eP.checked.get.find? nm).elim #[] fun ci => doms ci.type #[]
  if ts.size != nPs then return #[]
  return (Array.range nPs).foldl (init := #[]) fun acc i =>
    let k := envParamKindC ts[i]!; if k > 0 then acc.push (i, k) else acc
private partial def chkAttrCbC (sp : SearchPath) (eP : Environment)
    (getModIR : Nat → Array IR.Decl) (getModInits : Nat → Array (Name × Name))
    (isAllowedInitMod : Name → Bool) (symM : HashMap String (Name × Name))
    (stdIrSyms : HashSet String × HashMap String UInt64)
    (visM : IO.Ref (HashMap Name (HashSet Name)))
    (cycRef : IO.Ref (HashSet (String × Array (Nat × UInt8)))) (dC : MCData)
    (fuel : Nat) (fnS : String)
    (vis : HashMap (String × Array (Nat × UInt8)) (UInt8 × UInt64 × Bool))
    (goodParams : Array (Nat × UInt8) := #[]) : IO (Option (UInt8 × UInt64)) := do
  let visKey := (fnS, goodParams)
  let (curA, curOM) : UInt8 × UInt64 ← match vis[visKey]? with
    | some (a, om, true) => cycRef.modify (·.insert visKey); return some (a, om)
    | some (a, om, false) => pure (a, om) | none => pure (0, 0)
  if fuel == 0 || !(← recMetaVisC eP symM visM fnS) then return none
  let (dC', bd) ← match dC.fM[fnS]? with
    | some b => pure (dC, b)
    | none => match lookupSymModC symM fnS with
      | some (cM, _) =>
        let some d2 ← loadVerifiedModC sp eP getModIR getModInits isAllowedInitMod cM | return none
        match d2.fM[fnS]? with | some b => pure (d2, b) | none => return none
      | none => return none
  let some fnPs := parseFnParamsC bd | return none
  let vis := vis.insert visKey (curA, curOM, true)
  let isStdEnvGet (fn : String) : Bool := fn.startsWith "l_Lean_getEnv" ||
    (fn.splitOn "_getEnv").length > 1 || fn == "l_get" || fn.startsWith "l_get___" ||
    #["l_Lean_Core_instMonadEnv", "l_ST_Prim_Ref_get", "l_ST_Prim_Ref_take", "l_ST_Prim_Ref_swap",
      "l_IO_Ref_get", "l_IO_Ref_take", "l_IO_Ref_swap", "l_StateRefT_x27_get", "l_getThe",
      "l_StateRefT_x27_modifyGet", "l_StateT_get", "l_StateT_modifyGet", "l_MonadState",
      "l_Lean_Core_State_env"].any (fn.startsWith ·)
  let stdModClosK (op : String) : Option UInt8 := if #["l_Lean_modifyEnv", "l_Lean_modifyGetEnv",
      "l_Lean_Core_instMonadEnv", "l_Lean_MonadEnv_"].any (op.startsWith ·) then some 5
    else if op == "l_modify" || op.startsWith "l_modify___" || #["l_ST_Prim_Ref_modify",
      "l_IO_Ref_modify", "l_StateRefT_x27_modify", "l_StateT_modify", "l_MonadState"].any
      (op.startsWith ·) then some 4 else none
  let chkFn (tDC : MCData) (fn : String) (gPs : Array (Nat × UInt8) := #[]) :=
    if tDC.fM.contains fn || (lookupSymModC symM fn).isSome then
      chkAttrCbC sp eP getModIR getModInits isAllowedInitMod symM stdIrSyms visM cycRef tDC
        (fuel - 1) fn vis gPs
    else pure (if stdIrSyms.1.contains fn then some (if isStdEnvGet fn then 6 else 0, 0) else none)
  let allLines := ((bd.splitOn "\n").drop 1).map fun l =>
    stripConstCast dC' (tokC l.trimAscii.toString)
  let mut (badAssign, goodExt, assignCnt) : HashSet String × HashMap String UInt8 ×
    HashMap String Nat := ({}, {}, {})
  let mut (extSrcs, copySrcs, projSrcs, storeSrcs) : Array (String × String) ×
    Array (String × String) × Array (String × String × Nat) × Array (String × String × Nat) :=
    (#[], #[], #[], #[])
  let mut (stTakeVars, envVars, wrapEnvVars, mkRefs, ctxRefVars, knownClos) : HashSet String ×
    HashSet String × HashSet String × HashSet String × HashSet String × HashSet String :=
    ({}, {}, {}, {}, {}, {})
  let mut (wrapIdx, callSrcs, setTargets, applySites, closNf, localClos, stTakeSrc) :
    HashMap String (HashSet Nat) × Array (String × String × Array (Array String)) × Array String ×
    Array (String × Array (Array String)) × HashMap String (Nat × Nat) × HashMap String String ×
    HashMap String String := ({}, #[], #[], #[], {}, {}, {})
  let seeded := seedEnvParamsC eP symM fnS fnPs.size
  for idx in [:fnPs.size] do
    let p := fnPs[idx]!; assignCnt := assignCnt.insert p 1; badAssign := badAssign.insert p
    match goodParams.find? (·.1 == idx) <|> seeded.find? (·.1 == idx) with
    | some (_, 4) => stTakeVars := stTakeVars.insert p | some (_, 5) => envVars := envVars.insert p
    | some (_, 6) => wrapEnvVars := wrapEnvVars.insert p
    | some (_, 7) => ctxRefVars := ctxRefVars.insert p
    | some (_, 8) => knownClos := knownClos.insert p
    | some (_, 9) => envVars := envVars.insert p; wrapEnvVars := wrapEnvVars.insert p
    | some (_, k) =>
      if k >= 16 then wrapIdx := wrapIdx.insert p ((wrapIdx[p]?.getD {}).insert (k.toNat - 16))
      else goodExt := goodExt.insert p k; badAssign := badAssign.erase p
    | none => pure ()
  for ts in allLines do
    if ts[0]? == some "(" then return none
    if ts.size >= 10 && ts[1]? == some "=" && ts[2]? == some "lean_alloc_ctor" &&
        (ts[6]?.bind String.toNat?).any (· >= 13) then return none
    if ts.size >= 6 && ts[0]!.startsWith "lean_ctor_set" && ts[1]? == some "(" && isCId ts[2]! then
      setTargets := setTargets.push ts[2]!
    if ts.size >= 6 && isCId ts[0]! && ts[1]? == some "=" && ts[3]? == some "(" then
      if let some args := splitCallArgsC ts then
        let (v, op) := (ts[0]!, ts[2]!); callSrcs := callSrcs.push (v, op, args)
        if op.startsWith "lean_apply_" && args.size >= 2 && args[0]!.size == 1 then
          applySites := applySites.push (args[0]![0]!, args.extract 1 args.size)
        let addArr (ps : Array (Array String)) (isSt : Bool) := ps.foldl (init := (projSrcs,
          storeSrcs)) fun (pr, st) a => match a with
          | #[w] => if isCId w then if isSt then (pr, st.push (v, w, 999999))
            else (pr.push (v, w, 999999), st) else (pr, st) | _ => (pr, st)
        if op == "lean_array_get" then (projSrcs, storeSrcs) := addArr (args.extract 0 2) false
        else if #["lean_array_fget", "lean_array_fget_borrowed", "lean_array_uget",
            "lean_array_uget_borrowed", "lean_array_get_borrowed"].contains op then
          (projSrcs, storeSrcs) := addArr (args.extract 0 1) false
        else if #["lean_array_push", "lean_array_set", "lean_array_uset", "lean_array_fset",
            "lean_mk_array"].contains op || op.startsWith "l_Array_mkArray" then
          (projSrcs, storeSrcs) := addArr args true
    match ts with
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
      knownClos := knownClos.insert clV; localClos := localClos.insert clV clV
      if let (some ar, some nf) := (arS.toNat?, nfS.toNat?) then
        closNf := closNf.insert clV (ar, nf)
    | #["lean_ctor_set", "(", c, ",", iS, ",", val, ")", ";"]
    | #["lean_closure_set", "(", c, ",", iS, ",", val, ")", ";"] =>
      if isCId c && isCId val then if let some fi := iS.toNat? then
        storeSrcs := storeSrcs.push (c, val, fi)
    | _ => pure ()
    for k in [:ts.size] do
      if ts[k]! == "=" then
        let prev := if k > 0 then ts[k - 1]! else ""
        let nxt := if k + 1 < ts.size then ts[k + 1]! else ""
        if prev != "=" && prev != "!" && prev != "<" && prev != ">" && nxt != "=" then
          if k >= 1 && isCId prev then
            let n := assignCnt[prev]?.getD 0 + 1; assignCnt := assignCnt.insert prev n
            if n > 1 || k != 1 then badAssign := badAssign.insert prev
          if k != 1 then
            let okTyped := (k == 3 && ts.size == 9 && ts[0]! == "lean_object" &&
                ts[1]! == "*" && ts[2]!.startsWith "v_" && ts[4]! == "_args" &&
                ts[5]! == "[" && ts[6]!.toNat?.isSome && ts[7]! == "]" && ts[8]! == ";") ||
              (k == 5 && ts.size >= 8 && ts[0]! == "lean_object" && ts[1]! == "*" &&
                ts[2]! == "_aargs" && ts[3]! == "[" && ts[4]! == "]") ||
              (k == 3 && ts[0]! == "lean_object" && ts[1]! == "*" && ts[2]!.startsWith "_tmp_") ||
              (k == 2 && isScalarCTyC ts[0]! && ts[1]!.startsWith "_tmp_")
            if !okTyped then return none
          else match ts with
          | #[v, "=", g, ";"] =>
            if isCId g && !isAttrLocalOrKwC g then extSrcs := extSrcs.push (v, g)
            else if g.startsWith "v_" then copySrcs := copySrcs.push (v, g)
            else badAssign := badAssign.insert v
          | #[v, "=", "lean_ctor_get", "(", w, ",", iS, ")", ";"] =>
            if isCId w then if let some fi := iS.toNat? then projSrcs := projSrcs.push (v, w, fi)
            else badAssign := badAssign.insert v
          | _ => badAssign := badAssign.insert prev
  for (v, g) in extSrcs do if !badAssign.contains v then
    let kd ← if dC'.iVals.contains g then
        let k0 := (lookupSymModC symM g).elim (0 : UInt8) fun (_, nm) => envExtKindC eP nm
        pure (if k0 > 0 && verifiedExtInitKindC dC' g == k0 then k0 else 0)
      else match lookupSymModC symM g with
        | some (cM, nm) =>
          let k0 := envExtKindC eP nm
          if k0 == 0 then pure 0 else
            let d2? ← loadVerifiedModC sp eP getModIR getModInits isAllowedInitMod cM
            pure (d2?.elim 0 fun d2 =>
              if d2.iVals.contains g && verifiedExtInitKindC d2 g == k0 then k0 else 0)
        | none => pure 0
    if kd > 0 then goodExt := goodExt.insert v kd
  let isPureEnvReadOp (op : String) : Bool :=
    let hK p (xs : Array String) := op.startsWith p && xs.contains (op.drop p.length).toString
    hK "lean_" #["ctor_get", "is_exclusive", "is_scalar", "obj_tag", "array_get_size", "array_size",
      "st_ref_set", "st_ref_put", "alloc_ctor", "alloc_closure"] ||
    (op.startsWith "l_Lean_Environment_" && #["find_x3f", "contains", "getModuleIdxFor_x3f",
      "header", "isProjectionFn", "mainModule", "imports", "allImportedModuleNames", "isModule"].any
      ((op.drop 19).toString.startsWith ·)) || #["l_Lean_getStructureInfo_x3f",
      "l_Lean_instantiateMVarsCore", "l_Lean_getReducibilityStatusCore",
      "l___private_Lean_Environment_0__Lean_EnvExtension_getState"].any (op.startsWith ·) ||
    (op.startsWith "l_Lean_" && (op.splitOn "_getState").length > 1)
  let isUserFn (op : String) : Bool := dC'.fM.contains op || (lookupSymModC symM op).isSome
  let cpS (s : HashSet String) (v w : String) := if s.contains w then s.insert v else s
  let mut (retCalls, stdHoTaint, doneOnce, converged) :
      HashMap String UInt8 × HashMap String UInt8 × Bool × Bool := ({}, {}, false, false)
  let fnCa ← IO.mkRef ({} : HashMap (String × Array (Nat × UInt8)) (UInt8 × UInt64))
  let chkFnC (tDC : MCData) (fn : String) (gPs : Array (Nat × UInt8) := #[]) :
      IO (Option (UInt8 × UInt64)) := do
    if let some r := (← fnCa.get)[(fn, gPs)]? then return some r
    let some r ← chkFn tDC fn gPs | return none
    fnCa.modify (·.insert (fn, gPs) r); return some r
  for _ in [:16] do
    for _ in [:8] do
      for (v, rk) in retCalls do
        if rk == 5 then envVars := envVars.insert v
        else if rk >= 4 && rk != 7 && rk != 8 then wrapEnvVars := wrapEnvVars.insert v
      for (v, w) in copySrcs do
        stTakeVars := cpS stTakeVars v w; envVars := cpS envVars v w
        wrapEnvVars := cpS wrapEnvVars v w; mkRefs := cpS mkRefs v w
        ctxRefVars := cpS ctxRefVars v w; knownClos := cpS knownClos v w
        if let some sr := stTakeSrc[w]? then stTakeSrc := stTakeSrc.insert v sr
        if let some lc := localClos[w]? then localClos := localClos.insert v lc
        if let some fs := wrapIdx[w]? then
          wrapIdx := wrapIdx.insert v (fs.fold (·.insert ·) (wrapIdx[v]?.getD {}))
        if !badAssign.contains v && !badAssign.contains w then
          if let some kd := goodExt[w]? then goodExt := goodExt.insert v kd
      for (v, w, fIdx) in projSrcs do
        if fIdx == 0 && stTakeVars.contains w then envVars := envVars.insert v
        if ctxRefVars.contains v then ctxRefVars := ctxRefVars.insert w
        if wrapEnvVars.contains v && ctxRefVars.contains v then wrapEnvVars := wrapEnvVars.insert w
        if wrapEnvVars.contains w || (wrapIdx[w]?.getD {}).contains fIdx then
          envVars := envVars.insert v; wrapEnvVars := wrapEnvVars.insert v
        if !badAssign.contains v && !badAssign.contains w then match goodExt[w]?, fIdx with
          | some 3, 1 => goodExt := goodExt.insert v 2 | some 2, 0 => goodExt := goodExt.insert v 1
          | _, _ => pure ()
      for (c, val, fi) in storeSrcs do
        if ctxRefVars.contains val then ctxRefVars := ctxRefVars.insert c
        if wrapEnvVars.contains c && ctxRefVars.contains val then
          wrapEnvVars := wrapEnvVars.insert val
        if stTakeVars.contains val then wrapEnvVars := wrapEnvVars.insert c
        else if (envVars.contains val || wrapEnvVars.contains val || wrapIdx.contains val) &&
            !(fi == 0 && stTakeVars.contains c) then
          if wrapEnvVars.contains val || wrapIdx.contains val then
            wrapEnvVars := wrapEnvVars.insert c
          else wrapIdx := wrapIdx.insert c ((wrapIdx[c]?.getD {}).insert fi)
      for (v, op, args) in callSrcs do
        if retCalls.contains v || isUserFn op then pure ()
        else if isStdEnvGet op then wrapEnvVars := wrapEnvVars.insert v
        else if op == "lean_st_ref_set" || op == "lean_st_ref_put" || op == "lean_st_ref_swap" then
          if let (some #[r], some #[x]) := (args[0]?, args[1]?) then
            if envVars.contains x || wrapEnvVars.contains x ||
                (stTakeVars.contains x && (op == "lean_st_ref_swap" || mkRefs.contains r ||
                  stTakeSrc[x]? != some r)) ||
                (wrapIdx.contains x && (mkRefs.contains r || op != "lean_st_ref_put" ||
                  (wrapIdx[x]?.getD {}).any (· != 0))) then wrapEnvVars := wrapEnvVars.insert r
          if op == "lean_st_ref_swap" && args[0]?.any (·.any fun r =>
              wrapEnvVars.contains r || wrapIdx.contains r) then
            wrapEnvVars := wrapEnvVars.insert v; envVars := envVars.insert v
        else if !isPureEnvReadOp op && (args.any (·.any fun a => envVars.contains a ||
            wrapEnvVars.contains a || wrapIdx.contains a || stTakeVars.contains a) ||
            (op.startsWith "lean_apply_" && args[0]?.any (·.any (!knownClos.contains ·)) &&
              args.any (·.any ctxRefVars.contains))) then
          if #["l_ST_Ref_", "l_ST_Prim_Ref_", "l_IO_Ref_", "l_StateRefT_x27_set", "l_set"
              ].any (op.startsWith ·) then for tsA in args do for a in tsA do
            if ctxRefVars.contains a || mkRefs.contains a then
              wrapEnvVars := wrapEnvVars.insert a; ctxRefVars := ctxRefVars.insert a
          if op.startsWith "l_Lean_Environment_setExporting" ||
              op.startsWith "l_Lean_Environment_setRecordingDeps" ||
              (gatedEnvExtOpInfoC op).isSome then envVars := envVars.insert v
          else
            wrapEnvVars := wrapEnvVars.insert v
            if op.startsWith "lean_apply_" || (op.startsWith "lean_array_" &&
                (op.splitOn "get").length > 1) || ((op == "lean_st_ref_get" ||
                op == "lean_st_ref_take" || op == "lean_st_ref_swap") &&
                args[0]?.any (·.any fun r => wrapEnvVars.contains r || wrapIdx.contains r)) then
              envVars := envVars.insert v
    for (_, w, fIdx) in projSrcs do if fIdx == 0 && envVars.contains w then return none
    for c in setTargets do if envVars.contains c then return none
    let hasEnvT (a : String) : Bool := envVars.contains a || wrapEnvVars.contains a ||
      wrapIdx.contains a || stTakeVars.contains a
    for (apCl, apAs) in applySites do
      if (!localClos.contains apCl && apAs.any (·.any hasEnvT)) ||
          (!knownClos.contains apCl && apAs.any (·.any ctxRefVars.contains)) then return none
    for (_, op, args) in callSrcs do if !isUserFn op then
      let (am, mk?) := (stdIrSyms.2[op]?.getD 0, stdModClosK op)
      if (am != 0 && args.any (·.any fun a => hasEnvT a || ctxRefVars.contains a)) ||
          mk?.isSome then
        for j in [:args.size] do if j >= 64 || ((am >>> j.toUInt64) &&& 1) == 1 then
          if !(args[j]!.size == 1 && localClos.contains args[j]![0]!) then return none
        if mk?.isSome && !args.any (fun a => a.size == 1 && localClos.contains a[0]!) then
          return none
    let taintOf (a : String) : Option UInt8 :=
      if envVars.contains a && wrapEnvVars.contains a then some 9
      else if envVars.contains a then some 5 else if wrapEnvVars.contains a then some 6
      else if let some fs := wrapIdx[a]? then let arr := fs.toArray
        if arr.size == 1 && arr[0]! < 200 then some ((16 : UInt8) + arr[0]!.toUInt8) else some 6
      else if stTakeVars.contains a then some 4 else if ctxRefVars.contains a then some 7
      else if knownClos.contains a then some 8 else none
    let updTk (o : Option UInt8) (t : UInt8) : Option UInt8 := match o with
      | some 6 => some 6 | some 5 => some (if t == 6 then 6 else 5) | _ => some t
    let mut newRet := false
    for ts in allLines do
      match ts with
      | #[lhs, "=", op, "(", "&", s1, ",", "&", sO, ",", iS, ")", ";"] =>
        if !isSafeAttrLeanPrimC op || !op.endsWith "_once" || sO != s1 ++ "_once" ||
            iS != "_init_" ++ s1 then return none
        if !doneOnce then
          let some (rk, _) ← chkAttrCbC sp eP getModIR getModInits isAllowedInitMod symM stdIrSyms
            visM cycRef dC' (fuel - 1) iS vis | return none
          if rk > 0 && isCId lhs && retCalls[lhs]? != some rk then
            retCalls := retCalls.insert lhs rk; newRet := true
        continue
      | #[clV, "=", "lean_alloc_closure", "(", "(", "void", "*", ")", "(", f, ")", ",", _, ",",
          _, ")", ";"] =>
        let mut (gPs, clTk?) : Array (Nat × UInt8) × Option UInt8 := (#[], stdHoTaint[clV]?)
        for (c, val, fi) in storeSrcs do
          if c == clV then if let some t := taintOf val then gPs := gPs.push (fi, t)
        if let some (ar, nf) := closNf[clV]? then
          for (apCl, apAs) in applySites do if localClos[apCl]? == some clV then
            if apAs.any (·.any fun a => hasEnvT a || ctxRefVars.contains a) then
              clTk? := updTk clTk? (if apAs.any (·.any hasEnvT) then 6 else 7)
            for j in [:apAs.size] do if apAs[j]!.size == 1 then
              if let some t := taintOf apAs[j]![0]! then gPs := gPs.push (nf + j, t)
          for (_, op, args) in callSrcs do if !isUserFn op then
            let (am, mk?) := (stdIrSyms.2[op]?.getD 0, stdModClosK op)
            if (am != 0 && args.any (·.any fun a => hasEnvT a || ctxRefVars.contains a)) ||
                mk?.isSome then
              let tk : UInt8 := mk?.getD (if args.any (·.any hasEnvT) then 6 else 7)
              for j in [:args.size] do
                if (mk?.isSome || j >= 64 || ((am >>> j.toUInt64) &&& 1) == 1) &&
                    args[j]!.size == 1 && localClos[args[j]![0]!]? == some clV then
                  clTk? := updTk clTk? tk
                  for pIdx in [nf : max (nf + 1) ar] do gPs := gPs.push (pIdx, tk)
          if let some tk := stdHoTaint[clV]? then
            for pIdx in [nf : max (nf + 1) ar] do gPs := gPs.push (pIdx, tk)
        let isStdHO (am : UInt64) (j : Nat) := j >= 64 || ((am >>> j.toUInt64) &&& 1) == 1
        if !isUserFn f then
          let (am, mk?) := (stdIrSyms.2[f]?.getD 0, stdModClosK f)
          if am != 0 || mk?.isSome then
            let okPap := closNf[clV]?.any fun (ar, nf) => ar <= 64 && am != 0 &&
              !(Array.range ar).any (fun j => j >= nf && isStdHO am j) &&
              (Array.range nf).all fun j => !isStdHO am j ||
                (storeSrcs.any (fun (c, _, fi) => c == clV && fi == j) &&
                 storeSrcs.all fun (c, v, fi) => !(c == clV && fi == j) || localClos.contains v)
            if !okPap then
              if localClos.contains clV then
                localClos := localClos.filter fun _ lc => lc != clV; newRet := true
            else
              if let some tk := mk? then clTk? := updTk clTk? tk
              for (c, val, fi) in storeSrcs do
                if c == clV && !isStdHO am fi && (hasEnvT val || ctxRefVars.contains val) then
                  clTk? := updTk clTk? (if hasEnvT val then 6 else 7)
              if let some tk := clTk? then for (c, val, fi) in storeSrcs do
                if c == clV && isStdHO am fi then
                  let rt := localClos[val]?.getD val; let nt := (updTk stdHoTaint[rt]? tk).getD tk
                  if stdHoTaint[rt]? != some nt then
                    stdHoTaint := stdHoTaint.insert rt nt; newRet := true
        let some (rk, om) ← chkFnC dC' f gPs | return none
        if om != 0 then
          let mut outVs : Array String := #[]
          for (c, val, fi) in storeSrcs do
            if c == clV && isStdHO om fi then outVs := outVs.push val
          if let some (_, nf) := closNf[clV]? then
            for (apCl, apAs) in applySites do if localClos[apCl]? == some clV then
              for j in [:apAs.size] do if isStdHO om (nf + j) then outVs := outVs ++ apAs[j]!
            if nf >= 64 || (om >>> nf.toUInt64) != 0 then
              if storeSrcs.any (fun (_, v, _) => localClos[v]? == some clV) || allLines.any (fun
                | #["return", rv, ";"] => localClos[rv]? == some clV | _ => false) then return none
              for (_, _, args) in callSrcs do
                if args.any (fun a => a.size == 1 && localClos[a[0]!]? == some clV) then
                  for a in args do for x in a do if localClos[x]? != some clV then
                    outVs := outVs.push x
          for x in outVs do if !wrapEnvVars.contains x || !ctxRefVars.contains x then
            wrapEnvVars := wrapEnvVars.insert x; ctxRefVars := ctxRefVars.insert x; newRet := true
        if !isUserFn f && knownClos.contains clV then
          knownClos := knownClos.erase clV; newRet := true
        if rk > 0 && retCalls[clV]? != some 6 then
          retCalls := retCalls.insert clV 6; knownClos := knownClos.erase clV; newRet := true
        continue
      | _ => pure ()
      let okGatedOp := match ts[2]?.bind gatedEnvExtOpInfoC with
        | some (argIdx, reqK) =>
          (nthCallArgC ts argIdx).any fun ev => !badAssign.contains ev && goodExt[ev]? == some reqK
        | none => false
      let directCallGood : Array (Nat × UInt8) :=
        if ts.size >= 6 && ts[1]? == some "=" && ts[3]? == some "(" then
          match splitCallArgsC ts with
          | some args => Id.run do
            let mut out : Array (Nat × UInt8) := #[]
            for j in [:args.size] do if args[j]!.size == 1 then
              let a := args[j]![0]!
              if !badAssign.contains a then
                if let some kd := goodExt[a]? then out := out.push (j, kd)
              if let some t := taintOf a then out := out.push (j, t)
            return out
          | none => #[]
        else #[]
      for k in [:ts.size] do
        let tk := ts[k]!
        if tk == ")" && k + 1 < ts.size && ts[k + 1]! == "(" then return none
        if k == 2 && okGatedOp then continue
        if !isCId tk || isAttrLocalOrKwC tk then continue
        if tk.startsWith "lean_" then if !isSafeAttrLeanPrimC tk then return none
        else if tk.endsWith "_once" then return none
        else if dC'.pM.contains tk || dC'.fM.contains ("_init_" ++ tk) || dC'.fM.contains tk ||
            dC'.iVals.contains tk || (lookupSymModC symM tk).isSome then
          let (tDC, nm?) ← if dC'.pM.contains tk || dC'.fM.contains ("_init_" ++ tk) ||
              dC'.fM.contains tk || dC'.iVals.contains tk then
              pure (dC', (lookupSymModC symM tk).map (·.2))
            else match lookupSymModC symM tk with
              | some (cM, nm) =>
                let some d2 ← loadVerifiedModC sp eP getModIR getModInits isAllowedInitMod cM
                  | return none
                pure (d2, some nm)
              | none => return none
          let setR (v : String) (rk : UInt8) :=
            if rk > 0 && ts.size >= 3 && ts[1]? == some "=" && isCId v && retCalls[v]? != some rk
            then (retCalls.insert v rk, true) else (retCalls, newRet)
          if tDC.pM.contains tk then
            if !doneOnce then for cb in collectStaticFunsC tDC tk do
              let some (rk, om) ← chkFn tDC cb | return none
              if om != 0 then return none
              (retCalls, newRet) := setR ts[0]! (if rk > 0 then 6 else 0)
          else if tDC.fM.contains ("_init_" ++ tk) then
            if !doneOnce then
              let some (rk, _) ← chkAttrCbC sp eP getModIR getModInits isAllowedInitMod symM
                stdIrSyms visM cycRef tDC (fuel - 1) ("_init_" ++ tk) vis | return none
              (retCalls, newRet) := setR ts[0]! rk
          else if tDC.fM.contains tk then
            let some (rk, om) ← chkFnC tDC tk (if k == 2 then directCallGood else #[]) | return none
            if k == 2 then
              (retCalls, newRet) := setR ts[0]! rk
              if om != 0 then if let some args := splitCallArgsC ts then
                for j in [:args.size] do if j >= 64 || ((om >>> j.toUInt64) &&& 1) == 1 then
                  for a in args[j]! do if !wrapEnvVars.contains a || !ctxRefVars.contains a then
                    wrapEnvVars := wrapEnvVars.insert a; ctxRefVars := ctxRefVars.insert a
                    newRet := true
          else
            let k0 := nm?.elim (0 : UInt8) (envExtKindC eP ·)
            if !(tDC.iVals.contains tk && k0 > 0 && verifiedExtInitKindC tDC tk == k0) then
              return none
        else if stdIrSyms.1.contains tk || isSafeAttrStdGlobC tk then pure ()
        else return none
    doneOnce := true; if !newRet then converged := true; break
  if !converged then return none
  let stripB : Name → Name
    | .str (.str p "_redArg") "_boxed" | .str p "_redArg" | .str p "_boxed" => p | u => u
  let rec codHasEnv : Expr → Bool
    | .forallE _ _ b _ => codHasEnv b
    | e => e.getUsedConstants.any fun u => #[`Lean.Environment, `Lean.Kernel.Environment,
        `Lean.VisibilityMap, `Lean.Core.State].contains u
  let isStdMsgFn := goodParams.all (fun p => p.2 < 4 || p.2 == 7 || p.2 == 8) &&
    (lookupSymModC symM fnS).any fun (_, nm) =>
      let (cP, u, own) := (eP.checked.get, stripB nm, metaOwnerOfC eP.checked.get nm)
      let pfx? := #["Lean.addMessageContextPartial", "Lean.addMessageContextFull",
        "Lean.mkUnknownIdentifierMessageCore"].find? fun p => nm.toString.startsWith (p ++ "._at_")
      (cP.find? nm).isNone && (cP.find? u).isNone && pfx?.any (fun p => (cP.find? p.toName).isSome)
      && own != .anonymous && (cP.find? own).isSome && !own.toString.startsWith "Lean." &&
      (Compiler.LCNF.getDeclCore? eP Compiler.LCNF.baseExt u).any (!codHasEnv ·.type)
  let mut (retK, outM) : UInt8 × UInt64 := (0, 0)
  for ts in allLines do if let #["return", rv, ";"] := ts then
    if !isStdMsgFn && (wrapEnvVars.contains rv || wrapIdx.contains rv || stTakeVars.contains rv)
      then retK := 6 else if retK != 6 && envVars.contains rv then retK := 5
  for j in [:fnPs.size] do
    if wrapEnvVars.contains fnPs[j]! &&
        !goodParams.any (fun p => p.1 == j && (p.2 == 6 || p.2 == 9)) then
      outM := outM ||| (if j < 64 then (1 : UInt64) <<< j.toUInt64 else ~~~0)
  if (retK > curA || (outM &&& ~~~curOM) != 0) && (← cycRef.get).contains visKey then
    cycRef.modify (·.erase visKey)
    return ← chkAttrCbC sp eP getModIR getModInits isAllowedInitMod symM stdIrSyms visM cycRef dC'
      (fuel - 1) fnS (vis.insert visKey (max retK curA, outM ||| curOM, false)) goodParams
  return some (retK, outM)
private partial def chkSafeInitC (sp : SearchPath) (eP : Environment)
    (getModIR : Nat → Array IR.Decl) (getModInits : Nat → Array (Name × Name))
    (isAllowedInitMod : Name → Bool) (symM : HashMap String (Name × Name))
    (getStdSyms : IO (HashSet String × HashMap String UInt64))
    (visM : IO.Ref (HashMap Name (HashSet Name))) (dC : MCData) (fuel : Nat) (fnS : String)
    (ps : Array String) (vis : HashSet String) (inCb : Bool := false)
    (argCbs : HashMap String (Array String) := {}) (argRefT : HashSet String := {}) :
    IO (Option (Array String × Bool)) := do
  if fuel == 0 || vis.contains fnS || !(← recMetaVisC eP symM visM fnS) then return none
  let some bd := dC.fM[fnS]? | return none
  let vis := vis.insert fnS
  let isMR (nm : Name) : Bool × Bool := if !isMarkedMeta eP nm then (false, false) else
    match eP.checked.get.find? nm with
    | some ci => let r := ci.type.isAppOf ``IO.Ref || ci.type.isAppOf ``ST.Ref
      (r, r && ci.type.getAppArgs.back?.any (·.isAppOf ``Array)) | none => (false, false)
  let isMRSym (s : String) : Bool := (symM[s]?).any fun (_, nm) => (isMR nm).1
  let (ioExtOps, pureExtOps, attrExtOps, noCbRegOps) := (
    #["EnvExtension___redArg", "PersistentEnvExtension___redArg", "ScopedEnvExtension___redArg",
      "ParametricAttribute", "TagAttribute"].map ("l_Lean_register" ++ ·) ++
      #["l_Lean_mkTagAttribute", "l_Lean_Elab_registerDerivingHandler"],
    #["SimplePersistentEnvExtension", "SimpleScopedEnvExtension"].map
      ("l_Lean_register" ++ · ++ "___redArg"),
    #["l_Lean_registerBuiltinAttribute", "l_Lean_KeyedDeclsAttribute_init___redArg",
      "l_Lean_KeyedDeclsAttribute_addBuiltin___redArg"],
    #["lean_register_option", "l_Lean_Meta_registerSimpAttr", "l_Lean_Meta_mkSimpExt",
      "l_Lean_Meta_Simp_registerSimprocAttr", "l_Lean_Meta_Sym_Simp_registerSymSimpAttr",
      "l_Lean_registerTraceClass", "l_Lean_Parser_registerParserAlias",
      "l_Lean_Parser_registerParserCategory"])
  let okReg (op : String) := #["l_Std_Mutex_new___redArg",
    "l___private_Init_ShareCommon_0__ShareCommon_Internal_mkStateImpl"].contains op || (!inCb &&
    #[ioExtOps, pureExtOps, attrExtOps, noCbRegOps].any (·.contains op))
  let (nmOps, stdG) := (fun (op : String) => (op.startsWith "lean_" && #["box", "unbox",
    "unsigned_to_nat", "mk_string_unchecked", "string_append", "string_dec_eq", "name_eq",
    "nat_dec_lt", "nat_dec_le", "nat_dec_eq", "usize_of_nat"].contains (op.drop 5).toString) ||
    (op.startsWith "l_Lean_Name_" && (#["str___override", "num___override"].contains
      (op.drop 12).toString || (op.startsWith "l_Lean_Name_mkStr" &&
        #["1", "2", "3", "4", "5", "6", "7", "8"].contains (op.drop 17).toString))),
    #["l_Lean_NameSet_empty", "l_Lean_ShareCommon_objectFactory"])
  let pA (v : HashSet String) (a : String) :=
    isNumLitC a || v.contains a || (a.startsWith "\"" && a.endsWith "\"")
  let addC (m : HashMap String (Array String)) (k : String) (xs : Array String) :=
    if xs.isEmpty then m else
      m.insert k (xs.foldl (fun a x => if a.contains x then a else a.push x) (m[k]?.getD #[]))
  let bdLs := bd.splitOn "\n"
  let pToks : Array (Array String) := bdLs.foldl (init := #[]) fun o l0 =>
    let ln := l0.trimAscii.toString
    if isDeclLineC ln || (parseRcLineC ln).isSome || ln.isEmpty || ln == "_start:" || ln == "{" ||
        ln == "}" || ln == "else" || ln.startsWith "static " || ln.startsWith "LEAN_EXPORT " ||
        (ln.endsWith ":" && isCId (ln.dropEnd 1).toString && ln.startsWith "v_") then o
    else o.push (stripConstCast dC (tokC ln))
  let (nF, nR, nA) : HashSet String × HashSet String × HashSet String := Id.run do
    let mut (nf, nr, nar, na, cS, chg) : HashSet String × HashSet String × HashSet String ×
        HashSet String × HashSet String × Bool := ({}, {}, {}, {}, {}, true)
    for p in ps do nf := nf.insert p; nr := nr.insert p; nar := nar.insert p; na := na.insert p
    for ts in pToks do if ts.size >= 6 && ts[0]!.startsWith "v_" && ts[1]! == "=" &&
        ((ts.size >= 10 && ts[2]! == "lean_alloc_ctor") || ts[2]! == "lean_register_option") then
      if cS.contains ts[0]! then nf := nf.insert ts[0]! else cS := cS.insert ts[0]!
    let ins (s : HashSet String) (x : String) :=
      if s.contains x then (s, false) else (s.insert x, true)
    while chg do
      chg := false
      let add4 (v : String) (bF bR bAr bA : Bool)
          (s : HashSet String × HashSet String × HashSet String × HashSet String × Bool) :=
        let ((_, r, ar, a, c), (f, c1)) := (s, if bF then ins s.1 v else (s.1, false))
        let ((r, c2), (ar, c3), (a, c4)) := (if bR then ins r v else (r, false),
          if bAr then ins ar v else (ar, false), if bA then ins a v else (a, false))
        (f, r, ar, a, c || c1 || c2 || c3 || c4)
      for ts in pToks do
        let st0 := (nf, nr, nar, na, chg)
        let (f', r', ar', a', c') := match ts with
          | #[v, "=", lt, ";"] => if !v.startsWith "v_" then st0 else
            let iPA := (dC.pM[lt]?).any fun g0 => dC.vTy[g0]? == some "lean_array_object"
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
          | _ =>
            if ts.size >= 10 && ts[0]!.startsWith "v_" && ts[1]! == "=" &&
                ts[2]! == "lean_alloc_ctor" then add4 ts[0]! false true true true st0
            else if ts.size >= 4 && ts[0]!.startsWith "v_" && ts[1]! == "=" then
              add4 ts[0]! (ts[2]! != "lean_register_option") true true
                (ts[2]! != "lean_mk_array") st0
            else st0
        nf := f'; nr := r'; nar := ar'; na := a'; chg := c'
    return (nf, nr, na)
  let mut (vs, ct, cl, ar, fr, rv, av, lbls) : HashSet String × HashMap String (Nat × Nat × Nat) ×
      HashMap String Nat × HashSet String × HashSet String × HashSet String × HashSet String ×
      HashSet String := (ps.foldl (·.insert ·) {}, {}, {}, {}, {}, {}, {}, {})
  let some (vCbs0, vRefT0) := propCbsC dC isMRSym pToks argCbs argRefT | return none
  let mut (vCbs, vRefT, retCbs, retRefT) : HashMap String (Array String) × HashSet String ×
      Array String × Bool := (vCbs0, vRefT0, #[], false)
  for l0 in bdLs do
    let ln := l0.trimAscii.toString
    if isDeclLineC ln || (parseRcLineC ln).isSome || ln.isEmpty || ln == "_start:" ||
        ln.startsWith "static " || ln.startsWith "LEAN_EXPORT " then continue
    if ln == "{" || ln == "}" || ln == "else" then cl := {}; continue
    if ln.endsWith ":" && isCId (ln.dropEnd 1).toString && ln.startsWith "v_" then
      cl := {}; lbls := lbls.insert (ln.dropEnd 1).toString; continue
    let ts := stripConstCast dC (tokC ln); let isAsgn := ts.size >= 4 && ts[1]! == "="
    if isAsgn && !ts[0]!.startsWith "v_" then return none
    let wF := if isAsgn then fr.contains ts[0]! else false
    if isAsgn then
      let v := ts[0]!
      ct := ct.erase v; cl := cl.erase v; fr := fr.erase v; ar := ar.erase v
      rv := rv.erase v; av := av.erase v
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
      cl := cl.erase lt
      if isNumLitC lt || dC.pM.contains lt || vs.contains lt then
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
          let (isR, isA) := isMR nm; if !isR then return none else vs := vs.insert v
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
      cl := cl.erase a; if !pA vs a then return none else vs := vs.insert v
      if !nR.contains v then rv := rv.insert v
    | #[v, "=", "lean_st_ref_take", "(", r, ")", ";"]
    | #[v, "=", "lean_st_ref_get", "(", r, ")", ";"] =>
      if nR.contains r || !rv.contains r then return none
      vs := vs.insert v; vRefT := vRefT.insert v
      if ts[2]! == "lean_st_ref_take" && av.contains r && !nA.contains v then ar := ar.insert v
    | #[v, "=", "lean_st_ref_put", "(", r, ",", a, ")", ";"]
    | #[v, "=", "lean_st_ref_set", "(", r, ",", a, ")", ";"]
    | #[v, "=", "lean_st_ref_swap", "(", r, ",", a, ")", ";"] =>
      cl := cl.erase a; if nR.contains r || !rv.contains r || !pA vs a then return none
      vs := vs.insert v; vRefT := vRefT.insert v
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
      if nF.contains r0 || !vs.contains fv || r0 == fv then return none
      cl := cl.erase fv
      if !(ct[r0]?.elim (fr.contains r0 && iN == 0) fun (nN, _, _) => iN < nN) then return none
      if let some cs := vCbs[fv]? then vCbs := addC vCbs r0 cs
      if vRefT.contains fv then vRefT := vRefT.insert r0
    | #["lean_ctor_set", "(", r0, ",", ix, ",", "lean_box", "(", "0", ")", ")", ";"] =>
      let some iN := ix.toNat? | return none
      if nF.contains r0 || !(ct[r0]?.elim (fr.contains r0 && iN == 0) fun (nN, _, _) => iN < nN)
        then return none
    | #["lean_ctor_set_usize", "(", r0, ",", ix, ",", fv, ")", ";"] =>
      let (some iN, some (nN, nU, _)) := (ix.toNat?, ct[r0]?) | return none
      if nF.contains r0 || !(vs.contains fv || isNumLitC fv) || iN < nN || iN >= nN + nU then
        return none
    | #[v, "=", "lean_alloc_closure", "(", "(", "void", "*", ")", "(", f, ")", ",", a0, ",",
        nf, ")", ";"] =>
      let (some _, some nfN) := (a0.toNat?, nf.toNat?) | return none
      if !isCId f then return none
      vs := vs.insert v; cl := cl.insert v nfN; vCbs := addC vCbs v #[f]
    | #["lean_closure_set", "(", r0, ",", ix, ",", fv, ")", ";"] =>
      let (some nfN, some iN) := (cl[r0]?, ix.toNat?) | return none
      if iN >= nfN || !vs.contains fv || r0 == fv then return none
      cl := cl.erase fv; if let some cs := vCbs[fv]? then vCbs := addC vCbs r0 cs
      if vRefT.contains fv then vRefT := vRefT.insert r0
    | #["lean_closure_set", "(", r0, ",", ix, ",", "lean_box", "(", lt, ")", ")", ";"] =>
      let (some nfN, some iN) := (cl[r0]?, ix.toNat?) | return none
      if iN >= nfN || !isNumLitC lt then return none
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
        let mut (aCbs, aRefT) : Array String × Bool := (#[], false)
        for ca in cArgs do
          for c in vCbs[ca]?.getD #[] do if !aCbs.contains c then aCbs := aCbs.push c
          if vRefT.contains ca then aRefT := true
        if okReg op then
          if ioExtOps.contains op then
            if aRefT || aCbs.isEmpty || (op == "l_Lean_registerEnvExtension___redArg" &&
                !(cArgs.size >= 1 && !(vCbs[cArgs[0]!]?.getD #[]).isEmpty)) then return none
            for cb in aCbs do
              let (cbDC, cbBd) ← match dC.fM[cb]? with
                | some b => pure (dC, b)
                | none => match lookupSymModC symM cb with
                  | some (cM, _) =>
                    let some d2 ← loadVerifiedModC sp eP getModIR getModInits isAllowedInitMod cM
                      | return none
                    match d2.fM[cb]? with | some b => pure (d2, b) | none => return none
                  | none => return none
              let some cbQ := parseFnParamsC cbBd | return none
              if (← chkSafeInitC sp eP getModIR getModInits isAllowedInitMod symM getStdSyms visM
                  cbDC (fuel - 1) cb cbQ vis true).isNone then return none
          else if pureExtOps.contains op then
            if aRefT || aCbs.isEmpty then return none
            for cb in aCbs do if !(← chkPureCbC sp eP getModIR getModInits isAllowedInitMod symM
                visM dC 32 cb {}) then return none
          else if attrExtOps.contains op then
            if aRefT || aCbs.isEmpty then return none
            let (stdIrSyms, cycRef) := (← getStdSyms, ← IO.mkRef {})
            for cb in aCbs do if (← chkAttrCbC sp eP getModIR getModInits isAllowedInitMod symM
                stdIrSyms visM cycRef dC 24 cb {}).isNone then return none
          else if noCbRegOps.contains op then if aRefT || !aCbs.isEmpty then return none
          vs := vs.insert v
          if op == "lean_register_option" && !nF.contains v then fr := fr.insert v
        else if nmOps op || op == "lean_mk_array" then
          vs := vs.insert v; if aRefT then vRefT := vRefT.insert v
          if op == "lean_box" && inn == #["0"] && wF && !nF.contains v then fr := fr.insert v
          if op == "lean_mk_array" then
            vCbs := addC vCbs v aCbs; if !nA.contains v then ar := ar.insert v
        else if (!op.startsWith "_init_" && dC.fM.contains op) ||
            (lookupSymModC symM op).isSome then
          let (tDC, bdOp, isLoc) ← if !op.startsWith "_init_" && dC.fM.contains op then
              pure (dC, dC.fM[op]!, true)
            else match lookupSymModC symM op with
              | some (cM, _) =>
                let some d2 ← loadVerifiedModC sp eP getModIR getModInits isAllowedInitMod cM
                  | return none
                match d2.fM[op]? with | some b => pure (d2, b, false) | none => return none
              | none => return none
          let some q := parseFnParamsC bdOp | return none
          if q.size != cArgs.size then return none
          let mut (sCbs, sRefT) : HashMap String (Array String) × HashSet String := ({}, {})
          for k in [:q.size] do
            if let some cs := vCbs[cArgs[k]!]? then sCbs := sCbs.insert q[k]! cs
            if vRefT.contains cArgs[k]! then sRefT := sRefT.insert q[k]!
          match ← chkSafeInitC sp eP getModIR getModInits isAllowedInitMod symM
              getStdSyms visM tDC (fuel - 1) op q vis inCb sCbs sRefT with
          | some (rC, rT) =>
            vs := vs.insert v
            if !rC.isEmpty || rT then
              let some (m', t') := propCbsC dC isMRSym pToks (addC vCbs v rC)
                (if rT then vRefT.insert v else vRefT) | return none
              vCbs := m'; vRefT := t'
          | none =>
            let isBoolRet := isLoc &&
              (bdOp.startsWith "LEAN_EXPORT uint8_t " || bdOp.startsWith "static uint8_t ")
            if isBoolRet && aCbs.isEmpty && (← chkPureCbC sp eP getModIR getModInits
                isAllowedInitMod symM visM dC 32 op {} true) then
              vs := vs.insert v; if aRefT then vRefT := vRefT.insert v
            else return none
        else return none
      else if ts.size >= 8 && ts[0]!.startsWith "lean_ctor_set_" && ts[1]! == "(" &&
          ts[3]! == "," && ts[ts.size - 4]! == "," && ts[ts.size - 2]! == ")" &&
          ts[ts.size - 1]! == ";" then
        if nF.contains ts[2]! then return none
        let some (nN, nU, scN) := ct[ts[2]!]? | return none
        let w := scalarSetWidth ts[0]!
        let some off := if w > 0 then parseScalarOffC (nN + nU) (ts.extract 4 (ts.size - 4))
          else none | return none
        if off + w > scN || !(vs.contains ts[ts.size - 3]! || isNumLitC ts[ts.size - 3]!) then
          return none
      else return none
  return some (retCbs, retRefT)
private def chkModC (sp : SearchPath) (eP : Environment) (getModIR : Nat → Array IR.Decl)
    (getModInits : Nat → Array (Name × Name)) (isAllowedInitMod : Name → Bool)
    (i : Nat) (m : Name) : IO (Option Name × Option MCData × Array Name × Array Name) := do
  let some p ← findModCPath sp m | return (some m, none, #[], #[])
  let md ← p.metadata; let key := (p, md.byteSize, md.modified.sec, md.modified.nsec, m)
  if let some hit ← modCCa.atomically (return (← get)[key]?) then return hit
  let res := match chkModCSrc eP getModIR getModInits isAllowedInitMod i m (← IO.FS.readFile p) with
    | (some b, _) => (some b, none, #[], #[])
    | (none, some dC) =>
      let scanNT (allowH : Bool) (cs : Array (String × Name)) : Array Name :=
        (Id.run (StateT.run (s := ({} : HashMap String (Option Bool))) (cs.foldlM (init := #[])
          fun out (s, nm) => do
            let r ← isPureTrivC dC 256 allowH ("_init_" ++ s) #[]
            return if r.isNone then out.push nm else out))).1
      (none, if dC.iCalls.isEmpty then none else some dC,
        scanNT false dC.rtCafs, scanNT true dC.mtCafs)
    | (none, none) => (none, none, #[], #[])
  modCCa.atomically (modify fun mp => (if mp.size >= 4096 then {} else mp).insert key res)
  return res
private abbrev MetaModStampC := Name × Nat × Nat × UInt64 × Int × UInt32 × UInt64 × Int × UInt32
private initialize metaIrOkCaC :
    Std.Mutex (HashMap (SearchPath × Array MetaModStampC) (HashSet Name)) ← Std.Mutex.new {}
private def isAllowMetaExtC (nm : Name) : Bool :=
  #[`reducibilityCore, `reducibilityExtra, `recExt].contains nm || (let s := nm.toString
  let hP p (xs : Array String) := s.startsWith p && xs.contains (s.drop p.length).toString
  hP "Lean." #["protectedExt", "auxRecExt", "sparseCasesOnExt", "noConfusionExt", "externAttr",
    "noncomputableExt", "metaExt", "declMetaExt", "classExtension", "privateConstKindsExt",
    "projectionFnInfoExt", "auxParentProjInfoExt", "structureExt", "modPkgExt", "exportAttr",
    "regularInitAttr", "builtinInitAttr", "matchPatternAttr", "neverExtractAttr",
    "Meta.Match.Extension.extension", "Meta.matcherLikeExt", "Meta.structuralRecArgPosExt",
    "Meta.instanceExtension", "Meta.instanceExtension.moduleSummary", "Meta.eqnOptionsExt",
    "Meta.defaultInstanceExtension", "Meta.recursorAttribute", "Meta.congrKindsExt",
    "Meta.congrExtension", "Meta.sparseCasesOnInfoExt", "Meta.customEliminatorExt",
    "Meta.funIndInfoExt", "Elab.Structural.eqnInfoExt", "Elab.WF.eqnInfoExt", "IR.declMapExt",
    "Elab.PartialFixpoint.eqnInfoExt", "Compiler.inlineAttrs", "Compiler.nospecializeAttr",
    "Compiler.weakSpecializeAttr", "Compiler.specializeAttr", "Compiler.implementedByAttr",
    "Compiler.CSimp.ext", "IR.sorryDepExt", "IR.UnboxResult.unboxAttr"] ||
  hP "Lean.Compiler.LCNF." #["trivialStructureInfoExt", "monoTypeExt", "baseExt", "monoExt",
    "impureSigExt", "impureTypeExt", "impureTrivialStructureInfoExt", "ctorLayoutExt",
    "specExtension", "Simp.ConstantFold.folderExt", "passManagerExt", "taggedReturnAttr",
    "UnreachableBranches.functionSummariesExt", "postponedCompileDeclsExt"])
def finMetaExtsC (env : Environment) (srE : HashSet Name) (clrNonStd : Bool := true) :
    IO Environment := do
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
  | .vdecl v t (.fap f #[]) (.inc v' 1 _ p k) =>
    let (k', pap?) := (normMetaBodyC getD isAux k, if v == v' && isAux f then match getD f with
      | some (.fdecl _ #[] _ (.vdecl y _ (.pap g #[]) (.ret (.var y'))) _) =>
        if y == y' then some g else none | _ => none else none)
    match pap? with
    | some g => .vdecl v (normMetaTyC t) (.pap g #[]) k'
    | none => .vdecl v (normMetaTyC t) (.fap f #[]) (.inc v' 1 false p k')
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
  | .case n v t as => .case n v (normMetaTyC t) (as.map fun a =>
      a.setBody (normMetaBodyC getD isAux a.body))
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
private def modFileStampC (sp : SearchPath) (eP : Environment) (getModIR : Nat → Array IR.Decl)
    (m : Name) : IO MetaModStampC := do
  let stat (p? : Option System.FilePath) : IO (UInt64 × Int × UInt32) := match p? with
    | some p => try let md ← p.metadata; pure (md.byteSize, md.modified.sec, md.modified.nsec)
                catch _ => pure (0, 0, 0) | none => pure (0, 0, 0)
  let (cc, ic) := (eP.getModuleIdx? m).elim (0, 0) fun mi =>
    (eP.header.moduleData[mi.toNat]?.elim 0 (·.constNames.size), (getModIR mi.toNat).size)
  let (cS, oS) := (← stat (← findModCPath sp m), ← stat (← sp.findWithExt "olean" m))
  return (m, cc, ic, oS.1, oS.2.1, oS.2.2, cS.1, cS.2.1, cS.2.2)
private initialize indExtOkCaC : Std.Mutex
    (HashMap (SearchPath × Name × Array MetaModStampC) (HashSet Name)) ← Std.Mutex.new {}
abbrev CtorFieldTupleC := UInt8 × Nat × Nat × Expr
abbrev CtorLayoutTupleC := Name × Nat × Nat × Nat × Nat × Array CtorFieldTupleC
private def trivOptEqC (a b : Option Compiler.LCNF.TrivialStructureInfo) : Bool := match a, b with
  | none, none => true | some x, some y => x.ctorName == y.ctorName && x.numParams == y.numParams
    && x.fieldIdx == y.fieldIdx | _, _ => false
section
open Compiler.LCNF
private def impEnumTyC (n : Nat) : Expr := if n == 1 then ImpureType.tagged else if n < 256 then
  ImpureType.uint8 else if n < 65536 then ImpureType.uint16 else if n < 4294967296 then
  ImpureType.uint32 else ImpureType.tagged
private def isAnyProdTyC : Expr → Bool
  | .const ``lcAny _ => true | .forallE _ _ b _ => isAnyProdTyC b | _ => false
private partial def goMonoIndC (trivM : HashMap Name (Option TrivialStructureInfo))
    (getBaseTy : Name → List Level → CoreM Expr) (t0 : Expr) : CoreM Expr := do
  let visit (f : Expr) (args : Array Expr) : CoreM Expr := do match f with
    | .const ``lcErased _ => return erasedExpr | .const ``lcAny _ => return anyExpr
    | .const dn us =>
      if let some info ← if trivM.contains dn then pure trivM[dn]!
          else hasTrivialStructure? dn then
        let ps := getParamTypes (← instantiateForall (← getBaseTy info.ctorName [])
          (args.extract 0 info.numParams)); goMonoIndC trivM getBaseTy ps[info.fieldIdx]!
      else
        let mut (res, ty) := (mkConst dn, ← getBaseTy dn us); if ty.isErased then return erasedExpr
        for arg in args do
          let .forallE _ d b _ := ty.headBeta | return anyExpr
          let a := arg.headBeta
          res := mkApp res (← if d matches .const ``lcErased _ | .sort _ then
            goMonoIndC trivM getBaseTy a else pure anyExpr); ty := b.instantiate1 a
        return res
    | _ => return anyExpr
  match t0.headBeta with
  | .const .. => visit t0.headBeta #[] | .app .. => t0.headBeta.withApp visit
  | .forallE n d b bi =>
    let mb ← goMonoIndC trivM getBaseTy (b.instantiate1 anyExpr)
    if mb.isErased then return erasedExpr
    else return .forallE n (← goMonoIndC trivM getBaseTy d) mb bi
  | .sort _ => return erasedExpr | .mdata d b => return .mdata d (← goMonoIndC trivM getBaseTy b)
  | _ => return anyExpr
private partial def goImpIndC (impTrivM : HashMap Name (Option TrivialStructureInfo))
    (impTyM : HashMap Name Expr) (getImpTriv : Name → CoreM (Option TrivialStructureInfo))
    (getImpTy : Name → CoreM Expr) (getBaseTy : Name → List Level → CoreM Expr)
    (goMono : Expr → CoreM Expr) (t : Expr) : CoreM Expr := do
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
private def verifyInductiveExtsCoreC (getImpTriv : Name → CoreM (Option TrivialStructureInfo))
    (getImpTy : Name → CoreM Expr) (getLayout : Name → CoreM CtorLayoutTupleC)
    (inds : Array Name) : CoreM (Array Name) := do
  let env ← getEnv; let baseRef ← IO.mkRef ({} : HashMap Name Expr)
  let getBaseTy (n : Name) (us : List Level) : CoreM Expr := do
    let ci ← getConstInfo n
    let t ← (← baseRef.get)[n]?.getDM do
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
    for i in [:mask.size] do if mask[i]! then
      if res.isSome then return none
      res := some { ctorName := cn, fieldIdx := i, numParams := iv.numParams }
    return res
  let mut (trivM, impTrivM) : HashMap Name (Option TrivialStructureInfo) ×
      HashMap Name (Option TrivialStructureInfo) := ({}, {})
  for ia in inds do
    trivM := trivM.insert ia (← compTriv false ia)
    impTrivM := impTrivM.insert ia (← compTriv true ia)
  let goMono := goMonoIndC trivM getBaseTy; let mut impTyM : HashMap Name Expr := {}
  for ia in inds do
    let some (.inductInfo iv) := env.find? ia | continue
    let mut nSc := 0
    for cn in iv.ctors do
      let some (.ctorInfo cv) := env.find? cn | continue
      if !(← Meta.MetaM.run' <| Meta.forallTelescope cv.type fun ps _ => do
        for i in [cv.numParams:ps.size] do
          if !(← goMono (← Compiler.LCNF.toLCNFType (← ps[i]!.fvarId!.getType))).isErased then
            return true
        return false) then nSc := nSc + 1
    impTyM := impTyM.insert ia (if nSc == iv.ctors.length then impEnumTyC iv.ctors.length
      else if nSc == 0 then Compiler.LCNF.ImpureType.object else Compiler.LCNF.ImpureType.tobject)
  let goImp := goImpIndC impTrivM impTyM getImpTriv getImpTy getBaseTy goMono
  let compLayout (cn : Name) : CoreM CtorLayoutTupleC := do
    let some (.ctorInfo cv) := env.find? cn | throwError "not ctor"
    Meta.MetaM.run' <| Meta.forallTelescopeReducing cv.type fun ps _ => do
      let mut (flds, nxt) : Array CtorFieldTupleC × Nat := (#[], 0)
      for i in [cv.numParams:(cv.numParams + cv.numFields)] do
        let irT ← goImp (← goMono (← toLCNFType (← ps[i]!.fvarId!.getType)))
        let cf : CtorFieldTupleC ←
          if irT == ImpureType.object || irT == ImpureType.tagged || irT == ImpureType.tobject then
            let idx := nxt; nxt := nxt + 1; pure (2, idx, 0, irT)
          else if irT == ImpureType.usize then pure (3, 0, 0, .bvar 0)
          else if irT == ImpureType.erased then pure (0, 0, 0, .bvar 0)
          else if irT == ImpureType.void then pure (1, 0, 0, .bvar 0)
          else if irT == ImpureType.uint8 then pure (4, 1, 0, irT)
          else if irT == ImpureType.uint16 then pure (4, 2, 0, irT)
          else if irT == ImpureType.uint32 || irT == ImpureType.float32 then pure (4, 4, 0, irT)
          else if irT == ImpureType.uint64 || irT == ImpureType.float then pure (4, 8, 0, irT)
          else throwError "bad ir field"
        flds := flds.push cf
      let sLink := maxCtorNumObjs - 1
      if nxt > maxCtorNumObjs then
        flds := flds.map fun f => if f.1 == 2 then
          let d := f.2.1 / sLink; if d == 0 then f else (5, d, f.2.1 % sLink, f.2.2.2) else f
        nxt := sLink + 1
      let nObjs := nxt; let mut flds2 : Array CtorFieldTupleC := #[]
      for f in flds do
        if f.1 == 3 then flds2 := flds2.push (3, nxt, 0, .bvar 0); nxt := nxt + 1
        else flds2 := flds2.push f
      let nUSize := nxt - nObjs; let mut off := 0
      for sz in #[8, 4, 2, 1] do for i in [:flds2.size] do
        if flds2[i]!.1 == 4 && flds2[i]!.2.1 == sz then
          flds2 := flds2.set! i (4, sz, off, flds2[i]!.2.2.2); off := off + sz
      return (cn, cv.cidx, nObjs, nUSize, off, flds2)
  let tryC {α : Type} (x : CoreM α) : CoreM (Option α) := try some <$> x catch _ => pure none
  let mut bad : Array Name := #[]
  for ia in inds do
    let some (.inductInfo iv) := env.find? ia | continue
    let (t1?, t2?, m1?, i1?) := (← tryC (hasTrivialStructure? ia), ← tryC (getImpTriv ia),
      ← tryC (getOtherDeclMonoType ia), ← tryC (getImpTy ia))
    let isPred ← Meta.MetaM.run' (Meta.isPropFormerType iv.type)
    if isPred && t1?.isNone && t2?.isNone && m1?.isNone && i1?.isNone then
      if !(← iv.ctors.anyM fun cn => return (← tryC (getOtherDeclMonoType cn)).isSome ||
          (← tryC (getLayout cn)).isSome) then continue
    let mut ok := t1?.any (trivOptEqC · trivM[ia]!) && t2?.any (trivOptEqC · impTrivM[ia]!) &&
      m1? == some (← goMono (← getBaseTy ia [])) && i1? == impTyM[ia]?
    for cn in iv.ctors do
      if (← tryC (getOtherDeclMonoType cn)) != some (← goMono (← getBaseTy cn [])) then ok := false
      let cl? ← tryC (getLayout cn)
      if isPred then ok := ok && cl?.isNone
      else if cl? != some (← compLayout cn) then ok := false
    if !ok then bad := bad.push ia
  return bad
end
def verifyInductiveExtsC (getImpTriv : Name → CoreM (Option Compiler.LCNF.TrivialStructureInfo))
    (getImpTy : Name → CoreM Expr) (getLayout : Name → CoreM CtorLayoutTupleC)
    (env0 : Environment) (sr : HashSet Name) (seeds : Array Name) (useCache : Bool)
    (finFn : Environment → IO Environment := pure) : IO (Array Name) := do
  let env := env0.setExporting false; let inds0 := Std3GuardCEmit.collectNonStdIndsE env sr seeds
  let inds := if useCache then inds0 else inds0.filter fun ia => (env.getModuleIdxFor? ia).isNone
  if inds.isEmpty then return #[]
  let (sp, gIR) := (← searchPathRef.get, fun (i : Nat) =>
    IR.declMapExt.getModuleEntries env i ++ IR.declMapExt.getModuleIREntries env i)
  let indMs := (inds.foldl (init := ({} : HashSet Name).insert env.header.mainModule) fun s ia =>
    (env.getModuleIdxFor? ia |>.bind (env.header.moduleNames[·.toNat]?)).elim s
      s.insert).toArray.qsort Name.lt
  let cacheKey := (sp, env.header.mainModule, ← indMs.mapM (modFileStampC sp env gIR))
  if useCache && inds.all (← indExtOkCaC.atomically (return (← get)[cacheKey]?.getD {})).contains
    then return #[]
  let eFin ← finFn env
  let ctx : Core.Context := { fileName := "<ind>", fileMap := default, maxHeartbeats := 0 }
  let bad ← try
      (·.1) <$> (Core.CoreM.toIO (ctx := ctx) (s := { env := eFin }))
        (verifyInductiveExtsCoreC getImpTriv getImpTy getLayout inds)
    catch _ => pure #[inds[0]!]
  if useCache && bad.isEmpty then indExtOkCaC.atomically (modify fun mp =>
    let mp0 := if mp.size >= 32 then {} else mp
    mp0.insert cacheKey (inds.foldl (·.insert ·) (mp0[cacheKey]?.getD {})))
  return bad
private def verifyMetaInitDeclsC (sp : SearchPath) (eP : Environment) (srE : HashSet Name)
    (getModIR : Nat → Array IR.Decl) (visM : HashMap Name (HashSet Name))
    (verInds : Environment → HashSet Name → Array Name → IO (Array Name)) :
    IO (Option Name) := do
  if visM.isEmpty then return none
  let (cP, isAux) := (eP.checked.get, fun (n : Name) => (eP.checked.get.find? n).isNone)
  let auxNms (c : Name) := #[c, c.str "_redArg", c.str "_boxed", (c.str "_redArg").str "_boxed"]
  let isSelf (m : Name) (mi : ModuleIdx) : Bool := eP.getModulePackageByIdx? mi.toNat == some
    "LeanQbe" && #[`LeanQbe.T.Native.Std3GuardElab, `LeanQbe.T.Native.Std3GuardC,
      `LeanQbe.T.Native.Std3GuardCEmit, `LeanQbe.T.Native.Std3GuardCInit].contains m
  let isNonStd (c : Name) : Bool := (eP.getModuleIdxFor? c).any fun mi =>
    eP.header.moduleNames[mi.toNat]?.any fun mn => !srE.contains mn && !isSelf mn mi
  let defValOf (x : Name) : Option DefinitionVal := match cP.find? x with
    | some (.defnInfo dv) => some dv
    | some (.opaqueInfo _) =>
      match cP.find? (x.str "_unsafe_rec") with | some (.defnInfo dv) => some dv | _ => none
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
          isOkUnsafeRecC eP cP p dv.type dv.levelParams) then some p else none
      | _ => none
    | n => some n
  let isDefOrOp (c : Name) : Bool := cP.find? c matches some (.defnInfo _) | some (.opaqueInfo _)
  let isCompDef (c : Name) : Bool := isNonStd c && !(c matches .str _ "_unsafe_rec") &&
    isDefOrOp c && ((auxNms c).any (IR.findEnvDecl eP · matches some (.fdecl ..)) ||
      (Compiler.LCNF.getDeclCore? eP Compiler.LCNF.baseExt c).isSome ||
      (Compiler.LCNF.getDeclCore? eP Compiler.LCNF.monoExt c).isSome ||
      (Compiler.LCNF.getSigCore? eP Compiler.LCNF.impureSigExt c).isSome)
  let isBadUnsafe (c : Name) : Bool := isBadUnsafePrimC c || (isNonStd c && (
    ((Compiler.getImplementedBy? eP c).any fun im => !Std3GuardCEmit.isGenCtorIdxImplE eP cP c im)
    || match cP.find? c with
    | some (.defnInfo dv) => dv.safety == .unsafe &&
        !Std3GuardCEmit.isGenCtorIdxImplTargetE eP cP c && !isSafeKeyedInitDefC cP dv
    | some (.opaqueInfo ov) =>
      (ov.isUnsafe && !(ov.type.isAppOfArity ``KeyedDeclsAttribute 1 && hasInitAttr eP c)) ||
      match cP.find? (c.str "_unsafe_rec") with
      | some _ => !isOkUnsafeRecC eP cP c ov.type ov.levelParams | none => !hasInitAttr eP c
    | some ci => ci.isUnsafe | none => false))
  let mut (todoSet, seenK, indSeeds, q, modSet) :
    HashSet Name × HashSet Name × Array Name × Array Name × HashSet Name := ({}, {}, #[], #[], {})
  for (m, roots) in visM do
    let some mi := eP.getModuleIdx? m | return some m
    if isSelf m mi then continue else modSet := modSet.insert m
    for s in roots do
      if (s matches .str _ "_unsafe_rec") || isBadUnsafe s then return some s
      if !seenK.contains s then
        seenK := seenK.insert s; q := q.push s
        if isCompDef s then todoSet := todoSet.insert s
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
        indSeeds := indSeeds.push d
        if !seenK.contains d then
          seenK := seenK.insert d
          if isCompDef d then todoSet := todoSet.insert d; q := q.push d
          else if isDefOrOp d then q := q.push d
  if todoSet.isEmpty && indSeeds.isEmpty then return none
  let (todoMods, ck) := (modSet.toArray.qsort Name.lt,
    (sp, ← (modSet.toArray.qsort Name.lt).mapM (modFileStampC sp eP getModIR)))
  let okCached := (← metaIrOkCaC.atomically (return (← get)[ck]?)).getD {}
  if todoSet.all okCached.contains && indSeeds.all okCached.contains then return none
  let (eClean0, isNSIdx) := (← finMetaExtsC eP srE true,
    fun i => !(eP.header.moduleNames[i]?.any srE.contains))
  let (bE, mE, sE, fE) := (Compiler.LCNF.baseExt, Compiler.LCNF.monoExt,
    Compiler.LCNF.impureSigExt, Compiler.LCNF.UnreachableBranches.functionSummariesExt)
  let eClean := Std3GuardCEmit.prepCleanMetaE eP eClean0 cP isNSIdx bE mE
  if !indSeeds.isEmpty then
    let badInds ← verInds eClean srE indSeeds; if !badInds.isEmpty then return some badInds[0]!
  let todoModIdxs : HashSet Nat := todoMods.foldl (init := {}) fun s m =>
    (eP.getModuleIdx? m).elim s (s.insert ·.toNat)
  let mkOld ext := Std3GuardCEmit.buildOldPureByOwnerE ext eP cP todoModIdxs.contains
    todoSet.contains (metaOwnerOfC cP)
  let (oldBByOw, oldMByOw) := (mkOld bE, mkOld mE)
  let repOf (c : Name) : Name := (defValOf c).elim c fun dv => unRec (dv.all.headD c)
  let mut (grpMap, allReps) : HashMap Name (Array Name) × Array Name := ({}, #[])
  for c in todoSet do
    let r := repOf c; if !grpMap.contains r then
      let ms := (defValOf r).elim #[r] fun dv => (dv.all.toArray.map unRec).filter todoSet.contains
      grpMap := grpMap.insert r (if ms.isEmpty then #[r] else ms); allReps := allReps.push r
  let mut (visD, sortedReps) : HashMap Name UInt8 × Array Name := ({}, #[])
  for r0 in allReps do
    if visD.contains r0 then continue
    let mut dfs : Array (Name × Bool) := #[(r0, false)]
    while !dfs.isEmpty do
      let (u, done) := dfs.back!; dfs := dfs.pop
      if done then if visD[u]? != some 2 then
        visD := visD.insert u 2; if grpMap.contains u then sortedReps := sortedReps.push u
      else if !visD.contains u then
        visD := visD.insert u 1; dfs := dfs.push (u, true)
        for mc in grpMap[u]?.getD #[u] do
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
  let pubMetaRef ← IO.mkRef ({} : HashMap Name (Option Environment))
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
  let mut (eCur, ePubMask?, ePubAll?, pubTr, verIr) : Environment × Option Environment ×
      Option Environment × Bool × HashSet Name := (eClean, none, none, false, {})
  let mut modHint : HashMap Name (Bool × Bool × Bool) := {}
  for r in sortedReps do
    let grp := grpMap[r]!; let cM := eP.getModuleIdxFor? grp[0]!
    let gMod := cM.bind (eP.header.moduleNames[·.toNat]?) |>.getD eP.header.mainModule
    let gSet : HashSet Name := grp.foldl (·.insert ·) {}
    let keepK (k : Name) : Bool := gSet.contains k || (isAux k && gSet.contains (metaOwnerOfC cP k))
    let mut ows : Array Name := #[]
    for c in grp do
      for ow in Std3GuardCEmit.collectForeignClosedOwnersE eP cP c isCompDef (metaOwnerOfC cP) do
        if !ows.contains ow && !gSet.contains ow then ows := ows.push ow
    let tryG (eBase : Environment) (warm : Array Name) (noEC noRe : Bool) :
        IO (Option (Environment × HashSet Name)) := do
      let o1 := if noEC then Compiler.LCNF.compiler.extract_closed.set default false else default
      let opts := if noRe then Compiler.LCNF.compiler.reuse.set o1 false else o1
      let ctx : Core.Context :=
        { fileName := "<meta-init-ir>", fileMap := default, options := opts, maxHeartbeats := 0 }
      let mut eT := resetE eBase gMod; let oldIR := IR.declMapExt.getState eT
      for ow in warm do
        try eT := (← (Core.CoreM.toIO (ctx := ctx) (s := { env := eT })) <|
          Compiler.LCNF.CompilerM.run (Compiler.LCNF.PassManager.run #[ow] opts)).2.env
        catch _ => pure ()
      if grp.any (isSparseCasesOn eT ·) then eT := spReset eT
      try
        let (_, st) ← (Core.CoreM.toIO (ctx := ctx) (s := { env := eT })) <|
          Compiler.LCNF.CompilerM.run (Compiler.LCNF.PassManager.run grp opts)
        let irSt := IR.declMapExt.getState st.env
        let irPairVer (r1 r2 : Name) : Option (HashSet Name) := Id.run do
          let mut (stk, vis, chk) :
              Array (Name × Name) × HashSet (Name × Name) × HashSet Name := (#[(r1, r2)], {}, {})
          while !stk.isEmpty do
            let (f1, f2) := stk.back!; stk := stk.pop
            if vis.contains (f1, f2) then continue else vis := vis.insert (f1, f2)
            let isNewF2 := (irSt.find? f2).isSome && (oldIR.find? f2).isNone
            let ow1 := metaOwnerOfC cP f1
            if f1 == f2 && f1 != r1 && !isNewF2 then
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
        let mut newVer : HashSet Name := {}
        for c in grp do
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
    let ord := match modHint[gMod]? with | some h => #[h] ++ ord0.filter (· != h) | none => ord0
    for (uO, nE, nR) in ord do if okE?.isNone then
      if uO then
        if !pubTr then pubTr := true; if let some ep ← loadPubAll then
          ePubAll? := some ep; ePubMask? := some (ovWith eCur ep none)
        if let some epm := ePubMask? then
          okE? ← tryM (Std3GuardCEmit.patchSameModOvE bE mE sE fE epm eCur cM) nE nR
      else okE? ← tryM eCur nE nR
      if okE?.isSome then modHint := modHint.insert gMod (uO, nE, nR)
    if okE?.isNone then if let some ep ← getPubMeta gMod then
      let eM := ovWith eCur ep cM
      for (nE, nR) in #[(false, false), (true, false), (true, true)] do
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
/-- Verify `.c` files and `@[init]` C-body allowlist; return non-trivial runtime/meta CAFs. -/
def checkModulesC (sp : SearchPath) (eP : Environment) (srE : HashSet Name)
    (getModIR : Nat → Array IR.Decl) (getModInits : Nat → Array (Name × Name))
    (isAllowedInitMod : Name → Bool) (cJobs : Array (Nat × Name))
    (verInds : Environment → HashSet Name → Array Name → IO (Array Name)) :
    IO (Except Name (Array (Nat × Name × Array Name × Array Name) × Option Environment)) := do
  let (nW, stepC) := (min 4 cJobs.size, chkModC sp eP getModIR getModInits isAllowedInitMod)
  let runW (w : Nat) := do
    let mut (j, accI, accC) :=
      (w, (#[] : Array (Name × MCData)), (#[] : Array (Nat × Name × Array Name × Array Name)))
    while j < cJobs.size do
      let (i, m) := cJobs[j]!; j := j + max 1 nW; let (b?, d?, rtNT, mtNT) ← stepC i m
      if let some bC := b? then return (some bC, accI, accC)
      if let some dC := d? then accI := accI.push (m, dC)
      if !rtNT.isEmpty || !mtNT.isEmpty then accC := accC.push (i, m, rtNT, mtNT)
    return (none, accI, accC)
  let mut (initModsC, cafJobs) : Array (Name × MCData) ×
      Array (Nat × Name × Array Name × Array Name) := (#[], #[])
  if nW <= 1 then match ← runW 0 with
    | (some bC, _, _) => return .error bC | (none, accI, accC) => initModsC := accI; cafJobs := accC
  else for tk in ← (Array.range nW).mapM fun w => IO.asTask (prio := .dedicated) (runW w) do
    match ← IO.ofExcept tk.get with
    | (some bC, _, _) => return .error bC
    | (none, accI, accC) => initModsC := initModsC ++ accI; cafJobs := cafJobs ++ accC
  if initModsC.isEmpty then return .ok (cafJobs, none)
  let mut symM : HashMap String (Name × Name) := {}
  for h : j in [:eP.header.moduleNames.size] do
    let mj := eP.header.moduleNames[j]; if srE.contains mj then continue
    for nm in (eP.header.moduleData[j]?.elim #[] (·.constNames)) do
      symM := symM.insert (cSymOf eP nm) (mj, nm)
    for d in getModIR j do symM := symM.insert (cSymOf eP d.name) (mj, d.name)
  let (stdIrRef, visM) := (← IO.mkRef (none : Option (HashSet String × HashMap String UInt64)),
    ← IO.mkRef ({} : HashMap Name (HashSet Name)))
  let getStdSyms := do (← stdIrRef.get).getDM do
    let s := buildStdIrSymsC eP getModIR srE; stdIrRef.set (some s); pure s
  for (m, dC) in initModsC do for fn in dC.iCalls do if (← chkSafeInitC sp eP getModIR getModInits
      isAllowedInitMod symM getStdSyms visM dC 16 fn #[] {}).isNone then return .error m
  return (← verifyMetaInitDeclsC sp eP srE getModIR (← visM.get) verInds).elim
    (.ok (cafJobs, none)) .error
end
end LeanQbe.T.Native.Std3GuardCInit
