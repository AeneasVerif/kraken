module
public import Lean
public import scripts.AuditAxiomsC
import scripts.AuditAxiomsCEmit
import LeanQbe.T.Native.Std3GuardElab
set_option autoImplicit false
namespace AuditAxiomsCInit
open Lean Std AuditAxiomsC
private abbrev SS := HashSet String
private abbrev MS (α : Type) := HashMap String α
open LeanQbe.T.Native.Std3Guard (allowedStd3Axioms classifySpecialImpl isImpureInitDecl isPanicLeaf)
private def eraseUsedCloses (cl : Std.HashMap String Nat) (ts : Array String) :=
  if cl.isEmpty then cl else ts.foldl (init := cl) fun m t => if m.contains t then m.erase t else m
private partial def isPureTrivialFn (dC : ModCData) (fuel : Nat) (allowHelpers : Bool)
    (fnSym : String) (initParams : Array String) (allowExtGlob : Bool := true)
    (isMetaRef : String → Bool := fun _ => false) :
    StateM (Std.HashMap String (Option Bool)) (Option Bool) := do
  if let some hit := (← get)[fnSym]? then return hit
  let some bd := if fuel == 0 then none else dC.fnMap[fnSym]? | return none
  modify (·.insert fnSym none)
  let (eS, eM, eC) : SS × MS Nat × MS (Nat × Nat × Nat) := ({}, {}, {})
  let mut (vals, globVars, ctors, closes, arrs, retOk, retArr) := (eS, eS, eC, eM, eM, false, false)
  for p in initParams do vals := vals.insert p; globVars := globVars.insert p
  let hP (o p w : String) := o.startsWith p && (w.splitOn " ").contains (o.drop p.length).toString
  let isPureOp1 (op : String) := hP op "lean_" ("box box_uint32 box_uint64 box_usize box_float" ++
    " box_float32 unsigned_to_nat cstr_to_nat nat_to_int int_neg int8_of_nat int16_of_nat" ++
    " int32_of_nat int64_of_nat isize_of_nat uint8_of_nat uint16_of_nat uint32_of_nat" ++
    " uint64_of_nat usize_of_nat float_of_nat float32_of_nat uint32_of_nat_mk uint64_of_nat_mk" ++
    " mk_io_user_error") || hP op "l_Lean_" ("Name_mkStr1 mkAtom mkIdent mkNatLit mkBVar" ++
    " Level_ofNat Level_succ___override Expr_sort___override MessageData_ofFormat") ||
    #["l_String_toRawSubstring_x27", "l_Array_mkArray1___redArg"].contains op
  let isPureOpN (op : String) := hP op "lean_" ("nat_add nat_sub nat_mul nat_pow nat_shiftl" ++
    " uint32_lor uint32_land uint32_shift_left uint64_lor uint64_land uint64_shift_left" ++
    " float_of_scientific mk_string_unchecked mk_array") || hP op "l_Lean_" ("mkConst mkApp" ++
    " Expr_const___override Expr_app___override mkAppB mkApp3 mkApp4 mkApp5 mkApp6 mkLambda" ++
    " mkForall Name_str___override Name_num___override") ||
    hP op "l_Lean_Name_mkStr" "2 3 4 5 6 7 8" || hP op "l_Lean_Syntax_node" "1 2 3 4 5 6 7 8 9 10"
    || #["l_BitVec_ofNat", "l_List_appendTR___redArg"].contains op ||
    (op.startsWith "l_Array_mkArray" && op.endsWith "___redArg" &&
      ("2 3 4 5 6 7 8".splitOn " ").contains ((op.drop 15).dropEnd 9).toString)
  let pA (vs : SS) a := isNumLitC a || vs.contains a || (a.startsWith "\"" && a.endsWith "\"")
  let uA (m : MS Nat) a := (m[a]?).elim m fun r => if r >= 999999 then m else m.insert a (r - 1)
  for ln0 in bd.splitOn "\n" do
    let ln := ln0.trimAscii.toString; if (parseDeclLine ln).isSome then continue
    if let some (isDec, rcOp, rcV, rcK) := parseRcLine ln then
      if globVars.contains rcV && isDec then return none
      if !isDec then ctors := ctors.erase rcV; closes := closes.erase rcV
      if let some rc := arrs[rcV]? then if rc < 999999 then
        if rcOp == "lean_inc" || rcOp == "lean_inc_ref" then arrs := arrs.insert rcV (rc + 1)
        else if rcOp == "lean_inc_n" || rcOp == "lean_inc_ref_n" then
          if let some k := rcK.toNat? then arrs := arrs.insert rcV (rc + k)
        else if isDec then arrs := arrs.insert rcV (rc - 1)
      continue
    if ln == "{" || ln == "}" then closes := {}; continue
    if ln.isEmpty || ln == "_start:" || ln.startsWith "static " || ln.startsWith "LEAN_EXPORT " then
      continue
    if retOk then return none
    let ts := stripConstCast dC {} (tokC ln); if ts.size >= 4 && ts[1]! == "=" then
      let v := ts[0]!; if !v.startsWith "v_" || vals.contains v then return none
      ctors := ctors.erase v; closes := closes.erase v; arrs := arrs.erase v
      globVars := globVars.erase v
    match ts with
    | #[v, "=", lit, ";"] =>
      if !v.startsWith "v_" then return none
      closes := closes.erase lit; ctors := ctors.erase lit
      if isNumLitC lit || dC.ptrMap.contains lit || vals.contains lit then
        vals := vals.insert v; if globVars.contains lit then globVars := globVars.insert v
        if let some rc := arrs[lit]? then if rc >= 1 then arrs := (uA arrs lit).insert v 1
        if (dC.ptrMap[lit]?.bind fun g0 => dC.valMap[g0]?.map (·.1)) == some "lean_array_object"
          then arrs := arrs.insert v 999999
      else if isCIdent lit && (allowExtGlob || isMetaRef lit ||
          #["l_Lean_NameSet_empty", "l_Lean_ShareCommon_objectFactory"].contains lit) then
        vals := vals.insert v; globVars := globVars.insert v
      else return none
    | #[v, "=", "-", lit, ";"] =>
      if !v.startsWith "v_" || !isNumLitC lit then return none else vals := vals.insert v
    | #[v, "=", op, "(", "&", s1, ",", "&", sO, ",", iS, ")", ";"] =>
      if !v.startsWith "v_" || !op.startsWith "lean_" || !op.endsWith "_once" ||
          sO != s1 ++ "_once" || iS != "_init_" ++ s1 then return none
      let some isArr ← isPureTrivialFn dC (fuel - 1) allowHelpers ("_init_" ++ s1) #[]
          allowExtGlob isMetaRef | return none
      vals := vals.insert v; if isArr then arrs := arrs.insert v 999999
    | #[v, "=", "l_Array_mkArray0___redArg", "(", ")", ";"] =>
      if !v.startsWith "v_" then return none else vals := vals.insert v; arrs := arrs.insert v 1
    | #[v, "=", op, "(", a, ")", ";"] =>
      if !v.startsWith "v_" then return none else closes := closes.erase a; ctors := ctors.erase a
      if isPureOp1 op && pA vals a then
        vals := vals.insert v; arrs := uA arrs a
        if op == "l_Array_mkArray1___redArg" then arrs := arrs.insert v 1
      else if op == "lean_mk_empty_array_with_capacity" && (isNumLitC a || vals.contains a) then
        vals := vals.insert v; arrs := arrs.insert v 1
      else if allowHelpers && !op.startsWith "_init_" && pA vals a && dC.fnMap.contains op then
        let some ps := parseFnParams dC.fnMap[op]! | return none
        if ps.size != 1 then return none
        let some isArr ← isPureTrivialFn dC (fuel - 1) true op ps allowExtGlob isMetaRef
          | return none
        vals := vals.insert v; arrs := uA arrs a; if isArr then arrs := arrs.insert v 1
      else return none
    | #[v, "=", "lean_array_push", "(", a, ",", b, ")", ";"] =>
      if !v.startsWith "v_" || !vals.contains b then return none
      closes := (closes.erase a).erase b; ctors := (ctors.erase a).erase b
      if (arrs[a]?.getD 0) == 0 then return none
      arrs := (uA (uA arrs a) b).insert v 1; vals := vals.insert v
    | #["lean_ctor_set", "(", rv, ",", idx, ",", fv, ")", ";"] =>
      let (some (nN, _, _), some iN) := (ctors[rv]?, idx.toNat?) | return none
      if iN >= nN || !vals.contains fv || rv == fv then return none
      closes := closes.erase fv; ctors := ctors.erase fv; arrs := uA arrs fv
    | #["lean_ctor_set", "(", rv, ",", idx, ",", "lean_box", "(", "0", ")", ")", ";"] =>
      if !(ctors[rv]?.any fun (nN, _, _) => idx.toNat?.any (· < nN)) then return none
    | #["lean_ctor_set_usize", "(", rv, ",", idx, ",", fv, ")", ";"] =>
      if !(vals.contains fv || isNumLitC fv) || !(ctors[rv]?.any fun (nN, nU, _) =>
          idx.toNat?.any fun i => nN <= i && i < nN + nU) then return none
    | #[v, "=", "lean_alloc_closure", "(", "(", "void", "*", ")", "(", fn, ")", ",", ar, ",",
        nf, ")", ";"] =>
      let (some _, some nfN) := (ar.toNat?, nf.toNat?) | return none
      if !v.startsWith "v_" || !isCIdent fn then return none
      vals := vals.insert v; closes := closes.insert v nfN
    | #["lean_closure_set", "(", rv, ",", idx, ",", fv, ")", ";"] =>
      if !vals.contains fv || rv == fv || !(closes[rv]?.any fun nfN => idx.toNat?.any (· < nfN))
        then return none
      closes := closes.erase fv; ctors := ctors.erase fv; arrs := uA arrs fv
    | #["lean_closure_set", "(", rv, ",", idx, ",", "lean_box", "(", lit, ")", ")", ";"] =>
      if !isNumLitC lit || !(closes[rv]?.any fun nfN => idx.toNat?.any (· < nfN)) then return none
    | #["return", v, ";"] =>
      if !vals.contains v then return none
      else closes := closes.erase v; retOk := true; retArr := arrs.contains v
    | _ =>
      if ts.size >= 10 && ts[0]!.startsWith "v_" && ts[1]! == "=" && ts[2]! == "lean_alloc_ctor"
        then
        let some (_, nN, nU, scN) := parseCtorAllocArgsA (ts.extract 2 ts.size) | return none
        vals := vals.insert ts[0]!; ctors := ctors.insert ts[0]! (nN, nU, scN)
      else if ts.size >= 8 && ts[0]!.startsWith "v_" && ts[1]! == "=" && ts[3]! == "(" &&
          ts[ts.size - 2]! == ")" && ts[ts.size - 1]! == ";" then
        let (op, inner) := (ts[2]!, ts.extract 4 (ts.size - 2))
        if inner.size % 2 == 0 || !((List.range inner.size).all fun k =>
            if k % 2 == 0 then pA vals inner[k]! else inner[k]! == ",") then return none
        closes := eraseUsedCloses closes inner
        for k in [:inner.size] do if k % 2 == 0 then ctors := ctors.erase inner[k]!
        if isPureOpN op then
          for k in [:inner.size] do if k % 2 == 0 then arrs := uA arrs inner[k]!
          vals := vals.insert ts[0]!
          if op == "lean_mk_array" || op.startsWith "l_Array_mkArray" then
            arrs := arrs.insert ts[0]! 1
        else if allowHelpers && !op.startsWith "_init_" && dC.fnMap.contains op then
          let some ps := parseFnParams dC.fnMap[op]! | return none
          if ps.size != (inner.size + 1) / 2 then return none
          let some isArr ← isPureTrivialFn dC (fuel - 1) true op ps allowExtGlob isMetaRef
            | return none
          for k in [:inner.size] do if k % 2 == 0 then arrs := uA arrs inner[k]!
          vals := vals.insert ts[0]!; if isArr then arrs := arrs.insert ts[0]! 1
        else return none
      else if ts.size >= 8 && ts[0]!.startsWith "lean_ctor_set_" && ts[1]! == "(" &&
          ts[3]! == "," && ts[ts.size - 4]! == "," && ts[ts.size - 2]! == ")" &&
          ts[ts.size - 1]! == ";" then
        let (some (nN, nU, scN), width) := (ctors[ts[2]!]?, scalarSetWidthA ts[0]!) | return none
        let some off := if width > 0 then parseScalarOff? (nN + nU) (ts.extract 4 (ts.size - 4))
          else none | return none
        if off + width > scN || !(vals.contains ts[ts.size - 3]! || isNumLitC ts[ts.size - 3]!)
          then return none
      else return none
  let res := if retOk then some retArr else none; modify (·.insert fnSym res); return res
private def isMetaIoRef (env : Environment) (nm : Name) : Bool × Bool :=
  if !Lean.isMarkedMeta env nm then (false, false) else (env.find? nm).elim (false, false) fun ci =>
    let r := ci.type.isAppOf ``IO.Ref || ci.type.isAppOf ``ST.Ref
    (r, r && ci.type.getAppArgs.back?.any (·.isAppOf ``Array))
private def collectStaticFuns (dC : ModCData) (rootSym : String) : Array String := Id.run do
  let mut (stk, seen, out) : Array String × SS × Array String := (#[rootSym], {}, #[])
  while !stk.isEmpty do
    let x := stk.back!; stk := stk.pop; if seen.contains x then continue else seen := seen.insert x
    if let some t := dC.ptrMap[x]? then if !seen.contains t then stk := stk.push t
    if let some f := dC.valFun[x]? then if !out.contains f then out := out.push f
    if let some rs := dC.valRefs[x]? then for r in rs do if !seen.contains r then stk := stk.push r
  return out
private partial def collectInitFnCbsGo (dC : ModCData) (isMetaRef : String → Bool) (fuel : Nat)
    (fnSym : String) (active : Std.HashSet String) :
    StateM (Std.HashMap String (Array String × Bool)) (Option (Array String × Bool × Bool)) := do
  if active.contains fnSym then return some (#[], false, true)
  if let some hit := (← get)[fnSym]? then return some (hit.1, hit.2, false)
  let some bd := if fuel == 0 then none else dC.fnMap[fnSym]? | return none
  let (active', pushAll) := (active.insert fnSym, fun (a xs : Array String) =>
    xs.foldl (fun acc x => if acc.contains x then acc else acc.push x) a)
  let mut (out, hasR, hitCyc) : Array String × Bool × Bool := (#[], false, false)
  for ln0 in bd.splitOn "\n" do match stripConstCast dC {} (tokC ln0.trimAscii.toString) with
    | #[_, "=", lit, ";"] =>
      if dC.ptrMap.contains lit then out := pushAll out (collectStaticFuns dC lit)
      else if isMetaRef lit then hasR := true
    | #[_, "=", "lean_alloc_closure", "(", "(", "void", "*", ")", "(", fn, ")", ",", _, ",",
        _, ")", ";"] => if isCIdent fn && !out.contains fn then out := out.push fn
    | #[_, "=", _, "(", "&", s1, ",", "&", _, ",", _, ")", ";"] =>
      let some (cs, r, c) ← collectInitFnCbsGo dC isMetaRef (fuel - 1) ("_init_" ++ s1) active'
        | return none
      out := pushAll out cs; hasR := hasR || r; hitCyc := hitCyc || c
    | ts => if ts.size >= 6 && ts[0]!.startsWith "v_" && ts[1]! == "=" && ts[3]! == "(" &&
        ts[ts.size - 2]! == ")" && ts[ts.size - 1]! == ";" && !ts[2]!.startsWith "_init_" &&
        dC.fnMap.contains ts[2]! then
      let some (cs, r, c) ← collectInitFnCbsGo dC isMetaRef (fuel - 1) ts[2]! active' | return none
      out := pushAll out cs; hasR := hasR || r; hitCyc := hitCyc || c
  if !hitCyc then modify (·.insert fnSym (out, hasR))
  return some (out, hasR, hitCyc)
private def collectInitFnCbs (dC : ModCData) (isMetaRef : String → Bool) (fuel : Nat)
    (fnSym : String) :=
  ((collectInitFnCbsGo dC isMetaRef fuel fnSym {}).run' {}).map fun (a, b, _) => (a, b)
private def propCbsA (dC : ModCData) (isMR : String → Bool) (pToks : Array (Array String))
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
        if dC.ptrMap.contains lt then
          let (m', c) := mC vCbs v (collectStaticFuns dC lt); vCbs := m'; chg := chg || c
        if isMR lt then let (s', c) := aT vRefT v; vRefT := s'; chg := chg || c
        let (m', s', c) := prop v lt vCbs vRefT chg; vCbs := m'; vRefT := s'; chg := c
      | #[v, "=", _, "(", "&", s1, ",", "&", _, ",", _, ")", ";"] => if v.startsWith "v_" then
        let some (cs, rt) := collectInitFnCbs dC isMR 256 ("_init_" ++ s1) | none
        let (m', c1) := mC vCbs v cs; vCbs := m'; chg := chg || c1
        if rt then let (s', c2) := aT vRefT v; vRefT := s'; chg := chg || c2
      | #[v, "=", "lean_alloc_closure", "(", "(", "void", "*", ")", "(", fn, ")", ",", _, ",", _,
          ")", ";"] => if v.startsWith "v_" then
        let (m', c) := mC vCbs v #[fn]; vCbs := m'; chg := chg || c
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
          let (m1, s1, c1) := prop r a vCbs vRefT chg
          let (s2, c2) := aT s1 v; let (s3, c3) := aT s2 r
          let (m2, s4, c4) := if op == "lean_st_ref_swap" then prop v r m1 s3 (c1 || c2 || c3)
            else (m1, s3, c1 || c2 || c3)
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
private def lookupSymMod (symM : MS (Name × Name)) (s : String) : Option (Name × Name) :=
  symM[s]? <|> (if s.endsWith "___boxed" then let b := (s.dropEnd 8).toString
    symM[b]? <|> (if b.endsWith "___redArg" then symM[(b.dropEnd 9).toString]? else none)
  else if s.endsWith "___redArg" then symM[(s.dropEnd 9).toString]? else none)
private def isSafeAttrLeanPrimA (op : String) : Bool := op.startsWith "lean_" &&
  let r := (op.drop 5).toString
  let hP p (w : String) := r.startsWith p && (w.splitOn " ").contains (r.drop p.length).toString
  let has (w : String) := (w.splitOn " ").contains r
  (r.startsWith "apply_" && ((r.drop 6).toString.toNat?.any fun n => 1 <= n && n <= 16)) ||
  has ("inc inc_ref inc_n inc_ref_n dec dec_ref dec_ref_known del_object is_exclusive is_scalar" ++
    " mark_persistent obj_tag obj_tag_nat alloc_ctor ctor_set ctor_set_tag ctor_release" ++
    " ctor_get alloc_closure closure_set closure_get box unbox unsigned_to_nat uint64_to_nat" ++
    " cstr_to_nat mk_string_unchecked float_of_nat float32_of_nat mk_array mk_empty_byte_array" ++
    " mk_empty_array_with_capacity name_eq name_hash_ptr find_expr replace_expr local_ctx_find" ++
    " infer_type whnf kernel_whnf kernel_is_def_eq kernel_check st_mk_ref mk_io_user_error" ++
    " internal_panic_unreachable") ||
  hP "array_" ("get_size size fget fget_borrowed get get_borrowed uget uget_borrowed fset set" ++
    " uset push pop mk to_list propagate_mark") || hP "byte_array_" "get size push mk" ||
  hP "st_ref_" "get set put take reset swap ptr_eq" ||
  hP "io_result_" "is_ok is_error get_value mk_ok mk_error" ||
  hP "string_" ("append dec_eq dec_lt hash length utf8_byte_size utf8_get utf8_get_fast" ++
    " utf8_next utf8_next_fast utf8_prev utf8_at_end utf8_extract push data mk") ||
  hP "expr_" ("eqv equal hash has_loose_bvar consume_type_annotations instantiate1 instantiate" ++
    " instantiate_rev abstract abstract_range lift_loose_bvars lower_loose_bvars") ||
  #["usize", "uint8", "uint16", "uint32", "uint64", "float", "float32"].any (fun t =>
    r == "ctor_get_" ++ t || r == "ctor_set_" ++ t || r == t ++ "_once" || r == "obj_once" ||
    (t != "uint8" && t != "uint16" && (r == "box_" ++ t || r == "unbox_" ++ t))) ||
  hP "nat_" ("add sub mul div mod pow gcd log2 shiftl shiftr lor land lxor dec_eq dec_le dec_lt" ++
    " to_int") || hP "usize_" ("add sub mul div mod land lor xor shift_left shift_right dec_eq" ++
    " dec_lt dec_le of_nat to_nat mix_hash") || #["uint8_", "uint16_", "uint32_", "uint64_"].any
    (hP · ("of_nat of_nat_mk to_nat to_usize add sub mul dec_eq dec_lt dec_le land lor xor" ++
      " shift_left shift_right mix_hash"))
private def isExplicitSafeLeanDeclA (mj uOwn : Name) : Bool :=
  let (s, hasP) := (uOwn.toString, fun (p w : String) =>
    uOwn.toString.startsWith p && (w.splitOn " ").contains (uOwn.toString.drop p.length).toString)
  if mj == `Lean.Environment then s.startsWith "Lean.ConstantInfo." || s == "Lean.isPrivateName" ||
    hasP "Lean.Environment." ("contains find? getModuleIdxFor? header isProjectionFn setExporting"
      ++ " setRecordingDeps mainModule imports allImportedModuleNames isModule")
  else if mj == `Lean.Attributes then
    #[`Lean.instBEqAttributeKind.beq, `Lean.AttributeKind.beq].contains uOwn
  else if mj == `Lean.ScopedEnvExtension then false
  else if #[`Lean.CoreM, `Lean.MonadEnv, `Lean.ResolveName, `Lean.ReservedNameAction,
      `Lean.Elab.InfoTree.Main, `Lean.Log].contains mj then
    hasP "Lean." ("Elab.realizeGlobalConstNoOverloadWithInfo realizeGlobalConstNoOverload" ++
      " throwError throwErrorAt throwUnknownConstant throwUnknownConstantAt" ++
      " throwUnknownIdentifierAt replaceRef getEnv modifyEnv getRef getOptions getCurrNamespace" ++
      " getOpenDecls withRef withOptions Core.checkSystem logWarning logWarningAt logInfo" ++
      " logInfoAt logError logErrorAt Exception.isRuntime")
  else if #[`Lean.Meta.Basic, `Lean.Meta.WHNF, `Lean.Meta.InferType].contains mj then
    hasP "Lean.Meta." ("Config.toKey forallTelescopeReducingAuxAux forallTelescopeReducingImp" ++
      " withLocalDeclImp forallTelescope forallTelescopeReducing withLocalDecl isProp whnfR" ++
      " whnf inferType")
  else if mj == `Lean.Util.Recognizers then hasP "Lean.Expr."
    "isEq eq? iff? not? and? arrow? app1? app2? app3? app4? nat?"
  else if mj == `Lean.ReducibilityAttrs then
    #[`Lean.getReducibilityStatusCore, `Lean.instBEqReducibilityStatus.beq].contains uOwn
  else (mj == `Lean.Structure && uOwn == `Lean.getStructureInfo?) ||
    (mj == `Lean.ProjFns && uOwn == `Lean.Environment.isProjectionFn)
private def isSafeLeanZeroArgA (uOwn : Name) : Bool := let s := uOwn.toString
  s.startsWith "Lean." && (("Options.empty instInhabitedExpr unknownIdentifierMessageTag" ++
    " NameSet.empty NameMap.empty Level.zero MessageData.nil Syntax.missing SourceInfo.none" ++
    " PersistentHashMap.mkEmptyEntriesArray").splitOn " ").contains (s.drop 5).toString
private def isBadAttrStdTypeConstA (d : Name) : Bool :=
  #[`IO, `BaseIO, `Task, `ShareCommon, `Lake].contains d.getRoot || d == `System.FilePath ||
  d == `Lean.Dynlib || (("Std.Internal.UV. Std.Net. Std.Sync. Std.Http. Std.Async. Std.Time." ++
    " Lean.Compiler. Lean.Server. Lean.Widget. Lean.Elab.Frontend Lean.Elab.Command").splitOn
    " ").any (d.toString.startsWith ·)
private def stripAuxSuffixA : Name → Name
  | .str p "_boxed" | .str p "_redArg" => stripAuxSuffixA p | n => n
private def isSafeAttrStdDeclA (env : Environment) (mj : Name) (d : IR.Decl) : Bool :=
  let (nm, base) := (d.name, (nameAfterLastAtC d.name).getD d.name)
  let own0 := if (env.find? nm).isSome then nm else irOwnerOfC env base
  let own := if own0 == Name.anonymous then stripAuxSuffixA base else own0
  let (uNm, uOwn) := (Lean.privateToUserName nm, Lean.privateToUserName own)
  let badRoot (n : Name) :=
    #[`IO, `BaseIO, `EIO, `ST, `Task, `System, `Lake, `ShareCommon].contains n.getRoot
  if badRoot nm || badRoot own || badRoot uNm || badRoot uOwn ||
      (mj.getRoot == `Lean && d.params.isEmpty && !isSafeLeanZeroArgA uOwn) then false else
    let hasBadSub (s : String) := (("dbgTrace dbgSleep dbgStackTrace profileit loadDynlib" ++
      " loadPlugin writeModule readModule importModules runFrontend addDecl addAndCompile" ++
      " compileDecl evalConst evalExpr evalDecl enableInitializers setImplementedBy setExtern" ++
      " unsafe Unsafe initFn panic").splitOn " ").any fun k => (s.splitOn k).length > 1
    let badName := isImpureInitDecl own || isPanicLeaf own ||
      (("sorryAx Lean.ofReduceBool Lean.trustCompiler ptrAddrUnsafe withPtrAddr withPtrEq" ++
        " withPtrEqDecEq timeit allocprof withIsExclusive Lean.Order.fix").splitOn " ").contains
        own.toString || hasBadSub nm.toString || hasBadSub own.toString || hasBadSub uOwn.toString
    if badName then false else if isExactAllowLeanModA mj then isExplicitSafeLeanDeclA mj uOwn
    else match env.find? own with
      | none => #[(`Lean.Expr, `Lean.Expr.getAppArgsAux)].contains (mj, uOwn)
      | some ci =>
        let isSpec4 := match own with
          | .str b "_override" => classifySpecialImpl (fun _ => true)
              (fun d => (env.getModuleIdxFor? d).bind (env.header.moduleNames[·.toNat]?)) b own == 4
          | _ => false
        if (ci.isUnsafe && !isSpec4) || (ci.isAxiom && (Lean.getOriginalConstKind? env own).all
            (fun k => k != .defn && k != .thm && k != .opaque) &&
            !allowedStd3Axioms.contains own) then false
        else !ci.type.foldConsts false (fun d b => b || isBadAttrStdTypeConstA d)
private def buildStdIrSyms (env : Environment) (getModIR : Nat → Array IR.Decl)
    (trustedStd : Std.HashSet Name) : Std.HashSet String × Std.HashMap String UInt64 :=
  let st : Std.HashSet String := Id.run do
    let mut st : Std.HashSet String := {}; for h : j in [:env.header.moduleNames.size] do
      let mj := env.header.moduleNames[j]
      if trustedStd.contains mj && isSafeAttrStdModA mj then for d in getModIR j do
        if isSafeAttrStdDeclA env mj d then st := st.insert (cSymOf env d.name)
    return st
  (st, buildStdApMaskA env getModIR trustedStd isSafeAttrStdModA st)
private def isSafeAttrStdGlobA (g : String) : Bool := g.startsWith "l_Lean_" &&
  (("Options_empty instInhabitedExpr unknownIdentifierMessageTag NameSet_empty" ++
    " ShareCommon_objectFactory Level_zero").splitOn " ").contains (g.drop 7).toString
private def isAttrLocalOrKw (tk : String) : Bool := tk.startsWith "v_" || tk.startsWith "_tmp_" ||
  (("if else switch case default goto return break sizeof void double float uint8_t uint16_t" ++
    " uint32_t uint64_t size_t lean_object _start _args").splitOn " ").contains tk
private def splitCallArgsA (ts : Array String) : Option (Array (Array String)) := Id.run do
  if ts.size < 6 || ts[1]? != some "=" || ts[3]? != some "(" || ts[ts.size - 2]? != some ")" ||
      ts[ts.size - 1]? != some ";" then return none
  let mut (d, cur, out) : Nat × Array String × Array (Array String) := (0, #[], #[])
  for k in [4 : ts.size - 2] do
    let tk := ts[k]!; if tk == "(" then d := d + 1; cur := cur.push tk
    else if tk == ")" then if d == 0 then return none else d := d - 1; cur := cur.push tk
    else if tk == "," && d == 0 then out := out.push cur; cur := #[] else cur := cur.push tk
  return if d != 0 then none else some (if !cur.isEmpty || !out.isEmpty then out.push cur else out)
private def nthCallArgA (ts : Array String) (idx : Nat) : Option String := (splitCallArgsA ts).bind
  fun args => args[idx]?.bind fun a => if a.size == 1 && isCIdent a[0]! then some a[0]! else none
private def gatedEnvExtOpInfoA (s : String) : Option (Nat × UInt8) :=
  let mP (p : String) (xs : Array (String × Nat × UInt8)) :=
    xs.findSome? fun (k, v) => if p ++ k == s then some v else none
  mP "l___private_Lean_Environment_0__Lean_EnvExtension_" #[("modifyStateCore", (1, 1)),
    ("modifyStateCore___redArg", (0, 1)), ("panicUnloggedWrite", (1, 1)),
    ("panicUnloggedWrite___redArg", (0, 1)), ("getState", (2, 1)),
    ("getStateUnsafe___redArg", (1, 1)), ("getStateUnsafe", (2, 1))] <|>
  let mk (pre : String) (xs : Array (String × Nat × UInt8)) := mP ("l_Lean_" ++ pre) xs
  mk "EnvExtension_" #[("setState___redArg", (0, 1)), ("setState", (1, 1))] <|>
  mk "PersistentEnvExtension_" #[("addEntry___redArg", (0, 2)), ("addEntry", (3, 2)),
    ("getState___redArg", (1, 2)), ("getState", (4, 2))] <|>
  mk "SimplePersistentEnvExtension_" #[("addEntry___redArg", (0, 2)), ("addEntry", (2, 2)),
    ("getState___redArg", (1, 2)), ("getState", (3, 2))] <|>
  mk "ScopedEnvExtension_" #[("addEntry___redArg", (0, 3)), ("addEntry", (3, 3)),
    ("addCore___redArg", (1, 3)), ("addCore", (4, 3)), ("getState___redArg", (1, 3)),
    ("getState", (4, 3))] <|>
  mk "SimpleScopedEnvExtension_" #[("getState___redArg", (1, 3)), ("getState", (3, 3))]
private partial def fnRetExtKindA (dC : ModCData) (fnSym : String) (fuel : Nat) : UInt8 := Id.run do
  let some bd := dC.fnMap[fnSym]? | return 0
  let some ps := parseFnParams bd | return 0
  let mut (bad, cnt, tokLs) : SS × MS Nat × Array (Array String) := ({}, {}, #[])
  for p in ps do bad := bad.insert p; cnt := cnt.insert p 1
  for ln0 in (bd.splitOn "\n").drop 1 do
    let ln := ln0.trimAscii.toString
    if (parseDeclLine ln).isSome || (parseRcLine ln).isSome || ln.isEmpty || ln == "_start:" ||
        ln == "{" || ln == "}" then continue
    if ln == "else" || ln.endsWith ":" then return 0
    let ts := stripConstCast dC {} (tokC ln)
    if ts[0]? == some "(" || (ts.filter (· == ";")).size > 1 || ts.any (fun t =>
        #["{", "}", "if", "else", "goto", "switch", "while", "for", "?", ":", "lean_ctor_release",
          "lean_del_object"].contains t) then return 0
    for k in [:ts.size] do if ts[k]! == "=" then
      let (prev, nxt) :=
        (if k > 0 then ts[k - 1]! else "", if k + 1 < ts.size then ts[k + 1]! else "")
      if prev != "=" && prev != "!" && prev != "<" && prev != ">" && nxt != "=" then
        if k != 1 || !isCIdent prev then return 0
        let n := cnt[prev]?.getD 0 + 1; cnt := cnt.insert prev n
        if n > 1 then bad := bad.insert prev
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
      let isSetOp := ts.any fun t => t.startsWith "lean_ctor_set" || t == "lean_closure_set"
      if isSetOp && (ts.size < 6 || ts[1]! != "(" || !fresh.contains ts[2]! || regKd.contains ts[2]!
          || (grpOf alias ts[2]!).any regKd.contains ||
          !(ts[0]!.startsWith "lean_ctor_set" || ts[0]! == "lean_closure_set")) then return 0
      let mut inCall := false; for k in [:ts.size] do
        let t := ts[k]!; if t == "(" then inCall := true
        else if inCall && t.startsWith "v_" && (!isSetOp || k > 2) then for a in grpOf alias t do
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
          else if fuel > 0 && dC.fnMap.contains op then fnRetExtKindA dC op (fuel - 1) else 0
        if k != 0 && !bad.contains v then regKd := regKd.insert v k else bad := bad.insert v
      else if ts.size >= 3 && ts[0]!.startsWith "v_" && ts[1]! == "=" then bad := bad.insert ts[0]!
  return retKd?.getD 0
private def verifiedExtInitKindA (dC : ModCData) (lit : String) : UInt8 :=
  let allP := dC.rtInitPairs ++ dC.mtInitPairs ++ dC.allInitPairs
  match allP.find? (fun p => p.2 == some lit) with
  | some (fnSym, _) => fnRetExtKindA dC fnSym 8 | none => 0
private abbrev MetaModStampA := Name × Nat × Nat × UInt64 × Int × UInt32 × UInt64 × Int × UInt32
private def modFileStampA (sp : SearchPath) (env : Environment) (getModIR : Nat → Array IR.Decl)
    (m : Name) : IO MetaModStampA := do
  let stat (p? : Option System.FilePath) : IO (UInt64 × Int × UInt32) := match p? with
    | some p => try let md ← p.metadata; pure (md.byteSize, md.modified.sec, md.modified.nsec)
                catch _ => pure (0, 0, 0) | none => pure (0, 0, 0)
  let (cc, ic) := (env.getModuleIdx? m).elim (0, 0) fun mi =>
    (env.header.moduleData[mi.toNat]?.elim 0 (·.constNames.size), (getModIR mi.toNat).size)
  let (cS, oS) := (← stat (← findModCPathA sp m), ← stat (← sp.findWithExt "olean" m))
  return (m, cc, ic, oS.1, oS.2.1, oS.2.2, cS.1, cS.2.1, cS.2.2)
private initialize modCStructOkMu : Std.Mutex (Std.HashSet (SearchPath × MetaModStampA × Nat)) ←
  Std.Mutex.new {}
private def checkModCStructCached (env : Environment) (getModIR : Nat → Array IR.Decl)
    (i : Nat) (m : Name) (dC : ModCData) (owned : Std.HashMap String (Name × IR.Decl))
    (extDecls : Std.HashSet String) (inits : Array (Name × Name)) : IO (Option String) := do
  let sp ← Lean.searchPathRef.get; let key := (sp, ← modFileStampA sp env getModIR m, dC.fnMap.size)
  if ← modCStructOkMu.atomically (return (← get).contains key) then return none
  if let some err := checkModCStructAndDeps env getModIR i m dC owned extDecls inits then
    return some err
  modCStructOkMu.atomically (modify fun s => (if s.size >= 4096 then {} else s).insert key)
  return none
private def loadVerifiedModA (env : Environment) (getModIR : Nat → Array IR.Decl)
    (getModInits : Nat → Array (Name × Name)) (calMod : Name) : IO (Option ModCData) := do
  let some mi := env.getModuleIdx? calMod | return none
  let pkg? := env.getModulePackageByIdx? mi.toNat
  let some calDC ← loadModC calMod (calMod == `LeanQbeNative && pkg? == some "leanqbe_native") pkg?
    | return none
  if !calDC.initOk then return none
  let .ok (own, extD) := buildModOwnedIR env getModIR mi.toNat | return none
  if (← checkModCStructCached env getModIR mi.toNat calMod calDC own extD
      (getModInits mi.toNat)).isSome then return none else return some calDC
private def isScalarCTyInitA (t : String) : Bool :=
  #["uint8_t", "uint16_t", "uint32_t", "uint64_t", "size_t", "double", "float"].contains t
private def metaOwnerOfA (cP : Kernel.Environment) (nm : Name) : Name :=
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
    if r != .anonymous then r else rO (AuditAxiomsCEmit.stripHygAuxE b)
private def isBadUnsafePrimA (u : Name) : Bool :=
  #[`unsafeCast, `unsafeIO, `unsafeBaseIO, `unsafeEIO, `unsafeST, `ptrAddrUnsafe].contains u
private partial def parseNameLitA (e0 : Expr) : Option Name :=
  let e := e0.consumeMData; let (fn, as) := (e.getAppFn.consumeMData, e.getAppArgs)
  if fn.isConstOf ``Name.anonymous && as.isEmpty then some .anonymous
  else if fn.isConstOf ``Name.str && as.size == 2 then
    match parseNameLitA as[0]!, as[1]!.consumeMData with
    | some p, .lit (.strVal s) => some (.str p s) | _, _ => none
  else if fn.isConstOf ``Name.num && as.size == 2 then
    match parseNameLitA as[0]!, as[1]!.consumeMData with
    | some p, .lit (.natVal k) => some (.num p k) | _, _ => none
  else match fn.constName? with
    | some (.str (.str (.str .anonymous "Lean") "Name") s) =>
      if s.startsWith "mkStr" && (s.drop 5).toString.toNat? == some as.size && as.size > 0 then
        as.foldlM (init := Name.anonymous) fun acc a => match a.consumeMData with
          | .lit (.strVal seg) => some (.str acc seg) | _ => none
      else none
    | _ => none
private def isSafeKeyedInitDefA (cP : Kernel.Environment) (dv : DefinitionVal) : Bool :=
  let ki := ``KeyedDeclsAttribute.init; let noK (e : Expr) := !e.getUsedConstants.contains ki
  dv.levelParams.isEmpty && dv.type.isAppOfArity ``IO 1 &&
  dv.type.appArg!.isAppOfArity ``KeyedDeclsAttribute 1 &&
  match dv.type.appArg!.appArg!.consumeMData with
  | .const vtNm [] => (cP.find? vtNm).isSome && (dv.value.getUsedConstants.all fun u =>
      !isBadUnsafePrimA u && (u == ki || !(cP.find? u).any (·.isUnsafe))) &&
    let rec okE : Nat → Expr → Bool
      | 0, _ => false
      | d + 1, e0 =>
        let e := e0.consumeMData; let (fn, as) := (e.getAppFn.consumeMData, e.getAppArgs)
        if fn.isConstOf ki then as.size == 3 && as[0]!.consumeMData == .const vtNm [] && noK as[2]!
          && (let df := as[1]!.consumeMData; let dfAs := df.getAppArgs
           df.getAppFn.consumeMData.isConstOf ``KeyedDeclsAttribute.Def.mk && dfAs.size == 7 &&
           dfAs[0]!.consumeMData == .const vtNm [] && parseNameLitA dfAs[1]! == some .anonymous &&
           parseNameLitA dfAs[4]! == some vtNm && noK dfAs[5]! && noK dfAs[6]!)
        else if noK e then true else match e with
          | .letE _ _ v b _ => noK v && okE d (b.instantiate1 v) | .lam _ _ b _ => okE d b
          | _ => false
    !noK dv.value && okE 32 dv.value
  | _ => false
private def isOkUnsafeRecA (env : Environment) (cP : Kernel.Environment) (c : Name) (ty : Expr)
    (lps : List Name) : Bool := let ur := c.str "_unsafe_rec"; match cP.find? ur with
  | some (.defnInfo uv) => uv.safety != .unsafe && uv.type == ty && uv.levelParams == lps &&
      !Lean.isExtern env ur && (Lean.Compiler.getImplementedBy? env ur).isNone &&
      !uv.value.getUsedConstants.any isBadUnsafePrimA | _ => false
private def hasUnsafeRecA : Name → Bool
  | .str p "_boxed" | .str p "_redArg" => hasUnsafeRecA p | .str _ "_unsafe_rec" => true
  | _ => false
private def recMetaVisA (env : Environment) (symToMod : Std.HashMap String (Name × Name))
    (visM : IO.Ref (Std.HashMap Name (Std.HashSet Name))) (fnSym : String) : IO Bool := do
  let key := if fnSym.startsWith "_init_" then (fnSym.drop 6).toString else fnSym
  let some (mj, nm) := lookupSymMod symToMod key | return true
  let cP := env.checked.get; let c := metaOwnerOfA cP nm
  if hasUnsafeRecA nm || hasUnsafeRecA c then return false
  let ib? := Lean.Compiler.getImplementedBy? env c
  let okCtorIb := ib?.any fun im => AuditAxiomsCEmit.isGenCtorIdxImplE env cP c im
  if c == .anonymous || Lean.isExtern env c || (ib?.isSome && !okCtorIb) then return false
  let addV (m : Name) (c : Name) := visM.modify fun mp => mp.insert m ((mp[m]?.getD {}).insert c)
  if okCtorIb then
    if #[c, c.str "_redArg", c.str "_boxed"].any (IR.findEnvDecl env · |>.isSome) then return false
    addV mj (c.str "_impl"); return true
  match cP.find? c with
  | some (.defnInfo dv) =>
    if (dv.safety == .unsafe && !AuditAxiomsCEmit.isGenCtorIdxImplTargetE env cP c &&
        !isSafeKeyedInitDefA cP dv) || dv.value.getUsedConstants.any isBadUnsafePrimA then
      return false
    addV mj c; return true
  | some (.opaqueInfo ov) =>
    if ov.isUnsafe || !isOkUnsafeRecA env cP c ov.type ov.levelParams then return false
    addV mj c; return true
  | some (.ctorInfo cv) =>
    let some d := IR.findEnvDecl env nm | return false
    let (isB, uD?) := match nm with
      | .str p "_boxed" => (true, IR.findEnvDecl env p) | _ => (false, none)
    let sB? := (Lean.Compiler.LCNF.getSigCore? env Lean.Compiler.LCNF.impureSigExt d.name).map
      (·.params.map (·.borrow))
    if !AuditAxiomsCEmit.verifyCtorIrE cP c isB d uD? none sB? then return false
    addV mj cv.induct; return true
  | some (.inductInfo _) =>
    if (IR.findEnvDecl env nm).isSome then return false else addV mj c; return true
  | _ => return false
private def envParamKindA (t0 : Expr) : UInt8 := match t0.consumeMData with
  | .forallE .. => 0
  | e1 =>
    let (fn, as) := (e1.getAppFn.consumeMData.constName?, e1.getAppArgs)
    let hasE (x : Expr) := x.getUsedConstants.any fun u => #[`Lean.Environment,
      `Lean.Kernel.Environment, `Lean.VisibilityMap, `Lean.Core.State].contains u
    let hasR (x : Expr) := x.getUsedConstants.any (#[`ST.Ref, `IO.Ref, `Std.Mutex].contains ·)
    if fn == some `ST.Ref || fn == some `IO.Ref || fn == some `Std.Mutex then 7
    else if fn == some `Lean.Core.State then 4
    else if fn.any (#[`Lean.Environment, `Lean.Kernel.Environment, `Lean.VisibilityMap].contains ·)
      then 5
    else if fn == some ``Prod && as.size == 2 then match hasE as[0]!, hasE as[1]! with
      | true, false => 16 | false, true => 17 | true, true => 6
      | false, false => if hasR e1 then 7 else 0
    else if hasE e1 then 6 else if hasR e1 then 7 else 0
private def seedEnvParamsA (env : Environment) (symToMod : MS (Name × Name)) (fnSym : String)
    (nPs : Nat) : Array (Nat × UInt8) := Id.run do
  let some (_, nm0) := lookupSymMod symToMod fnSym | return #[]
  let nm := match nm0 with
    | .str (.str p "_redArg") "_boxed" | .str p "_redArg" | .str p "_boxed" => p | u => u
  let rec doms : Expr → Array Expr → Array Expr
    | .forallE _ d b _, acc => doms b (acc.push d) | _, acc => acc
  let isEr (t : Expr) := let t' := t.consumeMData
    t'.isSort || t'.isConstOf ``lcVoid || t'.isConstOf ``lcErased
  let ts : Array Expr := match Compiler.LCNF.getDeclCore? env Compiler.LCNF.baseExt nm with
    | some d => if d.params.size == nPs then d.params.map (·.type) else
        let f := (d.params.map (·.type)).filter (!isEr ·); if f.size == nPs then f else #[]
    | none => (env.checked.get.find? nm).elim #[] fun ci => doms ci.type #[]
  if ts.size != nPs then return #[]
  return (Array.range nPs).foldl (init := #[]) fun acc i =>
    let k := envParamKindA ts[i]!; if k > 0 then acc.push (i, k) else acc
private def isPureMetaDataOpA (op : String) : Bool :=
  (("lean_infer_type lean_whnf l_Lean_Elab_realizeGlobalConstNoOverload l_Lean_Meta_whnf" ++
    " l_Lean_realizeGlobalConstNoOverload l_Lean_Meta_inferType l_Lean_Meta_isProp" ++
    " l_Lean_Core_checkSystem l_Lean_throw l_Lean_log").splitOn " ").any (op.startsWith ·)
private def isMetaHoOpA (op : String) : Bool :=
  (("l_Lean_Meta_forallTelescope l___private_Lean_Meta_Basic_0__Lean_Meta_forallTelescope" ++
    " l_Lean_Meta_withLocalDecl l___private_Lean_Meta_Basic_0__Lean_Meta_withLocalDecl" ++
    " l_Lean_withRef l_Lean_withOptions").splitOn " ").any (op.startsWith ·)
private def isStdMsgFnA (env : Environment) (symToMod : MS (Name × Name)) (fnSym : String)
    (nPs : Nat) : Bool × UInt8 :=
  let stripB : Name → Name
    | .str (.str p "_redArg") "_boxed" | .str p "_redArg" | .str p "_boxed" => p | u => u
  let rec cod : Expr → Expr | .forallE _ _ b _ => cod b | e => e.consumeMData
  let (cP, fn?) := (env.checked.get, lookupSymMod symToMod fnSym)
  let okExc (e0 : Expr) : Bool := let e := cod e0; let as := e.getAppArgs
    e.getAppFn.consumeMData.isConstOf `EST.Out && as.size == 3 &&
    as[0]!.consumeMData.isConstOf `Lean.Exception && (as[1]!.consumeMData.isConstOf
      ``lcAny || as[1]!.consumeMData.isConstOf ``IO.RealWorld) &&
    (as[2]!.isBVar || as[2]!.consumeMData.isConstOf ``lcErased ||
      isSafeExtTyA cP {} 48 as[2]! false) && !e.getUsedConstants.any (#[`Lean.Environment,
      `Std.Mutex, `Lean.Kernel.Environment, `Lean.Core.State, `Lean.VisibilityMap, `ST.Ref,
      `IO.Ref, `Lean.Core.Context].contains ·)
  (fn?.any fun (_, nm) => let (u, own) := (stripB nm, metaOwnerOfA cP nm)
    let pfx? := ("throwError throwErrorAt throwUnknownConstant throwUnknownConstantAt" ++
      " throwUnknownIdentifierAt").splitOn " " |>.find?
        (nm.toString.startsWith <| "Lean." ++ · ++ "._at_")
    (cP.find? nm).isNone && (cP.find? u).isNone &&
    pfx?.any (fun p => (cP.find? ((`Lean).str p)).isSome) && own != .anonymous &&
    (cP.find? own).isSome && !own.toString.startsWith "Lean." &&
    (Compiler.LCNF.getDeclCore? env Compiler.LCNF.baseExt u).any (okExc ·.type),
   fn?.elim 0 fun (_, nm) => (cP.find? (stripB nm)).elim 0 (isPureRetTyA cP nPs ·.type))
private partial def hasBadEnvExtDeclA (cP : Kernel.Environment) (nm : Name) : Bool :=
  let p0 := Expr.sort .zero; let skip (fn : Name) := let s := fn.toString
    (s.startsWith "Lean." && (("KeyedDeclsAttribute AttributeImpl Environment Meta.SimpExtension" ++
      " Meta.Simp.SimprocExtension Meta.Sym.Simp.SymSimpExtension Core.State Meta.State Expr" ++
      " Core.Context Meta.Context Syntax MessageData Name NameSet").splitOn " "
      ).contains (s.drop 5).toString) || (("Nat Int Bool Char String ByteArray Unit PUnit Empty" ++
      " UInt8 UInt16 UInt32 UInt64 USize Float Float32 BitVec Fin").splitOn " ").contains s
  let rec codT (e : Expr) : Expr := match e.consumeMData with | .forallE _ _ b _ => codT b | e => e
  let rec hT (e : Expr) : Bool := match e.consumeMData with
    | .sort l => !l.isZero | .app f x | .lam _ f x _ | .forallE _ f x _ => hT f || hT x | _ => false
  let rec go (f : Nat) (e0 : Expr) : StateM (HashSet Expr) Bool := let e := e0.consumeMData; do
    if (← get).contains e then return false else if f == 0 then return true
    modify (·.insert e); let f' := f - 1; match e with
    | .forallE _ d b _ | .lam _ d b _ => go f' d <||> go f' (b.instantiate1 p0)
    | .letE _ t v b _ => go f' t <||> go f' v <||> go f' (b.instantiate1 v) | .proj _ _ b => go f' b
    | _ =>
      let (fn?, as) := (e.getAppFn.consumeMData.constName?, e.getAppArgs)
      let (kd, ar) := extKindArA fn?
      if kd > 0 then return !(as.size == ar && as.all (isSafeExtTyA cP {} 48 · false))
      for a in as do if ← go f' a then return true
      if fn?.any skip then return false
      match fn?.bind cP.find? with
      | some (.defnInfo dv) => if isSortDomA cP 8 dv.type || hT (codT dv.type) then
          go f' (betaAppA dv.value as 0) else pure false
      | some (.inductInfo i) => if as.size < i.numParams || codT i.type == p0 then pure false else
        i.ctors.anyM fun cn => match cP.find? cn with
        | some (.ctorInfo cv) =>
          let rec inst (k : Nat) (t : Expr) := if k < i.numParams then match t.consumeMData with
            | .forallE _ _ b _ => inst (k + 1) (b.instantiate1 as[k]!) | _ => none else some t
          let rec chkF (t : Expr) : StateM (HashSet Expr) Bool := match t.consumeMData with
            | .forallE _ d b _ => go f' d <||> chkF (b.instantiate1 p0) | _ => pure false
          (inst 0 cv.type).elim (pure false) chkF
        | _ => pure false
      | _ => pure false
  (cP.find? nm).any fun ci => (go 64 ci.type).run' {}
private structure AttrScanA where
  (badAssign mkRefs stTakeVars ctxRefVars knownClos nonLoc tag1Ctors retagged : SS)
  (assignCnt : MS Nat) (stTakeSrc : MS String) (closNf : MS (Nat × Nat)) (localClos : MS SS)
  (extSrcs copySrcs : Array (String × String)) (projSrcs : Array (String × String × Nat × Bool))
  (storeSrcs : Array (String × String × Nat)) (setTargets : Array String)
  (callSrcs : Array (String × String × Array (Array String)))
  (applySites : Array (String × Array (Array String)))
private def scanAttrLinesA (allLines : List (Array String)) (bad0 nonLoc0 : SS) (cnt0 : MS Nat)
    (st0 ctx0 kc0 : SS) : Option AttrScanA := do
  let eS : SS := {}; let mut (badAssign, assignCnt, extSrcs, copySrcs, projSrcs, storeSrcs,
    stTakeVars, mkRefs, ctxRefVars, knownClos, nonLoc, tag1Ctors, retagged) := (bad0, cnt0, #[],
      #[], #[], #[], st0, eS, ctx0, kc0, nonLoc0, eS, eS)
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
    if ts.size >= 6 && ts[0]!.startsWith "lean_ctor_set" && ts[1]? == some "(" && isCIdent ts[2]!
      then setTargets := setTargets.push ts[2]!
    if ts.size >= 6 && isCIdent ts[0]! && ts[1]? == some "=" && ts[3]? == some "(" then
      if let some args := splitCallArgsA ts then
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
      if isCIdent c && isCIdent val then if let some i := iS.toNat? then
        storeSrcs := storeSrcs.push (c, val, i)
    | _ => pure ()
    for k in [:ts.size] do if ts[k]! == "=" then
      let prev := if k > 0 then ts[k - 1]! else ""
      let nxt := if k + 1 < ts.size then ts[k + 1]! else ""
      if prev != "=" && prev != "!" && prev != "<" && prev != ">" && nxt != "=" then
        if k >= 1 && isCIdent prev then
          let n := assignCnt[prev]?.getD 0 + 1; assignCnt := assignCnt.insert prev n
          if n > 1 || k != 1 then badAssign := badAssign.insert prev
        if k != 1 then
          let okT := (k == 3 && ts.size == 9 && ts[0]! == "lean_object" && ts[1]! == "*" &&
              ts[2]!.startsWith "v_" && ts[4]! == "_args" && ts[5]! == "[" &&
              ts[6]!.toNat?.isSome && ts[7]! == "]" && ts[8]! == ";") ||
            (k == 3 && ts[0]! == "lean_object" && ts[1]! == "*" && ts[2]!.startsWith "_tmp_") ||
            (k == 2 && isScalarCTyInitA ts[0]! && ts[1]!.startsWith "_tmp_")
          if !okT then none else if k >= 1 && isCIdent prev then nonLoc := nonLoc.insert prev
        else match ts with
        | #[v, "=", g, ";"] =>
          if isCIdent g && !isAttrLocalOrKw g then
            extSrcs := extSrcs.push (v, g); nonLoc := nonLoc.insert v
          else if g.startsWith "v_" then copySrcs := copySrcs.push (v, g)
          else badAssign := badAssign.insert v; nonLoc := nonLoc.insert v
        | #[v, "=", "lean_ctor_get", "(", w, ",", iS, ")", ";"] =>
          nonLoc := nonLoc.insert v
          if isCIdent w then if let some fi := iS.toNat? then
            projSrcs := projSrcs.push (v, w, fi, fi == 0 && tag0Stk.any (· == some w))
          else badAssign := badAssign.insert v
        | _ =>
          badAssign := badAssign.insert prev
          if !(ts matches #[_, "=", "lean_alloc_closure", "(", "(", "void", "*", ")", "(", _, ")",
            ",", _, ",", _, ")", ";"]) then nonLoc := nonLoc.insert prev
  return ⟨badAssign, mkRefs, stTakeVars, ctxRefVars, knownClos, nonLoc, tag1Ctors, retagged,
    assignCnt, stTakeSrc, closNf, localClos, extSrcs, copySrcs, projSrcs, storeSrcs, setTargets,
    callSrcs, applySites⟩
private partial def isAttrCbFnC (env : Environment) (getModIR : Nat → Array IR.Decl)
    (getModInits : Nat → Array (Name × Name)) (symToMod : Std.HashMap String (Name × Name))
    (stdIrSyms : Std.HashSet String × Std.HashMap String UInt64)
    (visM : IO.Ref (Std.HashMap Name (Std.HashSet Name)))
    (cycRef : IO.Ref (Std.HashSet (String × Array (Nat × UInt8)) ×
      Std.HashMap (String × Array (Nat × UInt8)) (UInt8 × UInt64))) (dC : ModCData) (fuel : Nat)
    (fnSym : String) (vis : Std.HashMap (String × Array (Nat × UInt8)) (UInt8 × UInt64 × Bool))
    (goodParams : Array (Nat × UInt8) := #[]) : IO (Option (UInt8 × UInt64)) := do
  let visKey := (fnSym, goodParams); let (curA, curOM) : UInt8 × UInt64 ← match vis[visKey]? with
    | some (a, om, true) => cycRef.modify fun (c, m) => (c.insert visKey, m); return some (a, om)
    | some (a, om, false) => pure (a, om)
    | none => if let some r := (← cycRef.get).2[visKey]? then return some r else pure (0, 0)
  if fuel == 0 || !(← recMetaVisA env symToMod visM fnSym) then return none
  let loadVer := loadVerifiedModA env getModIR getModInits
  let (dC', bd) ← match dC.fnMap[fnSym]? with
    | some b => pure (dC, b)
    | none => match lookupSymMod symToMod fnSym with
      | some (calMod, _) =>
        let some calDC ← loadVer calMod | return none
        match calDC.fnMap[fnSym]? with | some b => pure (calDC, b) | none => return none
      | none => return none
  let some fnPs := parseFnParams bd | return none
  let vis := vis.insert visKey (curA, curOM, true)
  let chkFn (tDC : ModCData) (fn : String) (gPs : Array (Nat × UInt8) := #[]) :=
    if tDC.fnMap.contains fn || (lookupSymMod symToMod fn).isSome then
      isAttrCbFnC env getModIR getModInits symToMod stdIrSyms visM cycRef tDC (fuel - 1) fn vis gPs
    else pure (if stdIrSyms.1.contains fn then some (if isStdEnvGetA fn then 2 else 0, 0) else none)
  let allLines := ((bd.splitOn "\n").drop 1).map
    (stripConstCast dC' {} <| tokC ·.trimAscii.toString)
  let e0 : SS := {}; let mut (bad0, nonLoc0, st0, ctx0, kc0, envVars, wrapEnvVars, excOutVars,
    goodExt, cnt0, wrapIdx) := (e0, e0, e0, e0, e0, e0, e0, e0, ({} : MS UInt8), ({} : MS Nat),
      ({} : MS (HashSet Nat)))
  let seeded := seedEnvParamsA env symToMod fnSym fnPs.size; for idx in [:fnPs.size] do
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
    if !hasEnvP then if let some k := extK? then
      goodExt := goodExt.insert p k; bad0 := bad0.erase p
  let some sc := scanAttrLinesA allLines bad0 nonLoc0 cnt0 st0 ctx0 kc0 | return none
  let (badAssign, assignCnt, extSrcs, copySrcs, projSrcs, storeSrcs, callSrcs, setTargets,
    applySites, closNf, tag1Ctors) := (sc.badAssign, sc.assignCnt, sc.extSrcs, sc.copySrcs,
      sc.projSrcs, sc.storeSrcs, sc.callSrcs, sc.setTargets, sc.applySites, sc.closNf, sc.tag1Ctors)
  let mut (stTakeVars, mkRefs, ctxRefVars, knownClos, nonLoc, mutRefVars, stFieldVars, excValVars,
    pureOkVars, retagged, localClos, stTakeSrc) := (sc.stTakeVars, sc.mkRefs, sc.ctxRefVars,
      sc.knownClos, sc.nonLoc, e0, e0, e0, e0, sc.retagged, sc.localClos, sc.stTakeSrc)
  for (v, g) in extSrcs do if !badAssign.contains v then
    if let some (calMod, nm) := lookupSymMod symToMod g then
      let k0 := envExtKindA env nm; if k0 > 0 then
        let d2? ← if dC'.initVals.contains g then pure (some dC') else loadVer calMod
        if d2?.any fun d2 => d2.initVals.contains g && verifiedExtInitKindA d2 g == k0 then
          goodExt := goodExt.insert v k0
  let (isUserFn, cpS, insM, mSrc) := (
    fun (op : String) => dC'.fnMap.contains op || (lookupSymMod symToMod op).isSome,
    fun (s : Std.HashSet String) (v w : String) => if s.contains w then s.insert v else s,
    fun (m w : Std.HashSet String) (x : String) => (m.insert x, w.insert x),
    fun (m : Std.HashMap String String) (k sr : String) => m.insert k (match m[k]? with
      | none => sr | some s0 => if s0 == sr then sr else ""))
  let mut (retCalls, stdHoTaint, doneOnce, converged) := (({} : MS _), ({} : MS _), false, false)
  let chkFnC (tDC : ModCData) (fn : String) (gPs0 : Array (Nat × UInt8) := #[]) :=
    chkFn tDC fn ((gPs0.qsort fun a b => a.1 < b.1 || (a.1 == b.1 && a.2 < b.2)).foldl (init := #[])
      fun a x => if a.back? == some x then a else a.push x)
  for _ in [:16] do
    let mut (inConv, prevSz) : Bool × Nat := (false, 0)
    for it in [:max 64 (allLines.length + 1)] do
      for (v, rk) in retCalls do
        let aB (b : UInt8) (s : Std.HashSet String) := if (rk &&& b) != 0 then s.insert v else s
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
      for (c, val, fIdx) in storeSrcs do
        if ctxRefVars.contains val then
          ctxRefVars := ctxRefVars.insert c
          if !stFieldVars.contains val then stTakeSrc := stTakeSrc.insert c ""
        if mutRefVars.contains c then (mutRefVars, wrapEnvVars) := insM mutRefVars wrapEnvVars val
        else if wrapEnvVars.contains c && ctxRefVars.contains val then
          wrapEnvVars := wrapEnvVars.insert val
        let isT1 := fIdx == 0 && tag1Ctors.contains c && assignCnt[c]? == some 1 &&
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
            !(fIdx == 0 && stTakeVars.contains c) then
          if wrapEnvVars.contains val && !envVars.contains val && isT1 then
            excOutVars := excOutVars.insert c
          else if wrapEnvVars.contains val || wrapIdx.contains val then
            wrapEnvVars := wrapEnvVars.insert c
          else wrapIdx := wrapIdx.insert c ((wrapIdx[c]?.getD {}).insert fIdx)
      for (v, op, args) in callSrcs do
        if op == "lean_st_ref_set" || op == "lean_st_ref_put" || op == "lean_st_ref_swap" then
          if let (some #[r], some #[x]) := (args[0]?, args[1]?) then
            if mutRefVars.contains r && isCIdent x then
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
          if !isPureEnvReadOpA op then
            if op.startsWith "lean_array_" && (op.splitOn "get").length > 1 && ctxRefVars.contains v
                then for tsA in args.extract 0 2 do for a in tsA do
                  if isCIdent a then ctxRefVars := ctxRefVars.insert a
            if !isUserFn op && !isStdEnvGetA op && !isPureMetaDataOpA op &&
                (gatedEnvExtOpInfoA op).isNone then
              if isMetaHoOpA op then
                let am := stdIrSyms.2[op]?.getD 0; if (Array.range args.size).any (fun j =>
                    (j >= 64 || ((am >>> j.toUInt64) &&& 1) == 1) &&
                    args[j]!.any ctxRefVars.contains) then ctxRefVars := ctxRefVars.insert v
              else if args.any (·.any ctxRefVars.contains) then ctxRefVars := ctxRefVars.insert v
            if mutRefVars.contains v then for tsA in args do for a in tsA do
              if isCIdent a && (a.startsWith "v_" || a.startsWith "_tmp_" || fnPs.contains a) then
                (mutRefVars, wrapEnvVars) := insM mutRefVars wrapEnvVars a
          if !isUserFn op && (isPureMetaDataOpA op || (isMetaHoOpA op &&
              args.any (·.any ctxRefVars.contains))) then excOutVars := excOutVars.insert v
          let hasHardEnv (a : String) := envVars.contains a || wrapEnvVars.contains a ||
            wrapIdx.contains a || stTakeVars.contains a || stFieldVars.contains a ||
            excValVars.contains a
          if retCalls.contains v || isUserFn op then pure ()
          else if isStdEnvGetA op then
            wrapEnvVars := wrapEnvVars.insert v
            if op.startsWith "l_Lean_Core_State_env" || args.any (·.any fun r =>
                wrapEnvVars.contains r || wrapIdx.contains r) then envVars := envVars.insert v
          else if !isPureEnvReadOpA op && ((isMetaHoOpA op &&
              args.any (·.any excOutVars.contains) && !args.any (·.any hasHardEnv)) ||
              (op.startsWith "lean_apply_" && args[0]?.any (·.any fun f =>
                knownClos.contains f && excOutVars.contains f && !hasHardEnv f) &&
                !(args.extract 1 args.size).any (·.any fun a =>
                  hasHardEnv a || excOutVars.contains a))) then
            excOutVars := excOutVars.insert v
          else if !isPureEnvReadOpA op && (args.any (·.any fun a =>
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
                (gatedEnvExtOpInfoA op).isSome then envVars := envVars.insert v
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
      if let some (extIdx, _) := gatedEnvExtOpInfoA op then
        if (op.splitOn "getState").length == 1 then
          let envIdx := if (op.splitOn "addCore").length > 1 then extIdx - 1 else extIdx + 1
          for j in [:args.size] do
            if j != extIdx && j != envIdx && args[j]!.any hasER then return none
      let (am, mk?) := (stdIrSyms.2[op]?.getD 0, stdModClosKA op)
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
        if !isSafeAttrLeanPrimA op || !op.endsWith "_once" || sO != s1 ++ "_once" ||
            iS != "_init_" ++ s1 then return none
        if !doneOnce then
          let some (rk, _) ← isAttrCbFnC env getModIR getModInits symToMod stdIrSyms visM cycRef
            dC' (fuel - 1) iS vis | return none
          let prev := retCalls[lhs]?.getD 0; let nxt := prev ||| rk
          if nxt != prev && isCIdent lhs then retCalls := retCalls.insert lhs nxt; newRet := true
        continue
      | #[clV, "=", "lean_alloc_closure", "(", "(", "void", "*", ")", "(", fn, ")", ",", _, ",",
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
            let (am, mk?) := (stdIrSyms.2[op]?.getD 0, stdModClosKA op)
            if (am != 0 && args.any (·.any hasER)) || mk?.isSome then
              let tk : UInt8 := mk?.getD (if args.any (·.any hasArgEnvT) then 6 else 7)
              for j in [:args.size] do if (mk?.isSome || isStdHO am j) &&
                  args[j]!.size == 1 && hasClos args[j]![0]! clV then
                clTk? := updTk clTk? tk
                for pIdx in [nf : max (nf + 1) ar] do gPs := gPs.push (pIdx, tk)
          if let some tk := stdHoTaint[clV]? then
            for pIdx in [nf : max (nf + 1) ar] do gPs := gPs.push (pIdx, tk)
          if isUserFn fn && (escSR || callSrcs.any (fun (_, op, as) =>
              isUserFn op && as.any (·.any (hasClos · clV)))) then
            let pts := (lookupSymMod symToMod fn).bind fun (_, nm) => Compiler.LCNF.getDeclCore?
              env Compiler.LCNF.monoExt (match nm with | .str p "_boxed" => p | n => n)
            for pIdx in [nf : max (nf + 1) ar] do if !(pts.any fun d => d.params.size == ar &&
                (d.params[pIdx]?).any fun p => let t := p.type.consumeMData
                  #[``lcVoid, ``IO.RealWorld, `Lean.Core.Context, `Lean.Meta.Context].any
                    t.isConstOf || isSafeExtTyA env.checked.get {} 48 t false) then
              gPs := gPs.push (pIdx, 7)
        if !isUserFn fn then
          let (am, mk?) := (stdIrSyms.2[fn]?.getD 0, stdModClosKA fn)
          if am != 0 || mk?.isSome then
            let okPap := closNf[clV]?.any fun (ar, nf) => ar <= 64 && am != 0 &&
              !(Array.range ar).any (fun j => j >= nf && isStdHO am j) &&
              (Array.range nf).all fun j => !isStdHO am j ||
                (storeSrcs.any (fun (c, _, fi) => c == clV && fi == j) &&
                 storeSrcs.all fun (c, v, fi) => !(c == clV && fi == j) || isMustLocal v)
            if !okPap then if !nonLoc.contains clV then nonLoc := nonLoc.insert clV; newRet := true
            else
              if let some tk := mk? then clTk? := updTk clTk? tk
              for (c, val, fi) in storeSrcs do
                if c == clV && !isStdHO am fi && hasER val then
                  clTk? := updTk clTk? (if hasEnvT val then 6 else 7)
              if let some tk := clTk? then for (c, val, fi) in storeSrcs do
                if c == clV && isStdHO am fi then for rt in (localClos[val]?.getD {}).toArray do
                  let nt := (updTk stdHoTaint[rt]? tk).getD tk; if stdHoTaint[rt]? != some nt then
                    stdHoTaint := stdHoTaint.insert rt nt; newRet := true
        let some (rk, om) ← chkFnC dC' fn gPs | return none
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
        if (!isUserFn fn || (rk &&& 3) != 0) && knownClos.contains clV then
          knownClos := knownClos.erase clV; newRet := true
        if rk != 0 then
          let nxt := retCalls[clV]?.getD 0 ||| ((if (rk &&& 3) != 0 then 2 else 0) ||| (rk &&& 12))
          if nxt != retCalls[clV]?.getD 0 then retCalls := retCalls.insert clV nxt; newRet := true
        continue
      | _ => pure ()
      let okGatedOp := (ts[2]?.bind gatedEnvExtOpInfoA).any fun (argIdx, reqK) =>
        (nthCallArgA ts argIdx).any fun ev => !badAssign.contains ev && goodExt[ev]? == some reqK
      let directCallGood : Array (Nat × UInt8) :=
        if ts.size >= 6 && ts[1]? == some "=" && ts[3]? == some "(" then
          (splitCallArgsA ts).elim #[] fun args => (Array.range args.size).foldl (init := #[])
            fun out j => if args[j]!.size != 1 then out else let a := args[j]![0]!
              addTs (if !badAssign.contains a then
                (goodExt[a]?).elim out fun k => out.push (j, k) else out) j a else #[]
      for k in [:ts.size] do
        let tk := ts[k]!; if tk == ")" && k + 1 < ts.size && ts[k + 1]! == "(" then return none
        if k == 2 && okGatedOp || !isCIdent tk || isAttrLocalOrKw tk then continue
        if tk.startsWith "lean_" then if !isSafeAttrLeanPrimA tk then return none
        else if tk.endsWith "_once" then return none
        else
          let inLoc := dC'.ptrMap.contains tk || dC'.fnMap.contains ("_init_" ++ tk) ||
            dC'.fnMap.contains tk || dC'.initVals.contains tk
          if inLoc || (lookupSymMod symToMod tk).isSome then
            let (tDC, nm?) ← if inLoc then pure (dC', (lookupSymMod symToMod tk).map (·.2))
              else match lookupSymMod symToMod tk with
                | some (calMod, nm) =>
                  let some calDC ← loadVer calMod | return none
                  pure (calDC, some nm)
                | none => return none
            let setR (v : String) (rk : UInt8) :=
              let prev := retCalls[v]?.getD 0; let nxt := prev ||| rk
              if nxt != prev && ts.size >= 3 && ts[1]? == some "=" && isCIdent v
              then (retCalls.insert v nxt, true) else (retCalls, newRet)
            if tDC.ptrMap.contains tk then
              if !doneOnce then for cb in collectStaticFuns tDC tk do
                let some (rk, om) ← chkFn tDC cb | return none
                if om != 0 then return none
                (retCalls, newRet) :=
                  setR ts[0]! ((if (rk &&& 11) != 0 then 2 else 0) ||| (rk &&& 4))
            else if tDC.fnMap.contains ("_init_" ++ tk) then if !doneOnce then
              let some (rk, _) ← isAttrCbFnC env getModIR getModInits symToMod stdIrSyms visM
                cycRef tDC (fuel - 1) ("_init_" ++ tk) vis | return none
              (retCalls, newRet) := setR ts[0]! rk
            else if tDC.fnMap.contains tk then
              let some (rk, om) ← chkFnC tDC tk (if k == 2 then directCallGood else #[])
                | return none
              if k == 2 then
                (retCalls, newRet) := setR ts[0]! rk
                if om != 0 then if let some args := splitCallArgsA ts then
                  for j in [:args.size] do if j >= 64 || ((om >>> j.toUInt64) &&& 1) == 1 then
                    for a in args[j]! do if !wrapEnvVars.contains a || !ctxRefVars.contains a ||
                        !mutRefVars.contains a then
                      (mutRefVars, wrapEnvVars) := insM mutRefVars wrapEnvVars a
                      ctxRefVars := ctxRefVars.insert a; newRet := true
            else
              let k0 := nm?.elim (0 : UInt8) (envExtKindA env ·)
              if !(tDC.initVals.contains tk && k0 > 0 && verifiedExtInitKindA tDC tk == k0) then
                return none
          else if stdIrSyms.1.contains tk || isSafeAttrStdGlobA tk then pure () else return none
    doneOnce := true; if !newRet then converged := true; break
  if !converged then return none
  let (isStdThrow, pureK) := isStdMsgFnA env symToMod fnSym fnPs.size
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
    return ← isAttrCbFnC env getModIR getModInits symToMod stdIrSyms visM cycRef dC' (fuel - 1)
      fnSym (vis.insert visKey (retK ||| curA, outM ||| curOM, false)) goodParams
  if !(← cycRef.get).1.any (fun k => k != visKey && vis.contains k) then
    cycRef.modify fun (c, m) => (c, m.insert visKey (retK, outM))
  return some (retK, outM)
private def pureCbOpsA (op : String) : Bool :=
  (op.startsWith "lean_" && (("box unbox box_uint32 box_uint64 box_usize unbox_uint32 unbox_uint64"
    ++ " unbox_usize unsigned_to_nat mk_string_unchecked string_append string_dec_eq string_hash"
    ++ " name_eq array_fget array_fget_borrowed array_fset array_get_size array_mk"
    ++ " array_propagate_mark array_push array_uget_borrowed array_uset mk_array"
    ++ " mk_empty_array_with_capacity nat_add nat_sub nat_mul nat_div nat_mod nat_dec_eq"
    ++ " nat_dec_le nat_dec_lt uint64_mix_hash uint64_of_nat uint64_shift_right uint64_to_usize"
    ++ " uint64_xor usize_add usize_sub usize_land usize_dec_eq usize_dec_lt usize_of_nat").splitOn
    " ").contains (op.drop 5).toString) ||
  #["l_Array_append___redArg", "l_Lean_NameSet_insert",
    "l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_NameMap_find_x3f_spec__0___redArg",
    "l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_NameMap_insert_spec__0___redArg",
    "l_Lean_Name_str___override", "l_Lean_Name_num___override",
    "l_Lean_Name_getString_x21"].contains op || (op.startsWith "l_Lean_Name_mkStr" &&
    ("1 2 3 4 5 6 7 8".splitOn " ").contains (op.drop 17).toString)
private abbrev ElseEndA := MS (Nat × Nat × Nat) × SS × SS × SS × HashSet Nat × MS SS ×
  MS (HashSet Nat) × HashSet Nat × Bool
private structure PureCbStA where
  (vals fnReset fnResetPois curKilled curFreed curReuse closedLbls lblHadTok lblOuterMut backTgts
    startFreed mutOrExclVars : SS := {}) (closes fnShv fnExAl : MS Nat := {})
  (freshCtors : MS (Nat × Nat × Nat) := {}) (killedToks mutatedToks : HashSet Nat := {})
  (gotoKilled : MS (SS × SS × HashSet Nat) := {}) (gotoReuse aliases : MS SS := {})
  (fnStk : Array BlkFrameA := #[]) (fnPend : Option Nat := none) (fnTok : Nat := 0)
  (terminated expectBrace sawStart : Bool := false) (openLbls : Array (String × Nat) := #[])
  (lblEdges : MS (Array String) := {}) (curLbl : Option String := none)
  (aliasExcl gotoMutToks : MS (HashSet Nat) := {}) (gotoAliasExcl : MS (MS (HashSet Nat)) := {})
  (pendEM lastEnd : Option ElseEndA := none) (lastPre : Option BlkFrameA := none)
private def pcbUnlinkA (al : MS SS) (v : String) :=
  al[v]?.elim al fun ps => ps.fold (init := al.erase v) fun m p => match m[p]? with
    | some s => let s' := s.erase v; if s'.isEmpty then m.erase p else m.insert p s' | none => m
private def pcbLinkA (al0 : MS SS) (lhs src : String) :=
  if lhs == src then al0 else let al := pcbUnlinkA al0 lhs; let grp := (al[src]?.getD {}).insert src
  grp.fold (init := al.insert lhs grp) fun m p => m.insert p ((m[p]?.getD {}).insert lhs)
private def pcbMrgMA {α : Type} [BEq α] [Hashable α] (a b : MS (HashSet α)) :=
  if a.isEmpty then b else if b.isEmpty then a
  else b.fold (init := a) fun m k s => m.insert k (s.fold (·.insert ·) (m[k]?.getD {}))
private def pcbIsExA (s : PureCbStA) (v : String) : Bool := !s.curKilled.contains v &&
  !s.curFreed.contains v && (s.fnExAl[v]?.any fun t => !s.killedToks.contains t &&
    s.fnStk.any (·.tok == some t))
private def pcbIsReA (s : PureCbStA) (v : String) : Bool := !s.curKilled.contains v &&
  !s.curFreed.contains v && s.curReuse.contains v && (s.fnExAl[v]?.all (!s.killedToks.contains ·))
private def pcbKillA (s : PureCbStA) (v : String) (killT isFr : Bool) : PureCbStA :=
  let kt' := s.fnExAl[v]?.elim s.killedToks fun t =>
    if killT || s.fnStk.any (·.tok == some t) || s.fnReset.contains v then s.killedToks.insert t
    else s.killedToks
  { s with
    freshCtors := s.freshCtors.erase v, closes := s.closes.erase v, killedToks := kt',
    curKilled := s.curKilled.insert v, curReuse := s.curReuse.erase v,
    curFreed := if isFr then s.curFreed.insert v else s.curFreed }
private def pcbReadAlA (s : PureCbStA) (v : String) : Option PureCbStA :=
  s.aliasExcl[v]?.elim (some s) fun tks => if tks.any s.mutatedToks.contains then none
    else some { s with killedToks := tks.fold (·.insert ·) s.killedToks }
private def pcbClrAssignA (s : PureCbStA) (v : String) (keepEx : Bool := false) : PureCbStA :=
  { s with
    vals := s.vals.insert v, closes := s.closes.erase v, freshCtors := s.freshCtors.erase v,
    curReuse := s.curReuse.erase v, fnShv := s.fnShv.erase v, curKilled := s.curKilled.erase v,
    curFreed := s.curFreed.erase v, aliases := pcbUnlinkA s.aliases v,
    aliasExcl := s.aliasExcl.erase v, fnExAl := if keepEx then s.fnExAl else s.fnExAl.erase v,
    fnReset := if keepEx then s.fnReset else s.fnReset.erase v,
    fnResetPois := if keepEx then s.fnResetPois else s.fnResetPois.insert v }
private def pcbMarkMutA (s : PureCbStA) (v : String) : PureCbStA :=
  { s with
    lblOuterMut := s.openLbls.foldl (init := s.lblOuterMut) fun a (lb, _) => a.insert lb,
    mutOrExclVars := s.mutOrExclVars.insert v,
    mutatedToks := s.fnExAl[v]?.elim s.mutatedToks s.mutatedToks.insert }
private def pcbStepCtrlA (ln : String) (s : PureCbStA) : Option (Option PureCbStA) := do
  let needB := s.fnPend.isSome || s.expectBrace || s.pendEM.isSome; if needB && ln != "{" then none
  if ln == "{" then
    let fr : BlkFrameA := ⟨if needB then s.fnPend else none, s.freshCtors, s.curReuse, s.curKilled,
      s.curFreed, s.killedToks, s.aliases, s.aliasExcl, s.mutatedToks, s.pendEM⟩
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
      else (pcbMrgMA fr.savedAliases s.aliases, pcbMrgMA fr.savedAliasExcl s.aliasExcl,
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
        (ae : MS (HashSet Nat)) (mt : HashSet Nat) (tm : Bool) (lp : Option BlkFrameA)
        (le : Option ElseEndA) := { s with
      fnStk := stk', openLbls := ol', closedLbls := cl', curLbl := curL', curKilled := k,
      curFreed := f, killedToks := kt, curReuse := r, freshCtors := fc, aliases := al,
      aliasExcl := ae, mutatedToks := mt, terminated := tm, lastPre := lp, lastEnd := le,
      closes := {} }
    match fr.elseMerge with
    | some (ifFr, ifR, ifK, ifF, ifKT, ifAl, ifAE, ifMT, ifTerm) =>
      let (k', f', kt', term') := (ifK.fold (·.insert ·) endK, ifF.fold (·.insert ·) endF,
        ifKT.fold (·.insert ·) endKT, ifTerm && s.terminated)
      let (al', ae', mt') := if term' then (fr.savedAliases, fr.savedAliasExcl, fr.savedMutToks)
        else if ifTerm then (endAl, endAE, endMT) else if s.terminated then (ifAl, ifAE, ifMT)
        else (pcbMrgMA ifAl endAl, pcbMrgMA ifAE endAE, endMT.fold (·.insert ·) ifMT)
      let r' := if ifTerm then endR else if s.terminated then ifR else ifR.fold (init := ({} : SS))
        fun a v => if endR.contains v && !k'.contains v && !f'.contains v then a.insert v else a
      let fc' : MS (Nat × Nat × Nat) := if ifTerm then endFr else if s.terminated then ifFr
        else ifFr.fold (init := ({} : MS (Nat × Nat × Nat))) fun m v info =>
          if !k'.contains v && !f'.contains v && endFr[v]? == some info then m.insert v info else m
      return some (mkEnd k' f' kt' r' fc' al' ae' mt' term' none none)
    | none => return some (mkEnd endK endF endKT endR endFr endAl endAE endMT s.terminated (some fr)
        (some (endFr, endR, endK, endF, endKT, endAl, endAE, endMT, s.terminated)))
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
  if (parseDeclLine ln).isSome then return some s
  if let some (isDec, _, rcV, _) := parseRcLine ln then
    return some (pcbKillA (← pcbReadAlA s rcV) rcV (!isDec) isDec)
  if ln == "_start:" || ln == "default:" ||
      (ln.endsWith ":" && isCIdent (ln.dropEnd 1).toString && ln.startsWith "v_") ||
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
        | some gae => if s1.terminated then gae else pcbMrgMA s1.aliasExcl gae
        | none => if s1.terminated then {} else s1.aliasExcl
      let mt' := match s1.gotoMutToks[lbl]? with
        | some gmt => if s1.terminated then gmt else s1.mutatedToks.fold (·.insert ·) gmt
        | none => if s1.terminated then {} else s1.mutatedToks
      let cr' := if s1.terminated then s1.gotoReuse[lbl]?.getD {}
        else match s1.gotoReuse[lbl]? with
          | some gr => s1.curReuse.fold (init := ({} : Std.HashSet String)) fun a x =>
              if gr.contains x then a.insert x else a | none => s1.curReuse
      s1 := { s1 with
        openLbls := s1.openLbls.push (lbl, s1.fnStk.size), curLbl := some lbl, lblHadTok := ht',
        curKilled := gv.fold (·.insert ·) s1.curKilled, aliasExcl := ae', mutatedToks := mt',
        curFreed := gf.fold (·.insert ·) s1.curFreed, curReuse := cr',
        killedToks := gt.fold (·.insert ·) s1.killedToks }
    return some { s1 with expectBrace := true, freshCtors := {}, closes := {}, terminated := false }
  if ln == "break;" then return some { s with closes := {}, terminated := true } else return none
private def pcbStepStmtA (dC' : ModCData) (symToMod : Std.HashMap String (Name × Name))
    (ln : String) (s0 : PureCbStA) (noNonFreshMut : Bool := false) :
    Option (PureCbStA × Array String) := do
  let s := { s0 with lastPre := none, lastEnd := none, pendEM := none }
  let ts := stripConstCast dC' {} (tokC ln); if ts[0]? == some "(" then none
  let pArg (vs : Std.HashSet String) (a : String) :=
    isNumLitC a || vs.contains a || (a.startsWith "\"" && a.endsWith "\"")
  let isFr (st : PureCbStA) (r : String) :=
    !st.curKilled.contains r && !st.curFreed.contains r && st.freshCtors.contains r
  let chkMut (st : PureCbStA) (r : String) (okFr : Nat × Nat × Nat → Bool) : Option PureCbStA :=
    if isFr st r then if okFr st.freshCtors[r]! then some st else none
    else if !noNonFreshMut && (pcbIsExA st r || pcbIsReA st r) then some (pcbMarkMutA st r)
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
    let gae' := s1.gotoAliasExcl.insert lb (pcbMrgMA (s1.gotoAliasExcl[lb]?.getD {}) s1.aliasExcl)
    let gmt' := s1.gotoMutToks.insert lb
      (s1.mutatedToks.fold (·.insert ·) (s1.gotoMutToks[lb]?.getD {}))
    let lr := s1.curReuse.fold (init := {}) fun a x => if pcbIsReA s1 x then a.insert x else a
    let gr' := match s1.gotoReuse[lb]? with
      | none => lr
      | some pr => pr.fold (init := {}) fun a x => if lr.contains x then a.insert x else a
    return ({ s1 with
      backTgts := bt', lblEdges := le', gotoKilled := gk', gotoAliasExcl := gae',
      gotoMutToks := gmt', gotoReuse := s1.gotoReuse.insert lb gr' }, #[])
  | #["switch", "(", "lean_obj_tag", "(", v, ")", ")"] | #["switch", "(", v, ")"] =>
    if !s.vals.contains v then none else return ({ s with closes := {}, expectBrace := true }, #[])
  | #["if", "(", "lean_obj_tag", "(", v, ")", "=", "=", n, ")"]
  | #["if", "(", v, "!", "=", n, ")"] =>
    if !s.vals.contains v || !isNumLitC n then none
    else return ({ s with closes := {}, expectBrace := true }, #[])
  | #["if", "(", v, "=", "=", n, ")"] =>
    if !s.vals.contains v || !isNumLitC n then none else
    let fp := if n == "0" then s.fnShv[v]? <|> s.fnPend else s.fnPend
    return ({ s with closes := {}, expectBrace := true, fnPend := fp }, #[])
  | #["if", "(", "lean_is_exclusive", "(", v, ")", ")"] =>
    if !s.vals.contains v then none
    let tk := s.fnTok + 1
    let ck' := if s.curFreed.contains v then s.curKilled else s.curKilled.erase v
    let ae' := (s.aliases[v]?).elim s.aliasExcl fun psA => psA.fold (init := s.aliasExcl) fun m a =>
      if a == v then m else m.insert a ((m[a]?.getD {}).insert tk)
    return ({ s with
      closes := {}, expectBrace := true, curKilled := ck', fnTok := tk, fnPend := some tk,
      fnExAl := s.fnExAl.insert v tk, aliasExcl := ae',
      mutOrExclVars := s.mutOrExclVars.insert v }, #[])
  | #["lean_del_object", "(", v, ")", ";"] =>
    if !s.vals.contains v || s.curKilled.contains v || s.curFreed.contains v then none
    let isFrDel := s.freshCtors.contains v
    if (noNonFreshMut && !isFrDel) || !(isFrDel || pcbIsExA s v || pcbIsReA s v ||
        (s.fnReset.contains v && !s.fnResetPois.contains v &&
          s.fnExAl[v]?.all (!s.killedToks.contains ·))) then none
    return (pcbKillA (if isFrDel then s else pcbMarkMutA s v) v true true, #[])
  | #["return", v, ";"] =>
    if !s.vals.contains v then none
    return ({ pcbKillA (← pcbReadAlA s v) v true false with terminated := true }, #[])
  | #[v, "=", "(", "(", "size_t", ")", n, ")", ";"] =>
    if !v.startsWith "v_" || !isNumLitC n then none else return (pcbClrAssignA s v, #[])
  | #[v, "=", lit, ";"] =>
    if !v.startsWith "v_" then none
    let s1 ← pcbReadAlA s lit; let s2 := { s1 with
      closes := (s1.closes.erase v).erase lit, fnShv := s1.fnShv.erase v,
      fnExAl := s1.fnExAl.erase v, curKilled := s1.curKilled.erase v,
      curFreed := s1.curFreed.erase v }
    if isNumLitC lit || s2.vals.contains lit || lit == "l_Lean_NameSet_empty" then
      if s2.vals.contains lit then
        let shv' := (s1.fnShv[lit]?).elim s2.fnShv (s2.fnShv.insert v)
        let (tOk, srcFr, srcRe) := (pcbIsExA s1 lit, !s1.curKilled.contains lit &&
          !s1.curFreed.contains lit && s1.freshCtors.contains lit, pcbIsReA s1 lit)
        let (ex', rst', rp') := if tOk && !s2.fnResetPois.contains v then
            (s2.fnExAl.insert v s1.fnExAl[lit]!, s2.fnReset.insert v, s2.fnResetPois)
          else (s2.fnExAl, s2.fnReset.erase v, s2.fnResetPois.insert v)
        let fc' := if srcFr then (s2.freshCtors.erase lit).insert v s1.freshCtors[lit]!
          else s2.freshCtors.erase v
        let cr' := if tOk || srcFr || srcRe then s2.curReuse.insert v else s2.curReuse.erase v
        let (al', ae0) := (pcbLinkA s2.aliases v lit, s2.aliasExcl.erase v)
        let ae' := if tOk && v != lit then
            ae0.insert lit ((ae0[lit]?.getD {}).insert s1.fnExAl[lit]!)
          else (ae0[lit]?).elim ae0 (ae0.insert v)
        return ({ s2 with
          vals := s2.vals.insert v, fnShv := shv', fnExAl := ex', fnReset := rst',
          fnResetPois := rp', freshCtors := fc', curReuse := cr', aliases := al',
          aliasExcl := ae' }, #[])
      else return (pcbClrAssignA s2 v, #[])
    else if dC'.ptrMap.contains lit then return (pcbClrAssignA s2 v, collectStaticFuns dC' lit)
    else none
  | #[v, "=", op, "(", "&", s1, ",", "&", sO, ",", iS, ")", ";"] =>
    if !v.startsWith "v_" || !op.startsWith "lean_" || !op.endsWith "_once" ||
        sO != s1 ++ "_once" || iS != "_init_" ++ s1 then none
    if (Id.run (StateT.run (s := ({} : Std.HashMap String (Option Bool)))
        (isPureTrivialFn dC' 256 true ("_init_" ++ s1) #[] false))).1.isNone then none
    let some (cbs, _) := collectInitFnCbs dC' (fun _ => false) 256 ("_init_" ++ s1) | none
    return (pcbClrAssignA s v, cbs)
  | #[v, "=", "!", "lean_is_exclusive", "(", a, ")", ";"] =>
    if !v.startsWith "v_" || !s.vals.contains a then none
    let (tk, s1) := (s.fnTok + 1, pcbClrAssignA { s with closes := s.closes.erase a } v)
    let ck' := if s.curFreed.contains a then s1.curKilled else s1.curKilled.erase a
    let ae' := (s1.aliases[a]?).elim s1.aliasExcl fun psA => psA.fold (init := s1.aliasExcl)
      fun m x => if x == a then m else m.insert x ((m[x]?.getD {}).insert tk)
    return ({ s1 with
      curKilled := ck', fnTok := tk, fnShv := s1.fnShv.insert v tk,
      fnExAl := s1.fnExAl.insert a tk, mutOrExclVars := s1.mutOrExclVars.insert a,
      aliasExcl := ae' }, #[])
  | #[v, "=", "lean_obj_tag", "(", a, ")", ";"]
  | #[v, "=", "lean_is_exclusive", "(", a, ")", ";"] =>
    if !v.startsWith "v_" || !s.vals.contains a then none
    let s1 ← pcbReadAlA s a; return (pcbClrAssignA { s1 with closes := s1.closes.erase a } v, #[])
  | #[v, "=", "lean_ctor_get", "(", a, ",", idx, ")", ";"] =>
    if !v.startsWith "v_" || !s.vals.contains a || idx.toNat?.isNone then none
    let s1 ← pcbReadAlA s a; return (pcbClrAssignA { s1 with closes := s1.closes.erase a } v, #[])
  | #[v, "=", "lean_alloc_closure", "(", "(", "void", "*", ")", "(", fn, ")", ",", a0, ",",
      nf, ")", ";"] =>
    let (some _, some nfN) := (a0.toNat?, nf.toNat?) | none
    if !v.startsWith "v_" || !isCIdent fn then none
    return ({ pcbClrAssignA s v with closes := (pcbClrAssignA s v).closes.insert v nfN }, #[fn])
  | #["lean_closure_set", "(", rv, ",", idx, ",", fv, ")", ";"] =>
    let (some nfN, some iN) := (s.closes[rv]?, idx.toNat?) | none
    if iN >= nfN || !s.vals.contains fv || rv == fv then none
    return (pcbKillA (← pcbReadAlA s fv) fv true false, #[])
  | #["lean_closure_set", "(", rv, ",", idx, ",", "lean_box", "(", lt, ")", ")", ";"] =>
    let (some nfN, some iN) := (s.closes[rv]?, idx.toNat?) | none
    if iN >= nfN || !isNumLitC lt then none else return (s, #[])
  | #["lean_ctor_set", "(", rv, ",", idx, ",", fv, ")", ";"] =>
    let some iN := idx.toNat? | none
    if !s.vals.contains rv || !s.vals.contains fv || rv == fv then none
    return (pcbKillA (← chkMut (← pcbReadAlA s fv) rv (iN < ·.1)) fv true false, #[])
  | #["lean_ctor_set", "(", rv, ",", idx, ",", "lean_box", "(", "0", ")", ")", ";"] =>
    let some iN := idx.toNat? | none
    if !s.vals.contains rv then none else return (← chkMut s rv (iN < ·.1), #[])
  | #["lean_ctor_set_usize", "(", rv, ",", idx, ",", fv, ")", ";"] =>
    let some iN := idx.toNat? | none
    if !s.vals.contains rv || !(s.vals.contains fv || isNumLitC fv) then none
    return (← chkMut s rv fun (nO, nU, _) => nO <= iN && iN < nO + nU, #[])
  | #["lean_ctor_set_tag", "(", rv, ",", tg, ")", ";"] =>
    if !s.vals.contains rv || !(tg.toNat?.any (· < 244)) then none
    return (← chkMut s rv (fun _ => true), #[])
  | _ =>
    if ts.size >= 10 && ts[0]!.startsWith "v_" && ts[1]! == "=" && ts[2]! == "lean_alloc_ctor" then
      let some (_, nO, nU, scN) := parseCtorAllocArgsA (ts.extract 2 ts.size) | none
      let s1 := pcbClrAssignA s ts[0]!
      return ({ s1 with freshCtors := s1.freshCtors.insert ts[0]! (nO, nU, scN) }, #[])
    else if ts.size >= 8 && ts[0]!.startsWith "lean_ctor_set_" && ts[1]! == "(" && ts[3]! == ","
        && ts[ts.size - 4]! == "," && ts[ts.size - 2]! == ")" && ts[ts.size - 1]! == ";" then
      let (rv, fv, w) := (ts[2]!, ts[ts.size - 3]!, scalarSetWidthA ts[0]!)
      if !s.vals.contains rv || !(s.vals.contains fv || isNumLitC fv) then none
      let some (wOff, bOff) :=
        if w > 0 then parseSsetOffPairA (ts.extract 4 (ts.size - 4)) else none | none
      return (← chkMut s rv fun (nO, nU, scN) => wOff == nO + nU && bOff + w <= scN, #[])
    else if ts.size >= 6 && ts[0]!.startsWith "v_" && ts[1]! == "=" &&
        ts[2]!.startsWith "lean_ctor_get_" && ts[3]! == "(" && ts[ts.size - 2]! == ")" &&
        ts[ts.size - 1]! == ";" then
      if !s.vals.contains ts[4]! then none
      let s1 ← pcbReadAlA s ts[4]!
      return (pcbClrAssignA { s1 with closes := s1.closes.erase ts[4]! } ts[0]!, #[])
    else if ts.size >= 6 && ts[0]!.startsWith "v_" && ts[1]! == "=" && ts[3]! == "(" &&
        ts[ts.size - 2]! == ")" && ts[ts.size - 1]! == ";" then
      let (v, op, inn) := (ts[0]!, ts[2]!, ts.extract 4 (ts.size - 2))
      if !(inn.isEmpty || (inn.size % 2 == 1 && (List.range inn.size).all fun k =>
          if k % 2 == 0 then pArg s.vals inn[k]! else inn[k]! == ",")) then none
      let isBox0 := op == "lean_box" && inn == #["0"]; let mut s1 := s
      for k in [:inn.size] do if k % 2 == 0 then
        let a := inn[k]!; s1 ← pcbReadAlA s1 a
        if a.startsWith "v_" && !#["lean_array_get_size", "lean_array_fget_borrowed",
            "lean_array_uget_borrowed"].contains op then
          s1 := pcbKillA s1 a true false
      s1 := { s1 with closes := eraseUsedCloses s1.closes inn }
      if pureCbOpsA op then return (pcbClrAssignA s1 v isBox0, #[])
      else if !op.startsWith "_init_" && (dC'.fnMap.contains op ||
          (lookupSymMod symToMod op).isSome) then
        return (pcbClrAssignA s1 v, #[op])
      else none
    else none
private def pcbHasCycA (edges : Std.HashMap String (Array String)) : Bool := Id.run do
  if edges.isEmpty then return false
  let mut (st, stk) : Std.HashMap String UInt8 × Array (String × Nat) := ({}, #[])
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
private partial def isPureCbFnC (env : Environment) (getModIR : Nat → Array IR.Decl)
    (getModInits : Nat → Array (Name × Name)) (symToMod : Std.HashMap String (Name × Name))
    (visM : IO.Ref (Std.HashMap Name (Std.HashSet Name))) (dC : ModCData) (fuel : Nat)
    (fnSym : String) (vis : Std.HashSet String) (noNonFreshMut : Bool := false) : IO Bool := do
  if #["l_Lean_ScopedEnvExtension_addImportedGlobals___boxed", "l_Lean_NameSet_insert",
      "l_Lean_NameSet_insert___boxed", "l_Array_push", "l_Array_push___boxed",
      "l_Lean_mkStateFromImportedEntries___boxed"].contains fnSym || vis.contains fnSym then
    return true
  if fuel == 0 || !(← recMetaVisA env symToMod visM fnSym) then return false
  let (dC', bd) ← match dC.fnMap[fnSym]? with
    | some b => pure (dC, b)
    | none => match lookupSymMod symToMod fnSym with
      | some (calMod, _) =>
        let some calDC ← loadVerifiedModA env getModIR getModInits calMod | return false
        match calDC.fnMap[fnSym]? with | some b => pure (calDC, b) | none => return false
      | none => return false
  let some ps := parseFnParams bd | return false
  let (vis, st) := (vis.insert fnSym, ({ vals := ps.foldl (·.insert ·) {} } : PureCbStA))
  let mut st := st
  for ln0 in (bd.splitOn "\n").drop 1 do
    let ln := ln0.trimAscii.toString; if ln.isEmpty then continue
    match pcbStepCtrlA ln st with
    | none => return false | some (some st') => st := st'
    | some none =>
      let some (st', cbs) := pcbStepStmtA dC' symToMod ln st noNonFreshMut | return false
      st := st'
      for cb in cbs do if !(← isPureCbFnC env getModIR getModInits symToMod visM dC' (fuel - 1) cb
          vis noNonFreshMut) then return false
  let badBack := st.backTgts.any fun lb => st.lblHadTok.contains lb || st.lblOuterMut.contains lb
  let badStartF := st.startFreed.any fun v => ps.contains v && st.mutOrExclVars.contains v
  return st.fnPend.isNone && !st.expectBrace && st.pendEM.isNone && !badBack && !badStartF &&
    !pcbHasCycA st.lblEdges
private partial def isSafeInitFnC (env : Environment) (getModIR : Nat → Array IR.Decl)
    (getModInits : Nat → Array (Name × Name)) (symToMod : Std.HashMap String (Name × Name))
    (getStdSyms : IO (Std.HashSet String × Std.HashMap String UInt64))
    (visM : IO.Ref (Std.HashMap Name (Std.HashSet Name))) (dC : ModCData) (fuel : Nat)
    (fnSym : String) (initParams : Array String) (vis : Std.HashSet String) (inCb : Bool := false)
    (argCbs : Std.HashMap String (Array String) := {}) (argRefT : Std.HashSet String := {}) :
    IO (Option (Array String × Bool)) := do
  if fuel == 0 || vis.contains fnSym || !(← recMetaVisA env symToMod visM fnSym) then return none
  let some bd := dC.fnMap[fnSym]? | return none
  let vis := vis.insert fnSym
  let eS : SS := {}; let mut (vals, ctors, closes, arrs, freshRes, refVars, arrRefVars) :=
    (initParams.foldl (·.insert ·) eS, ({} : MS (Nat × Nat × Nat)), ({} : MS Nat), eS, eS, eS, eS)
  let mut (vCbs, vRefT, retCbs, retRefT) := (argCbs, argRefT, (#[] : Array String), false)
  let (addCbs, isMRSym) := (fun (m : Std.HashMap String (Array String)) (k : String)
      (xs : Array String) => if xs.isEmpty then m else m.insert k
        (xs.foldl (fun a x => if a.contains x then a else a.push x) (m[k]?.getD #[])),
    fun (s : String) => (symToMod[s]?).any fun (_, nm) => (isMetaIoRef env nm).1)
  let (ioExtOps, pureExtOps, attrExtOps, noCbRegOps) := (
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
      " l_Lean_Parser_registerParserCategory").splitOn " ")
  let isSafeRegOp op := op == "l___private_Init_ShareCommon_0__ShareCommon_Internal_mkStateImpl" ||
    (!inCb && (op == "l_Std_Mutex_new___redArg" || ioExtOps.contains op || pureExtOps.contains op ||
      attrExtOps.contains op || noCbRegOps.contains op))
  let isPureNameOp (op : String) := (op.startsWith "lean_" &&
    (("box unbox unsigned_to_nat mk_string_unchecked string_append string_dec_eq name_eq" ++
      " nat_dec_lt nat_dec_le nat_dec_eq usize_of_nat").splitOn " ").contains (op.drop 5).toString)
    || (op.startsWith "l_Lean_Name_" && (#["str___override", "num___override"].contains
      (op.drop 12).toString || (op.startsWith "l_Lean_Name_mkStr" &&
        ("1 2 3 4 5 6 7 8".splitOn " ").contains (op.drop 17).toString)))
  let (isSafeStdGlob, isPureArg, loadVer, bdLines) := (
    fun (g : String) => #["l_Lean_NameSet_empty", "l_Lean_ShareCommon_objectFactory"].contains g,
    fun (vs : Std.HashSet String) (a : String) =>
      isNumLitC a || vs.contains a || (a.startsWith "\"" && a.endsWith "\""),
    loadVerifiedModA env getModIR getModInits, bd.splitOn "\n")
  let parsedToks : Array (Array String) := bdLines.foldl (init := #[]) fun out ln0 =>
    let ln := ln0.trimAscii.toString
    if (parseDeclLine ln).isSome || (parseRcLine ln).isSome || ln.isEmpty || ln == "_start:" ||
        ln == "{" || ln == "}" || ln == "else" || ln.startsWith "static " ||
        ln.startsWith "LEAN_EXPORT " || (ln.endsWith ":" && isCIdent (ln.dropEnd 1).toString &&
          ln.startsWith "v_") then out
    else out.push (stripConstCast dC {} (tokC ln))
  let (nonFresh, nonRef, nonArr) : SS × SS × SS := Id.run do
    let eT : SS := {}; let mut (nf, nr, nar, na, ctorSeen, chg) := (eT, eT, eT, eT, eT, true)
    for p in initParams do
      nf := nf.insert p; nr := nr.insert p; nar := nar.insert p; na := na.insert p
    for ts in parsedToks do if ts.size >= 6 && ts[0]!.startsWith "v_" && ts[1]! == "=" &&
        ((ts.size >= 10 && ts[2]! == "lean_alloc_ctor") || ts[2]! == "lean_register_option") then
      if ctorSeen.contains ts[0]! then nf := nf.insert ts[0]!
      else ctorSeen := ctorSeen.insert ts[0]!
    let addS (s : SS) (x : String) := if s.contains x then (s, false) else (s.insert x, true)
    let add4 (v : String) (bF bR bAr bA : Bool) (s : SS × SS × SS × SS × Bool) :=
      let ((_, r, ar, a, c), (f, c1)) := (s, if bF then addS s.1 v else (s.1, false))
      let ((r, c2), (ar, c3), (a, c4)) := (if bR then addS r v else (r, false),
        if bAr then addS ar v else (ar, false), if bA then addS a v else (a, false))
      (f, r, ar, a, c || c1 || c2 || c3 || c4)
    while chg do
      chg := false; for ts in parsedToks do
        let st0 := (nf, nr, nar, na, chg); let (f', r', ar', a', c') := match ts with
          | #[v, "=", lit, ";"] => if !v.startsWith "v_" then st0 else
            let iPA := (dC.ptrMap[lit]?).any fun g0 =>
              (dC.valMap[g0]?.map (·.1)) == some "lean_array_object"
            let (iRG, iAG) := (symToMod[lit]?).elim (false, false) fun (_, nm) => isMetaIoRef env nm
            add4 v (!lit.startsWith "v_" || nf.contains lit)
              (!(iRG || (lit.startsWith "v_" && !nr.contains lit)))
              (!(iAG || (lit.startsWith "v_" && !nar.contains lit)))
              (!(iPA || (lit.startsWith "v_" && !na.contains lit))) st0
          | #[v, "=", "lean_box", "(", "0", ")", ";"] => add4 v false true true true st0
          | #[v, "=", "lean_st_mk_ref", "(", _, ")", ";"] => add4 v true false true true st0
          | #[v, "=", "lean_st_ref_take", "(", r, ")", ";"] =>
            add4 v true true true (nr.contains r || nar.contains r) st0
          | #[v, "=", "lean_mk_empty_array_with_capacity", "(", _, ")", ";"]
          | #[v, "=", "lean_array_push", "(", _, ",", _, ")", ";"] =>
            add4 v true true true false st0
          | #[v, "=", op, "(", "&", s1, ",", "&", _, ",", _, ")", ";"] =>
            let iA := (Id.run (StateT.run (s := ({} : Std.HashMap String (Option Bool)))
              (isPureTrivialFn dC 256 true ("_init_" ++ s1) #[] false isMRSym))).1 == some true
            add4 v true true true (!iA || !op.endsWith "_once") st0
          | _ => if ts.size >= 4 && ts[0]!.startsWith "v_" && ts[1]! == "=" then
              let a := ts[2]! == "lean_alloc_ctor" && ts.size >= 10
              add4 ts[0]! (!a && ts[2]! != "lean_register_option") true true
                (a || ts[2]! != "lean_mk_array") st0 else st0
        nf := f'; nr := r'; nar := ar'; na := a'; chg := c'
    return (nf, nr, na)
  let some (vCbsInit, vRefTInit) := propCbsA dC isMRSym parsedToks argCbs argRefT | return none
  vCbs := vCbsInit; vRefT := vRefTInit; let mut seenLbls : Std.HashSet String := {}
  let loadFn (f : String) : IO (Option (ModCData × String × Bool)) := do
    if let some b := dC.fnMap[f]? then return some (dC, b, true)
    let some (cM, _) := lookupSymMod symToMod f | return none
    let some d2 ← loadVer cM | return none
    return d2.fnMap[f]?.map (d2, ·, false)
  for ln0 in bdLines do
    let ln := ln0.trimAscii.toString
    if (parseDeclLine ln).isSome || (parseRcLine ln).isSome || ln.isEmpty || ln == "_start:" ||
        ln.startsWith "static " || ln.startsWith "LEAN_EXPORT " then continue
    if ln == "{" || ln == "}" || ln == "else" then closes := {}; continue
    if ln.endsWith ":" && isCIdent (ln.dropEnd 1).toString && ln.startsWith "v_" then
      closes := {}; seenLbls := seenLbls.insert (ln.dropEnd 1).toString; continue
    let ts := stripConstCast dC {} (tokC ln); let isAsgn := ts.size >= 4 && ts[1]! == "="
    if isAsgn && !ts[0]!.startsWith "v_" then return none
    let wasFr := if isAsgn then freshRes.contains ts[0]! else false
    if isAsgn then
      let v := ts[0]!
      ctors := ctors.erase v; closes := closes.erase v; freshRes := freshRes.erase v
      arrs := arrs.erase v; refVars := refVars.erase v; arrRefVars := arrRefVars.erase v
    match ts with
    | #["goto", lbl, ";"] => closes := {}; if !lbl.startsWith "v_" || seenLbls.contains lbl then
        return none
    | #["if", "(", "lean_obj_tag", "(", v, ")", "=", "=", n, ")"]
    | #["if", "(", v, "=", "=", n, ")"] | #["if", "(", v, "!", "=", n, ")"] =>
      closes := {}; if !vals.contains v || !isNumLitC n then return none
    | #["if", "(", "lean_is_exclusive", "(", v, ")", ")"] =>
      closes := {}; if !vals.contains v then return none
    | #["lean_ctor_set_tag", "(", rv, ",", tg, ")", ";"] =>
      if nonFresh.contains rv || !(ctors.contains rv || freshRes.contains rv) ||
          !(tg.toNat?.any (· < 244)) then return none
    | #[v, "=", lit, ";"] =>
      closes := closes.erase lit
      if isNumLitC lit || dC.ptrMap.contains lit || vals.contains lit then
        vals := vals.insert v
        let cp (s n : Std.HashSet String) :=
          if s.contains lit && !n.contains v then s.insert v else s
        arrs := cp arrs nonArr; freshRes := cp freshRes nonFresh
        refVars := cp refVars nonRef; arrRefVars := cp arrRefVars nonRef
        if dC.ptrMap.contains lit then vCbs := addCbs vCbs v (collectStaticFuns dC lit)
        if let some cs := vCbs[lit]? then vCbs := addCbs vCbs v cs
        if vRefT.contains lit then vRefT := vRefT.insert v
        if let some g0 := dC.ptrMap[lit]? then
          if (dC.valMap[g0]?.map (·.1)) == some "lean_array_object" && !nonArr.contains v then
            arrs := arrs.insert v
      else if isCIdent lit then match symToMod[lit]? with
        | some (_, nm) =>
          let (isR, isA) := isMetaIoRef env nm; if inCb || !isR then return none
          vals := vals.insert v; vRefT := vRefT.insert v
          if !nonRef.contains v then
            refVars := refVars.insert v; if isA then arrRefVars := arrRefVars.insert v
        | none => if !isSafeStdGlob lit then return none else vals := vals.insert v
      else return none
    | #[v, "=", op, "(", "&", s1, ",", "&", sO, ",", iS, ")", ";"] =>
      if !op.startsWith "lean_" || !op.endsWith "_once" || sO != s1 ++ "_once" ||
          iS != "_init_" ++ s1 then return none
      let some isArr := (Id.run (StateT.run (s := ({} : Std.HashMap String (Option Bool)))
        (isPureTrivialFn dC 256 true ("_init_" ++ s1) #[] false isMRSym))).1 | return none
      vals := vals.insert v; if isArr && !nonArr.contains v then arrs := arrs.insert v
      let some (cs, rt) := collectInitFnCbs dC isMRSym 256 ("_init_" ++ s1) | return none
      vCbs := addCbs vCbs v cs; if rt then vRefT := vRefT.insert v
    | #[v, "=", "lean_st_mk_ref", "(", a, ")", ";"] =>
      closes := closes.erase a
      if inCb || !isPureArg vals a then return none else vals := vals.insert v
      vRefT := vRefT.insert v; if let some cs := vCbs[a]? then vCbs := addCbs vCbs v cs
      if !nonRef.contains v then refVars := refVars.insert v
    | #[v, "=", "lean_st_ref_take", "(", r, ")", ";"]
    | #[v, "=", "lean_st_ref_get", "(", r, ")", ";"] =>
      if nonRef.contains r || !refVars.contains r then return none
      vRefT := vRefT.insert v; vals := vals.insert v
      if let some cs := vCbs[r]? then vCbs := addCbs vCbs v cs
      if ts[2]! == "lean_st_ref_take" && arrRefVars.contains r && !nonArr.contains v then
        arrs := arrs.insert v
    | #[v, "=", "lean_st_ref_put", "(", r, ",", a, ")", ";"]
    | #[v, "=", "lean_st_ref_set", "(", r, ",", a, ")", ";"]
    | #[v, "=", "lean_st_ref_swap", "(", r, ",", a, ")", ";"] =>
      closes := closes.erase a
      if nonRef.contains r || !refVars.contains r || !isPureArg vals a then return none
      vRefT := (vRefT.insert v).insert r; vals := vals.insert v
      if let some cs := vCbs[a]? then vCbs := addCbs vCbs r cs
      if ts[2]! == "lean_st_ref_swap" then if let some cs := vCbs[r]? then vCbs := addCbs vCbs v cs
    | #[v, "=", "lean_ctor_get", "(", a, ",", idx, ")", ";"] =>
      closes := closes.erase a; if !vals.contains a || idx.toNat?.isNone then return none
      vals := vals.insert v; if let some cs := vCbs[a]? then vCbs := addCbs vCbs v cs
      if vRefT.contains a then vRefT := vRefT.insert v
    | #[v, "=", "lean_obj_tag", "(", a, ")", ";"]
    | #[v, "=", "lean_is_exclusive", "(", a, ")", ";"]
    | #[v, "=", "!", "lean_is_exclusive", "(", a, ")", ";"] =>
      closes := closes.erase a; if !vals.contains a then return none else vals := vals.insert v
    | #[v, "=", "(", "(", "size_t", ")", n, ")", ";"] =>
      if !isNumLitC n then return none else vals := vals.insert v
    | #[v, "=", "lean_array_get_size", "(", a, ")", ";"] =>
      closes := closes.erase a; if nonArr.contains a || !arrs.contains a then return none
      vals := vals.insert v; if vRefT.contains a then vRefT := vRefT.insert v
    | #[v, "=", "lean_mk_empty_array_with_capacity", "(", a, ")", ";"] =>
      if !(isNumLitC a || vals.contains a) then return none
      vals := vals.insert v; if !nonArr.contains v then arrs := arrs.insert v
    | #[v, "=", "lean_array_push", "(", a, ",", b, ")", ";"] =>
      closes := (closes.erase a).erase b
      if nonArr.contains a || !arrs.contains a || !vals.contains b then return none
      vCbs := addCbs vCbs v ((vCbs[a]?.getD #[]) ++ (vCbs[b]?.getD #[]))
      if vRefT.contains a || vRefT.contains b then vRefT := vRefT.insert v
      vals := vals.insert v; if !nonArr.contains v then arrs := arrs.insert v
    | #["lean_ctor_set", "(", rv, ",", idx, ",", fv, ")", ";"] =>
      let some iN := idx.toNat? | return none
      if nonFresh.contains rv || !vals.contains fv || rv == fv then return none
      closes := closes.erase fv
      if !(ctors[rv]?.elim (freshRes.contains rv && iN == 0) fun (nN, _, _) => iN < nN) then
        return none
      if let some cs := vCbs[fv]? then vCbs := addCbs vCbs rv cs
      if vRefT.contains fv then vRefT := vRefT.insert rv
    | #["lean_ctor_set", "(", rv, ",", idx, ",", "lean_box", "(", "0", ")", ")", ";"] =>
      if nonFresh.contains rv || !(idx.toNat?.any fun iN =>
          ctors[rv]?.elim (freshRes.contains rv && iN == 0) (iN < ·.1)) then return none
    | #["lean_ctor_set_usize", "(", rv, ",", idx, ",", fv, ")", ";"] =>
      if nonFresh.contains rv || !(vals.contains fv || isNumLitC fv) ||
          !(ctors[rv]?.any fun (nN, nU, _) => idx.toNat?.any fun iN => nN <= iN && iN < nN + nU)
        then return none
    | #[v, "=", "lean_alloc_closure", "(", "(", "void", "*", ")", "(", fn, ")", ",", ar, ",",
        nf, ")", ";"] =>
      let (some _, some nfN) := (ar.toNat?, nf.toNat?) | return none
      if !isCIdent fn then return none
      vCbs := addCbs vCbs v #[fn]; vals := vals.insert v; closes := closes.insert v nfN
    | #["lean_closure_set", "(", rv, ",", idx, ",", fv, ")", ";"] =>
      if !vals.contains fv || rv == fv || !(closes[rv]?.any fun nfN => idx.toNat?.any (· < nfN))
        then return none
      closes := closes.erase fv; if let some cs := vCbs[fv]? then vCbs := addCbs vCbs rv cs
      if vRefT.contains fv then vRefT := vRefT.insert rv
    | #["lean_closure_set", "(", rv, ",", idx, ",", "lean_box", "(", lit, ")", ")", ";"] =>
      if !isNumLitC lit || !(closes[rv]?.any fun nfN => idx.toNat?.any (· < nfN)) then return none
    | #["return", v, ";"] =>
      closes := closes.erase v; if !vals.contains v then return none
      for c in vCbs[v]?.getD #[] do if !retCbs.contains c then retCbs := retCbs.push c
      if vRefT.contains v then retRefT := true
    | _ =>
      if isAsgn && ts.size >= 10 && ts[2]! == "lean_alloc_ctor" then
        let some (_, nN, nU, scN) := parseCtorAllocArgsA (ts.extract 2 ts.size) | return none
        vals := vals.insert ts[0]!
        if !nonFresh.contains ts[0]! then
          ctors := ctors.insert ts[0]! (nN, nU, scN); freshRes := freshRes.insert ts[0]!
      else if isAsgn && ts.size >= 6 && ts[3]! == "(" && ts[ts.size - 2]! == ")" &&
          ts[ts.size - 1]! == ";" then
        let (v, op, inner) := (ts[0]!, ts[2]!, ts.extract 4 (ts.size - 2))
        if !(inner.isEmpty || (inner.size % 2 == 1 && (List.range inner.size).all fun k =>
            if k % 2 == 0 then isPureArg vals inner[k]! else inner[k]! == ",")) then return none
        closes := eraseUsedCloses closes inner
        let callArgs : Array String := (Array.range ((inner.size + 1) / 2)).map (inner[· * 2]!)
        let mut (aCbs, aRefT) : Array String × Bool := (#[], false); for ca in callArgs do
          for c in vCbs[ca]?.getD #[] do if !aCbs.contains c then aCbs := aCbs.push c
          if vRefT.contains ca then aRefT := true
        if isSafeRegOp op then
          if ioExtOps.contains op then
            let envArgOk := op != "l_Lean_registerEnvExtension___redArg" ||
              (callArgs.size >= 1 && !(vCbs[callArgs[0]!]?.getD #[]).isEmpty)
            if aRefT || aCbs.isEmpty || !envArgOk then return none
            for cb in aCbs do
              let some (cbDC, cbBd, _) ← loadFn cb | return none
              let some cbPs := parseFnParams cbBd | return none
              let some (cbC, cbR) ← isSafeInitFnC env getModIR getModInits symToMod getStdSyms
                visM cbDC (fuel - 1) cb cbPs vis true | return none
              if cbR || !cbC.isEmpty then return none
          else if pureExtOps.contains op then
            if aRefT || aCbs.isEmpty then return none
            for cb in aCbs do if !(← isPureCbFnC env getModIR getModInits symToMod visM dC 32 cb {})
              then return none
          else if attrExtOps.contains op then
            if aRefT || aCbs.isEmpty then return none
            let (stdIrSyms, cycRef) := (← getStdSyms, ← IO.mkRef ({}, {}))
            for cb in aCbs do if (← isAttrCbFnC env getModIR getModInits symToMod stdIrSyms visM
                cycRef dC 24 cb {}).isNone then return none
          else if noCbRegOps.contains op || op == "l_Std_Mutex_new___redArg" ||
              op == "l___private_Init_ShareCommon_0__ShareCommon_Internal_mkStateImpl" then
            if aRefT || !aCbs.isEmpty then return none
            if op == "l_Std_Mutex_new___redArg" then vRefT := vRefT.insert v
            else if op == "l___private_Init_ShareCommon_0__ShareCommon_Internal_mkStateImpl" then
              let okF (a : String) := a.startsWith "v_" && !initParams.contains a &&
                parsedToks.any (· == #[a, "=", "l_Lean_ShareCommon_objectFactory", ";"]) &&
                parsedToks.all fun t => t[0]? != some a || t[1]? != some "=" ||
                  t == #[a, "=", "l_Lean_ShareCommon_objectFactory", ";"]
              if !(callArgs.size == 1 && okF callArgs[0]!) then return none
          vals := vals.insert v
          if op == "lean_register_option" && !nonFresh.contains v then freshRes := freshRes.insert v
        else if isPureNameOp op || op == "lean_mk_array" then
          vals := vals.insert v; if aRefT then vRefT := vRefT.insert v
          if op == "lean_box" && inner == #["0"] && wasFr && !nonFresh.contains v then
            freshRes := freshRes.insert v
          if op == "lean_mk_array" then
            if !nonArr.contains v then arrs := arrs.insert v
            vCbs := addCbs vCbs v aCbs
        else if (!op.startsWith "_init_" && dC.fnMap.contains op) ||
            (lookupSymMod symToMod op).isSome then
          let some (tDC, bdOp, isLoc) ← (if op.startsWith "_init_" && dC.fnMap.contains op then
            pure none else loadFn op) | return none
          let some ps := parseFnParams bdOp | return none
          if ps.size != callArgs.size then return none
          let mut (subCbs, subRefT) : MS (Array String) × SS := ({}, {})
          for k in [:ps.size] do
            if let some cs := vCbs[callArgs[k]!]? then subCbs := subCbs.insert ps[k]! cs
            if vRefT.contains callArgs[k]! then subRefT := subRefT.insert ps[k]!
          match ← isSafeInitFnC env getModIR getModInits symToMod getStdSyms visM tDC
              (fuel - 1) op ps vis inCb subCbs subRefT with
          | some (rC, rT) =>
            vals := vals.insert v; if !rC.isEmpty || rT then
              let some (m', t') := propCbsA dC isMRSym parsedToks (addCbs vCbs v rC)
                (if rT then vRefT.insert v else vRefT) | return none
              vCbs := m'; vRefT := t'
          | none =>
            let isBoolRet := isLoc &&
              (bdOp.startsWith "LEAN_EXPORT uint8_t " || bdOp.startsWith "static uint8_t ")
            if isBoolRet && aCbs.isEmpty &&
                (← isPureCbFnC env getModIR getModInits symToMod visM dC 32 op {} true) then
              vals := vals.insert v; if aRefT then vRefT := vRefT.insert v
            else return none
        else return none
      else if ts.size >= 8 && ts[0]!.startsWith "lean_ctor_set_" && ts[1]! == "(" &&
          ts[3]! == "," && ts[ts.size - 4]! == "," && ts[ts.size - 2]! == ")" &&
          ts[ts.size - 1]! == ";" then
        if nonFresh.contains ts[2]! then return none
        let some (nN, nU, scN) := ctors[ts[2]!]? | return none
        let w := scalarSetWidthA ts[0]!
        let some off := if w > 0 then parseScalarOff? (nN + nU) (ts.extract 4 (ts.size - 4))
          else none | return none
        if off + w > scN || !(vals.contains ts[ts.size - 3]! || isNumLitC ts[ts.size - 3]!) then
          return none
      else return none
  return some (retCbs, retRefT)
private def buildSymToMod (env : Environment) (getModIR : Nat → Array IR.Decl)
    (trustedStd initMods : Std.HashSet Name) : Std.HashMap String (Name × Name) := Id.run do
  let ms := env.header.moduleNames; let mut mp : Std.HashMap String (Name × Name) := {}
  for j in [:ms.size] do
    let mj := ms[j]!; if trustedStd.contains mj || initMods.contains mj then continue
    if let some md := env.header.moduleData[j]? then
      for nm in md.constNames do mp := mp.insert (cSymOf env nm) (mj, nm)
    for d in getModIR j do mp := mp.insert (cSymOf env d.name) (mj, d.name)
  return mp
private def buildInitSyms (env : Environment) (inits : Array (Name × Name)) :
    Std.HashSet String × Std.HashSet String :=
  inits.foldl (init := ({}, {})) fun (fnS, valS) (dNm, fNm) =>
    (fnS.insert (cSymOf env (if fNm.isAnonymous then dNm else fNm)),
      if fNm.isAnonymous then valS else valS.insert (cSymOf env dNm))
private initialize indExtOkCaA : Std.Mutex
    (Std.HashMap (SearchPath × Name × Array MetaModStampA) (Std.HashSet Name)) ← Std.Mutex.new {}
public abbrev CtorFieldTupleA := UInt8 × Nat × Nat × Expr
public abbrev CtorLayoutTupleA := Name × Nat × Nat × Nat × Nat × Array CtorFieldTupleA
private def trivOptEqA : Option Lean.Compiler.LCNF.TrivialStructureInfo →
    Option Lean.Compiler.LCNF.TrivialStructureInfo → Bool
  | none, none => true | some x, some y => x.ctorName == y.ctorName && x.numParams == y.numParams
    && x.fieldIdx == y.fieldIdx | _, _ => false
section
open Lean.Compiler.LCNF
private def impEnumTyA (n : Nat) : Expr := if n == 1 then ImpureType.tagged else if n < 256 then
  ImpureType.uint8 else if n < 65536 then ImpureType.uint16 else if n < 4294967296 then
  ImpureType.uint32 else ImpureType.tagged
private def isAnyProdTyA : Expr → Bool
  | .const ``lcAny _ => true | .forallE _ _ b _ => isAnyProdTyA b | _ => false
private partial def goMonoIndA (trivM : Std.HashMap Name (Option TrivialStructureInfo))
    (getBaseTy : Name → List Level → CoreM Expr) (t0 : Expr) : CoreM Expr := do
  let visit (f : Expr) (args : Array Expr) : CoreM Expr := do match f with
    | .const ``lcErased _ => return erasedExpr | .const ``lcAny _ => return anyExpr
    | .const dn us =>
      if let some info ← if trivM.contains dn then pure trivM[dn]!
          else hasTrivialStructure? dn then
        let ps := getParamTypes (← instantiateForall (← getBaseTy info.ctorName [])
          (args.extract 0 info.numParams)); goMonoIndA trivM getBaseTy ps[info.fieldIdx]!
      else
        let mut (res, ty) := (mkConst dn, ← getBaseTy dn us)
        if ty.isErased then return erasedExpr
        for arg in args do
          let .forallE _ d b _ := ty.headBeta | return anyExpr
          let a := arg.headBeta
          res := mkApp res (← if d matches .const ``lcErased _ | .sort _ then
            goMonoIndA trivM getBaseTy a else pure anyExpr); ty := b.instantiate1 a
        return res
    | _ => return anyExpr
  match t0.headBeta with
  | .const .. => visit t0.headBeta #[] | .app .. => t0.headBeta.withApp visit
  | .forallE n d b bi =>
    let mb ← goMonoIndA trivM getBaseTy (b.instantiate1 anyExpr)
    if mb.isErased then return erasedExpr
    else return .forallE n (← goMonoIndA trivM getBaseTy d) mb bi
  | .sort _ => return erasedExpr | .mdata d b => return .mdata d (← goMonoIndA trivM getBaseTy b)
  | _ => return anyExpr
private partial def goImpIndA (impTrivM : Std.HashMap Name (Option TrivialStructureInfo))
    (impTyM : Std.HashMap Name Expr) (getImpTriv : Name → CoreM (Option TrivialStructureInfo))
    (getImpTy : Name → CoreM Expr) (getBaseTy : Name → List Level → CoreM Expr)
    (goMono : Expr → CoreM Expr) (t : Expr) : CoreM Expr := do
  let visit (dn : Name) (args : Array Expr) : CoreM Expr := do
    if let some info ← if impTrivM.contains dn then pure impTrivM[dn]! else getImpTriv dn then
      let ps := getParamTypes (← instantiateForall
        (← getBaseTy info.ctorName []) (args.extract 0 info.numParams))
      goImpIndA impTrivM impTyM getImpTriv getImpTy getBaseTy goMono (← goMono ps[info.fieldIdx]!)
    else if let some ty := impTyM[dn]? then return ty else getImpTy dn
  match t with
  | .const dn _ => visit dn #[]
  | .app .. => match t.getAppFn with
    | .const dn _ => visit dn t.getAppArgs | _ => return ImpureType.tobject
  | .forallE _ _ b _ => return if isAnyProdTyA b then ImpureType.tobject else ImpureType.object
  | .mdata _ b => goImpIndA impTrivM impTyM getImpTriv getImpTy getBaseTy goMono b
  | _ => return ImpureType.tobject
private def verifyInductiveExtsCoreA (getImpTriv : Name → CoreM (Option TrivialStructureInfo))
    (getImpTy : Name → CoreM Expr) (getLayout : Name → CoreM CtorLayoutTupleA)
    (inds : Array Name) : CoreM (Array Name) := do
  let env ← getEnv; let baseRef ← IO.mkRef ({} : Std.HashMap Name Expr)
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
  let mut (trivM, impTrivM) : Std.HashMap Name (Option TrivialStructureInfo) ×
      Std.HashMap Name (Option TrivialStructureInfo) := ({}, {})
  for ia in inds do
    let a ← compTriv false ia; trivM := trivM.insert ia a
    let b ← compTriv true ia; impTrivM := impTrivM.insert ia b
  let goMono := goMonoIndA trivM getBaseTy; let mut impTyM : Std.HashMap Name Expr := {}
  for ia in inds do
    let some (.inductInfo iv) := env.find? ia | continue
    let mut nSc := 0; for cn in iv.ctors do
      let some (.ctorInfo cv) := env.find? cn | continue
      if !(← Meta.MetaM.run' <| Meta.forallTelescope cv.type fun ps _ => do
        for i in [cv.numParams:ps.size] do
          if !(← goMono (← toLCNFType (← ps[i]!.fvarId!.getType))).isErased then return true
        return false) then nSc := nSc + 1
    impTyM := impTyM.insert ia (if nSc == iv.ctors.length then impEnumTyA iv.ctors.length
      else if nSc == 0 then ImpureType.object else ImpureType.tobject)
  let goImp := goImpIndA impTrivM impTyM getImpTriv getImpTy getBaseTy goMono
  let compLayout (cn : Name) : CoreM CtorLayoutTupleA := do
    let some (.ctorInfo cv) := env.find? cn | throwError "not ctor"
    Meta.MetaM.run' <| Meta.forallTelescopeReducing cv.type fun ps _ => do
      let mut (flds, nxt) : Array CtorFieldTupleA × Nat := (#[], 0)
      for i in [cv.numParams:(cv.numParams + cv.numFields)] do
        let irT ← goImp (← goMono (← toLCNFType (← ps[i]!.fvarId!.getType)))
        let cf : CtorFieldTupleA ←
          if #[ImpureType.object, ImpureType.tagged, ImpureType.tobject].contains irT then
            let idx := nxt; nxt := nxt + 1; pure (2, idx, 0, irT)
          else match #[(ImpureType.usize, (3, 0, 0, .bvar 0)), (ImpureType.uint8, (4, 1, 0, irT)),
              (ImpureType.erased, (0, 0, 0, .bvar 0)), (ImpureType.void, (1, 0, 0, .bvar 0)),
              (ImpureType.uint16, (4, 2, 0, irT)), (ImpureType.uint32, (4, 4, 0, irT)),
              (ImpureType.float32, (4, 4, 0, irT)), (ImpureType.uint64, (4, 8, 0, irT)),
              (ImpureType.float, (4, 8, 0, irT))].findSome? (fun (t, v) =>
                if t == irT then some v else none) with
            | some v => pure v | none => throwError "bad ir field"
        flds := flds.push cf
      if nxt > maxCtorNumObjs then
        let sL := maxCtorNumObjs - 1; nxt := sL + 1; flds := flds.map fun f => if f.1 == 2 then
          let d := f.2.1 / sL; if d == 0 then f else (5, d, f.2.1 % sL, f.2.2.2) else f
      let (nObjs, flds2, nxt2) := flds.foldl (init := (nxt, (#[] : Array CtorFieldTupleA), nxt))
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
    let (t1?, t2?, m1?, i1?) := (← tryC (hasTrivialStructure? ia), ← tryC (getImpTriv ia),
      ← tryC (getOtherDeclMonoType ia), ← tryC (getImpTy ia))
    let isPred ← Meta.MetaM.run' (Meta.isPropFormerType iv.type)
    if isPred && t1?.isNone && t2?.isNone && m1?.isNone && i1?.isNone &&
        !(← iv.ctors.anyM fun cn => return (← tryC (getOtherDeclMonoType cn)).isSome ||
          (← tryC (getLayout cn)).isSome) then continue
    let mut ok := t1?.any (trivOptEqA · trivM[ia]!) && t2?.any (trivOptEqA · impTrivM[ia]!) &&
      m1? == some (← goMono (← getBaseTy ia [])) && i1? == impTyM[ia]?
    for cn in iv.ctors do
      if (← tryC (getOtherDeclMonoType cn)) != some (← goMono (← getBaseTy cn [])) then ok := false
      let cl? ← tryC (getLayout cn)
      if isPred then ok := ok && cl?.isNone else if cl? != some (← compLayout cn) then ok := false
    if !ok then bad := bad.push ia
  return bad
end
public def verifyInductiveExtsA
    (getImpTriv : Name → CoreM (Option Lean.Compiler.LCNF.TrivialStructureInfo))
    (getImpTy : Name → CoreM Expr) (getLayout : Name → CoreM CtorLayoutTupleA)
    (env0 : Environment) (sr : Std.HashSet Name) (seeds : Array Name) : IO (Array Name) := do
  let env := env0.setExporting false; let inds := AuditAxiomsCEmit.collectNonStdIndsE env sr seeds
  if inds.isEmpty then return #[]
  let sp ← Lean.searchPathRef.get; let gIR (i : Nat) :=
    IR.declMapExt.getModuleEntries env i ++ IR.declMapExt.getModuleIREntries env i
  let indMs := (inds.foldl (init := ({} : Std.HashSet Name).insert env.header.mainModule) fun s ia
    => match env.getModuleIdxFor? ia |>.bind (env.header.moduleNames[·.toNat]?) with
    | some mn => s.insert mn | none => s).toArray.qsort Name.lt
  let ck := (sp, env.header.mainModule, ← indMs.mapM (modFileStampA sp env gIR))
  if inds.all (← indExtOkCaA.atomically (return (← get)[ck]?.getD {})).contains then return #[]
  let ctx : Core.Context :=
    { fileName := "<ind-ext-chk>", fileMap := default, options := {}, maxHeartbeats := 0 }
  let bad ← try
      (·.1) <$> (Core.CoreM.toIO (ctx := ctx) (s := { env }))
        (verifyInductiveExtsCoreA getImpTriv getImpTy getLayout inds)
    catch _ => pure #[inds[0]!]
  if bad.isEmpty then indExtOkCaA.atomically (modify fun mp =>
    let m0 := if mp.size >= 32 then {} else mp
    m0.insert ck (inds.foldl (·.insert ·) (m0[ck]?.getD {})))
  return bad
private initialize initFnOkMu : Std.Mutex (Std.HashSet
    (SearchPath × Array MetaModStampA × Name × String × Nat)) ← Std.Mutex.new {}
private initialize metaIrOkMuA : Std.Mutex (Std.HashMap
    (SearchPath × Array MetaModStampA) (Std.HashSet Name)) ← Std.Mutex.new {}
private def verifyMetaInitDeclsA (sp : SearchPath) (env : Environment)
    (trustedStd : Std.HashSet Name) (getModIR : Nat → Array IR.Decl)
    (visM : Std.HashMap Name (Std.HashSet Name))
    (verInds : Environment → Std.HashSet Name → Array Name → IO (Array Name)) :
    IO (Option Name) := do
  if visM.isEmpty then return none
  let cP := env.checked.get; let isAux (n : Name) : Bool := (cP.find? n).isNone
  let auxNms (c : Name) := #[c, c.str "_redArg", c.str "_boxed", (c.str "_redArg").str "_boxed"]
  let isSelf (m : Name) (mi : ModuleIdx) : Bool := env.getModulePackageByIdx? mi.toNat == some
    "LeanQbe" && #[`LeanQbe.T.Native.Std3GuardElab, `LeanQbe.T.Native.Std3GuardC,
      `LeanQbe.T.Native.Std3GuardCEmit, `LeanQbe.T.Native.Std3GuardCInit].contains m
  let isNonStd (c : Name) : Bool := (env.getModuleIdxFor? c).any fun mi =>
    env.header.moduleNames[mi.toNat]?.any fun mn => !trustedStd.contains mn && !isSelf mn mi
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
    (Lean.Compiler.getImplementedBy? env x).elim a a.push
  let unRec : Name → Name | .str p "_unsafe_rec" => p | n => n
  let unRec? : Name → Option Name
    | .str p "_unsafe_rec" => match cP.find? p with
      | some (.opaqueInfo ov) => if !isNonStd p || isOkUnsafeRecA env cP p ov.type ov.levelParams
          then some p else none
      | some (.defnInfo dv) => if !isNonStd p || (dv.safety != .unsafe &&
          isOkUnsafeRecA env cP p dv.type dv.levelParams) then some p else none
      | _ => none
    | n => some n
  let isDefOrOp (c : Name) : Bool := cP.find? c matches some (.defnInfo _) | some (.opaqueInfo _)
  let isCompDef (c : Name) : Bool := isNonStd c && !(c matches .str _ "_unsafe_rec") &&
    isDefOrOp c && ((auxNms c).any (IR.findEnvDecl env · matches some (.fdecl ..)) ||
      (Compiler.LCNF.getDeclCore? env Compiler.LCNF.baseExt c).isSome ||
      (Compiler.LCNF.getDeclCore? env Compiler.LCNF.monoExt c).isSome ||
      (Compiler.LCNF.getSigCore? env Compiler.LCNF.impureSigExt c).isSome)
  let isBadUnsafe (c : Name) : Bool := isBadUnsafePrimA c || (isNonStd c && (
    ((Compiler.getImplementedBy? env c).any fun im =>
      !AuditAxiomsCEmit.isGenCtorIdxImplE env cP c im) || match cP.find? c with
    | some (.defnInfo dv) => dv.safety == .unsafe &&
        !AuditAxiomsCEmit.isGenCtorIdxImplTargetE env cP c && !isSafeKeyedInitDefA cP dv
    | some (.opaqueInfo ov) =>
      (ov.isUnsafe && !(ov.type.isAppOfArity ``KeyedDeclsAttribute 1 && hasInitAttr env c)) ||
      match cP.find? (c.str "_unsafe_rec") with
      | some _ => !isOkUnsafeRecA env cP c ov.type ov.levelParams | none => !hasInitAttr env c
    | some ci => ci.isUnsafe | none => false))
  let mut (todoSet, seenK, indSeeds, q, modSet) :
    Std.HashSet Name × Std.HashSet Name × Array Name × Array Name × Std.HashSet Name :=
    ({}, {}, #[], #[], {})
  for (m, roots) in visM do
    let some mi := env.getModuleIdx? m | return some m
    if isSelf m mi then continue else modSet := modSet.insert m
    for s in roots do
      if (s matches .str _ "_unsafe_rec") || isBadUnsafe s then return some s
      if !seenK.contains s then
        seenK := seenK.insert s; q := q.push s; if isCompDef s then todoSet := todoSet.insert s
        else if isNonStd s then indSeeds := indSeeds.push s
  while !q.isEmpty do
    let x := q.back!; q := q.pop
    for d0 in depsOf x ++ AuditAxiomsCEmit.collectForeignClosedOwnersE env cP x isCompDef
        (metaOwnerOfA cP) do
      if isBadUnsafe d0 then return some d0
      let some d := unRec? d0 | return some d0
      if isBadUnsafe d then return some d
      if isNonStd d then
        if let some mn := (env.getModuleIdxFor? d).bind (env.header.moduleNames[·.toNat]?) then
          modSet := modSet.insert mn
        indSeeds := indSeeds.push d; if !seenK.contains d then
          seenK := seenK.insert d; if isCompDef d then todoSet := todoSet.insert d; q := q.push d
          else if isDefOrOp d then q := q.push d
  if todoSet.isEmpty && indSeeds.isEmpty then return none
  let todoMods := modSet.toArray.qsort Name.lt
  let cacheKey := (sp, ← todoMods.mapM (modFileStampA sp env getModIR))
  let okCached := (← metaIrOkMuA.atomically (return (← get)[cacheKey]?)).getD {}
  if todoSet.all okCached.contains && indSeeds.all okCached.contains then return none
  let isNSIdx (i : Nat) : Bool := !(env.header.moduleNames[i]?.any trustedStd.contains)
  let eClean0 ← AuditAxiomsCEmit.filterMonoIndE (← AuditAxiomsCEmit.filterMetaCompExtsE
    Lean.noConfusionExt.toPersistentEnvExtension (← finMetaExtsA env trustedStd) trustedStd) isNSIdx
  let (bE, mE, sE, fE) := (Lean.Compiler.LCNF.baseExt, Lean.Compiler.LCNF.monoExt,
    Lean.Compiler.LCNF.impureSigExt, Lean.Compiler.LCNF.UnreachableBranches.functionSummariesExt)
  let (eClean, resetE) := (AuditAxiomsCEmit.prepCleanMetaE env eClean0 cP isNSIdx bE mE,
    fun (spR : Environment → Environment) (e : Environment) (m : Name) =>
      let setU {α} [Inhabited α] (x : EnvExtension α) (a : Environment) (v : α) :=
        x.setState (asyncMode := .sync) (log := .unlogged) a v
      (setU Compiler.LCNF.impureExt (setU Compiler.LCNF.auxDeclCacheExt.toEnvExtension
        (setU Lean.closedTermCacheExt (spR e) default) ([], {})) {}).setMainModule m)
  if !indSeeds.isEmpty then
    let badInds ← verInds eClean trustedStd indSeeds
    if !badInds.isEmpty then return some badInds[0]!
  let todoModIdxs : Std.HashSet Nat := todoMods.foldl (init := {}) fun s m =>
    (env.getModuleIdx? m).elim s (s.insert ·.toNat)
  let mkOld ext := AuditAxiomsCEmit.buildOldPureByOwnerE ext env cP todoModIdxs.contains
    todoSet.contains (metaOwnerOfA cP)
  let ((oldBByOw, oldMByOw), repOf) := ((mkOld bE, mkOld mE),
    fun (c : Name) => (defValOf c).elim c fun dv => unRec (dv.all.headD c))
  let mut (grpMap, allReps) : Std.HashMap Name (Array Name) × Array Name := ({}, #[])
  for c in todoSet do
    let r := repOf c; if !grpMap.contains r then
      let ms := (defValOf r).elim #[r] fun dv => (dv.all.toArray.map unRec).filter todoSet.contains
      grpMap := grpMap.insert r (if ms.isEmpty then #[r] else ms); allReps := allReps.push r
  let mut (visD, sortedReps) : Std.HashMap Name UInt8 × Array Name := ({}, #[])
  for r0 in allReps do if !visD.contains r0 then
    let mut dfs : Array (Name × Bool) := #[(r0, false)]; while !dfs.isEmpty do
      let (u, done) := dfs.back!; dfs := dfs.pop; if done then if visD[u]? != some 2 then
        visD := visD.insert u 2; if grpMap.contains u then sortedReps := sortedReps.push u
      else if !visD.contains u then
        visD := visD.insert u 1; dfs := dfs.push (u, true); for mc in grpMap[u]?.getD #[u] do
          for d0 in depsOf mc ++ AuditAxiomsCEmit.collectForeignClosedOwnersE env cP mc isCompDef
              (metaOwnerOfA cP) do
            let d := unRec d0; let t? := if todoSet.contains d then some (repOf d)
              else if isNonStd d && isDefOrOp d then some d else none
            if let some t := t? then if t != u && !visD.contains t then dfs := dfs.push (t, false)
  let (specReset, spReset) :=
    ((← AuditAxiomsCEmit.mkExtResetE eClean `Lean.Compiler.LCNF.Specialize.specCacheExt).1,
     (← AuditAxiomsCEmit.mkExtResetE eClean `Lean.sparseCasesOnExt).1)
  let resetE := resetE specReset
  let ovWith (eB ePub : Environment) (cM : Option ModuleIdx) : Environment :=
    AuditAxiomsCEmit.hideForeignPureExtsE bE mE fE (AuditAxiomsCEmit.overlayExpPureExtsE bE mE fE
      eB ePub cM (fun _ => false) (fun _ => false) isNSIdx) cM (some ePub)
  let pubMetaRef ← IO.mkRef ({} : Std.HashMap Name (Option Environment))
  let loadPubAll : IO (Option Environment) := do
    let mut (imps, snI, mq) : Array Import × Std.HashSet Name × Array Name := (#[], {}, todoMods)
    while !mq.isEmpty do
      let m := mq.back!; mq := mq.pop; if snI.contains m then continue
      snI := snI.insert m; imps := imps.push { module := m }
      if let some md := env.getModuleIdx? m |>.bind (env.header.moduleData[·.toNat]?) then
        for imp in md.imports do
          if (imp.isMeta || !trustedStd.contains imp.module) && !snI.contains imp.module then
            mq := mq.push imp.module
    try some <$> importModules imps {} 0 (loadExts := false) (level := .exported)
    catch _ => pure none
  let getPubMeta (gMod : Name) : IO (Option Environment) := do
    if let some hit := (← pubMetaRef.get)[gMod]? then return hit
    let imps := (env.getModuleIdx? gMod |>.bind (env.header.moduleData[·.toNat]?)).elim
      #[{ module := gMod }] fun md => md.imports.foldl (init := #[{ module := gMod }]) fun b imp =>
        if imp.isMeta then b.push { module := imp.module } else b
    let ov' ← try some <$> importModules imps {} 0 (loadExts := false) (level := .exported)
      catch _ => pure none
    pubMetaRef.modify (·.insert gMod ov'); return ov'
  let mut (eCur, ePubMask?, ePubAll?, pubTr, verIr) : Environment × Option Environment ×
      Option Environment × Bool × Std.HashSet Name := (eClean, none, none, false, {})
  let mut modHint : Std.HashMap Name (Bool × Bool × Bool) := {}
  for r in sortedReps do
    let grp := grpMap[r]!; let cM := env.getModuleIdxFor? grp[0]!
    let gMod := cM.bind (env.header.moduleNames[·.toNat]?) |>.getD env.header.mainModule
    let gSet : Std.HashSet Name := grp.foldl (·.insert ·) {}
    let keepK (k : Name) : Bool := gSet.contains k || (isAux k && gSet.contains (metaOwnerOfA cP k))
    let mut ows : Array Name := #[]
    for c in grp do
      for ow in AuditAxiomsCEmit.collectForeignClosedOwnersE env cP c isCompDef (metaOwnerOfA cP) do
        if !ows.contains ow && !gSet.contains ow then ows := ows.push ow
    let tryG (eBase : Environment) (warm : Array Name) (noEC noRe : Bool) :
        IO (Option (Environment × Std.HashSet Name)) := do
      let o1 :=
        if noEC then Lean.Compiler.LCNF.compiler.extract_closed.set default false else default
      let opts := if noRe then Lean.Compiler.LCNF.compiler.reuse.set o1 false else o1
      let ctx : Core.Context :=
        { fileName := "<meta-init-ir>", fileMap := default, options := opts, maxHeartbeats := 0 }
      let mut eT := resetE eBase gMod; let oldIR := IR.declMapExt.getState eT
      for ow in warm do
        try eT := (← (Core.CoreM.toIO (ctx := ctx) (s := { env := eT })) <|
          Lean.Compiler.LCNF.CompilerM.run (Lean.Compiler.LCNF.PassManager.run #[ow] opts)).2.env
        catch _ => pure ()
      if grp.any (isSparseCasesOn eT ·) then eT := spReset eT
      try
        let (_, st) ← (Core.CoreM.toIO (ctx := ctx) (s := { env := eT })) <|
          Lean.Compiler.LCNF.CompilerM.run (Lean.Compiler.LCNF.PassManager.run grp opts)
        let irSt := IR.declMapExt.getState st.env
        let irPairVer (r1 r2 : Name) : Option (Std.HashSet Name) := Id.run do
          let mut (stk, vis, chk) : Array (Name × Name) × Std.HashSet (Name × Name) ×
              Std.HashSet Name := (#[(r1, r2)], {}, {})
          while !stk.isEmpty do
            let (f1, f2) := stk.back!; stk := stk.pop
            if vis.contains (f1, f2) then continue else vis := vis.insert (f1, f2)
            let isNewF2 := (irSt.find? f2).isSome && (oldIR.find? f2).isNone
            let ow1 := metaOwnerOfA cP f1; if f1 == f2 && f1 != r1 && !isNewF2 then
              if !isNonStd ow1 || (verIr.contains f1 && (irSt.find? f2).isNone) then continue
              else if cP.find? ow1 matches some (.ctorInfo _) then
                let (isB, uD?) := match f1 with
                  | .str p "_boxed" => (true, IR.findEnvDecl env p) | _ => (false, none)
                let sB? := (Lean.Compiler.LCNF.getSigCore? env Lean.Compiler.LCNF.impureSigExt
                  f1).map (·.params.map (·.borrow))
                if (IR.findEnvDecl env f1).any
                    (AuditAxiomsCEmit.verifyCtorIrE cP ow1 isB · uD? none sB?) then continue
                else return none
              else return none
            let some (.fdecl _ xs1 r1t b1 _) := IR.findEnvDecl env f1 | return none
            let d2? := if f2 == r2 then irSt.find? f2 else irSt.find? f2 <|>
              (if !isNonStd (metaOwnerOfA cP f2) || verIr.contains f2 then IR.findEnvDecl env f2
                else none)
            let some (.fdecl _ xs2 r2t b2 _) := d2? | return none
            if normMetaTyA r1t != normMetaTyA r2t || xs1.size != xs2.size then return none
            let getD2 (x : Name) := irSt.find? x <|> IR.findEnvDecl env x
            let ((b1', a1), (b2', a2)) :=
              (AuditAxiomsCEmit.irStripAuxE isAux (normMetaBodyA (IR.findEnvDecl env) isAux b1),
               AuditAxiomsCEmit.irStripAuxE isAux (normMetaBodyA getD2 isAux b2))
            if a1.size != a2.size || !(IR.addParamsRename ∅ xs1 xs2).any fun ρ =>
                (AuditAxiomsC.irBodyEq ρ {} {} b1' b2').isSome then return none
            chk := chk.insert f1; for i in [:a1.size] do stk := stk.push (a1[i]!, a2[i]!)
          return some chk
        let mut newVer : Std.HashSet Name := {}
        for c in grp do
          if !Lean.isExtern env c && (Lean.Compiler.getImplementedBy? env c).isNone then
            for a in auxNms c do
              if IR.findEnvDecl env a matches some (.fdecl ..) then
                let some vs := irPairVer a a | return none
                newVer := vs.fold (·.insert ·) newVer
          if !AuditAxiomsCEmit.chkPureExtsMatchE env st.env isAux (metaOwnerOfA cP) c
              (oldBByOw[c]?.getD #[]) (oldMByOw[c]?.getD #[]) bE mE (irPairVer · · |>.isSome) then
            return none
        return some (st.env, newVer)
      catch _ => return none
    let tryM (e : Environment) (nE nR : Bool) : IO (Option (Environment × Std.HashSet Name)) := do
      if let some r ← tryG e ows nE nR then return some r
      if !ows.isEmpty then tryG e #[] nE nR else return none
    let isMod := (cM.bind (env.header.moduleData[·.toNat]?)).any (·.isModule)
    let mut okE? : Option (Environment × Std.HashSet Name) := none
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
          okE? ← tryM (AuditAxiomsCEmit.patchSameModOvE bE mE sE fE epm eCur cM) nE nR
      else okE? ← tryM eCur nE nR
      if okE?.isSome then modHint := modHint.insert gMod (uO, nE, nR)
    if okE?.isNone then if let some ep ← getPubMeta gMod then
      let eM := ovWith eCur ep cM; for (nE, nR) in #[(false, false), (true, false), (true, true)] do
        if okE?.isNone then okE? ← tryM eM nE nR
    let some (eNext, vAdd) := okE? | return some gMod
    verIr := vAdd.fold (·.insert ·) verIr
    eCur := AuditAxiomsCEmit.mergeImpMetaExtsE bE mE sE fE (·.name) (·.name) eCur eNext keepK
    if let some epm := ePubMask? then ePubMask? := some (AuditAxiomsCEmit.mergeImpMetaExtsE bE mE sE
      fE (·.name) (·.name) epm eNext keepK (AuditAxiomsCEmit.maskPureDeclE env ePubAll? bE)
      (AuditAxiomsCEmit.maskPureDeclE env ePubAll? mE) true)
  metaIrOkMuA.atomically (modify fun mp => let m0 := if mp.size >= 512 then {} else mp
    let s1 := todoSet.fold (·.insert ·) (m0[cacheKey]?.getD {})
    m0.insert cacheKey (indSeeds.foldl (·.insert ·) s1))
  return none
private def runInitTodoA (env : Environment) (getModIR : Nat → Array IR.Decl)
    (getModInits : Nat → Array (Name × Name)) (trustedStd initMods : Std.HashSet Name)
    (initTodo : Array (Name × ModCData)) (root : Name)
    (verInds : Environment → Std.HashSet Name → Array Name → IO (Array Name)) :
    IO (Option String) := do
  if initTodo.isEmpty then return none
  let (sp, okSet) := (← Lean.searchPathRef.get, ← initFnOkMu.atomically get)
  let nsStamps ← (env.header.moduleNames.filter fun mn => !trustedStd.contains mn &&
    !initMods.contains mn).qsort Name.lt |>.mapM (modFileStampA sp env getModIR)
  let mut pending : Array (Name × ModCData × Array String) := #[]
  for (m, dC) in initTodo do
    let fns := dC.initCalls.filter fun fn => !okSet.contains (sp, nsStamps, m, fn, dC.fnMap.size)
    if !fns.isEmpty then pending := pending.push (m, dC, fns)
  if pending.isEmpty then return none
  let (mp, stdIrMu) := (buildSymToMod env getModIR trustedStd initMods,
    ← Std.Mutex.new (none : Option (Std.HashSet String × Std.HashMap String UInt64)))
  let getStdSyms : IO (Std.HashSet String × Std.HashMap String UInt64) := do
    (← stdIrMu.atomically get).getDM do
      let s := buildStdIrSyms env getModIR trustedStd; stdIrMu.atomically (set (some s)); pure s
  let checkItem (m : Name) (dC : ModCData) (fns : Array String) : IO (Except String _) := do
    if let some mi := env.getModuleIdx? m then for (dNm, _) in getModInits mi.toNat do
      if hasBadEnvExtDeclA env.checked.get dNm then
        return .error s!"unsafe EnvExtension state type on {dNm} in {m} (from {root})"
    let visM ← IO.mkRef ({} : Std.HashMap Name (Std.HashSet Name)); let mut keys := #[]
    for fn in fns do
      if (← isSafeInitFnC env getModIR getModInits mp getStdSyms visM dC 16 fn #[] {}).isNone then
        return .error s!"unsafe/impure @[init] fn {fn} in {m} (from {root})"
      keys := keys.push (m, fn, dC.fnMap.size)
    return .ok (← visM.get, keys)
  let mergeVis (a b : Std.HashMap Name (Std.HashSet Name)) :=
    b.fold (init := a) fun acc k s => acc.insert k (s.fold (·.insert ·) (acc[k]?.getD {}))
  let runW (w : Nat) : IO (Except String _) := do
    let mut (j, vm0, ks0) := (w, ({} : Std.HashMap Name (Std.HashSet Name)), #[])
    while h : j < pending.size do
      let (m, dC, fns) := pending[j]; j := j + max 1 (min 8 pending.size)
      match ← checkItem m dC fns with
      | .error err => return .error err | .ok (vm, ks) => vm0 := mergeVis vm0 vm; ks0 := ks0 ++ ks
    return .ok (vm0, ks0)
  let (allVis, allKeys) ← if pending.size <= 1 then
      match ← runW 0 with | .error err => return some err | .ok p => pure p
    else do
      let mut (av, ak) := (({} : Std.HashMap Name (Std.HashSet Name)),
        (#[] : Array (Name × String × Nat)))
      for tk in ← (Array.range (min 8 pending.size)).mapM fun w =>
          IO.asTask (prio := .dedicated) (runW w) do
        match ← IO.ofExcept tk.get with
        | .error err => return some err | .ok (vm, ks) => av := mergeVis av vm; ak := ak ++ ks
      pure (av, ak)
  if let some badM ← verifyMetaInitDeclsA sp env trustedStd getModIR allVis verInds then
    return some s!"forged @[init]/attr callback IR in {badM} (from {root})"
  initFnOkMu.atomically (modify fun s => allKeys.foldl (fun a (m, fn, sz) =>
    a.insert (sp, nsStamps, m, fn, sz)) (if s.size >= 4096 then {} else s))
  return none
public def collectRuntimeCafs (env : Environment) (getModIR : Nat → Array IR.Decl)
    (getModInits : Nat → Array (Name × Name)) (trustedStd initMods : Std.HashSet Name)
    (rootMods : Array Name) (root : Name)
    (verInds : Environment → Std.HashSet Name → Array Name → IO (Array Name)) :
    IO (Except String (Array (Name × Name × Name × UInt8))) := do
  let rtMods := collectRuntimeModClosure env rootMods; let mut jobs : Array (Nat × Name) := #[]
  for h : i in [:env.header.moduleNames.size] do
    let m := env.header.moduleNames[i]
    if rtMods.contains m && !trustedStd.contains m && !initMods.contains m then
      jobs := jobs.push (i, m)
  let checkOne (i : Nat) (m : Name) :
      IO (Except String (Option (Name × ModCData) × Array (Name × Name × Name × UInt8))) := do
    let pkg? := env.getModulePackageByIdx? i
    let some dC ← loadModC m (m == `LeanQbeNative && pkg? == some "leanqbe_native") pkg?
      | return .error s!"missing .c for runtime module {m} (from {root})"
    if !dC.initOk then return .error s!"invalid .c syntax or init order in {m} (from {root})"
    let .ok (owned, extDecls) := buildModOwnedIR env getModIR i
      | return .error s!"bad IR in runtime module {m} (from {root})"
    let inits := getModInits i; let (initFnSyms, initValSyms) := buildInitSyms env inits
    if let some err ← checkModCStructCached env getModIR i m dC owned extDecls inits then
      return .error s!"{err} (from {root})"
    if dC.initOrder.isEmpty && dC.metaInitOrder.isEmpty && dC.initCalls.isEmpty &&
        dC.initVals.isEmpty && inits.isEmpty then return .ok (none, #[])
    for fn in dC.initCalls do if !owned.contains fn || !initFnSyms.contains fn then
      return .error s!"unowned/unregistered @[init] call {fn} in {m} (from {root})"
    for s in dC.initVals do if !owned.contains s || !initValSyms.contains s then
      return .error s!"unowned/unregistered @[init] val {s} in {m} (from {root})"
    for fn in initFnSyms do if !dC.initCalls.contains fn then
      return .error s!"missing @[init] C call {fn} in {m} (from {root})"
    let mut cafOut : Array (Name × Name × Name × UInt8) := #[]
    for (isMetaCaf, ordMap) in #[(false, dC.initOrder), (true, dC.metaInitOrder)] do
      let nonTriv := (Id.run (StateT.run (s := ({} : Std.HashMap String (Option Bool))) do
        let mut arr : Array String := #[]
        for (s, _) in ordMap do
          if (← isPureTrivialFn dC 256 isMetaCaf ("_init_" ++ s) #[]).isNone then arr := arr.push s
        return arr)).1
      for s in nonTriv do
        let some (nm, irD) := owned[s]?
          | return .error s!"unowned init CAF {s} in {m} (from {root})"
        if !(irD matches .fdecl _ #[] ..) || Lean.isMarkedMeta env nm != isMetaCaf then
          return .error s!"invalid/phase-mismatch init CAF {nm} ({s}) in {m} (from {root})"
        let own := if (env.find? nm).isSome then nm
          else irOwnerOfC env ((nameAfterLastAtC nm).getD nm)
        if (env.find? own).isNone || env.getModuleIdxFor? own != some i then
          return .error s!"unowned init CAF aux {nm} (owner {own}) in {m} (from {root})"
        cafOut := cafOut.push (m, nm, own, if isMetaCaf then 2 else 1)
    return .ok (if dC.initCalls.isEmpty then none else some (m, dC), cafOut)
  let mut (out, initTodo, nW) :=
    ((#[] : Array (Name × Name × Name × UInt8)), (#[] : Array _), min 8 jobs.size)
  let runW (w : Nat) : IO (Except String _) := do
    let mut (initsW, cafsW, j) := (#[], #[], w)
    while j < jobs.size do
      let (i, m) := jobs[j]!; j := j + max 1 nW
      match ← checkOne i m with
      | .error e => return .error e
      | .ok (p?, cs) => cafsW := cafsW ++ cs; if let some p := p? then initsW := initsW.push p
    return .ok (initsW, cafsW)
  if nW <= 1 then match ← runW 0 with
    | .error e => return .error e | .ok (ps, cs) => initTodo := ps; out := cs
  else for tk in ← (Array.range nW).mapM fun w => IO.asTask (prio := .dedicated) (runW w) do
    match ← IO.ofExcept tk.get with
    | .error e => return .error e | .ok (ps, cs) => initTodo := initTodo ++ ps; out := out ++ cs
  if let some err ← runInitTodoA env getModIR getModInits trustedStd initMods initTodo root verInds
      then return .error err
  return .ok out
public def checkEnvModulesC (env : Environment) (getModIR : Nat → Array IR.Decl)
    (getModInits : Nat → Array (Name × Name)) (trustedStd initMods : Std.HashSet Name)
    (root : Name) (verInds : Environment → Std.HashSet Name → Array Name → IO (Array Name)) :
    IO (Option String) := do
  let jobs := (Array.range env.header.moduleNames.size).filterMap fun i =>
    let m := env.header.moduleNames[i]!
    if !trustedStd.contains m && !initMods.contains m then some (i, m) else none
  let checkOne (i : Nat) (m : Name) : IO (Except String (Option (Name × ModCData))) := do
    let (pkg?, bad) := (env.getModulePackageByIdx? i,
      fun msg => (.error s!"{msg} in {m} (from {root})" : Except String (Option (Name × ModCData))))
    let some dC ← loadModC m (m == `LeanQbeNative && pkg? == some "leanqbe_native") pkg?
      | return bad "missing .c"
    if !dC.initOk then return bad "invalid .c syntax/init order"
    if dC.hasMain && env.getModuleIdxFor? `main != some i then return bad "unexpected main"
    let .ok (owned, extDecls) := buildModOwnedIR env getModIR i | return bad "bad IR"
    let (inits, (initFnSyms, initValSyms)) := (getModInits i, buildInitSyms env (getModInits i))
    if let some err ← checkModCStructCached env getModIR i m dC owned extDecls inits then
      return .error s!"{err} (from {root})"
    for (sym, _) in dC.fnMap do
      if sym.startsWith "_init_" then
        if !(owned[(sym.drop 6).toString]? matches some (_, .fdecl _ #[] ..)) then return bad sym
      else if !(owned[sym]?.any fun | (_, .fdecl _ xs ..) => !xs.isEmpty | _ => false) then
        return bad sym
    for (s, t) in dC.ptrMap do if !owned.contains s || !dC.valMap.contains t then return bad s
    for (vs, _) in dC.valMap do if !(stripGroundValSym? vs).any owned.contains then return bad vs
    for nm in dC.localDeclSyms do if !owned.contains nm && !extDecls.contains nm then return bad nm
    for fn in dC.initCalls do if !owned.contains fn || !initFnSyms.contains fn then return bad fn
    for s in dC.initVals do if !owned.contains s || !initValSyms.contains s then return bad s
    for fn in initFnSyms do if !dC.initCalls.contains fn then return bad s!"missing @[init] {fn}"
    return .ok (if dC.initCalls.isEmpty then none else some (m, dC))
  let mut (initTodo, nW) := ((#[] : Array (Name × ModCData)), min 8 jobs.size)
  let runW (w : Nat) : IO (Except String _) := do
    let mut (out, j) : Array (Name × ModCData) × Nat := (#[], w)
    while j < jobs.size do
      let (i, m) := jobs[j]!; j := j + max 1 nW; match ← checkOne i m with
      | .error e => return .error e | .ok (some p) => out := out.push p | .ok none => pure ()
    return .ok out
  if nW <= 1 then match ← runW 0 with | .error e => return some e | .ok ps => initTodo := ps
  else for tk in ← (Array.range nW).mapM fun w => IO.asTask (prio := .dedicated) (runW w) do
    match ← IO.ofExcept tk.get with | .error e => return some e | .ok p => initTodo := initTodo ++ p
  runInitTodoA env getModIR getModInits trustedStd initMods initTodo root verInds
end AuditAxiomsCInit
