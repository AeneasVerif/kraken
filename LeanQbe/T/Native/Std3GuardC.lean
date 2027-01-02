/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public meta import Lean
public meta import LeanQbe.T.Native.Std3GuardCEmit
/-!
# `.c` EmitC Syntax, Init-Order, Ownership, and Mutation Verifier (`Std3GuardC`)
Companion TCB module to `LeanQbe.T.Native.Std3GuardElab` (`Lean`-only import, zero `unsafe`,
zero `@[extern]`, zero custom axioms). Verifies emitted `.c` files for every non-stdlib runtime
and meta-imported module:
1. Strict Lean 4.38 EmitC header/footer, syntax, brace/escape hygiene, and symbol ownership.
2. Exact `EmitC.lean:980-1091` module-init state machine (`runtime_initialize_*`,
   `meta_initialize_*`, `initialize_*`), phase-segregated CAF & `@[init]` tracking, exact ordered
   `impInitFns`, exact `initValSyms` pairing + `lean_mark_persistent` parity, strict `onceDecls`.
3. Flow-sensitive MUST-exclusive `lean_ctor_set*` (with exact `lean_alloc_ctor` bounds and
   `IR.Decl` cross-check for exclusive reuse), fresh `lean_closure_set`, strict `fnPend`
   next-line-`{` rule, `lean_inc`/escape/block-exit invalidation, and strict `lean_del_object`
   verification across EVERY function body and `_init_*` CAF.
-/
set_option autoImplicit false
namespace LeanQbe.T.Native.Std3GuardC
public meta section
open Lean Std LeanQbe.T.Native.Std3GuardCEmit
structure MCData where
  (pM vTy vFun : HashMap String String := {}) (vRef : HashMap String (Array String) := {})
  (fM : HashMap String String := {}) (iCalls : Array String := #[]) (iVals : HashSet String := {})
  (iValFn : HashMap String String := {}) (rtCafs mtCafs : Array (String × Name) := #[])
def idByte (b : UInt8) : Bool :=
  (b >= 48 && b <= 57) || (b >= 65 && b <= 90) || (b >= 97 && b <= 122) || b == 95
def isCId (s : String) : Bool := Id.run do
  let bs := s.toUTF8; let n := bs.size; if n == 0 then return false
  let b0 := bs.get! 0
  if !((b0 >= 65 && b0 <= 90) || (b0 >= 97 && b0 <= 122) || b0 == 95) then return false
  for i in [1:n] do if !idByte (bs.get! i) then return false
  return true
def isEmitCBuiltinTokC (t : String) : Bool :=
  (("if else switch case default goto return break sizeof void double float uint8_t uint16_t" ++
    " uint32_t uint64_t size_t lean_object _start _args _aargs LEAN_EXPORT static").splitOn " "
    ).contains t || (t.startsWith "lean_" && let r := (t.drop 5).toString
    (("alloc_ctor ctor_set ctor_set_tag ctor_release ctor_get ctor_get_usize ctor_get_uint8" ++
      " ctor_get_uint16 ctor_get_uint32 ctor_get_uint64 ctor_get_float ctor_get_float32" ++
      " ctor_set_usize ctor_set_uint8 ctor_set_uint16 ctor_set_uint32 ctor_set_uint64" ++
      " ctor_set_float ctor_set_float32 alloc_closure closure_set is_exclusive is_scalar obj_tag"
      ++ " inc inc_ref inc_n inc_ref_n dec dec_ref dec_ref_known del_object box box_usize" ++
      " box_uint32 box_uint64 box_float box_float32 unbox unbox_usize unbox_uint32 unbox_uint64" ++
      " unbox_float unbox_float32 obj_once uint8_once uint16_once uint32_once uint64_once" ++
      " usize_once float_once float32_once apply_m unsigned_to_nat uint64_to_nat cstr_to_nat" ++
      " mk_string_unchecked internal_panic_unreachable").splitOn " ").contains r ||
      (r.startsWith "apply_" && ((r.drop 6).toString.toNat?.any fun n => 1 <= n && n <= 16)))
def isEmitCBuiltinIdentC (tk : String) : Bool :=
  tk.startsWith "v_" || tk.startsWith "_tmp_" || isEmitCBuiltinTokC tk
def isCfTokC : String → Bool
  | "{" | "}" | "else" | "if" | "switch" | "case" | "default" | "goto" | "break" | "return" => true
  | _ => false
structure LineScanRes where
  (ts : Array String) (dB : Int) (semis : Nat)
  (hasBrace hasEq hasExcl hasCtorSet hasClosSet hasDel hasRc hasOnce : Bool)
  (extIds : Array String)
def tokC (s : String) : Array String := Id.run do
  let bs := s.toUTF8; let n := bs.size; let mut (out, i) := (#[], 0)
  while i < n do
    let b := bs.get! i
    if b == 32 || b == 9 || b == 10 || b == 13 || b == 12 || b == 11 then i := i + 1
    else if b == 34 || b == 39 then
      let st := i; i := i + 1
      while i < n do
        let d := bs.get! i; i := i + 1
        if d == 92 && i < n then i := i + 1 else if d == b then break
      out := out.push (String.fromUTF8! (bs.extract st i))
    else if idByte b then
      let st := i; while i < n && idByte (bs.get! i) do i := i + 1
      out := out.push (String.fromUTF8! (bs.extract st i))
    else
      let st := i; i := i + 1
      if b >= 128 then while i < n && (bs.get! i &&& 0xc0) == 0x80 do i := i + 1
      out := out.push (String.fromUTF8! (bs.extract st i))
  return out
def tokLineExC (ln : String) (inFn : Bool) : Option LineScanRes := Id.run do
  let bs := ln.toUTF8; let n := bs.size
  if n > 0 && bs.get! (n - 1) == 92 then return none
  let mut (out, extIds, k, dB, semis) :
      Array String × Array String × Nat × Int × Nat := (#[], #[], 0, 0, 0)
  let mut (hasBrace, hasEq, hasExcl, hasCtorSet, hasClosSet, hasDel, hasRc, hasOnce) :=
    (false, false, false, false, false, false, false, false)
  while k < n do
    let b := bs.get! k
    if b == 0 || b == 13 || b == 35 then return none
    if b == 32 || b == 9 || b == 10 || b == 12 || b == 11 then k := k + 1
    else if b == 34 || b == 39 then
      k := k + 1; let mut cl := false
      while k < n do
        let d := bs.get! k
        if d == 0 || d == 13 then return none
        k := k + 1
        if d == 92 then do
          if k >= n then return none else k := k + 1
        else if d == b then cl := true; break
      if !cl then return none
      out := out.push "\"\""
    else if k + 1 < n && (let c := bs.get! (k + 1);
        (b == 47 && (c == 47 || c == 42)) || (b == 42 && c == 47) || (b == 91 && c == 91) ||
        (b == 93 && c == 93) || (b == 60 && (c == 37 || c == 58)) || (b == 37 && (c == 62 ||
        c == 58)) || (b == 58 && c == 62) || (b == 63 && c == 63)) then return none
    else if idByte b then
      let st := k; while k < n && idByte (bs.get! k) do k := k + 1
      let t := String.fromUTF8! (bs.extract st k)
      if b == 97 || b == 95 || (inFn && b == 101) then
        if t == "asm" || t == "__asm" || t == "__asm__" || t == "__attribute__" ||
            t == "__attribute" || t == "_Pragma" || t == "__extension__" ||
            (inFn && t == "extern") then return none
      if b < 48 || b > 57 then
        if b == 118 && k - st >= 2 && bs.get! (st + 1) == 95 then pure ()
        else if b == 108 then
          if t == "lean_is_exclusive" then hasExcl := true
          else if t == "lean_closure_set" then hasClosSet := true
          else if t.startsWith "lean_ctor_set" then hasCtorSet := true
          else if t == "lean_del_object" then hasDel := true
          else if t.startsWith "lean_inc" || t.startsWith "lean_dec" then hasRc := true
          else if t.endsWith "_once" then hasOnce := true
          if !isEmitCBuiltinTokC t then extIds := extIds.push t
        else if !t.startsWith "_tmp_" && !isEmitCBuiltinTokC t then
          extIds := extIds.push t
      out := out.push t
    else
      k := k + 1
      if b == 59 then semis := semis + 1; out := out.push ";"
      else if b == 61 then hasEq := true; out := out.push "="
      else if b == 123 then dB := dB + 1; hasBrace := true; out := out.push "{"
      else if b == 125 then dB := dB - 1; hasBrace := true; out := out.push "}"
      else if let some s := match b with
        | 40 => some "(" | 41 => some ")" | 44 => some "," | 42 => some "*" | 58 => some ":"
        | 33 => some "!" | _ => none then out := out.push s
      else
        let st := k - 1
        if b >= 128 then while k < n && (bs.get! k &&& 0xc0) == 0x80 do k := k + 1
        out := out.push (String.fromUTF8! (bs.extract st k))
  return some ⟨out, dB, semis, hasBrace, hasEq, hasExcl, hasCtorSet, hasClosSet, hasDel, hasRc,
    hasOnce, extIds⟩
def tokLineC (ln : String) (inFn : Bool) : Option (Array String × Int) :=
  (tokLineExC ln inFn).map fun r => (r.ts, r.dB)
def scanFnLineC (ln : String) (inFn : Bool) : Option Int :=
  (tokLineExC ln inFn).map (·.dB)
def parseValMetaToksC (ty : String) (ts : Array String) :
    Option (Option String × Array String) := Id.run do
  let n := ts.size
  let mut (mf?, rfs, k) : Option String × Array String × Nat := (none, #[], 0)
  while k < n do
    if k + 7 < n && ts[k]! == "." && ts[k + 1]! == "m_fun" && ts[k + 2]! == "=" &&
        ts[k + 3]! == "(" && ts[k + 4]! == "void" && ts[k + 5]! == "*" && ts[k + 6]! == ")" then
      if ts[k + 7]! == "(" && k + 9 < n && ts[k + 9]! == ")" && isCId ts[k + 8]! then
        mf? := some ts[k + 8]!; k := k + 10; continue
      else if isCId ts[k + 7]! then mf? := some ts[k + 7]!; k := k + 8; continue
      else return none
    if k + 1 < n && ts[k]! == "&" && isCId ts[k + 1]! then
      if !rfs.contains ts[k + 1]! then rfs := rfs.push ts[k + 1]!
      k := k + 2; continue
    if k + 4 < n && ts[k]! == "(" && ts[k + 1]! == "lean_object" && ts[k + 2]! == "*" &&
        ts[k + 3]! == ")" then
      let c? := if isCId ts[k + 4]! then some ts[k + 4]!
        else if ts[k + 4]! == "(" && k + 6 < n && isCId ts[k + 5]! && ts[k + 6]! == ")" then
          some ts[k + 5]! else none
      if let some c := c? then if !rfs.contains c then rfs := rfs.push c
    k := k + 1
  if ty == "lean_closure_object" && mf?.isNone then return none
  return some (mf?, rfs)
def parseValMetaC (ty nsRhs : String) : Option (Option String × Array String) :=
  parseValMetaToksC ty (tokC nsRhs)
private def extractSymRefsToksC (ts : Array String) : Array String := Id.run do
  let mut (out, sn) : Array String × HashSet String := (#[], {})
  for tk in ts do
    if (tk.startsWith "l_" || tk.startsWith "lp_" || tk.startsWith "_init_") &&
        isCId tk && !sn.contains tk then
      sn := sn.insert tk; out := out.push tk
  return out
def cSymOf (eP : Environment) (n : Name) : String := match getExportNameFor? eP n with
  | some (.str .anonymous s) => s | _ => if n == `main then "_lean_main" else getSymbolStem eP n
def isClosedAuxNameC : Name → Bool
  | .str p s => s.startsWith "_closed_" || isClosedAuxNameC p
  | .num p _ => isClosedAuxNameC p | .anonymous => false
inductive MutSiteC where
  | oset (i : Nat) | uset (i : Nat) | sset (op : String) (w b : Nat) | setTag (tg : Nat)
  deriving BEq, Hashable
private def irTypeToSsetOpC : IR.IRType → Option String
  | .float => some "lean_ctor_set_float" | .float32 => some "lean_ctor_set_float32"
  | .uint8 => some "lean_ctor_set_uint8" | .uint16 => some "lean_ctor_set_uint16"
  | .uint32 => some "lean_ctor_set_uint32" | .uint64 => some "lean_ctor_set_uint64" | _ => none
structure IRMutInfoC where
  (hasMut hasDel : Bool := false) (sites : HashSet MutSiteC := {})
def collectIRMutInfoC (bd : IR.FnBody) : IRMutInfoC := Id.run do
  let mut (stk, hasMut, hasDel, sites) :
      Array IR.FnBody × Bool × Bool × HashSet MutSiteC := (#[bd], false, false, {})
  while !stk.isEmpty do
    let c := stk.back!; stk := stk.pop; match c with
    | .vdecl _ _ (.reset _ _) k | .vdecl _ _ (.isShared _) k => hasMut := true; stk := stk.push k
    | .vdecl _ _ (.reuse _ ci upd args) k =>
      hasMut := true; if upd then sites := sites.insert (.setTag ci.cidx)
      for i in [:args.size] do sites := sites.insert (.oset i)
      stk := stk.push k
    | .vdecl _ _ _ k => stk := stk.push k
    | .set _ i _ k => hasMut := true; sites := sites.insert (.oset i); stk := stk.push k
    | .uset _ i _ k => hasMut := true; sites := sites.insert (.uset i); stk := stk.push k
    | .sset _ w b _ ty k =>
      hasMut := true; if let some op := irTypeToSsetOpC ty then sites := sites.insert (.sset op w b)
      stk := stk.push k
    | .setTag _ tg k => hasMut := true; sites := sites.insert (.setTag tg); stk := stk.push k
    | .del _ k => hasDel := true; stk := stk.push k
    | .jdecl _ _ u k => stk := (stk.push k).push u
    | .case _ _ _ as => stk := as.foldl (·.push ·.body) stk
    | x => if !x.isTerminal then stk := stk.push x.body
  return ⟨hasMut, hasDel, sites⟩
def irRefsC (b : IR.FnBody) : Array Name := Id.run do
  let mut (stk, out, vis) : Array IR.FnBody × Array Name × HashSet Name := (#[b], #[], {})
  while !stk.isEmpty do
    let c := stk.back!; stk := stk.pop
    if let .vdecl _ _ e k := c then
      stk := stk.push k
      let f? := match e with | .fap f _ | .pap f _ => some f | _ => none
      if let some f := f? then
        if !vis.contains f then vis := vis.insert f; out := out.push f
    else if let .jdecl _ _ u k := c then stk := (stk.push k).push u
    else if let .case _ _ _ as := c then stk := as.foldl (·.push ·.body) stk
    else if !c.isTerminal then stk := stk.push c.body
  return out
def checkWholeModInitOrderC (pM : HashMap String String)
    (fnDeps : HashMap String (Array String)) (iO : HashMap String Nat) : Bool := Id.run do
  if iO.isEmpty then return true
  let mut adj : HashMap String (Int × Array String) := {}
  let getAdj (cur : String) (a : HashMap String (Int × Array String)) :=
    match a[cur]? with
    | some v => (v, a)
    | none =>
      let res := match fnDeps[cur]? with
        | none => (-1, #[])
        | some tks => Id.run do
          let mut (mx, es, sn) : Int × Array String × HashSet String := (-1, #[], {})
          let pushE (t : String) (es : Array String) (sn : HashSet String) :=
            if sn.contains t then (es, sn) else (es.push t, sn.insert t)
          for tk in tks do
            if let some dP := iO[tk]? then
              if Int.ofNat dP > mx then mx := Int.ofNat dP
            if fnDeps.contains tk then
              let (e', s') := pushE tk es sn; es := e'; sn := s'
            if let some g := pM[tk]? then
              let (e', s') := pushE g es sn; es := e'; sn := s'
            if tk.endsWith "_once" then
              let ib := "_init_" ++ (tk.dropEnd 5).toString
              if fnDeps.contains ib then
                let (e', s') := pushE ib es sn; es := e'; sn := s'
          return (mx, es)
      (res, a.insert cur res)
  let mut (nextIdx, idxM, lowM, onStk, tarStk, maxR) :
      Nat × HashMap String Nat × HashMap String Nat × HashSet String × Array String ×
      HashMap String Int := (0, {}, {}, {}, #[], {})
  for (s0, _) in iO do
    let root := "_init_" ++ s0
    if idxM.contains root then continue
    let ((_, rEs), adj0) := getAdj root adj; adj := adj0
    idxM := idxM.insert root nextIdx; lowM := lowM.insert root nextIdx; nextIdx := nextIdx + 1
    onStk := onStk.insert root; tarStk := tarStk.push root
    let mut dfs : Array (String × Array String × Nat) := #[(root, rEs, 0)]
    while !dfs.isEmpty do
      let (u, es, k) := dfs.back!; dfs := dfs.pop
      if h : k < es.size then
        dfs := dfs.push (u, es, k + 1)
        let w := es[k]
        match idxM[w]? with
        | none =>
          let ((_, wEs), adj1) := getAdj w adj; adj := adj1
          idxM := idxM.insert w nextIdx; lowM := lowM.insert w nextIdx; nextIdx := nextIdx + 1
          onStk := onStk.insert w; tarStk := tarStk.push w; dfs := dfs.push (w, wEs, 0)
        | some wIdx =>
          if onStk.contains w && wIdx < lowM[u]! then lowM := lowM.insert u wIdx
      else
        if !dfs.isEmpty then
          let par := dfs.back!.1
          if lowM[u]! < lowM[par]! then lowM := lowM.insert par lowM[u]!
        if lowM[u]! == idxM[u]! then
          let mut comp : Array String := #[]
          while !tarStk.isEmpty do
            let v := tarStk.back!; tarStk := tarStk.pop
            onStk := onStk.erase v; comp := comp.push v; if v == u then break
          let mut mC : Int := -1
          for v in comp do
            let (dm, vEs) := adj[v]!
            if dm > mC then mC := dm
            for w in vEs do if let some wm := maxR[w]? then if wm > mC then mC := wm
          for v in comp do maxR := maxR.insert v mC
  for (s0, pos) in iO do
    if maxR["_init_" ++ s0]?.getD (-1) >= Int.ofNat pos then return false
  return true
private def isUnboxInitRhsC (rhs : String) : Bool :=
  #["lean_unbox", "lean_unbox_usize", "lean_unbox_uint32", "lean_unbox_uint64",
    "lean_unbox_float", "lean_unbox_float32"].any
    (rhs == s!"{·}(lean_io_result_get_value(res));")
/-- Exact `EmitC.lean:980-1091` phase-segregated initializer accumulator. -/
private structure InitAccC where
  (st rtC mtC allC : Nat := 0) (sawBody rtSawLeanInit allSawLeanInit allSawTailSelfRet : Bool :=
    false) (pendP pendCall : Option String := none) (rtIO mtIO allIO : HashMap String Nat := {})
  (rtCalls mtCalls allCalls rtVals mtVals allVals rtImps mtImps allImps : Array String := #[])
  (rtPairs mtPairs allPairs : Array (String × Option String) := #[])
  (objVals scVals pers : HashSet String := {})
private def addPhasePairC (md : Nat) (fn : String) (val? : Option String) (a : InitAccC) :
    InitAccC := if md == 2 then { a with rtPairs := a.rtPairs.push (fn, val?) } else if md == 3 then
      { a with mtPairs := a.mtPairs.push (fn, val?) }
    else { a with allPairs := a.allPairs.push (fn, val?) }
private def addPhaseValC (md : Nat) (s : String) (a : InitAccC) : InitAccC :=
  let pushU (xs : Array String) := if xs.contains s then xs else xs.push s
  if md == 2 then { a with rtVals := pushU a.rtVals } else if md == 3 then
    { a with mtVals := pushU a.mtVals } else { a with allVals := pushU a.allVals }
private def stepInitBodyC (md : Nat) (fnName ln : String) (a : InitAccC) : Option InitAccC := do
  if ln.startsWith "lean_mark_persistent(" && ln.endsWith ");" then
    let sym := ((ln.drop 21).dropEnd 2).toString
    if isCId sym && a.pendP == some sym then
      return { a with pers := a.pers.insert sym, pendP := none }
    else none
  let a := { a with pendP := none }
  if ln == "return lean_io_result_mk_ok(lean_box(0));" then return { a with st := 99 }
  else if md == 6 && !a.sawBody && ln == s!"return {fnName}(builtin);" then
    return { a with allSawTailSelfRet := true, st := 99 }
  else if ln.startsWith "res = " && ln.endsWith "(builtin);" then
    if a.sawBody then none
    let fn := ((ln.drop 6).dropEnd 10).toString
    let okPfx := if md == 2 || md == 3 then fn.startsWith "runtime_initialize_"
      else fn.startsWith "initialize_" || fn.startsWith "runtime_initialize_" ||
        fn.startsWith "meta_initialize_"
    if !isCId fn || !okPfx then none
    let a' := if md == 2 then { a with rtImps := a.rtImps.push fn } else if md == 3 then
        { a with mtImps := a.mtImps.push fn } else { a with allImps := a.allImps.push fn }
    return { a' with st := 10 }
  else if ln.startsWith "res = " && ln.endsWith "();" then
    let fn := ((ln.drop 6).dropEnd 3).toString; if !isCId fn then none
    let pushU (xs : Array String) := if xs.contains fn then xs else xs.push fn
    let a' := if md == 2 then { a with rtCalls := pushU a.rtCalls } else if md == 3 then
        { a with mtCalls := pushU a.mtCalls } else { a with allCalls := pushU a.allCalls }
    return { a' with pendCall := some fn, sawBody := true, st := 20 }
  else match ln.splitOn " = _init_" with
    | [s, tl] =>
      if !isCId s || tl != s ++ "();" then none
      if md == 2 then if a.rtIO.contains s then none else
        return { a with rtIO := a.rtIO.insert s a.rtC, rtC := a.rtC + 1,
                        sawBody := true, pendP := some s }
      else if md == 3 then if a.mtIO.contains s then none else
        return { a with mtIO := a.mtIO.insert s a.mtC, mtC := a.mtC + 1,
                        sawBody := true, pendP := some s }
      else if a.allIO.contains s then none else
        return { a with allIO := a.allIO.insert s a.allC, allC := a.allC + 1,
                        sawBody := true, pendP := some s }
    | _ => none
private def stepInitFnLineC (md : Nat) (fnName ln : String) (a : InitAccC) : Option InitAccC := do
  if ln.isEmpty then return a
  let gVar := if md == 2 then "_G_runtime_initialized"
    else if md == 3 then "_G_meta_initialized" else "_G_initialized"
  match a.st with
  | 0 => if ln == "lean_object * res;" || ln == "lean_object* res;" then return { a with st := 1 }
         else none
  | 1 => if ln == s!"if ({gVar}) return lean_io_result_mk_ok(lean_box(0));" then
           return { a with st := 2 } else none
  | 2 => if ln == s!"{gVar} = true;" then return { a with st := 3 } else none
  | 3 =>
    if md != 3 && (ln == "lean_initialize_runtime_module();" || ln == "lean_initialize();") then
      if md == 2 then return { a with rtSawLeanInit := true, st := 4 }
      else return { a with allSawLeanInit := true, st := 4 }
    else stepInitBodyC md fnName ln { a with st := 4 }
  | 4 => stepInitBodyC md fnName ln a
  | 10 => if ln == "if (lean_io_result_is_error(res)) return res;" then return { a with st := 11 }
          else none
  | 11 | 23 => if ln == "lean_dec_ref(res);" then return { a with st := 4 } else none
  | 20 => if ln == "if (lean_io_result_is_error(res)) return res;" then return { a with st := 21 }
          else none
  | 21 =>
    let some fn := a.pendCall | none
    if ln == "lean_dec_ref(res);" then
      return addPhasePairC md fn none { a with pendCall := none, st := 4 }
    else match ln.splitOn " = " with
      | [s, rhs] =>
        if !isCId s then none
        let a1 := addPhaseValC md s a
        if rhs == "lean_io_result_get_value(res);" then
          return { a1 with objVals := a1.objVals.insert s, pendP := some s, st := 22 }
        else if isUnboxInitRhsC rhs then
          let a2 := addPhasePairC md fn (some s) { a1 with pendCall := none }
          return { a2 with scVals := a2.scVals.insert s, st := 23 }
        else none
      | _ => none
  | 22 =>
    let some fn := a.pendCall | none
    let some s := a.pendP | none
    if ln == "lean_dec_ref(res);" then
      return addPhasePairC md fn (some s) { a with pendCall := none, pendP := none, st := 4 }
    else if ln == s!"lean_mark_persistent({s});" then
      let a1 := addPhasePairC md fn (some s) { a with pendCall := none, pendP := none }
      return { a1 with pers := a1.pers.insert s, st := 23 }
    else none
  | _ => none
def isScalarCTyC (t : String) : Bool :=
  #["uint8_t", "uint16_t", "uint32_t", "uint64_t", "size_t", "double", "float"].contains t
private def findAssignEqIdxC (ts : Array String) : Option (Option Nat) := Id.run do
  let mut hit : Option Nat := none
  for k in [:ts.size] do
    if ts[k]! == "=" then
      let prev := if k > 0 then ts[k - 1]! else ""
      let nxt := if k + 1 < ts.size then ts[k + 1]! else ""
      if prev != "=" && prev != "!" && prev != "<" && prev != ">" && nxt != "=" then
        if hit.isSome then return none
        hit := some k
  return some hit
def eraseUsedClosesC (cl : HashMap String Nat) (ts : Array String) : HashMap String Nat :=
  if cl.isEmpty then cl else ts.foldl (init := cl) fun m t =>
    if m.contains t then m.erase t else m
def isNumLitC (s : String) : Bool :=
  let s := (s.dropEndWhile (fun c => #['u', 'U', 'l', 'L', 'f', 'F'].contains c)).toString
  if s.isEmpty then false
  else if s.startsWith "0x" || s.startsWith "0X" then
    let h := (s.drop 2).toString
    !h.isEmpty && h.all fun c => c.isDigit || ('a' <= c && c <= 'f') || ('A' <= c && c <= 'F')
  else s.all fun c => c.isDigit || c == '.'
def scalarSetWidth : String → Nat
  | "lean_ctor_set_uint8" => 1 | "lean_ctor_set_uint16" => 2
  | "lean_ctor_set_uint32" | "lean_ctor_set_float32" => 4
  | "lean_ctor_set_uint64" | "lean_ctor_set_usize" | "lean_ctor_set_float" => 8 | _ => 0
def parseCtorAllocArgsC (rhs : Array String) : Option (Nat × Nat × Nat × Nat) :=
  -- `lean_alloc_ctor(tg, nObjs, scExpr);` -> `(tg, nObjs, nUsize, nSsize)`
  if rhs.size < 8 || rhs[0]! != "lean_alloc_ctor" || rhs[1]! != "(" ||
      rhs[rhs.size - 2]! != ")" || rhs[rhs.size - 1]! != ";" ||
      rhs[3]! != "," || rhs[5]! != "," then none
  else match rhs[2]!.toNat?, rhs[4]!.toNat? with
    | some tg, some nObjs =>
      if tg >= 244 then none
      else match rhs.extract 6 (rhs.size - 2) with
        | #[s] => s.toNat?.map (tg, nObjs, 0, ·)
        | #["sizeof", "(", "size_t", ")", "*", u] => u.toNat?.map (tg, nObjs, ·, 0)
        | #["sizeof", "(", "size_t", ")", "*", u, "+", s] =>
          match u.toNat?, s.toNat? with
          | some uN, some sN => some (tg, nObjs, uN, sN) | _, _ => none
        | _ => none
    | _, _ => none
def parseSsetOffPairC (ts : Array String) : Option (Nat × Nat) :=
  match ts with
  | #[k] => k.toNat?.map (0, ·)
  | #["sizeof", "(", "void", "*", ")", "*", n] => n.toNat?.map (·, 0)
  | #["sizeof", "(", "void", "*", ")", "*", n, "+", k] =>
    match n.toNat?, k.toNat? with
    | some w, some b => some (w, b) | _, _ => none
  | _ => none
def parseScalarOffC (nObjs : Nat) (ts : Array String) : Option Nat :=
  match parseSsetOffPairC ts with
  | some (w, b) => if w == nObjs then some b else none
  | none => none
private def isReadOnlyPrimC : String → Bool
  | "lean_ctor_get" | "lean_ctor_get_usize" | "lean_ctor_get_uint8" | "lean_ctor_get_uint16"
  | "lean_ctor_get_uint32" | "lean_ctor_get_uint64" | "lean_ctor_get_float"
  | "lean_ctor_get_float32" | "lean_obj_tag" | "lean_is_scalar" | "lean_is_exclusive"
  | "lean_ctor_release" | "lean_array_get_size" | "lean_array_size"
  | "lean_array_fget_borrowed" | "lean_array_get_borrowed" | "lean_array_uget_borrowed" => true
  | _ => false
abbrev ElseEndC := HashMap String (Nat × Nat × Nat) × HashSet String × HashSet String ×
  HashSet String × Array String × Bool × HashSet Nat × HashMap String (HashSet String) ×
  HashMap String (HashSet Nat) × HashSet Nat × Bool
/-- Per-block saved state for flow-sensitive freshness & kill tracking. -/
structure BlkFrameC where
  (tok : Option Nat) (savedFresh : HashMap String (Nat × Nat × Nat))
  (savedReuse savedKilled savedFreed : HashSet String)
  (savedFGen savedFDeltaSz savedFErasedSz : Nat := 0) (savedFDirty : Bool := false)
  (savedKillToks : HashSet Nat) (savedAliases : HashMap String (HashSet String) := {})
  (savedAliasExcl : HashMap String (HashSet Nat) := {}) (savedMutToks : HashSet Nat := {})
  (elseMerge : Option ElseEndC := none)
  deriving Inhabited
structure CfgTrackC where
  (expectBrace sawStart : Bool := false) (openLbls : Array (String × Nat) := #[])
  (closedLbls lblHadOuterTok backGotoTgts fnParams declVars startFreed mutOrExclVars :
    HashSet String := {}) (lblEntryTok : HashMap String Nat := {})
  (lblMutSites : HashMap String (Array (String × Option Nat × Bool)) := {})
  (lblEdges : HashMap String (Array String) := {})
  (aliases : HashMap String (HashSet String) := {})
  (aliasExcl : HashMap String (HashSet Nat) := {})
  (gotoAliasExcl : HashMap String (HashMap String (HashSet Nat)) := {})
  (mutatedToks : HashSet Nat := {}) (gotoMutToks : HashMap String (HashSet Nat) := {})
private def unlinkAliasC (al : HashMap String (HashSet String)) (v : String) :
    HashMap String (HashSet String) := match al[v]? with
  | none => al
  | some ps => ps.fold (init := al.erase v) fun m p => match m[p]? with
    | some s => let s' := s.erase v; if s'.isEmpty then m.erase p else m.insert p s' | none => m
private def linkAliasC (al0 : HashMap String (HashSet String)) (lhs src : String) :
    HashMap String (HashSet String) :=
  if lhs == src then al0 else
    let al := unlinkAliasC al0 lhs; let grp := (al[src]?.getD {}).insert src
    grp.fold (init := al.insert lhs grp) fun m p => m.insert p ((m[p]?.getD {}).insert lhs)
private def mergeAliasExclC (a b : HashMap String (HashSet Nat)) : HashMap String (HashSet Nat) :=
  if a.isEmpty then b else if b.isEmpty then a else
    b.fold (init := a) fun m k s => m.insert k (s.fold (·.insert ·) (m[k]?.getD {}))
private def mergeAliasesC (a b : HashMap String (HashSet String)) :
    HashMap String (HashSet String) := if a.isEmpty then b else if b.isEmpty then a else
    b.fold (init := a) fun m k s => m.insert k (s.fold (·.insert ·) (m[k]?.getD {}))
private def markExclAliasesC (cfg : CfgTrackC) (obj : String) (tk : Nat) : CfgTrackC :=
  match cfg.aliases[obj]? with
  | none => { cfg with mutOrExclVars := cfg.mutOrExclVars.insert obj }
  | some ps =>
    { cfg with
      aliasExcl := ps.fold (init := cfg.aliasExcl) fun m a =>
        if a == obj then m else m.insert a ((m[a]?.getD {}).insert tk),
      mutOrExclVars := cfg.mutOrExclVars.insert obj }
private def hasLblCycleC (edges : HashMap String (Array String)) : Bool := Id.run do
  if edges.isEmpty then return false
  let mut (st, stk) : HashMap String UInt8 × Array (String × Nat) := ({}, #[])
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
private def markOuterMutLblsC (cfg : CfgTrackC) (v : String) (tk? : Option Nat) (isRe : Bool) :
    CfgTrackC := if cfg.openLbls.isEmpty then cfg else
  { cfg with lblMutSites := cfg.openLbls.foldl (init := cfg.lblMutSites) fun m (lb, _) =>
      m.insert lb ((m[lb]?.getD #[]).push (v, tk?, isRe)) }
structure FnScanSt where
  (fnEx fnHasDel fnBadS freedDirty terminated : Bool := false) (freedGen fnTok : Nat := 0)
  (freshCtors : HashMap String (Nat × Nat × Nat) := {})
  (curReuse fnReset fnResetPois curKilled curFreed onceUsed bareSyms : HashSet String := {})
  (gotoReuse : HashMap String (HashSet String) := {}) (curLbl : Option String := none)
  (usedReuseAtLbl : Array (String × String) := #[]) (freedDelta freedErased : Array String := #[])
  (fnShv fnExAl fnCloses : HashMap String Nat := {}) (killedToks : HashSet Nat := {})
  (gotoKilled : HashMap String (HashSet String × HashSet String × Nat × Bool × HashSet Nat) := {})
  (fnStk : Array BlkFrameC := #[]) (fnPend : Option Nat := none)
  (lastPre : Option BlkFrameC := none)
  (pendElseMerge lastEnd : Option ElseEndC := none) (exclMuts : Array MutSiteC := #[])
  (cfg : CfgTrackC := {})
private def unionSetC {α : Type} [BEq α] [Hashable α] (a b : HashSet α) : HashSet α :=
  if a.isEmpty then b else if b.isEmpty then a
  else if a.size <= b.size then a.fold (·.insert ·) b else b.fold (·.insert ·) a
private def eraseFreedC (st : FnScanSt) (v : String) : FnScanSt :=
  if st.curFreed.contains v then
    match st with
    | { fnEx, fnHasDel, fnBadS, freshCtors, curReuse, gotoReuse, curLbl, usedReuseAtLbl,
        fnShv, fnExAl, fnReset, fnResetPois, fnCloses, curKilled, curFreed, freedGen,
        freedDelta, freedErased, freedDirty, killedToks, gotoKilled, fnStk, fnPend, fnTok,
        terminated, pendElseMerge, lastPre, lastEnd, exclMuts, onceUsed, bareSyms, cfg } =>
      { fnEx, fnHasDel, fnBadS, freshCtors, curReuse, gotoReuse, curLbl, usedReuseAtLbl,
        fnShv, fnExAl, fnReset, fnResetPois, fnCloses, curKilled,
        curFreed := curFreed.erase v, freedGen, freedDelta,
        freedErased := freedErased.push v, freedDirty, killedToks, gotoKilled, fnStk, fnPend,
        fnTok, terminated, pendElseMerge, lastPre, lastEnd, exclMuts, onceUsed, bareSyms, cfg }
  else st
private def isTokActiveC (st : FnScanSt) (t : Nat) : Bool :=
  !st.killedToks.contains t && st.fnStk.any (·.tok == some t)
private def isVarExclNowC (st : FnScanSt) (v : String) : Bool :=
  !st.curKilled.contains v && !st.curFreed.contains v && (st.fnExAl[v]?.any (isTokActiveC st))
private def isVarReuseNowC (st : FnScanSt) (v : String) : Bool :=
  !st.curKilled.contains v && !st.curFreed.contains v && st.curReuse.contains v &&
    (st.fnExAl[v]?.all (!st.killedToks.contains ·))
private def killVarC (st : FnScanSt) (v : String) (killExclTok : Bool) (isFree : Bool := false) :
    FnScanSt := match st with
  | { fnEx, fnHasDel, fnBadS, freshCtors, curReuse, gotoReuse, curLbl, usedReuseAtLbl, fnShv,
      fnExAl, fnReset, fnResetPois, fnCloses, curKilled, curFreed, freedGen, freedDelta,
      freedErased, freedDirty, killedToks, gotoKilled, fnStk, fnPend, fnTok, terminated,
      pendElseMerge, lastPre, lastEnd, exclMuts, onceUsed, bareSyms, cfg } =>
    let tracked := (!freshCtors.isEmpty && freshCtors.contains v) || (!curReuse.isEmpty &&
      curReuse.contains v) || (!fnExAl.isEmpty && fnExAl.contains v) ||
      (!fnReset.isEmpty && fnReset.contains v)
    let killedToks := if !tracked then killedToks else match fnExAl[v]? with
      | some t => if killExclTok || fnStk.any (·.tok == some t) || fnReset.contains v then
          killedToks.insert t else killedToks | none => killedToks
    let (curFreed, freedDelta) := if isFree && !curFreed.contains v then
      (curFreed.insert v, freedDelta.push v) else (curFreed, freedDelta)
    let freshCtors := if tracked && !freshCtors.isEmpty then freshCtors.erase v else freshCtors
    let curReuse := if tracked && !curReuse.isEmpty then curReuse.erase v else curReuse
    let fnCloses := if fnCloses.isEmpty then fnCloses else fnCloses.erase v
    let curKilled := if tracked then curKilled.insert v else curKilled
    { fnEx, fnHasDel, fnBadS, freshCtors, curReuse, gotoReuse, curLbl, usedReuseAtLbl, fnShv,
      fnExAl, fnReset, fnResetPois, fnCloses, curKilled, curFreed, freedGen, freedDelta,
      freedErased, freedDirty, killedToks, gotoKilled, fnStk, fnPend, fnTok, terminated,
      pendElseMerge, lastPre, lastEnd, exclMuts, onceUsed, bareSyms, cfg }
private def checkReadAliasC (st : FnScanSt) (v : String) : FnScanSt :=
  if st.cfg.aliasExcl.isEmpty then st else match st.cfg.aliasExcl[v]? with
    | none => st | some tks => { st with
        killedToks := tks.fold (·.insert ·) st.killedToks,
        fnBadS := st.fnBadS || tks.any st.cfg.mutatedToks.contains }
private def checkReadToksC (st : FnScanSt) (ts : Array String) : FnScanSt :=
  if st.cfg.aliasExcl.isEmpty then st
  else ts.foldl (init := st) fun s t => if t.startsWith "v_" then checkReadAliasC s t else s
private def clearLhsC (st : FnScanSt) (lhs : String) (isBox0 : Bool := false)
    (dep? : Option String := none) : FnScanSt := match st with
  | { fnEx, fnHasDel, fnBadS, freshCtors, curReuse, gotoReuse, curLbl, usedReuseAtLbl, fnShv,
      fnExAl, fnReset, fnResetPois, fnCloses, curKilled, curFreed, freedGen, freedDelta,
      freedErased, freedDirty, killedToks, gotoKilled, fnStk, fnPend, fnTok, terminated,
      pendElseMerge, lastPre, lastEnd, exclMuts, onceUsed, bareSyms, cfg } =>
    let (curFreed, freedErased) := if !curFreed.isEmpty && curFreed.contains lhs then
      (curFreed.erase lhs, freedErased.push lhs) else (curFreed, freedErased)
    let fnShv := if fnShv.isEmpty then fnShv else fnShv.erase lhs
    let fnExAl := if isBox0 || fnExAl.isEmpty then fnExAl else fnExAl.erase lhs
    let freshCtors := if freshCtors.isEmpty then freshCtors else freshCtors.erase lhs
    let curReuse := if curReuse.isEmpty then curReuse else curReuse.erase lhs
    let fnReset := if isBox0 || fnReset.isEmpty then fnReset else fnReset.erase lhs
    let fnResetPois := if isBox0 then fnResetPois else fnResetPois.insert lhs
    let curKilled := if curKilled.isEmpty then curKilled else curKilled.erase lhs
    let bareSyms := match dep? with | some d => bareSyms.insert d | none => bareSyms
    let cfg := if cfg.aliases.isEmpty && cfg.aliasExcl.isEmpty then cfg else
      { cfg with aliases := unlinkAliasC cfg.aliases lhs, aliasExcl := cfg.aliasExcl.erase lhs }
    { fnEx, fnHasDel, fnBadS, freshCtors, curReuse, gotoReuse, curLbl, usedReuseAtLbl, fnShv,
      fnExAl, fnReset, fnResetPois, fnCloses, curKilled, curFreed, freedGen, freedDelta,
      freedErased, freedDirty, killedToks, gotoKilled, fnStk, fnPend, fnTok, terminated,
      pendElseMerge, lastPre, lastEnd, exclMuts, onceUsed, bareSyms, cfg }
private def allocCtorLhsC (st : FnScanSt) (lhs : String) (nN nU scN : Nat) : FnScanSt :=
  match st with
  | { fnEx, fnHasDel, fnBadS, freshCtors, curReuse, gotoReuse, curLbl, usedReuseAtLbl, fnShv,
      fnExAl, fnReset, fnResetPois, fnCloses, curKilled, curFreed, freedGen, freedDelta,
      freedErased, freedDirty, killedToks, gotoKilled, fnStk, fnPend, fnTok, terminated,
      pendElseMerge, lastPre, lastEnd, exclMuts, onceUsed, bareSyms, cfg } =>
    let (curFreed, freedErased) := if !curFreed.isEmpty && curFreed.contains lhs then
      (curFreed.erase lhs, freedErased.push lhs) else (curFreed, freedErased)
    let fnShv := if fnShv.isEmpty then fnShv else fnShv.erase lhs
    let fnExAl := if fnExAl.isEmpty then fnExAl else fnExAl.erase lhs
    let freshCtors := freshCtors.insert lhs (nN, nU, scN)
    let curReuse := if curReuse.isEmpty then curReuse else curReuse.erase lhs
    let fnReset := if fnReset.isEmpty then fnReset else fnReset.erase lhs
    let fnResetPois := fnResetPois.insert lhs
    let curKilled := if curKilled.isEmpty then curKilled else curKilled.erase lhs
    let cfg := if cfg.aliases.isEmpty && cfg.aliasExcl.isEmpty then cfg else
      { cfg with aliases := unlinkAliasC cfg.aliases lhs, aliasExcl := cfg.aliasExcl.erase lhs }
    { fnEx, fnHasDel, fnBadS, freshCtors, curReuse, gotoReuse, curLbl, usedReuseAtLbl, fnShv,
      fnExAl, fnReset, fnResetPois, fnCloses, curKilled, curFreed, freedGen, freedDelta,
      freedErased, freedDirty, killedToks, gotoKilled, fnStk, fnPend, fnTok, terminated,
      pendElseMerge, lastPre, lastEnd, exclMuts, onceUsed, bareSyms, cfg }
private def assignVarC (st0 : FnScanSt) (lhs src : String) : FnScanSt :=
  match checkReadAliasC st0 src with
  | { fnEx, fnHasDel, fnBadS, freshCtors, curReuse, gotoReuse, curLbl, usedReuseAtLbl, fnShv,
      fnExAl, fnReset, fnResetPois, fnCloses, curKilled, curFreed, freedGen, freedDelta,
      freedErased, freedDirty, killedToks, gotoKilled, fnStk, fnPend, fnTok, terminated,
      pendElseMerge, lastPre, lastEnd, exclMuts, onceUsed, bareSyms, cfg } =>
    let srcNotK := (curKilled.isEmpty || !curKilled.contains src) &&
      (curFreed.isEmpty || !curFreed.contains src)
    let srcExTok? := if srcNotK && !fnExAl.isEmpty then fnExAl[src]? else none
    let tOk := srcExTok?.any fun t => !killedToks.contains t && fnStk.any (·.tok == some t)
    let srcFrInfo? := if srcNotK && !freshCtors.isEmpty then freshCtors[src]? else none
    let srcRe := srcNotK && !curReuse.isEmpty && curReuse.contains src &&
      (fnExAl[src]?.all (!killedToks.contains ·))
    let fnShv := if fnShv.isEmpty then fnShv else
      let s' := fnShv.erase lhs; match s'[src]? with | some t => s'.insert lhs t | none => s'
    let fnExAl := if fnExAl.isEmpty then fnExAl else fnExAl.erase lhs
    let (fnExAl, fnReset, fnResetPois) := if tOk && !fnResetPois.contains lhs then
        (fnExAl.insert lhs srcExTok?.get!, fnReset.insert lhs, fnResetPois)
      else (fnExAl, if fnReset.isEmpty then fnReset else fnReset.erase lhs, fnResetPois.insert lhs)
    let freshCtors := match srcFrInfo? with
      | some info => (freshCtors.erase src).insert lhs info
      | none => if freshCtors.isEmpty then freshCtors else freshCtors.erase lhs
    let curReuse := if tOk || srcFrInfo?.isSome || srcRe then curReuse.insert lhs
      else if curReuse.isEmpty then curReuse else curReuse.erase lhs
    let (curFreed, freedErased) := if !curFreed.isEmpty && curFreed.contains lhs then
      (curFreed.erase lhs, freedErased.push lhs) else (curFreed, freedErased)
    let curKilled := if curKilled.isEmpty then curKilled else curKilled.erase lhs
    let (al', ae0) := (linkAliasC cfg.aliases lhs src, cfg.aliasExcl.erase lhs)
    let ae1 := if tOk && lhs != src then ae0.insert src ((ae0[src]?.getD {}).insert srcExTok?.get!)
      else match ae0[src]? with | some ts => ae0.insert lhs ts | none => ae0
    let cfg := { cfg with aliases := al', aliasExcl := ae1 }
    { fnEx, fnHasDel, fnBadS, freshCtors, curReuse, gotoReuse, curLbl, usedReuseAtLbl, fnShv,
      fnExAl, fnReset, fnResetPois, fnCloses, curKilled, curFreed, freedGen, freedDelta,
      freedErased, freedDirty, killedToks, gotoKilled, fnStk, fnPend, fnTok, terminated,
      pendElseMerge, lastPre, lastEnd, exclMuts, onceUsed, bareSyms, cfg }
private def killCallArgsC (st0 : FnScanSt) (args : Array String) : FnScanSt :=
  args.foldl (init := st0) fun st t =>
    if t.startsWith "v_" || t.startsWith "_tmp_" then killVarC st t true else st
private def liveReuseSetC (st : FnScanSt) : HashSet String :=
  if st.curReuse.isEmpty then {}
  else st.curReuse.fold (init := ({} : HashSet String)) fun s v =>
    if isVarReuseNowC st v then s.insert v else s
private def recordGotoKillC (st : FnScanSt) (lbl : String) : Option FnScanSt :=
  if lbl == "_start" then some { st with
      terminated := true, fnCloses := {},
      cfg := { st.cfg with startFreed := unionSetC st.cfg.startFreed st.curFreed } }
  else if st.cfg.openLbls.any (·.1 == lbl) then none
  else
    let curDirty := st.freedDirty || !st.freedErased.isEmpty
    let (v', f', fg', fd', t') := match st.gotoKilled[lbl]? with
      | none => (st.curKilled, st.curFreed, st.freedGen, curDirty, st.killedToks)
      | some (prevV, prevF, prevG, prevD, prevT) =>
        let (f', fg', fd') := if st.freedGen == prevG && !curDirty && !prevD then
            (st.freedDelta.foldl (·.insert ·) prevF, prevG, false)
          else (unionSetC prevF st.curFreed, prevG, true)
        (unionSetC prevV st.curKilled, f', fg', fd', unionSetC prevT st.killedToks)
    let curR := liveReuseSetC st
    let r' := match st.gotoReuse[lbl]? with
      | none => curR
      | some prevR => if prevR.isEmpty || curR.isEmpty then {}
        else prevR.fold (init := ({} : HashSet String)) fun s x =>
          if curR.contains x then s.insert x else s
    let src := st.curLbl.getD "_start"; let es := st.cfg.lblEdges[src]?.getD #[]
    let es' := if es.contains lbl then es else es.push lbl
    let bg' := if st.cfg.closedLbls.contains lbl then st.cfg.backGotoTgts.insert lbl
      else st.cfg.backGotoTgts
    let gae' := st.cfg.gotoAliasExcl.insert lbl
      (mergeAliasExclC (st.cfg.gotoAliasExcl[lbl]?.getD {}) st.cfg.aliasExcl)
    let gmt' := st.cfg.gotoMutToks.insert lbl
      (unionSetC (st.cfg.gotoMutToks[lbl]?.getD {}) st.cfg.mutatedToks)
    let cfg' := { st.cfg with
      backGotoTgts := bg', lblEdges := st.cfg.lblEdges.insert src es',
      gotoAliasExcl := gae', gotoMutToks := gmt' }
    some { st with gotoKilled := st.gotoKilled.insert lbl (v', f', fg', fd', t'),
                   gotoReuse := st.gotoReuse.insert lbl r', terminated := true, fnCloses := {},
                   cfg := cfg' }
private def enterBlockC (st : FnScanSt) : FnScanSt :=
  let fr : BlkFrameC := ⟨st.fnPend, st.freshCtors, st.curReuse, st.curKilled, st.curFreed,
    st.freedGen, st.freedDelta.size, st.freedErased.size, st.freedDirty, st.killedToks,
    st.cfg.aliases, st.cfg.aliasExcl, st.cfg.mutatedToks, st.pendElseMerge⟩
  { st with
    fnStk := st.fnStk.push fr, fnPend := none, pendElseMerge := none, lastPre := none,
    lastEnd := none, fnCloses := {}, terminated := false,
    cfg := { st.cfg with expectBrace := false } }
private def exitBlockC (st : FnScanSt) : FnScanSt :=
  if st.fnStk.isEmpty then { st with fnCloses := {}, lastPre := none, lastEnd := none }
  else
    let (fr, stk') := (st.fnStk.back!, st.fnStk.pop)
    let (oLbls, cLbls) := Id.run do
      let mut (ol, cl) := (st.cfg.openLbls, st.cfg.closedLbls)
      while !ol.isEmpty && ol.back!.2 == stk'.size do cl := cl.insert ol.back!.1; ol := ol.pop
      return (ol, cl)
    let curLbl' := oLbls.back?.map (·.1)
    let (endAl, endAE, endMT) := if st.terminated then
        (fr.savedAliases, fr.savedAliasExcl, fr.savedMutToks)
      else (mergeAliasesC fr.savedAliases st.cfg.aliases,
        mergeAliasExclC fr.savedAliasExcl st.cfg.aliasExcl,
        unionSetC fr.savedMutToks st.cfg.mutatedToks)
    let endK := if st.terminated then fr.savedKilled else unionSetC fr.savedKilled st.curKilled
    let endKT := if st.terminated then fr.savedKillToks else if st.freedGen == fr.savedFGen then
      st.killedToks else unionSetC fr.savedKillToks st.killedToks
    let hadFErase := st.freedErased.size > fr.savedFErasedSz
    let (endF, endFGen, endFDelta, endFErased, endFDirty) := if st.terminated then
        (fr.savedFreed, fr.savedFGen, st.freedDelta.shrink fr.savedFDeltaSz,
          st.freedErased.shrink fr.savedFErasedSz, fr.savedFDirty)
      else if st.freedGen == fr.savedFGen && !st.freedDirty && !fr.savedFDirty then
        if !hadFErase then (st.curFreed, st.freedGen, st.freedDelta, st.freedErased, false)
        else let fRest := Id.run do
            let mut f := st.curFreed; for j in [fr.savedFErasedSz : st.freedErased.size] do
              let v := st.freedErased[j]!; if fr.savedFreed.contains v then f := f.insert v
            return f
          (fRest, st.freedGen, st.freedDelta, st.freedErased.shrink fr.savedFErasedSz, false)
      else (unionSetC fr.savedFreed st.curFreed, st.freedGen + 1, #[], #[], true)
    let endR : HashSet String := if st.terminated then fr.savedReuse
      else if fr.savedReuse.isEmpty || st.curReuse.isEmpty then {}
      else fr.savedReuse.fold (init := {}) fun s v =>
        if st.curReuse.contains v && !endK.contains v && !endF.contains v then s.insert v else s
    let endFresh : HashMap String (Nat × Nat × Nat) := if st.terminated then fr.savedFresh
      else if fr.savedFresh.isEmpty || st.freshCtors.isEmpty then {}
      else fr.savedFresh.fold (init := {}) fun m v info =>
        if !endK.contains v && !endF.contains v && st.freshCtors[v]? == some info then
          m.insert v info else m
    match fr.elseMerge with
    | some (ifFresh, ifR, ifK, ifF, ifFD, ifFDirty, ifKT, ifAl, ifAE, ifMT, ifTerm) =>
      let (k', kt', term') := (unionSetC ifK endK, unionSetC ifKT endKT, ifTerm && st.terminated)
      let (f', fg', fdl', fer', fd') :=
        if ifTerm then (endF, endFGen, endFDelta, endFErased, endFDirty)
        else if !ifFDirty && !endFDirty && endFGen == fr.savedFGen then
          (ifFD.foldl (·.insert ·) endF, endFGen, endFDelta ++ ifFD, endFErased, false)
        else (unionSetC ifF endF, endFGen + 1, #[], #[], true)
      let (al', ae', mt') := if term' then (fr.savedAliases, fr.savedAliasExcl, fr.savedMutToks)
        else if ifTerm then (endAl, endAE, endMT) else if st.terminated then (ifAl, ifAE, ifMT)
        else (mergeAliasesC ifAl endAl, mergeAliasExclC ifAE endAE, unionSetC ifMT endMT)
      let r' := if ifTerm then endR else if st.terminated then ifR
        else if ifR.isEmpty || endR.isEmpty then {} else ifR.fold (init := {}) fun s v =>
          if endR.contains v && !k'.contains v && !f'.contains v then s.insert v else s
      let fc' : HashMap String (Nat × Nat × Nat) := if ifTerm then endFresh
        else if st.terminated then ifFresh else if ifFresh.isEmpty || endFresh.isEmpty then {}
        else ifFresh.fold (init := {}) fun m v info =>
          if !k'.contains v && !f'.contains v && endFresh[v]? == some info then m.insert v info
          else m
      let cfg' := { st.cfg with openLbls := oLbls, closedLbls := cLbls, aliases := al',
                                aliasExcl := ae', mutatedToks := mt' }
      { st with
        fnStk := stk', freshCtors := fc', curReuse := r', curLbl := curLbl', curKilled := k',
        curFreed := f', freedGen := fg', freedDelta := fdl', freedErased := fer',
        freedDirty := fd', killedToks := kt', fnCloses := {}, terminated := term', lastPre := none,
        lastEnd := none, cfg := cfg' }
    | none =>
      let ifDelta := if !st.terminated && !endFDirty && endFGen == fr.savedFGen then
          let rawD := endFDelta.extract fr.savedFDeltaSz endFDelta.size
          if hadFErase then rawD.filter endF.contains else rawD else #[]
      let cfg' := { st.cfg with openLbls := oLbls, closedLbls := cLbls, aliases := endAl,
                                aliasExcl := endAE, mutatedToks := endMT }
      { st with
        fnStk := stk', freshCtors := endFresh, curReuse := endR, curLbl := curLbl',
        curKilled := endK, curFreed := endF, freedGen := endFGen, freedDelta := endFDelta,
        freedErased := endFErased, freedDirty := endFDirty, killedToks := endKT, fnCloses := {},
        terminated := st.terminated, lastPre := some fr, cfg := cfg',
        lastEnd := some (endFresh, endR, endK, endF, ifDelta, endFDirty || endFGen != fr.savedFGen,
          endKT, endAl, endAE, endMT, st.terminated) }
private def stepElseC (st : FnScanSt) : FnScanSt := match st.lastPre, st.lastEnd with
  | some fr, some endInfo => { st with
      freshCtors := fr.savedFresh, curReuse := fr.savedReuse, curKilled := fr.savedKilled,
      curFreed := fr.savedFreed, freedGen := fr.savedFGen, freedDirty := fr.savedFDirty,
      freedDelta := st.freedDelta.shrink fr.savedFDeltaSz, killedToks := fr.savedKillToks,
      freedErased := st.freedErased.shrink fr.savedFErasedSz, pendElseMerge := some endInfo,
      lastPre := none, lastEnd := none, fnCloses := {}, terminated := false,
      cfg := { st.cfg with expectBrace := true, aliases := fr.savedAliases,
                           aliasExcl := fr.savedAliasExcl, mutatedToks := fr.savedMutToks } }
  | _, _ => { st with
      pendElseMerge := none, lastPre := none, lastEnd := none, fnCloses := {},
      terminated := false, cfg := { st.cfg with expectBrace := true } }
private def checkCtorSetMutC (st0 : FnScanSt) (ts : Array String) : FnScanSt :=
  let fail := { st0 with fnBadS := true }
  if ts.size < 6 || !ts[0]!.startsWith "lean_ctor_set" || ts[1]! != "(" ||
      !isCId ts[2]! || ts[3]! != "," || ts[ts.size - 2]! != ")" || ts[ts.size - 1]! != ";" then
    fail
  else
    let (op, dst) := (ts[0]!, ts[2]!)
    let isFr := !st0.curKilled.contains dst && !st0.curFreed.contains dst &&
      st0.freshCtors.contains dst
    let isExDirect := isVarExclNowC st0 dst
    let isExReuse := !isFr && !isExDirect && isVarReuseNowC st0 dst
    let isEx := isExDirect || isExReuse
    let st0 := if !isFr && isEx then
        let mToks := match st0.fnExAl[dst]? with
          | some t => st0.cfg.mutatedToks.insert t | none => st0.cfg.mutatedToks
        let cfg1 := markOuterMutLblsC st0.cfg dst st0.fnExAl[dst]? isExReuse
        { st0 with cfg := { cfg1 with mutatedToks := mToks,
                                      mutOrExclVars := cfg1.mutOrExclVars.insert dst } }
      else st0
    let st0 := if isExReuse then
        match st0.curLbl with
        | some l => { st0 with usedReuseAtLbl := st0.usedReuseAtLbl.push (l, dst) }
        | none => st0
      else st0
    if !isFr && !isEx then fail
    else if op == "lean_ctor_set" then
      match ts with
      | #["lean_ctor_set", "(", _, ",", ix, ",", fv, ")", ";"] =>
        match ix.toNat? with
        | none => fail
        | some iN =>
          let st1 := if fv.startsWith "v_" || fv.startsWith "_tmp_" then killVarC st0 fv true
            else st0
          if isFr then
            let (nObjs, _, _) := st0.freshCtors[dst]!
            if iN < nObjs && fv != dst then st1 else fail
          else
            if fv != dst then { st1 with exclMuts := st1.exclMuts.push (.oset iN) } else fail
      | #["lean_ctor_set", "(", _, ",", ix, ",", "lean_box", "(", "0", ")", ")", ";"] =>
        match ix.toNat? with
        | none => fail
        | some iN =>
          if isFr then
            let (nObjs, _, _) := st0.freshCtors[dst]!
            if iN < nObjs then st0 else fail
          else { st0 with exclMuts := st0.exclMuts.push (.oset iN) }
      | _ => fail
    else if op == "lean_ctor_set_tag" then
      match ts with
      | #["lean_ctor_set_tag", "(", _, ",", tg, ")", ";"] =>
        match tg.toNat? with
        | some tgN =>
          if tgN >= 244 then fail
          else if isFr then st0
          else { st0 with exclMuts := st0.exclMuts.push (.setTag tgN) }
        | none => fail
      | _ => fail
    else if op == "lean_ctor_set_usize" then
      match ts with
      | #["lean_ctor_set_usize", "(", _, ",", ix, ",", _, ")", ";"] =>
        match ix.toNat? with
        | none => fail
        | some iN =>
          if isFr then
            let (nObjs, nUsize, _) := st0.freshCtors[dst]!
            if nObjs <= iN && iN < nObjs + nUsize then st0 else fail
          else { st0 with exclMuts := st0.exclMuts.push (.uset iN) }
      | _ => fail
    else
      let w := scalarSetWidth op
      if w == 0 || ts.size < 8 || ts[ts.size - 4]! != "," then fail
      else match parseSsetOffPairC (ts.extract 4 (ts.size - 4)) with
        | none => fail
        | some (wOff, bOff) =>
          if isFr then
            let (nObjs, nUsize, nSsize) := st0.freshCtors[dst]!
            if wOff == nObjs + nUsize && bOff + w <= nSsize then st0 else fail
          else { st0 with exclMuts := st0.exclMuts.push (.sset op wOff bOff) }
private def stepFnLineC (allowMultiSemi : Bool) (r : LineScanRes) (st0 : FnScanSt) :
    Option FnScanSt := Id.run do
  let ts := r.ts
  if ts.isEmpty then return some st0
  -- STRICT brace rule (`[R7-P0-3]` / `[R311-P0-2]` / `[R312-P0-4]`): MUST be `"{"`!
  if st0.fnPend.isSome || st0.cfg.expectBrace || st0.pendElseMerge.isSome then
    if ts == #["{"] then return some (enterBlockC st0)
    else return none
  if ts == #["{"] then return some (enterBlockC st0)
  if ts == #["}"] then return some (exitBlockC st0)
  if ts == #["else"] then return some (stepElseC st0)
  let st0 := { st0 with lastPre := none, lastEnd := none, pendElseMerge := none }
  let decls? := if !r.hasEq && !r.hasBrace then parsePureDeclLineE ts else none
  let isDecl := decls?.isSome
  let isAargs := r.hasBrace && ts.size >= 8 && ts[0]! == "lean_object" && ts[1]! == "*" &&
    ts[2]! == "_aargs" && ts[3]! == "[" && ts[4]! == "]" && ts[5]! == "=" &&
    ts[6]! == String.singleton '{'
  if !isDecl && !allowMultiSemi then
    if r.semis > 1 then return none
    if !isAargs && ts.size > 1 && r.hasBrace then return none
    if ts[0]? == some "(" then return none
  if let some decls := decls? then
    let mut dv := st0.cfg.declVars
    for (_, cv) in decls do
      if dv.contains cv then return none
      dv := dv.insert cv
    return some { st0 with cfg := { st0.cfg with declVars := dv } }
  let mut st := st0
  -- Track `onceUsed` vs bare symbol references for strict `onceDecls`.
  let mut onceBase? : Option String := none
  if r.hasOnce then
    match ts with
    | #[_, "=", op, "(", "&", s1, ",", "&", sO, ",", iS, ")", ";"] =>
      if op.startsWith "lean_" && op.endsWith "_once" && isCId s1 &&
          sO == s1 ++ "_once" && iS == "_init_" ++ s1 then
        st := { st with onceUsed := st.onceUsed.insert s1 }
        onceBase? := some s1
      else return none
    | _ => return none
  for tk in r.extIds do
    if onceBase? != some tk && tk != "_init_" ++ onceBase?.getD "" &&
        tk != onceBase?.getD "" ++ "_once" then
      st := { st with bareSyms := st.bareSyms.insert tk }
  if !st.fnCloses.isEmpty then
    let hasCf := r.hasBrace || ts.any isCfTokC
    let isLbl := ts.size == 2 && ts[1]! == ":" && isCId ts[0]!
    if hasCf || isLbl then st := { st with fnCloses := {} }
  -- Labels (`v_lbl:`, `_start:`, `case N:`, `default:`): merge `gotoKilled`, clear fresh.
  if (ts.size == 2 && ts[1]! == ":" && isCId ts[0]!) ||
      (ts.size == 3 && ts[0]! == "case" && ts[2]! == ":" && ts[1]!.toNat?.isSome) then
    let lbl := ts[0]!
    let isCaseOrDef := lbl == "case" || lbl == "default"
    if lbl == "_start" && (!st.fnStk.isEmpty || st.cfg.sawStart) then return none
    if !isCaseOrDef && lbl != "_start" &&
        (st.cfg.openLbls.any (·.1 == lbl) || st.cfg.closedLbls.contains lbl) then return none
    let (baseK, baseF, baseG, baseD, baseKT) :=
      if !st.terminated then (st.curKilled, st.curFreed, st.freedGen, st.freedDirty, st.killedToks)
      else if isCaseOrDef then
        match st.fnStk.back? with
        | some fr => (fr.savedKilled, fr.savedFreed, fr.savedFGen, fr.savedFDirty, fr.savedKillToks)
        | none => ({}, {}, st.freedGen, false, {})
      else ({}, {}, st.freedGen, false, {})
    let (k', f', kt') := if isCaseOrDef || lbl == "_start" then (baseK, baseF, baseKT)
      else match st.gotoKilled[lbl]? with
        | none => (baseK, baseF, baseKT)
        | some (gkV, gkF, gkG, gkD, gkT) =>
          let ff := if st.terminated then gkF
            else if baseG == gkG && !baseD && !gkD && st.freedErased.isEmpty then
              st.freedDelta.foldl (·.insert ·) gkF
            else unionSetC baseF gkF
          (unionSetC baseK gkV, ff, unionSetC baseKT gkT)
    let r' := if isCaseOrDef || lbl == "_start" then
        if !st.terminated then st.curReuse
        else if isCaseOrDef then (st.fnStk.back?.map (·.savedReuse)).getD {} else {}
      else if st.terminated then st.gotoReuse[lbl]?.getD {}
      else match st.gotoReuse[lbl]? with
        | some gr =>
          if st.curReuse.isEmpty || gr.isEmpty then {}
          else st.curReuse.fold (init := ({} : HashSet String)) fun s x =>
            if gr.contains x then s.insert x else s
        | none => st.curReuse
    let curLbl' := if isCaseOrDef || lbl == "_start" then st.curLbl else some lbl
    let cfg' := if lbl == "_start" then
        { st.cfg with expectBrace := true, sawStart := true }
      else if isCaseOrDef then
        let (al', ae', mt') := if !st.terminated then
            (st.cfg.aliases, st.cfg.aliasExcl, st.cfg.mutatedToks)
          else match st.fnStk.back? with
            | some fr => (fr.savedAliases, fr.savedAliasExcl, fr.savedMutToks)
            | none => ({}, {}, {})
        { st.cfg with expectBrace := true, aliases := al', aliasExcl := ae', mutatedToks := mt' }
      else
        let ht' := if st.fnStk.any (·.tok.isSome) then st.cfg.lblHadOuterTok.insert lbl
          else st.cfg.lblHadOuterTok
        let ae' := match st.cfg.gotoAliasExcl[lbl]? with
          | some gae => if st.terminated then gae else mergeAliasExclC st.cfg.aliasExcl gae
          | none => if st.terminated then {} else st.cfg.aliasExcl
        let mt' := match st.cfg.gotoMutToks[lbl]? with
          | some gmt => if st.terminated then gmt else unionSetC st.cfg.mutatedToks gmt
          | none => if st.terminated then {} else st.cfg.mutatedToks
        { st.cfg with expectBrace := true, openLbls := st.cfg.openLbls.push (lbl, st.fnStk.size),
                      lblHadOuterTok := ht', lblEntryTok := st.cfg.lblEntryTok.insert lbl st.fnTok,
                      aliasExcl := ae', mutatedToks := mt' }
    let (fg', fdl', fer', fd') := if isCaseOrDef then
        if !st.terminated then (st.freedGen, st.freedDelta, st.freedErased, st.freedDirty)
        else match st.fnStk.back? with
          | some fr => (fr.savedFGen, st.freedDelta.shrink fr.savedFDeltaSz,
              st.freedErased.shrink fr.savedFErasedSz, fr.savedFDirty)
          | none => (st.freedGen + 1, #[], #[], false)
      else (st.freedGen + 1, #[], #[], false)
    return some { st with freshCtors := {}, curReuse := r', curLbl := curLbl', fnCloses := {},
                          curKilled := k', curFreed := f', freedGen := fg', freedDelta := fdl',
                          freedErased := fer', freedDirty := fd', killedToks := kt',
                          terminated := false, cfg := cfg' }
  if ts == #["break", ";"] then
    return some { st with fnCloses := {}, terminated := true }
  match ts with
  | #["goto", lb, ";"] => return recordGotoKillC st lb
  | #["return", v, ";"] =>
    let st0' := if v.startsWith "v_" then checkReadAliasC st v else st
    let st1 := if v.startsWith "v_" || v.startsWith "_tmp_" then killVarC st0' v true else st0'
    return some { st1 with terminated := true, fnCloses := {} }
  | #["lean_internal_panic_unreachable", "(", ")", ";"] =>
    return some { st with terminated := true, fnCloses := {} }
  | _ => pure ()
  -- Strict `lean_del_object` (`[R7-P0-4]` 5c): ONLY fresh, currently-exclusive, or pure `fnReset`!
  if r.hasDel then
    match ts with
    | #["lean_del_object", "(", v, ")", ";"] =>
      let isFrDel := st.freshCtors.contains v
      let isExDDel := !isFrDel && isVarExclNowC st v
      let isReDel := !isFrDel && !isExDDel && isVarReuseNowC st v
      let okDel := !st.curKilled.contains v && !st.curFreed.contains v &&
        (isFrDel || isExDDel || isReDel ||
          (st.fnReset.contains v && !st.fnResetPois.contains v &&
            (st.fnExAl[v]?.all (!st.killedToks.contains ·))))
      if !okDel then return some { st with fnBadS := true }
      let st0' := if isReDel then
          match st.curLbl with
          | some l => { st with usedReuseAtLbl := st.usedReuseAtLbl.push (l, v) }
          | none => st
        else st
      let mToks := match st0'.fnExAl[v]? with
        | some t => st0'.cfg.mutatedToks.insert t | none => st0'.cfg.mutatedToks
      let cfg1 := if isFrDel then st0'.cfg else markOuterMutLblsC st0'.cfg v st0'.fnExAl[v]? isReDel
      let mVs := cfg1.mutOrExclVars.insert v
      let st0'' := { st0' with cfg := { cfg1 with mutatedToks := mToks, mutOrExclVars := mVs } }
      let st1 := killVarC st0'' v true true
      return some { st1 with fnHasDel := true }
    | _ => return some { st with fnBadS := true }
  -- Strict RC invalidation: `lean_inc*` kills freshness & exclusivity token; `lean_dec*` frees.
  if r.hasRc then
    match ts with
    | #[op, "(", v, ")", ";"] | #[op, "(", v, ",", _, ")", ";"] =>
      let stR := checkReadAliasC st v
      if op == "lean_inc" || op == "lean_inc_ref" || op == "lean_inc_n" || op == "lean_inc_ref_n"
          then
        return some (killVarC stR v true false)
      else if op == "lean_dec" || op == "lean_dec_ref" || op == "lean_dec_ref_known" then
        return some (killVarC stR v false true)
    | _ => return none
  if r.hasExcl then
    st := { st with fnEx := true }
    match ts with
    | #[lh, "=", "!", "lean_is_exclusive", "(", obj, ")", ";"] =>
      if isCId lh && isCId obj then
        let tk := st.fnTok + 1
        let k' := st.curKilled.erase lh
        let k'' := if st.curFreed.contains obj then k' else k'.erase obj
        let st1 := eraseFreedC st lh
        let cfg0 := { st1.cfg with
          aliases := unlinkAliasC st1.cfg.aliases lh,
          aliasExcl := st1.cfg.aliasExcl.erase lh }
        let cfg1 := markExclAliasesC cfg0 obj tk
        st := { st1 with
          fnTok := tk, fnShv := st1.fnShv.insert lh tk,
          fnExAl := st1.fnExAl.insert obj tk, freshCtors := st1.freshCtors.erase lh,
          fnReset := st1.fnReset.erase lh, fnResetPois := st1.fnResetPois.insert lh,
          fnCloses := (st1.fnCloses.erase lh).erase obj,
          curKilled := k'', cfg := cfg1 }
    | #["if", "(", "lean_is_exclusive", "(", obj, ")", ")"] =>
      if isCId obj then
        let tk := st.fnTok + 1
        let k' := if st.curFreed.contains obj then st.curKilled else st.curKilled.erase obj
        st := { st with fnTok := tk, fnExAl := st.fnExAl.insert obj tk,
                        curKilled := k', fnPend := some tk,
                        cfg := markExclAliasesC st.cfg obj tk }
    | _ =>
      if r.hasEq then
        if let some (some eqIdx) := findAssignEqIdxC ts then
          if eqIdx == 1 && isCId ts[0]! then
            let lh := ts[0]!
            let cfg0 := { st.cfg with
              aliases := unlinkAliasC st.cfg.aliases lh,
              aliasExcl := st.cfg.aliasExcl.erase lh }
            st := { st with
              fnShv := st.fnShv.erase lh, fnExAl := st.fnExAl.erase lh,
              freshCtors := st.freshCtors.erase lh, fnReset := st.fnReset.erase lh,
              fnResetPois := st.fnResetPois.insert lh, fnCloses := st.fnCloses.erase lh,
              curKilled := st.curKilled.erase lh, cfg := cfg0 }
  else if r.hasEq then match ts with
    | #["if", "(", v, "=", "=", "0", ")"] =>
      if let some t := st.fnShv[v]? then st := { st with fnPend := some t }
    | _ =>
      match findAssignEqIdxC ts with
      | none => if !allowMultiSemi then return none
      | some none => pure ()
      | some (some eqIdx) =>
        if isAargs then
          let inn := ts.extract 6 ts.size
          st := checkReadToksC st inn
          st := killCallArgsC st inn
          st := { st with fnCloses := eraseUsedClosesC st.fnCloses inn }
        else
          let lhOpt : Option (String × Array String) :=
            if eqIdx == 1 && isCId ts[0]! then some (ts[0]!, ts.extract 2 ts.size)
            else if eqIdx == 3 && ts[0]! == "lean_object" && ts[1]! == "*" &&
                ((ts.size == 9 && ts[2]!.startsWith "v_" && ts[4]! == "_args" &&
                  ts[5]! == "[" && ts[6]!.toNat?.isSome && ts[7]! == "]" && ts[8]! == ";") ||
                 ts[2]!.startsWith "_tmp_") then
              some (ts[2]!, ts.extract 4 ts.size)
            else if eqIdx == 2 && isScalarCTyC ts[0]! && ts[1]!.startsWith "_tmp_" then
              some (ts[1]!, ts.extract 3 ts.size)
            else none
          match lhOpt with
          | none => if !allowMultiSemi then return none
          | some (lh, rhs) =>
            if eqIdx == 3 && lh.startsWith "v_" then
              if st.cfg.declVars.contains lh then return none
              st := { st with cfg := { st.cfg with declVars := st.cfg.declVars.insert lh } }
            if !allowMultiSemi && rhs[0]? == some "(" then
              let hasParenCall := (List.range (rhs.size - 1)).any fun j =>
                isCId rhs[j]! && rhs[j + 1]! == "(" && !isScalarCTyC rhs[j]! &&
                rhs[j]! != "lean_object" && rhs[j]! != "void" && rhs[j]! != "sizeof"
              if hasParenCall then return none
            st := checkReadToksC st rhs
            let shv' := st.fnShv.erase lh
            let isBox0 := rhs == #["lean_box", "(", "0", ")", ";"]
            let exAl' := if isBox0 then st.fnExAl else st.fnExAl.erase lh
            let cl0 := st.fnCloses.erase lh
            let k0 := st.curKilled.erase lh
            let stF := eraseFreedC st lh
            let cfgClr := { stF.cfg with
              aliases := unlinkAliasC stF.cfg.aliases lh,
              aliasExcl := stF.cfg.aliasExcl.erase lh }
            if rhs.size >= 8 && rhs[0]! == "lean_alloc_ctor" then
              match parseCtorAllocArgsC rhs with
              | some (_, nObjs, nUsize, nSsize) =>
                st := { stF with fnShv := shv', fnExAl := exAl',
                                 freshCtors := stF.freshCtors.insert lh (nObjs, nUsize, nSsize),
                                 curReuse := stF.curReuse.erase lh,
                                 fnReset := stF.fnReset.erase lh,
                                 fnResetPois := stF.fnResetPois.insert lh,
                                 fnCloses := cl0, curKilled := k0, cfg := cfgClr }
              | none => return some { st with fnBadS := true }
            else if isBox0 then
              st := { stF with fnShv := shv', fnExAl := exAl',
                               freshCtors := stF.freshCtors.erase lh,
                               curReuse := stF.curReuse.erase lh,
                               fnCloses := cl0, curKilled := k0, cfg := cfgClr }
            else match rhs with
            | #[src, ";"] =>
              let cl1 := cl0.erase src
              if isCId src && (src.startsWith "v_" || src.startsWith "_tmp_") then
                let shv2 := if let some t := shv'[src]? then shv'.insert lh t else shv'
                let tOk := isVarExclNowC st src
                let srcFr := !st.curKilled.contains src && !st.curFreed.contains src &&
                  st.freshCtors.contains src
                let srcRe := isVarReuseNowC st src
                let (exAl2, rst2, rPois2) :=
                  if tOk && !st.fnResetPois.contains lh then
                    (exAl'.insert lh st.fnExAl[src]!, st.fnReset.insert lh, st.fnResetPois)
                  else
                    (exAl', st.fnReset.erase lh, st.fnResetPois.insert lh)
                let fc2 :=
                  if srcFr then (st.freshCtors.erase src).insert lh st.freshCtors[src]!
                  else st.freshCtors.erase lh
                let cr2 := if tOk || srcFr || srcRe then st.curReuse.insert lh
                  else st.curReuse.erase lh
                let al2 := linkAliasC stF.cfg.aliases lh src
                let ae0 := stF.cfg.aliasExcl.erase lh
                let ae2 := if tOk && lh != src then
                    ae0.insert src ((ae0[src]?.getD {}).insert st.fnExAl[src]!)
                  else match ae0[src]? with | some tks => ae0.insert lh tks | none => ae0
                st := { stF with fnShv := shv2, fnExAl := exAl2, freshCtors := fc2,
                                 curReuse := cr2, fnReset := rst2, fnResetPois := rPois2,
                                 fnCloses := cl1, curKilled := k0,
                                 cfg := { stF.cfg with aliases := al2, aliasExcl := ae2 } }
              else
                st := { stF with fnShv := shv', fnExAl := exAl',
                                 freshCtors := stF.freshCtors.erase lh,
                                 curReuse := stF.curReuse.erase lh,
                                 fnReset := stF.fnReset.erase lh,
                                 fnResetPois := stF.fnResetPois.insert lh,
                                 fnCloses := cl1, curKilled := k0, cfg := cfgClr }
            | #["lean_alloc_closure", "(", "(", "void", "*", ")", "(", fn, ")", ",", ar, ",",
                nf, ")", ";"] =>
              let cl1 := match ar.toNat?, nf.toNat? with
                | some _, some nfN => if isCId fn then cl0.insert lh nfN else cl0
                | _, _ => cl0
              st := { stF with fnShv := shv', fnExAl := exAl',
                               freshCtors := stF.freshCtors.erase lh,
                               curReuse := stF.curReuse.erase lh,
                               fnReset := stF.fnReset.erase lh,
                               fnResetPois := stF.fnResetPois.insert lh,
                               fnCloses := cl1, curKilled := k0, cfg := cfgClr }
            | _ =>
              let stA := if rhs.size >= 3 && rhs[1]! == "(" && !isReadOnlyPrimC rhs[0]! then
                killCallArgsC st (rhs.extract 2 rhs.size) else st
              let stAF := eraseFreedC stA lh
              let cfgA := { stAF.cfg with
                aliases := unlinkAliasC stAF.cfg.aliases lh,
                aliasExcl := stAF.cfg.aliasExcl.erase lh }
              st := { stAF with fnShv := shv', fnExAl := exAl',
                                freshCtors := stAF.freshCtors.erase lh,
                                curReuse := stAF.curReuse.erase lh,
                                fnReset := stAF.fnReset.erase lh,
                                fnResetPois := stAF.fnResetPois.insert lh,
                                fnCloses := eraseUsedClosesC cl0 rhs,
                                curKilled := stAF.curKilled.erase lh, cfg := cfgA }
  if r.hasCtorSet then
    st := checkReadToksC st (ts.extract 3 ts.size)
    st := checkCtorSetMutC st ts
    st := { st with fnCloses := eraseUsedClosesC st.fnCloses (ts.extract 3 ts.size) }
  if r.hasClosSet then
    st := checkReadToksC st (ts.extract 3 ts.size)
    let okCl := match ts with
      | #["lean_closure_set", "(", rv, ",", ix, ",", fv, ")", ";"] =>
        match st.fnCloses[rv]?, ix.toNat? with
        | some nfN, some iN => iN < nfN && rv != fv
        | _, _ => false
      | #["lean_closure_set", "(", rv, ",", ix, ",", "lean_box", "(", lt, ")", ")", ";"] =>
        match st.fnCloses[rv]?, ix.toNat? with
        | some nfN, some iN => iN < nfN && isNumLitC lt
        | _, _ => false
      | _ => false
    if !okCl then st := { st with fnBadS := true }
    else if ts.size == 8 then
      let fv := ts[6]!
      let st1 := if fv.startsWith "v_" || fv.startsWith "_tmp_" then killVarC st fv true else st
      st := { st1 with fnCloses := st1.fnCloses.erase fv }
  if !r.hasBrace && (ts[0]? == some "if" || ts[0]? == some "switch") &&
      !(allowMultiSemi && ts.back? == some ";") then
    st := { st with cfg := { st.cfg with expectBrace := true } }
  if r.hasBrace then
    for tk in ts do
      if tk == "{" then st := enterBlockC st
      else if tk == "}" then st := exitBlockC st
  return some st
private def isAsciiIdC (s : String) : Bool :=
  !s.isEmpty && (let b := s.toUTF8.get! 0; !(b >= 48 && b <= 57)) &&
  (s.splitOn "_").all (·.all Char.isAlphanum)
private def isSimpleVC (s : String) : Bool :=
  s.startsWith "v_" && (s.splitOn "_").all (·.all Char.isAlphanum)
private def isDigsC (s : String) : Bool :=
  !s.isEmpty && s.all Char.isDigit
private def isBadCTokC (t : String) : Bool :=
  t == "asm" || t == "__asm" || t == "__asm__" || t == "__attribute__" ||
  t == "__attribute" || t == "_Pragma" || t == "__extension__" || t == "extern"
private def chkVCacheC (vv : HashSet String) (s : String) : Bool × HashSet String :=
  if vv.contains s then (true, vv)
  else if isSimpleVC s then (true, vv.insert s)
  else (false, vv)
private def chkIdCacheC (vi : HashSet String) (s : String) : Bool × HashSet String :=
  if vi.contains s then (true, vi)
  else if isAsciiIdC s && !isBadCTokC s then (true, vi.insert s)
  else (false, vi)
private def chkDeclSegsCacheC (vv0 dv0 : HashSet String) (s : String) :
    Option (HashSet String × HashSet String) :=
  Id.run do
    let mut (vv, dv) := (vv0, dv0)
    for seg in s.splitOn "; " do
      let v? :=
        if seg.startsWith "lean_object* " then some (seg.drop 13).toString
        else if seg.startsWith "uint8_t " then some (seg.drop 8).toString
        else if seg.startsWith "uint16_t " then some (seg.drop 9).toString
        else if seg.startsWith "uint32_t " then some (seg.drop 9).toString
        else if seg.startsWith "uint64_t " then some (seg.drop 9).toString
        else if seg.startsWith "size_t " then some (seg.drop 7).toString
        else if seg.startsWith "double " then some (seg.drop 7).toString
        else if seg.startsWith "float " then some (seg.drop 6).toString
        else none
      let some v := v? | return none
      let (ok, vv') := chkVCacheC vv v; vv := vv'
      if !ok || dv.contains v then return none
      dv := dv.insert v
    return some (vv, dv)
private def tryFastFnLineC (ln : String) (st : FnScanSt) (vv0 vi0 : HashSet String) :
    FnScanSt × HashSet String × HashSet String × Option (Int × Option String) := Id.run do
  let mut (st, vv, vi) := (st, vv0, vi0)
  if ln.isEmpty then return (st, vv, vi, some (0, none))
  if st.fnPend.isSome || st.cfg.expectBrace || st.pendElseMerge.isSome then
    if ln == "{" then return (enterBlockC st, vv, vi, some (1, none))
    else return (st, vv, vi, none)
  if ln == "{" then return (enterBlockC st, vv, vi, some (1, none))
  if ln == "}" then return (exitBlockC st, vv, vi, some (-1, none))
  if ln == "else" then return (stepElseC st, vv, vi, some (0, none))
  st := { st with lastPre := none, lastEnd := none, pendElseMerge := none }
  if ln == "_start:" then
    if !st.fnStk.isEmpty || st.cfg.sawStart then return (st, vv, vi, none)
    return ({ st with freshCtors := {}, curReuse := {}, fnCloses := {},
                      freedGen := st.freedGen + 1, freedDelta := #[], freedErased := #[],
                      freedDirty := false, terminated := false,
                      cfg := { st.cfg with expectBrace := true, sawStart := true } },
            vv, vi, some (0, none))
  if ln == "break;" then
    return ({ st with fnCloses := {}, terminated := true }, vv, vi, some (0, none))
  if ln == "default:" then
    let (bk, bf, bg, bdl, ber, bd, bkt, br, bal, bae, bmt) := if !st.terminated then
        (st.curKilled, st.curFreed, st.freedGen, st.freedDelta, st.freedErased, st.freedDirty,
          st.killedToks, st.curReuse, st.cfg.aliases, st.cfg.aliasExcl, st.cfg.mutatedToks)
      else match st.fnStk.back? with
        | some fr => (fr.savedKilled, fr.savedFreed, fr.savedFGen,
            st.freedDelta.shrink fr.savedFDeltaSz, st.freedErased.shrink fr.savedFErasedSz,
            fr.savedFDirty, fr.savedKillToks, fr.savedReuse,
            fr.savedAliases, fr.savedAliasExcl, fr.savedMutToks)
        | none => ({}, {}, st.freedGen + 1, #[], #[], false, {}, {}, {}, {}, {})
    return ({ st with freshCtors := {}, curReuse := br, fnCloses := {},
                      curKilled := bk, curFreed := bf, freedGen := bg, freedDelta := bdl,
                      freedErased := ber, freedDirty := bd, killedToks := bkt,
                      terminated := false,
                      cfg := { st.cfg with expectBrace := true, aliases := bal,
                                           aliasExcl := bae, mutatedToks := bmt } },
            vv, vi, some (0, none))
  if !st.fnCloses.isEmpty then return (st, vv, vi, none)
  if ln.startsWith "v_" then
    if ln.endsWith ";" then
      match ln.splitOn " = " with
      | [lhs, rhs] =>
        let (okL, vv') := chkVCacheC vv lhs; vv := vv'
        if !okL then return (st, vv, vi, none)
        if rhs.startsWith "v_" then
          let src := (rhs.dropEnd 1).toString
          let (okS, vv') := chkVCacheC vv src; vv := vv'
          if !okS then return (st, vv, vi, none)
          return (assignVarC st lhs src, vv, vi, some (0, none))
        else if rhs.startsWith "lean_alloc_ctor(" && rhs.endsWith ");" then
          match ((rhs.drop 16).dropEnd 2).toString.splitOn ", " with
          | [tg, n, sc] =>
            match tg.toNat?, n.toNat?, sc.toNat? with
            | some tgN, some nN, some scN =>
              if tgN < 244 then
                return (allocCtorLhsC st lhs nN 0 scN, vv, vi, some (0, none))
              else return (st, vv, vi, none)
            | _, _, _ => return (st, vv, vi, none)
          | _ => return (st, vv, vi, none)
        else if rhs.startsWith "((lean_object*)(" && rhs.endsWith "));" then
          let sym := ((rhs.drop 16).dropEnd 3).toString
          if !sym.startsWith "lean_" then
            let (okI, vi') := chkIdCacheC vi sym; vi := vi'
            if !okI then return (st, vv, vi, none)
            let dep? := if sym.startsWith "v_" || sym.startsWith "_tmp_" ||
                isEmitCBuiltinTokC sym then none else some sym
            return (clearLhsC st lhs false dep?, vv, vi, some (0, dep?))
          else return (st, vv, vi, none)
        else if rhs.startsWith "((size_t)" && rhs.endsWith "));" &&
            isNumLitC ((rhs.drop 9).dropEnd 3).toString then
          return (clearLhsC st lhs, vv, vi, some (0, none))
        else if rhs.endsWith ");" then
          match (rhs.dropEnd 2).toString.splitOn "(" with
          | [fn, argS] =>
            if fn != "lean_is_exclusive" && fn != "lean_alloc_ctor" &&
                fn != "lean_alloc_closure" && fn != "lean_closure_set" &&
                !fn.startsWith "lean_ctor_set" && fn != "lean_del_object" &&
                !fn.endsWith "_once" then
              let (okF, vi') := chkIdCacheC vi fn; vi := vi'
              if !okF then return (st, vv, vi, none)
              let args := if argS.isEmpty then #[] else (argS.splitOn ", ").toArray
              let mut argsOk := true
              for a in args do
                if a.startsWith "v_" then
                  let (okA, vv') := chkVCacheC vv a; vv := vv'
                  if !okA then argsOk := false; break
                else if !(isDigsC a || (a.endsWith "u" && isDigsC (a.dropEnd 1).toString)) then
                  argsOk := false; break
              if !argsOk then return (st, vv, vi, none)
              let isBox0 := fn == "lean_box" && argS == "0"
              st := checkReadToksC st args
              if !isReadOnlyPrimC fn then st := killCallArgsC st args
              let dep? := if fn.startsWith "v_" || fn.startsWith "_tmp_" ||
                  isEmitCBuiltinTokC fn then none else some fn
              return (clearLhsC st lhs isBox0 dep?, vv, vi, some (0, dep?))
            else return (st, vv, vi, none)
          | _ => return (st, vv, vi, none)
        else if isDigsC (rhs.dropEnd 1).toString ||
            ((rhs.dropEnd 1).toString.endsWith "u" && isDigsC (rhs.dropEnd 2).toString) then
          return (clearLhsC st lhs, vv, vi, some (0, none))
        else return (st, vv, vi, none)
      | _ => return (st, vv, vi, none)
    else if ln.endsWith ":" then
      let lbl := (ln.dropEnd 1).toString
      let (okL, vv') := chkVCacheC vv lbl; vv := vv'
      if !okL || st.cfg.openLbls.any (·.1 == lbl) || st.cfg.closedLbls.contains lbl then
        return (st, vv, vi, none)
      let (k', f', kt') := match st.gotoKilled[lbl]? with
        | none => if st.terminated then ({}, {}, {})
          else (st.curKilled, st.curFreed, st.killedToks)
        | some (gkV, gkF, gkG, gkD, gkT) =>
          if st.terminated then (gkV, gkF, gkT)
          else
            let ff := if st.freedGen == gkG && !st.freedDirty && !gkD &&
                st.freedErased.isEmpty then
                st.freedDelta.foldl (·.insert ·) gkF
              else unionSetC st.curFreed gkF
            (unionSetC st.curKilled gkV, ff, unionSetC st.killedToks gkT)
      let br := if st.terminated then st.gotoReuse[lbl]?.getD {}
        else match st.gotoReuse[lbl]? with
          | some gr =>
            if st.curReuse.isEmpty || gr.isEmpty then {}
            else st.curReuse.fold (init := ({} : HashSet String)) fun s x =>
              if gr.contains x then s.insert x else s
          | none => st.curReuse
      let ht' := if st.fnStk.any (·.tok.isSome) then st.cfg.lblHadOuterTok.insert lbl
        else st.cfg.lblHadOuterTok
      let ae' := match st.cfg.gotoAliasExcl[lbl]? with
        | some gae => if st.terminated then gae else mergeAliasExclC st.cfg.aliasExcl gae
        | none => if st.terminated then {} else st.cfg.aliasExcl
      let mt' := match st.cfg.gotoMutToks[lbl]? with
        | some gmt => if st.terminated then gmt else unionSetC st.cfg.mutatedToks gmt
        | none => if st.terminated then {} else st.cfg.mutatedToks
      let cfg' := { st.cfg with expectBrace := true,
                                openLbls := st.cfg.openLbls.push (lbl, st.fnStk.size),
                                lblHadOuterTok := ht',
                                lblEntryTok := st.cfg.lblEntryTok.insert lbl st.fnTok,
                                aliasExcl := ae', mutatedToks := mt' }
      return ({ st with
        freshCtors := {}, curReuse := br, curLbl := some lbl,
        curKilled := k', curFreed := f', freedGen := st.freedGen + 1,
        freedDelta := #[], freedErased := #[], freedDirty := false,
        killedToks := kt', terminated := false, cfg := cfg' }, vv, vi, some (0, none))
    else return (st, vv, vi, none)
  else if ln.startsWith "lean_" then
    if ln.endsWith ");" then
      if ln.startsWith "lean_dec(" then
        let v := ((ln.drop 9).dropEnd 2).toString
        let (ok, vv') := chkVCacheC vv v; vv := vv'
        if ok then return (killVarC (checkReadAliasC st v) v false true, vv, vi, some (0, none))
        else return (st, vv, vi, none)
      else if ln.startsWith "lean_dec_ref(" then
        let v := ((ln.drop 13).dropEnd 2).toString
        let (ok, vv') := chkVCacheC vv v; vv := vv'
        if ok then return (killVarC (checkReadAliasC st v) v false true, vv, vi, some (0, none))
        else return (st, vv, vi, none)
      else if ln.startsWith "lean_dec_ref_known(" then
        match ((ln.drop 19).dropEnd 2).toString.splitOn ", " with
        | [v, k] =>
          if isDigsC k then
            let (ok, vv') := chkVCacheC vv v; vv := vv'
            if ok then return (killVarC (checkReadAliasC st v) v false true, vv, vi, some (0, none))
            else return (st, vv, vi, none)
          else return (st, vv, vi, none)
        | _ => return (st, vv, vi, none)
      else if ln.startsWith "lean_inc(" then
        let v := ((ln.drop 9).dropEnd 2).toString
        let (ok, vv') := chkVCacheC vv v; vv := vv'
        if ok then return (killVarC (checkReadAliasC st v) v true false, vv, vi, some (0, none))
        else return (st, vv, vi, none)
      else if ln.startsWith "lean_inc_ref(" then
        let v := ((ln.drop 13).dropEnd 2).toString
        let (ok, vv') := chkVCacheC vv v; vv := vv'
        if ok then return (killVarC (checkReadAliasC st v) v true false, vv, vi, some (0, none))
        else return (st, vv, vi, none)
      else if ln.startsWith "lean_inc_n(" then
        match ((ln.drop 11).dropEnd 2).toString.splitOn ", " with
        | [v, k] =>
          if isDigsC k then
            let (ok, vv') := chkVCacheC vv v; vv := vv'
            if ok then return (killVarC (checkReadAliasC st v) v true false, vv, vi, some (0, none))
            else return (st, vv, vi, none)
          else return (st, vv, vi, none)
        | _ => return (st, vv, vi, none)
      else if ln.startsWith "lean_inc_ref_n(" then
        match ((ln.drop 15).dropEnd 2).toString.splitOn ", " with
        | [v, k] =>
          if isDigsC k then
            let (ok, vv') := chkVCacheC vv v; vv := vv'
            if ok then return (killVarC (checkReadAliasC st v) v true false, vv, vi, some (0, none))
            else return (st, vv, vi, none)
          else return (st, vv, vi, none)
        | _ => return (st, vv, vi, none)
      else if ln.startsWith "lean_ctor_set(" then
        match ((ln.drop 14).dropEnd 2).toString.splitOn ", " with
        | [dst, ix, fv] =>
          if isDigsC ix then
            let (okD, vv') := chkVCacheC vv dst; vv := vv'
            if !okD then return (st, vv, vi, none)
            let isBox0 := fv == "lean_box(0)"
            if !isBox0 then
              let (okF, vv') := chkVCacheC vv fv; vv := vv'
              if !okF then return (st, vv, vi, none)
            let some iN := ix.toNat? | return (st, vv, vi, none)
            if !isBox0 then st := checkReadAliasC st fv
            let isFr := !st.curKilled.contains dst && !st.curFreed.contains dst &&
              st.freshCtors.contains dst
            let isExD := isVarExclNowC st dst
            let isExR := !isFr && !isExD && isVarReuseNowC st dst
            if isExR then if let some l := st.curLbl then
              st := { st with usedReuseAtLbl := st.usedReuseAtLbl.push (l, dst) }
            if isFr then
              let (nObjs, _, _) := st.freshCtors[dst]!
              if iN < nObjs && (isBox0 || fv != dst) then
                return (if isBox0 then st else killVarC st fv true, vv, vi, some (0, none))
              else return ({ st with fnBadS := true }, vv, vi, some (0, none))
            else if (isExD || isExR) && (isBox0 || fv != dst) then
              let mToks := match st.fnExAl[dst]? with
                | some t => st.cfg.mutatedToks.insert t | none => st.cfg.mutatedToks
              let cfg1 := markOuterMutLblsC st.cfg dst st.fnExAl[dst]? isExR
              let mVs := cfg1.mutOrExclVars.insert dst
              let cfg2 := { cfg1 with mutatedToks := mToks, mutOrExclVars := mVs }
              let st0' := { st with cfg := cfg2 }
              let st1 := if isBox0 then st0' else killVarC st0' fv true
              return ({ st1 with exclMuts := st1.exclMuts.push (.oset iN) }, vv, vi, some (0, none))
            else return ({ st with fnBadS := true }, vv, vi, some (0, none))
          else return (st, vv, vi, none)
        | _ => return (st, vv, vi, none)
      else return (st, vv, vi, none)
    else if ln.startsWith "lean_object* v_" && ln.endsWith ";" then
      match chkDeclSegsCacheC vv st.cfg.declVars (ln.dropEnd 1).toString with
      | some (vv', dv') =>
        return ({ st with cfg := { st.cfg with declVars := dv' } }, vv', vi, some (0, none))
      | none => return (st, vv, vi, none)
    else return (st, vv, vi, none)
  else if ln.startsWith "goto v_" && ln.endsWith ";" then
    let lb := ((ln.drop 5).dropEnd 1).toString
    let (ok, vv') := chkVCacheC vv lb; vv := vv'
    if !ok then return (st, vv, vi, none)
    match recordGotoKillC st lb with
    | some st' => return (st', vv, vi, some (0, none))
    | none => return (st, vv, vi, none)
  else if ln == "goto _start;" then
    match recordGotoKillC st "_start" with
    | some st' => return (st', vv, vi, some (0, none))
    | none => return (st, vv, vi, none)
  else if ln.startsWith "return v_" && ln.endsWith ";" then
    let v := ((ln.drop 7).dropEnd 1).toString
    let (ok, vv') := chkVCacheC vv v; vv := vv'
    if ok then
      return ({ killVarC (checkReadAliasC st v) v true with terminated := true }, vv, vi,
              some (0, none))
    else return (st, vv, vi, none)
  else if ln.startsWith "if (v_" then
    if ln.endsWith " == 0)" then
      let v := ((ln.drop 4).dropEnd 6).toString
      let (ok, vv') := chkVCacheC vv v; vv := vv'
      if !ok then return (st, vv, vi, none)
      let st1 := { st with cfg := { st.cfg with expectBrace := true } }
      return (if let some t := st.fnShv[v]? then { st1 with fnPend := some t } else st1,
              vv, vi, some (0, none))
    else if ln.endsWith " != 0)" then
      let v := ((ln.drop 4).dropEnd 6).toString
      let (ok, vv') := chkVCacheC vv v; vv := vv'
      if !ok then return (st, vv, vi, none)
      return ({ st with cfg := { st.cfg with expectBrace := true } }, vv, vi, some (0, none))
    else return (st, vv, vi, none)
  else if ln.startsWith "if (lean_obj_tag(v_" && ln.endsWith ")" then
    match ((ln.drop 17).dropEnd 1).toString.splitOn ") " with
    | [v, rest] =>
      if (rest.startsWith "== " && isDigsC (rest.drop 3).toString) ||
          (rest.startsWith "!= " && isDigsC (rest.drop 3).toString) then
        let (ok, vv') := chkVCacheC vv v; vv := vv'
        if !ok then return (st, vv, vi, none)
        return ({ st with cfg := { st.cfg with expectBrace := true } }, vv, vi, some (0, none))
      else return (st, vv, vi, none)
    | _ => return (st, vv, vi, none)
  else if ln.startsWith "case " && ln.endsWith ":" &&
      isDigsC ((ln.drop 5).dropEnd 1).toString then
    let (bk, bf, bg, bdl, ber, bd, bkt, br, bal, bae, bmt) := if !st.terminated then
        (st.curKilled, st.curFreed, st.freedGen, st.freedDelta, st.freedErased, st.freedDirty,
          st.killedToks, st.curReuse, st.cfg.aliases, st.cfg.aliasExcl, st.cfg.mutatedToks)
      else match st.fnStk.back? with
        | some fr => (fr.savedKilled, fr.savedFreed, fr.savedFGen,
            st.freedDelta.shrink fr.savedFDeltaSz, st.freedErased.shrink fr.savedFErasedSz,
            fr.savedFDirty, fr.savedKillToks, fr.savedReuse,
            fr.savedAliases, fr.savedAliasExcl, fr.savedMutToks)
        | none => ({}, {}, st.freedGen + 1, #[], #[], false, {}, {}, {}, {}, {})
    return ({ st with freshCtors := {}, curReuse := br,
                      curKilled := bk, curFreed := bf, freedGen := bg, freedDelta := bdl,
                      freedErased := ber, freedDirty := bd, killedToks := bkt,
                      terminated := false,
                      cfg := { st.cfg with expectBrace := true, aliases := bal,
                                           aliasExcl := bae, mutatedToks := bmt } },
            vv, vi, some (0, none))
  else if ln.startsWith "switch (" && ln.endsWith ")" then
    if ln.startsWith "switch (v_" then
      let (ok, vv') := chkVCacheC vv ((ln.drop 8).dropEnd 1).toString; vv := vv'
      if !ok then return (st, vv, vi, none)
      return ({ st with cfg := { st.cfg with expectBrace := true } }, vv, vi, some (0, none))
    else if ln.startsWith "switch (lean_obj_tag(v_" && ln.endsWith "))" then
      let (ok, vv') := chkVCacheC vv ((ln.drop 21).dropEnd 2).toString; vv := vv'
      if !ok then return (st, vv, vi, none)
      return ({ st with cfg := { st.cfg with expectBrace := true } }, vv, vi, some (0, none))
    else return (st, vv, vi, none)
  else if ln.endsWith ";" &&
      (ln.startsWith "uint8_t v_" || ln.startsWith "uint16_t v_" || ln.startsWith "uint32_t v_" ||
        ln.startsWith "uint64_t v_" || ln.startsWith "size_t v_" || ln.startsWith "double v_" ||
        ln.startsWith "float v_") then
    match chkDeclSegsCacheC vv st.cfg.declVars (ln.dropEnd 1).toString with
    | some (vv', dv') =>
      return ({ st with cfg := { st.cfg with declVars := dv' } }, vv', vi, some (0, none))
    | none => return (st, vv, vi, none)
  else return (st, vv, vi, none)
def stripConstCast (dC : MCData) (ts : Array String) : Array String := Id.run do
  let n := ts.size; let mut (o, i) := (#[], 0)
  while i < n do
    if i + 8 < n && ts[i]! == "(" && ts[i + 1]! == "(" && ts[i + 2]! == "lean_object" &&
        ts[i + 3]! == "*" && ts[i + 4]! == ")" && ts[i + 5]! == "(" && ts[i + 7]! == ")" &&
        ts[i + 8]! == ")" && dC.pM.contains ts[i + 6]! then o := o.push ts[i + 6]!; i := i + 9
    else o := o.push ts[i]!; i := i + 1
  return o
private def addExternIdentsC (eP : Environment) (g : Name) (acc : HashSet String) :
    HashSet String :=
  match getExternAttrData? eP g |>.bind (getExternEntryFor · `c) with
  | some (.standard _ ex) => acc.insert ex
  | some (.inline _ pat) =>
    (tokC pat).foldl (init := acc) fun s t => if isCId t then s.insert t else s
  | _ => acc
private def isBannedCompExtCSymC := isBannedCompExtCSymE
private def checkInitAndDepsC (eP : Environment) (i : Nat) (m : Name) (alI : Bool)
    (iAcc : InitAccC) (rtFn? mtFn? allFn? : Option String) (fM : HashMap String String)
    (pM vTy vFun : HashMap String String) (statD expD onceD onceUsed onceBare : HashSet String)
    (extProtos : Array String) (fnDeps : HashMap String (Array String))
    (own : HashMap String (Name × IR.Decl)) (extS : HashSet String)
    (inits : Array (Name × Name)) : Option Name := Id.run do
  let some md := eP.header.moduleData[i]? | return some m
  let pkg? := eP.getModulePackageByIdx? i
  let expRt := mkModuleInitializationFunctionName m pkg? .runtime
  let expMt := mkModuleInitializationFunctionName m pkg? .comptime
  let expAll := mkModuleInitializationFunctionName m pkg? .all
  let mut (expRtI, expMtI, expAllI) : Array String × Array String × Array String := (#[], #[], #[])
  for imp in md.imports do
    let some depIdx := eP.getModuleIdx? imp.module | return some m
    let depPkg? := eP.getModulePackageByIdx? depIdx
    let depRt := mkModuleInitializationFunctionName imp.module depPkg? .runtime
    let depAll := mkModuleInitializationFunctionName imp.module depPkg? .all
    if !imp.isMeta then expRtI := expRtI.push depRt else expMtI := expMtI.push depRt
    expAllI := expAllI.push depAll
  -- Exact `EmitC.lean:1013-1091` init-fn & phase-segregation check (`[R7-P0-2]`, `[R7-P1-2]`).
  if md.isModule then
    let expAllS := (expAllI.push expRt).push expMt
    if rtFn? != some expRt || mtFn? != some expMt || allFn? != some expAll then return some m
    if !iAcc.rtSawLeanInit || iAcc.allSawLeanInit || !iAcc.allSawTailSelfRet then return some m
    if !iAcc.allIO.isEmpty || !iAcc.allCalls.isEmpty || !iAcc.allVals.isEmpty ||
        !iAcc.allPairs.isEmpty then return some m
    if iAcc.rtImps != expRtI || iAcc.mtImps != expMtI || iAcc.allImps != expAllS then return some m
  else
    if allFn? != some expAll || rtFn?.isSome || mtFn?.isSome || iAcc.allSawTailSelfRet ||
        !iAcc.allSawLeanInit || iAcc.allImps != expAllI then return some m
    if !iAcc.rtIO.isEmpty || !iAcc.mtIO.isEmpty || !iAcc.rtCalls.isEmpty ||
        !iAcc.mtCalls.isEmpty || !iAcc.rtVals.isEmpty || !iAcc.mtVals.isEmpty then return some m
  -- Strict `onceDecls` (`[R7-P0-5]`): static closed-term aux only, actually read via `_once`!
  let cP := eP.checked.get
  for s in onceD do
    if !statD.contains s || expD.contains s || !fM.contains ("_init_" ++ s) ||
        !onceUsed.contains s || onceBare.contains s ||
        iAcc.rtIO.contains s || iAcc.mtIO.contains s || iAcc.allIO.contains s then
      return some m
    match own[s]? with
    | some (nm, .fdecl _ #[] ..) =>
      if !isClosedAuxNameC nm || (cP.find? nm).isSome then return some nm
    | _ => return some m
  let rtOrd := if md.isModule then iAcc.rtIO else iAcc.allIO
  for (sym, _) in fM do
    if sym.startsWith "_init_" then
      let s := (sym.drop 6).toString
      let some (nm, .fdecl _ #[] ..) := own[s]? | return some m
      if !onceD.contains s then
        let inInit := if md.isModule && isMarkedMeta eP nm then iAcc.mtIO.contains s
          else rtOrd.contains s
        if !inInit then return some nm
    else match own[sym]? with
      | some (_, .fdecl _ xs ..) => if xs.isEmpty then return some m
      | _ => return some m
  for (sym, tgt) in pM do if !own.contains sym || !vTy.contains tgt then return some m
  for (vs, _) in vTy do
    let b? := if vs.endsWith "_value" then some (vs.dropEnd 6).toString else
      let ps := vs.splitOn "_value_aux_"
      if ps.length >= 2 && !ps.getLast!.isEmpty && ps.getLast!.all Char.isDigit then
        some (String.intercalate "_value_aux_" ps.dropLast) else none
    if !b?.any own.contains then return some m
  for nm in statD do if !own.contains nm && !extS.contains nm then return some m
  for nm in expD do if !own.contains nm && !extS.contains nm then return some m
  for (s, _) in rtOrd do
    match own[s]? with
    | some (nm, .fdecl _ #[] rt ..) =>
      if (md.isModule && isMarkedMeta eP nm) || iAcc.pers.contains s != rt.isObj then
        return some nm
    | _ => return some m
  for (s, _) in iAcc.mtIO do
    match own[s]? with
    | some (nm, .fdecl _ #[] rt ..) =>
      if !isMarkedMeta eP nm || iAcc.pers.contains s != rt.isObj then return some nm
    | _ => return some m
  for s in iAcc.objVals do
    match own[s]? with
    | some (nm, irD) =>
      if !irD.params.isEmpty || irD.resultType.isScalar ||
          iAcc.pers.contains s != irD.resultType.isObj then return some nm
    | none => return some m
  for s in iAcc.scVals do
    match own[s]? with
    | some (nm, irD) =>
      if !irD.params.isEmpty || !irD.resultType.isScalar || iAcc.pers.contains s then return some nm
    | none => return some m
  if !checkWholeModInitOrderC pM fnDeps rtOrd || !checkWholeModInitOrderC pM fnDeps iAcc.mtIO then
    return some m
  -- Exact phase-segregated `@[init]` `(fn, val?)` pairing (`[R7-P1-1]` + `[R7-P0-2]`).
  let cSym := cSymOf eP
  let mut (expRtP, expMtP, inFnS) :
      HashSet (String × Option String) × HashSet (String × Option String) × HashSet String :=
    ({}, {}, {})
  for (dN, fN) in inits do
    let fnNm := if fN.isAnonymous then dN else fN
    let fnS := cSym fnNm
    let val? := if fN.isAnonymous then none else some (cSym dN)
    inFnS := inFnS.insert fnS
    let isMetaD := md.isModule && isMarkedMeta eP dN
    if md.isModule && isMarkedMeta eP fnNm != isMetaD then return some dN
    if isMetaD then expMtP := expMtP.insert (fnS, val?) else expRtP := expRtP.insert (fnS, val?)
  let gotRtP := if md.isModule then iAcc.rtPairs else iAcc.allPairs
  let gotMtP := iAcc.mtPairs
  for (fn, v?) in gotRtP do
    if !alI || !own.contains fn || !expRtP.contains (fn, v?) then return some m
    if let some sv := v? then if !own.contains sv then return some m
  for (fn, v?) in gotMtP do
    if !alI || !own.contains fn || !expMtP.contains (fn, v?) then return some m
    if let some sv := v? then if !own.contains sv then return some m
  for p in expRtP do if !gotRtP.contains p then return some m
  for p in expMtP do if !gotMtP.contains p then return some m
  let mut symCa : HashMap Name String := {}
  let mut refsCa : HashMap String (Array Name) := {}
  let mut allowedTop : HashSet String :=
    ((expRtI ++ expMtI ++ expAllI).foldl (init := ({} : HashSet String)) (·.insert ·))
      |>.insert expRt |>.insert expMt |>.insert expAll
  for (s, (nm, _)) in own do allowedTop := allowedTop.insert s; symCa := symCa.insert nm s
  for s in extS do allowedTop := allowedTop.insert s
  for s in inFnS do allowedTop := allowedTop.insert s
  for (s, (_, d)) in own do
    if let .fdecl _ _ _ bd _ := d then
      let rs := irRefsC bd
      refsCa := refsCa.insert s rs
      for g in rs do
        let sg := match symCa[g]? with | some x => x | none => cSym g
        if !symCa.contains g then symCa := symCa.insert g sg
        allowedTop := allowedTop.insert sg
        if let some ex := getExternNameFor eP `c g then allowedTop := allowedTop.insert ex
  let alInitExt := alI && pkg?.any fun p =>
    #["LeanQbe", "tier1", "bv_decide_qbe", "leanqbe_attest"].contains p
  for nm in extProtos do
    if isBannedCompExtCSymC m pkg? alInitExt nm || !allowedTop.contains nm then return some m
  for (sym, deps) in fnDeps do
    if vTy.contains sym then continue
    let base := if sym.startsWith "_init_" then (sym.drop 6).toString else sym
    let some (nm, .fdecl ..) := own[base]? | return some m
    let mut alS : HashSet String := ({} : HashSet String).insert base |>.insert sym
    for g in refsCa[base]?.getD #[] do
      let sg := symCa[g]?.getD (cSym g)
      alS := addExternIdentsC eP g (alS.insert sg)
    for tk in deps do
      if isBannedCompExtCSymC m pkg? alInitExt tk then return some nm
      let b := if tk.startsWith "_init_" then (tk.drop 6).toString
        else if tk.endsWith "_once" then (tk.dropEnd 5).toString else tk
      if !alS.contains tk && !alS.contains b then return some nm
  let mut vFunCa : HashMap String (HashSet String) := {}
  for (vs, mf) in vFun do
    let b? := if vs.endsWith "_value" then some (vs.dropEnd 6).toString else
      let ps := vs.splitOn "_value_aux_"
      if ps.length >= 2 then some (String.intercalate "_value_aux_" ps.dropLast) else none
    let some base := b? | return some m
    let some (nm, .fdecl ..) := own[base]? | return some m
    let alS := match vFunCa[base]? with
      | some hit => hit
      | none => Id.run do
        let mut (al, q, sn) : HashSet String × Array String × HashSet String := ({}, #[base], {})
        while !q.isEmpty do
          let sx := q.back!; q := q.pop; if sn.contains sx then continue else sn := sn.insert sx
          al := al.insert sx
          for g in refsCa[sx]?.getD #[] do
            let sg := symCa[g]?.getD (cSym g)
            al := al.insert sg
            if own.contains sg && !sn.contains sg then q := q.push sg
        return al
    if !vFunCa.contains base then vFunCa := vFunCa.insert base alS
    if !alS.contains mf then return some nm
  return none
private def chkInitCafGlobMutC (pM : HashMap String String) (bdC : String) : Bool := Id.run do
  let dummyD : MCData := { pM }
  let mut gV : HashSet String := {}
  for raw in (bdC.splitOn "\n").drop 1 do
    let ln := raw.trimAscii.toString
    let some (ts0, _) := tokLineC ln true | return false
    let ts := stripConstCast dummyD ts0
    if ts.isEmpty then continue
    if ts.any (·.startsWith "lean_ctor_set") then
      let dstOk := ts.size >= 6 && ts[0]!.startsWith "lean_ctor_set" && ts[1]! == "(" &&
        isCId ts[2]! && !gV.contains ts[2]!
      if !dstOk then return false
    match ts with
    | #[lh, "=", rh, ";"] =>
      if lh.startsWith "v_" then
        if (rh.startsWith "l_" || rh.startsWith "lp_") || gV.contains rh then
          gV := gV.insert lh
        else gV := gV.erase lh
    | #[lh, "=", op, "(", "&", s1, ",", "&", _, ",", _, ")", ";"] =>
      if lh.startsWith "v_" && op.startsWith "lean_" && op.endsWith "_once" &&
          (s1.startsWith "l_" || s1.startsWith "lp_") then
        gV := gV.insert lh
    | #[lh, "=", op, "(", a, ",", _, ")", ";"] =>
      if lh.startsWith "v_" then
        if (op == "lean_ctor_get" || op == "lean_array_get_core" || op == "lean_closure_get") &&
            gV.contains a then gV := gV.insert lh
        else gV := gV.erase lh
    | _ =>
      if ts.size >= 4 && ts[1]! == "=" && ts[0]!.startsWith "v_" then
        gV := gV.erase ts[0]!
  return true
def chkModCSrc (eP : Environment) (getModIR : Nat → Array IR.Decl)
    (getModInits : Nat → Array (Name × Name)) (isAllowedInitMod : Name → Bool)
    (i : Nat) (m : Name) (src : String) (keepAllFns := false) :
    Option Name × Option MCData := Id.run do
  let pkg? := eP.getModulePackageByIdx? i
  let alInitExt := isAllowedInitMod m && pkg?.any fun p =>
    #["LeanQbe", "tier1", "bv_decide_qbe", "leanqbe_attest"].contains p
  if hasBannedCompExtCStr m pkg? alInitExt src then return (some m, none)
  let ls0 := (src.splitOn "\n").toArray
  let ls := if ls0.back? == some "" then ls0.pop else ls0
  if !isEmitHeaderE ls then return (some m, none)
  let cSym := cSymOf eP
  let mut (own, extS) : HashMap String (Name × IR.Decl) × HashSet String := ({}, {})
  for d in getModIR i do
    let s := cSym d.name
    if let some (p0, _) := own[s]? then if p0 != d.name then return (some m, none)
    own := own.insert s (d.name, d)
    if let some ex := getExternNameFor eP `c d.name then extS := extS.insert ex
  let getIR (fn : Name) : Option IR.Decl :=
    (own[cSym fn]?.map (·.2)) <|> IR.findEnvDecl eP fn
  let getParams (fn : Name) : Option (Array IR.Param) := (getIR fn).map (·.params)
  let cnt (s : String) (t : UInt8) :=
    s.toUTF8.foldl (fun c b => if b == t then c + 1 else c) 0
  let strp (ln : String) : Option String := Id.run do
    let bs := ln.toUTF8; let n := bs.size
    if n > 0 && bs.get! (n - 1) == 92 then return none
    let mut (o, k) := (ByteArray.emptyWithCapacity n, 0)
    while k < n do
      let b := bs.get! k
      if b == 0 || b == 13 then return none
      if b == 34 || b == 39 then
        k := k + 1; let mut cl := false
        while k < n do
          let d := bs.get! k
          if d == 0 || d == 13 then return none
          k := k + 1
          if d == 92 then do
            if k >= n then return none else k := k + 1
          else if d == b then cl := true; break
        if !cl then return none
        o := (o.push 34).push 34
      else o := o.push b; k := k + 1
    String.fromUTF8? o
  let vT := #["double", "float", "uint8_t", "uint16_t", "uint32_t", "uint64_t",
    "size_t", "lean_object*"]
  let pT := vT ++ #["lean_object**", "const lean_object*", "int", "char**", "char **"]
  let okM (inM : Bool) (ln : String) :=
    if !inM then
      #["", "lean_object* in = lean_box(0);", "int i = argc;", "while (i > 1) {",
        "lean_object* n;", "i--;", "in = n;", "}",
        "n = lean_alloc_ctor(1,2,0); lean_ctor_set(n, 0, lean_mk_string(argv[i])); " ++
          "lean_ctor_set(n, 1, in);",
        "return _lean_main(in);", "return _lean_main();"].contains ln
    else
      #["", "#if defined(WIN32) || defined(_WIN32)", "SetErrorMode(SEM_FAILCRITICALERRORS);",
        "SetConsoleOutputCP(CP_UTF8);", "#endif", "lean_object* res;", "lean_dec_ref(res);",
        "argv = lean_setup_args(argc, argv);", "lean_io_mark_end_initialization();", "return 1;",
        "if (lean_io_result_is_ok(res)) {", "lean_init_task_manager();", "} else {", "}",
        "res = lean_run_main(&run_main, argc, argv);", "lean_finalize_task_manager();",
        "int ret = lean_unbox_uint32(lean_io_result_get_value(res));", "int ret = 0;",
        "return ret;", "lean_io_result_show_error(res);"].contains ln ||
      (ln.startsWith "res = " && ln.endsWith "(1 /* builtin */);" &&
        let f := ((ln.drop 6).dropEnd 18).toString
        isCId f && (f.startsWith "runtime_initialize_" || f.startsWith "initialize_"))
  let alI := isAllowedInitMod m
  let alNI := m == `LeanQbeNative && pkg? == some "leanqbe_native"
  let isNatInl (ln : String) : Option Int :=
    if ln == "extern void pthread_jit_write_protect_np(int) __attribute__((weak));" then some 0
    else match ln.splitOn " = ({ extern " with
    | [lh, rh] =>
      if isCId lh && (rh == "void *mmap(void*, size_t, int, int, int, long);" ||
          rh == "int mprotect(void*, size_t, int);" ||
          rh == "void *memcpy(void*, const void*, size_t);" ||
          (rh.startsWith "int munmap(void*, size_t); munmap((void*)" && rh.endsWith ");" &&
            match ((rh.drop 41).dropEnd 2).toString.splitOn ", " with
            | [a, b] => isCId a && isCId b | _ => false)) then some 1 else none
    | _ => none
  let mut (fM, pM, vTy, vFun, vRef, vRaw, statD, expD, onceD) :
      HashMap String String × HashMap String String × HashMap String String ×
      HashMap String String × HashMap String (Array String) ×
      HashMap String (String × String) ×
      HashSet String × HashSet String × HashSet String := ({}, {}, {}, {}, {}, {}, {}, {}, {})
  let mut (onceUsed, onceBare) : HashSet String × HashSet String := ({}, {})
  let mut (fnDeps, cDeps, extProtos) :
      HashMap String (Array String) × HashSet String × Array String := ({}, {}, #[])
  let mut iAcc : InitAccC := {}
  let mut (rtFn?, mtFn?, allFn?) : Option String × Option String × Option String :=
    (none, none, none)
  let mut (md, cS, keepB, cB, dep, sSu, sRm, hMn) :=
    (0, "", false, (#[] : Array String), (0 : Int), false, false, false)
  let mut (fnSt, badMut, exclFns, delFns, mutByFn) :
      FnScanSt × Array String × Array String × Array String ×
      HashMap String (Array MutSiteC) := ({}, #[], #[], #[], {})
  let mut (validV, validId) : HashSet String × HashSet String := ({}, {})
  let mut skipUntil : Nat := 0
  let bodyEnd := ls.size - 3
  for idx in [15 : bodyEnd] do
    if idx < skipUntil then continue
    let ln := ls[idx]!.trimAscii.toString
    if md == 1 then
      if !cS.startsWith "_init_" && fnSt.fnPend.isNone && !fnSt.cfg.expectBrace &&
          fnSt.pendElseMerge.isNone && ln.contains '{' then
        if let some (cnt, lh, arr, off, val?) := Std3GuardCEmit.matchByteArrayLEBlockE ls idx then
          if idx + cnt <= bodyEnd then
            for k in [:cnt] do cB := cB.push ls[idx + k]!.trimAscii.toString
            let st0 := { fnSt with lastPre := none, lastEnd := none, pendElseMerge := none,
                                   fnCloses := {} }
            let st1 := checkReadAliasC (checkReadAliasC st0 arr) off
            let st2 := match val? with
              | some v => killVarC (checkReadAliasC st1 v) arr true false
              | none => st1
            fnSt := clearLhsC st2 lh; skipUntil := idx + cnt; continue
      let allowM := alNI && !cS.startsWith "_init_"
      let (fnSt', vv', vi', fastRes?) := tryFastFnLineC ln fnSt validV validId
      fnSt := fnSt'; validV := vv'; validId := vi'
      match fastRes? with
      | some (dB, dep?) =>
        if let some dTk := dep? then cDeps := cDeps.insert dTk
        cB := cB.push ln
        dep := dep + dB
      | none =>
        let parsed? : Option LineScanRes :=
          if allowM then
            match isNatInl ln with
            | some d => (strp ln).map fun ns =>
              let ts := tokC ns
              let extIds := ts.filter fun tk => isCId tk && !isEmitCBuiltinIdentC tk
              let hasBr := ts.contains "{" || ts.contains "}"
              ⟨ts, d, ts.foldl (fun c t => if t == ";" then c + 1 else c) 0,
                hasBr, ts.contains "=", ts.contains "lean_is_exclusive",
                ts.any (·.startsWith "lean_ctor_set"), ts.contains "lean_closure_set",
                ts.contains "lean_del_object",
                ts.any (fun t => t.startsWith "lean_inc" || t.startsWith "lean_dec"),
                ts.any (fun t => t.startsWith "lean_" && t.endsWith "_once"), extIds⟩
            | none => tokLineExC ln true
          else tokLineExC ln true
        let some lr := parsed? | return (some m, none)
        for tk in lr.extIds do cDeps := cDeps.insert tk
        cB := cB.push ln
        let some fnSt'' := stepFnLineC allowM lr fnSt | return (some m, none)
        fnSt := fnSt''; dep := dep + lr.dB
      if dep <= 0 then
        if dep < 0 || fnSt.fnPend.isSome || fnSt.cfg.expectBrace || fnSt.pendElseMerge.isSome ||
            hasLblCycleC fnSt.cfg.lblEdges then return (some m, none)
        let badReuse := fnSt.usedReuseAtLbl.any fun (l, v) =>
          !(fnSt.gotoReuse[l]?.any (·.contains v)) ||
          fnSt.gotoKilled[l]?.any (fun (k, f, _, _, _) => k.contains v || f.contains v)
        let badBack := fnSt.cfg.backGotoTgts.any fun lb =>
          fnSt.cfg.lblHadOuterTok.contains lb ||
          (fnSt.cfg.lblMutSites[lb]?.getD #[]).any fun (v, tk?, _) =>
            let isInnerTok := tk?.any (· > fnSt.cfg.lblEntryTok[lb]?.getD 0)
            fnSt.gotoKilled[lb]?.any fun (k, f, _, _, kt) =>
              f.contains v || (!isInnerTok && (k.contains v || tk?.any kt.contains))
        let badStartF := fnSt.cfg.startFreed.any fun v =>
          fnSt.cfg.fnParams.contains v && fnSt.cfg.mutOrExclVars.contains v
        if fnSt.fnBadS || badReuse || badBack || badStartF then badMut := badMut.push cS
        if fnSt.fnEx then exclFns := exclFns.push cS
        if fnSt.fnHasDel then delFns := delFns.push cS
        if !fnSt.exclMuts.isEmpty then mutByFn := mutByFn.insert cS fnSt.exclMuts
        onceUsed := fnSt.onceUsed.fold (·.insert ·) onceUsed
        onceBare := fnSt.bareSyms.fold (·.insert ·) onceBare
        let baseS := if cS.startsWith "_init_" then (cS.drop 6).toString else cS
        if let some (nm, irD@(.fdecl ..)) := own[baseS]? then
          if !verifyIRFnC eP cSym getParams own.contains pM.contains onceD.contains irD cB then
            return (some nm, none)
        fM := fM.insert cS (if keepB then String.intercalate "\n" cB.toList else "")
        cB := #[]
        fnDeps := fnDeps.insert cS cDeps.toArray; cDeps := {}
        md := 0
      continue
    if md == 2 || md == 3 || md == 6 then
      let some (ts, dB) := tokLineC ln true | return (some m, none)
      if ln == "}" && dB == -1 && dep == 1 then
        if iAcc.st != 99 then return (some m, none)
      else
        if dB != 0 || ts.contains "{" || ts.contains "}" then return (some m, none)
        let some nxt := stepInitFnLineC md cS ln iAcc | return (some m, none)
        iAcc := nxt
      dep := dep + dB
      if dep <= 0 then do
        if dep < 0 then return (some m, none) else md := 0
      continue
    if md == 4 || md == 5 then
      let some ns := strp ln | return (some m, none)
      if (cnt ns 35 > 0 && ln != "#if defined(WIN32) || defined(_WIN32)" && ln != "#endif") ||
          !okM (md == 5) ln then return (some m, none)
      dep := dep + Int.ofNat (cnt ns 123) - Int.ofNat (cnt ns 125)
      if dep <= 0 then do
        if dep < 0 then return (some m, none) else md := 0
      continue
    if ln.isEmpty || (sSu && #["#if defined(WIN32) || defined(_WIN32)",
        "#include <windows.h>", "#endif"].contains ln) ||
        #["static bool _G_initialized = false;", "static bool _G_meta_initialized = false;",
          "static bool _G_runtime_initialized = false;"].contains ln then continue
    let trimSp (s : String) : String :=
      ((s.dropWhile (· == ' ')).dropEndWhile (· == ' ')).toString
    let pOkClean (nd : Bool) (ps : String) : Bool :=
      let s := trimSp ps
      s.isEmpty || s == "void" ||
      (s.splitOn ",").all fun r =>
        let g := trimSp r
        !g.isEmpty && ((!nd && pT.contains g) ||
          (let ws := (g.splitOn " ").filter (!·.isEmpty)
           ws.length >= 2 && isAsciiIdC ws.getLast! && !isBadCTokC ws.getLast! &&
             pT.contains (" ".intercalate ws.dropLast)))
    if (ln.startsWith "LEAN_EXPORT const lean_object* " ||
        ln.startsWith "static const lean_object* ") && ln.endsWith ";" then
      let r0 := ((ln.drop (if ln.startsWith "LEAN_EXPORT " then 31 else 26)).dropEnd 1).toString
      let [s, tgt] := r0.splitOn " = (const lean_object*)&" | return (some m, none)
      if !isAsciiIdC s || isBadCTokC s || !isAsciiIdC tgt || isBadCTokC tgt || pM.contains s then
        return (some m, none)
      pM := pM.insert s tgt
    else if ln.startsWith "static const " && ln.endsWith ";" then
      let some lr := tokLineExC ln false | return (some m, none)
      let ts := lr.ts
      if lr.semis != 1 || lr.dB != 0 || ts.size < 6 || ts[0]! != "static" ||
          ts[1]! != "const" || ts[4]! != "=" || ts.back! != ";" then return (some m, none)
      let (ty, vs) := (ts[2]!, ts[3]!)
      if !#["lean_ctor_object", "lean_string_object", "lean_closure_object", "lean_array_object",
          "lean_sarray_object"].contains ty || !isCId vs || vTy.contains vs then
        return (some m, none)
      let rhsTs := ts.extract 5 (ts.size - 1)
      let some (mf?, rfs) := parseValMetaToksC ty rhsTs | return (some m, none)
      vTy := vTy.insert vs ty
      if let some mf := mf? then vFun := vFun.insert vs mf
      if !rfs.isEmpty then vRef := vRef.insert vs rfs
      match ((ln.drop 13).dropEnd 1).toString.splitOn " = " with
      | _ :: rawRs => vRaw := vRaw.insert vs (ty, String.intercalate " = " rawRs)
      | _ => return (some m, none)
      fnDeps := fnDeps.insert vs (extractSymRefsToksC rhsTs)
    else if ln.startsWith "static lean_once_cell_t " &&
        ln.endsWith " = LEAN_ONCE_CELL_INITIALIZER;" then
      let nm := ((ln.drop 24).dropEnd 30).toString
      if !isAsciiIdC nm || isBadCTokC nm || !nm.endsWith "_once" then return (some m, none)
      onceD := onceD.insert (nm.dropEnd 5).toString
    else if (ln.endsWith "){" || ln.endsWith ") {") &&
        (ln.startsWith "LEAN_EXPORT " || ln.startsWith "static ") then
      let isSt := ln.startsWith "static "
      let s0 := trimSp ((ln.drop (if isSt then 7 else 12)).dropEnd 1).toString
      if !s0.endsWith ")" then return (some m, none)
      let [hdr, pS] := (s0.dropEnd 1).toString.splitOn "(" | return (some m, none)
      let [ty, sym] := hdr.splitOn " " | return (some m, none)
      if !vT.contains ty || !isAsciiIdC sym || isBadCTokC sym then return (some m, none)
      if sym.startsWith "runtime_initialize_" || sym.startsWith "meta_initialize_" ||
          sym.startsWith "initialize_" then
        let (isR, isM) := (sym.startsWith "runtime_initialize_", sym.startsWith "meta_initialize_")
        if isSt || ty != "lean_object*" || pS != "uint8_t builtin" ||
            (if isR then rtFn?.isSome else if isM then mtFn?.isSome else allFn?.isSome) then
          return (some m, none)
        md := if isR then 2 else if isM then 3 else 6
        if isR then rtFn? := some sym else if isM then mtFn? := some sym else allFn? := some sym
        cS := sym; dep := 1
        iAcc := { iAcc with st := 0, sawBody := false, pendP := none, pendCall := none }
      else
        if isSt then do
          if !sym.startsWith "_init_" || pS != "void" then return (some m, none)
        else if !pOkClean true pS then return (some m, none)
        if fM.contains sym then return (some m, none)
        let pNames : HashSet String := (pS.splitOn ",").foldl (init := {}) fun a seg =>
          match ((seg.trimAscii.toString.splitOn " ").filter (!·.isEmpty)).getLast? with
          | some v => if v.startsWith "v_" then a.insert v else a | none => a
        md := 1; cS := sym; keepB := keepAllFns || alI || sym.startsWith "_init_"; dep := 1
        fnSt := { cfg := { fnParams := pNames, declVars := pNames } }; cDeps := {}; cB := #[ln]
    else if ln == "lean_object* run_main(int argc, char ** argv) {" then
      if !sSu || sRm then return (some m, none) else md := 4; sRm := true; dep := 1
    else if ln == "int main(int argc, char ** argv) {" then
      if !sSu || !sRm || hMn then return (some m, none) else md := 5; hMn := true; dep := 1
    else if ln == "char ** lean_setup_args(int argc, char ** argv);" then
      if sSu then return (some m, none) else sSu := true
    else if ln.endsWith ";" then
      let s0 := (ln.dropEnd 1).toString
      let (px, s1) :=
        if s0.startsWith "LEAN_EXPORT " then (1, (s0.drop 12).toString)
        else if s0.startsWith "extern " then (2, (s0.drop 7).toString)
        else if s0.startsWith "static " then (3, (s0.drop 7).toString)
        else (0, s0)
      if s1.endsWith ")" then
        let [hdr, pS] := (s1.dropEnd 1).toString.splitOn "(" | return (some m, none)
        let [ty, nm] := hdr.splitOn " " | return (some m, none)
        if !isAsciiIdC nm || isBadCTokC nm then return (some m, none)
        if ty == "void" then
          if px != 0 || !(nm == "lean_initialize" || nm == "lean_initialize_runtime_module") ||
              !(pS.isEmpty || pS == "void") then return (some m, none)
        else
          if !vT.contains ty || !pOkClean false pS then return (some m, none)
          if px == 1 then expD := expD.insert nm
          else if px == 3 then statD := statD.insert nm
          else extProtos := extProtos.push nm
      else
        let [ty, nm] := s1.splitOn " " | return (some m, none)
        if !vT.contains ty || !isAsciiIdC nm || isBadCTokC nm then return (some m, none)
        if px == 1 then expD := expD.insert nm
        else if px == 3 then statD := statD.insert nm
        else extProtos := extProtos.push nm
    else return (some m, none)
  if dep != 0 || md != 0 || sSu != hMn || sRm != hMn ||
      (hMn && eP.getModuleIdxFor? `main != some i) then return (some m, none)
  let inits := getModInits i
  if let some bad := checkInitAndDepsC eP i m alI iAcc rtFn? mtFn? allFn?
      fM pM vTy vFun statD expD onceD onceUsed onceBare extProtos fnDeps own extS
      inits then
    return (some bad, none)
  if let some badG := verifyAllStaticGroundC cSym getIR getParams own pM vRaw m then
    return (some badG, none)
  for sym in badMut do
    let base := if sym.startsWith "_init_" then (sym.drop 6).toString else sym
    return (some (if let some (nm, _) := own[base]? then nm else m), none)
  let mut irMutCa : HashMap String IRMutInfoC := {}
  let getIrMut (sym : String) (ca : HashMap String IRMutInfoC) :
      Option (Name × IRMutInfoC) × HashMap String IRMutInfoC :=
    let base := if sym.startsWith "_init_" then (sym.drop 6).toString else sym
    match own[base]? with
    | some (nm, .fdecl _ _ _ bd _) =>
      match ca[base]? with
      | some info => (some (nm, info), ca)
      | none => let info := collectIRMutInfoC bd; (some (nm, info), ca.insert base info)
    | _ => (none, ca)
  for sym in exclFns do
    let (res?, ca') := getIrMut sym irMutCa; irMutCa := ca'
    let some (nm, info) := res? | return (some m, none)
    if !info.hasMut then return (some nm, none)
  for sym in delFns do
    let (res?, ca') := getIrMut sym irMutCa; irMutCa := ca'
    let some (nm, info) := res? | return (some m, none)
    if !info.hasDel then return (some nm, none)
  for (sym, sites) in mutByFn do
    let (res?, ca') := getIrMut sym irMutCa; irMutCa := ca'
    let some (nm, info) := res? | return (some m, none)
    if !info.hasMut || sites.any (!info.sites.contains ·) then return (some nm, none)
  let some mdObj := eP.header.moduleData[i]? | return (some m, none)
  let rtOrd := if mdObj.isModule then iAcc.rtIO else iAcc.allIO
  let (rtKeys, mtKeys) := (rtOrd.fold (init := #[]) fun a s _ => a.push s,
    iAcc.mtIO.fold (init := #[]) fun a s _ => a.push s)
  for s in rtKeys ++ mtKeys do
    if let (some (nm, _), some bdC) := (own[s]?, fM["_init_" ++ s]?) then
      if !chkInitCafGlobMutC pM bdC then return (some nm, none)
  let (rtCafs, mtCafs) := (rtKeys.filterMap fun s => own[s]?.map (s, ·.1),
    mtKeys.filterMap fun s => own[s]?.map (s, ·.1))
  let iValSet : HashSet String := (iAcc.rtVals ++ iAcc.mtVals ++ iAcc.allVals).foldl (·.insert ·) {}
  let iValFn : HashMap String String := (iAcc.rtPairs ++ iAcc.mtPairs ++ iAcc.allPairs).foldl
    (init := {}) fun m (fn, v?) => v?.elim m (m.insert · fn)
  return (none, some ⟨pM, vTy, vFun, vRef, fM, iAcc.rtCalls ++ iAcc.mtCalls ++ iAcc.allCalls,
    iValSet, iValFn, rtCafs, mtCafs⟩)
def isDeclLineC (ln : String) : Bool :=
  ln.endsWith ";" && (ln.splitOn "=").length == 1 && (ln.splitOn "(").length == 1 &&
  (ln.splitOn ":").length == 1 && !ln.startsWith "goto " && !ln.startsWith "return" &&
  (ln.splitOn ";").all fun g0 => let g := g0.trimAscii.toString
    g.isEmpty || (let ws := (g.splitOn " ").filter (!·.isEmpty); ws.length >= 2 &&
      ws.getLast!.startsWith "v_")
def parseRcLineC (ln : String) : Option (String × String × String) := match tokC ln with
  | #[op, "(", v, ")", ";"] => if #["lean_dec", "lean_dec_ref", "lean_inc",
      "lean_inc_ref"].contains op && v.startsWith "v_" then some (op, v, "") else none
  | #[op, "(", v, ",", k, ")", ";"] => if #["lean_dec_ref_known", "lean_inc_n",
      "lean_inc_ref_n"].contains op && v.startsWith "v_" then some (op, v, k) else none
  | _ => none
def parseFnParamsC (bd : String) : Option (Array String) :=
  match ((bd.splitOn "\n").headD "").splitOn "(" with
  | [_, rest] => match rest.splitOn ")" with
    | inn :: _ => let s := inn.trimAscii.toString
      if s.isEmpty || s == "void" then some #[] else (s.splitOn ",").toArray.mapM fun g =>
        ((g.trimAscii.toString.splitOn " ").filter (!·.isEmpty)).getLast?.filter (·.startsWith "v_")
    | _ => none
  | _ => none
def findModCPath (sp : SearchPath) (m : Name) : IO (Option System.FilePath) := do
  let some o ← sp.findWithExt "olean" m | return none
  let c1 := System.FilePath.mk ((o.toString.dropEnd 6).toString ++ ".c")
  if ← c1.pathExists then return some c1
  let ps := o.toString.splitOn "/lib/lean/"
  if ps.length >= 2 then
    let c2 := System.FilePath.mk (String.intercalate "/lib/lean/" ps.dropLast ++ "/ir/" ++
      (ps.getLast!.dropEnd 6).toString ++ ".c")
    if ← c2.pathExists then return some c2
  return none
initialize verModCCa : Std.Mutex
    (HashMap (System.FilePath × UInt64 × Int × UInt32 × Name) (Option MCData)) ← Std.Mutex.new {}
def loadVerifiedModC (sp : SearchPath) (eP : Environment) (getModIR : Nat → Array IR.Decl)
    (getModInits : Nat → Array (Name × Name)) (isAllowedInitMod : Name → Bool)
    (m : Name) : IO (Option MCData) := do
  let some i := eP.getModuleIdx? m | return none
  let some p ← findModCPath sp m | return none
  let md ← p.metadata; let key := (p, md.byteSize, md.modified.sec, md.modified.nsec, m)
  if let some hit ← verModCCa.atomically (return (← get)[key]?) then return hit
  let (b?, d?) := chkModCSrc eP getModIR getModInits isAllowedInitMod i.toNat m
    (← IO.FS.readFile p) true
  let r := if b?.isSome then none else d?
  verModCCa.atomically (modify fun mp => (if mp.size >= 512 then {} else mp).insert key r); return r
partial def buildStdApMaskC (eP : Environment) (getModIR : Nat → Array IR.Decl) (srE : HashSet Name)
    (isSafeMod : Name → Bool) (stdSyms : HashSet String) :
    HashMap String (UInt64 × UInt64) := Id.run do
  let rec scan (pm : HashMap Nat UInt64) (apM : UInt64) (cs : Array (Name × Array UInt64))
      (jm : HashMap Nat (Array UInt64)) : IR.FnBody →
      UInt64 × Array (Name × Array UInt64) × HashMap Nat (Array UInt64)
    | .vdecl v _ e k =>
      let mA : IR.Arg → UInt64 | .var y => pm[y.idx]?.getD 0 | .erased => 0
      let mAs (ys : Array IR.Arg) := ys.foldl (fun a y => a ||| mA y) 0
      match e with
      | .ap f ys => let fm := pm[f.idx]?.getD 0
        scan (pm.insert v.idx (fm ||| mAs ys)) (apM ||| fm) cs jm k
      | .fap g ys => scan (pm.insert v.idx (mAs ys)) apM (cs.push (g, ys.map mA)) jm k
      | .proj _ x | .uproj _ x | .sproj _ _ x | .reset _ x =>
        scan (pm.insert v.idx (pm[x.idx]?.getD 0)) apM cs jm k
      | .ctor _ ys | .reuse _ _ _ ys | .pap _ ys => scan (pm.insert v.idx (mAs ys)) apM cs jm k
      | _ => scan pm apM cs jm k
    | .jdecl j ps u k => let (ap1, cs1, jm1) := scan pm apM cs jm k; let ams := jm1[j.idx]?.getD #[]
      scan ((Array.range ps.size).foldl (init := pm) fun m i =>
        m.insert ps[i]!.x.idx (ams[i]?.getD 0)) ap1 cs1 jm1 u
    | .jmp j ys => let mA : IR.Arg → UInt64 | .var y => pm[y.idx]?.getD 0 | .erased => 0
      let prev := jm[j.idx]?.getD #[]; (apM, cs, jm.insert j.idx ((Array.range ys.size).map fun i =>
        prev[i]?.getD (0 : UInt64) ||| mA ys[i]!))
    | .case _ _ _ as => as.foldl (init := (apM, cs, jm)) fun (a, c, j) al => scan pm a c j al.body
    | b => if b.isTerminal then (apM, cs, jm) else scan pm apM cs jm b.body
  let isNonClosTy (t : Expr) : Bool := t.getAppFn.constName?.any fun u =>
    (("Nat Int String Bool Char Unit PUnit ByteArray Lean.Name Lean.Expr Lean.Level Lean.Syntax" ++
      " Lean.Options Lean.Environment Lean.Core.State Lean.Core.Context Lean.Meta.State ST.Ref" ++
      " IO.Ref lcErased lcVoid").splitOn " ").contains u.toString
  let ap0 : HashMap Name UInt64 := ({} : HashMap Name UInt64).insert `Lean.Meta.whnf 2 |>.insert
    `Lean.Meta.inferType 2
  let mut (apMap, mcMap, calls, conv) : HashMap Name UInt64 × HashMap Name UInt64 ×
      Array (Name × Array (Name × Array UInt64)) × Bool := (ap0, {}, #[], false)
  for j in [:eP.header.moduleNames.size] do
    let m := eP.header.moduleNames[j]!; if srE.contains m && isSafeMod m then
      for d in getModIR j do if let .fdecl nm xs _ bd _ := d then
        let bPs := (Compiler.LCNF.getDeclCore? eP Compiler.LCNF.baseExt
          (match nm with | .str p "_boxed" => p | u => u)).elim #[] (·.params)
        let (pm0, mcM) := (Array.range (min xs.size 64)).foldl (init := ({}, (0 : UInt64)))
          fun (m, mc) i => let b := (1 : UInt64) <<< i.toUInt64
            (if xs[i]!.ty.isScalar || xs[i]!.ty.isErased || (bPs.size == xs.size &&
              isNonClosTy bPs[i]!.type) then m else m.insert xs[i]!.x.idx b,
             if bPs.size == xs.size && bPs[i]!.type.getAppFn.isConstOf `Lean.Meta.Context then
               mc ||| b else mc)
        let (apM0, cs, _) := scan pm0 0 #[] {} bd; let apM := apM0 ||| mcM
        if mcM != 0 then mcMap := mcMap.insert nm mcM
        if xs.size > 64 then apMap := apMap.insert nm (~~~0)
        else if apM != 0 then apMap := apMap.insert nm apM
        if !cs.isEmpty then calls := calls.push (nm, cs)
  for _ in [:64] do
    let mut chg := false; for (nm, cs) in calls do
      let cur := apMap[nm]?.getD 0; let mut nxt := cur
      for (g, aMs) in cs do let gm := apMap[g]?.getD 0; if gm != 0 then for k in [:aMs.size] do
        if k >= 64 || ((gm >>> k.toUInt64) &&& 1) == 1 then nxt := nxt ||| aMs[k]!
      if nxt != cur then apMap := apMap.insert nm nxt; chg := true
    if !chg then conv := true; break
  if !conv then for (nm, _) in calls do apMap := apMap.insert nm (~~~0)
  let base : HashMap String (UInt64 × UInt64) :=
    ({} : HashMap String _).insert "lean_whnf" (2, 2) |>.insert "lean_infer_type" (2, 2)
  apMap.fold (init := base) fun acc nm m => let s := cSymOf eP nm
    if m != 0 && stdSyms.contains s then acc.insert s (m, mcMap[nm]?.getD 0) else acc
def betaAppC (v : Expr) (as : Array Expr) (i : Nat) : Expr :=
  if h : i < as.size then match v.consumeMData with
    | .lam _ _ b _ => betaAppC (b.instantiate1 as[i]) as (i + 1)
    | _ => mkAppN v (as.extract i as.size) else v
def isSortDomC (cP : Kernel.Environment) : Nat → Expr → Bool → Bool
  | 0, _, _ => true
  | f + 1, e0, bigInd => match e0.consumeMData with
    | .forallE _ _ b _ => isSortDomC cP f b bigInd
    | .letE _ _ v b _ => isSortDomC cP f (b.instantiate1 v) bigInd | .lit _ => false
    | e => if e.isSort then true else match e.getAppFn.consumeMData with
      | .lam .. => isSortDomC cP f (betaAppC e.getAppFn.consumeMData e.getAppArgs 0) bigInd
      | .const nm ls => match cP.find? nm with
        | some (.defnInfo dv) =>
          let rec bH : Expr → Expr | .lam _ _ b _ | .mdata _ b => bH b | x => x
          if !bigInd && nm.toString.endsWith ".below" &&
              (cP.find? nm.getPrefix matches some (.inductInfo _)) &&
              (bH dv.value).getAppFn.consumeMData.isConstOf (nm.getPrefix ++ `rec) then false
          else isSortDomC cP f (betaAppC dv.value e.getAppArgs 0) bigInd
        | some (.inductInfo iv) => bigInd &&
          let rec ct : Expr → Expr | .forallE _ _ b _ | .mdata _ b => ct b | y => y
          match ct iv.type with
          | .sort l =>
            !((l.instantiateParams iv.levelParams ls).normalize matches .zero | .succ .zero)
          | _ => true
        | some (.ctorInfo _) => false | _ => true
      | _ => true
partial def isSafeExtTyC (cP : Kernel.Environment) (seen : HashSet Expr) :
    Nat → Expr → Bool → Bool
  | 0, _, _ => false
  | fuel + 1, e0, inRec =>
    let e := e0.consumeMData; if seen.contains e || e.isLit || (inRec && e.isBVar) then true
    else if inRec && e.isApp && e.getAppFn.consumeMData.isLambda then
      isSafeExtTyC cP seen fuel (betaAppC e.getAppFn.consumeMData e.getAppArgs 0) true
    else if inRec && e.isProj then isSafeExtTyC cP seen fuel e.projExpr! true
    else if inRec && e.isLambda then
      (!e.bindingBody!.hasLooseBVar 0 || !isSortDomC cP 8 e.bindingDomain! false) &&
        isSafeExtTyC cP seen fuel e.bindingBody! true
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
def extKindArC : Option Name → UInt8 × Nat
  | some `Lean.EnvExtension => (1, 1) | some `Lean.PersistentEnvExtension => (2, 3)
  | some `Lean.SimplePersistentEnvExtension => (2, 2) | some `Lean.ScopedEnvExtension => (3, 3)
  | some `Lean.SimpleScopedEnvExtension => (3, 2) | _ => (0, 0)
def isPureRetTyC (cP : Kernel.Environment) (nPs : Nat) (t0 : Expr) : UInt8 :=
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
partial def hasBadEnvExtDeclC (cP : Kernel.Environment) (nm : Name) : Bool :=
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
      let (fn, a) := (e.getAppFn.consumeMData, e.getAppArgs)
      if e.isApp && fn.isLambda then return ← go f' (betaAppC fn a 0)
      let g := fn.constName?; let (k, r) := extKindArC g
      if k > 0 then return !(a.size == r && a.all (isSafeExtTyC cP {} 48 · false))
      if e.isApp && g.isNone then if ← go f' fn then return true
      for x in a do if ← go f' x then return true
      if g.any skip then return false
      match g.bind cP.find? with
      | some (.defnInfo dv) => if isSortDomC cP 8 dv.type true || hT (codT dv.type) then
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
def envExtKindC (eP : Environment) (nm : Name) : UInt8 := if !isMarkedMeta eP nm then 0
  else let cP := eP.checked.get; (cP.find? nm).elim 0 fun ci => let t := ci.type.consumeMData
    let ((kd, ar), as) := (extKindArC t.getAppFn.consumeMData.constName?, t.getAppArgs)
    if kd > 0 && as.size == ar && as.all (isSafeExtTyC cP {} 48 · false) then kd else 0
def splitCallArgsC (ts : Array String) : Option (Array (Array String)) := Id.run do
  if ts.size < 6 || ts[1]? != some "=" || ts[3]? != some "(" || ts[ts.size - 2]? != some ")" ||
      ts[ts.size - 1]? != some ";" then return none
  let mut (d, cur, out) : Nat × Array String × Array (Array String) := (0, #[], #[])
  for k in [4 : ts.size - 2] do
    let tk := ts[k]!; if tk == "(" then d := d + 1; cur := cur.push tk
    else if tk == ")" then if d == 0 then return none else d := d - 1; cur := cur.push tk
    else if tk == "," && d == 0 then out := out.push cur; cur := #[] else cur := cur.push tk
  return if d != 0 then none else some (if !cur.isEmpty || !out.isEmpty then out.push cur else out)
def nthCallArgC (ts : Array String) (idx : Nat) : Option String := (splitCallArgsC ts).bind
  fun args => args[idx]?.bind fun a => if a.size == 1 && isCId a[0]! then some a[0]! else none
def gatedEnvExtOpInfoC (s : String) : Option (Nat × UInt8) :=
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
end
end LeanQbe.T.Native.Std3GuardC
