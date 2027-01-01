module
public import Lean
import Lean.Compiler.LCNF.EmitC
import scripts.AuditAxiomsCEmit
/-! Clean-env `EmitC` `.c`, init-order, ghost-C, and noConfusion helpers for `audit_axioms`. -/
set_option autoImplicit false
namespace AuditAxiomsC
open Lean
public abbrev SumVal := Lean.Compiler.LCNF.UnreachableBranches.Value
public abbrev SumMap := Std.HashMap Name (Array (Name × SumVal))
public partial def wfSumVal : SumVal → Bool
  | .bot | .top => true | .ctor _ args => args.all wfSumVal
  | .choice vs => vs.length >= 2 &&
    let rec go (seen : Std.HashSet Name) : List SumVal → Bool
      | [] => true
      | .ctor c args :: rest => !seen.contains c && args.all wfSumVal && go (seen.insert c) rest
      | _ :: _ => false
    go {} vs
public partial def sumValLe (v1 v0 : SumVal) : Bool := wfSumVal v1 && wfSumVal v0 && go v1 v0
where
  go : SumVal → SumVal → Bool
    | .bot, v0 => v0 == .bot || v0 == .top | _, .top => true | .choice xs, v0 => xs.all (go · v0)
    | .ctor c1 a1, .choice ys => ys.any (go (.ctor c1 a1) ·)
    | .ctor c1 a1, .ctor c0 a0 =>
      c1 == c0 && a1.size == a0.size && (List.range a1.size).all fun i => go a1[i]! a0[i]!
    | _, _ => false
public abbrev JmpLog := Std.HashMap (Nat × Nat) (Array (Array IR.Arg × Array IR.Arg))
private def renIRArg (ρ : IR.IndexRenaming) : IR.Arg → IR.Arg
  | .var v => .var ⟨ρ.getD v.idx v.idx⟩ | .erased => .erased
private def collectRcRun (isInc : Bool) (b : IR.FnBody) :
    Array (IR.VarId × Nat × Bool × Bool) × IR.FnBody := Id.run do
  let mut (out, cur) := (#[], b)
  while true do match isInc, cur with
    | true, .inc x n c p k | false, .dec x n c p k => out := out.push (x, n, c, p); cur := k
    | _, _ => break
  return (out, cur)
private def rcRunsEq (ρ : IR.IndexRenaming) (r0 r1 : Array (IR.VarId × Nat × Bool × Bool)) : Bool :=
  Id.run do
    if r0.size != r1.size then return false
    let mut used := Array.replicate r1.size false
    for (x0, n0, c0, p0) in r0 do
      let rx0 := ρ.getD x0.idx x0.idx; let mut found := false
      for k in [:r1.size] do if !used[k]! then
        let (x1, n1, c1, p1) := r1[k]!
        if rx0 == x1.idx && n0 == n1 && c0 == c1 && p0 == p1 then
          used := used.set! k true; found := true; break
      if !found then return false
    return true
private partial def findJpPerm (p0 p1 : Array IR.Param)
    (sites : Array (Array IR.Arg × Array IR.Arg)) (tryBody : IR.IndexRenaming → Option JmpLog)
    (ρ : IR.IndexRenaming) (i : Nat) (used : Array Bool) (fuel : Nat) : Option JmpLog × Nat :=
  if fuel == 0 then (none, 0)
  else if h : i < p0.size then
    let rec loop (j rem : Nat) : Option JmpLog × Nat := if rem == 0 then (none, 0)
      else if hj : j < p1.size then
        if !used[j]! && p0[i].ty == p1[j].ty && sites.all (fun (a0, a1) => a0[i]! == a1[j]!) then
          let ρ' := IR.addVarRename ρ p0[i].x.idx p1[j].x.idx
          let (res?, rem') := findJpPerm p0 p1 sites tryBody ρ' (i + 1) (used.set! j true) rem
          if res?.isSome then (res?, rem') else loop (j + 1) rem'
        else loop (j + 1) rem else (none, rem)
    loop 0 fuel
  else (tryBody ρ, fuel - 1)
public partial def irBodyEq (ρ0 : IR.IndexRenaming) (jMap : Std.HashMap Nat Nat)
    (jmps0 : JmpLog) (b0_init b1_init : IR.FnBody) : Option JmpLog := Id.run do
  let mut (ρ, b0, b1) := (ρ0, b0_init, b1_init)
  while true do match b0, b1 with
    | .inc .., .inc .. =>
      let ((r0, k0), (r1, k1)) := (collectRcRun true b0, collectRcRun true b1)
      if !rcRunsEq ρ r0 r1 then return none else b0 := k0; b1 := k1
    | .dec .., .dec .. =>
      let ((r0, k0), (r1, k1)) := (collectRcRun false b0, collectRcRun false b1)
      if !rcRunsEq ρ r0 r1 then return none else b0 := k0; b1 := k1
    | .vdecl x0 t0 v0 k0, .vdecl x1 t1 v1 k1 =>
      if t0 == t1 && IR.aeqv ρ v0 v1 then
        ρ := IR.addVarRename ρ x0.idx x1.idx; b0 := k0; b1 := k1
      else if (v0 matches .unbox _) && (v1 matches .unbox _) then
        let y1 := match v1 with | .unbox y => y | _ => x1
        let rec pull (sk rd : Array IR.VarId) : IR.FnBody → Option (IR.VarId × IR.FnBody)
          | .vdecl xa ta va@(.unbox ya) ka =>
            if !sk.contains ya && !sk.contains xa && !rd.contains xa && ta == t0 &&
                IR.aeqv ρ v0 va then some (xa, ka)
            else (pull (sk.push xa) (rd.push ya) ka).map fun (xf, kr) => (xf, .vdecl xa ta va kr)
          | _ => none
        let some (xf, k1') := pull #[x1] #[y1] k1 | return none
        ρ := IR.addVarRename ρ x0.idx xf.idx; b0 := k0; b1 := .vdecl x1 t1 v1 k1'
      else return none
    | .set x0 i0 y0 k0, .set x1 i1 y1 k1 | .uset x0 i0 y0 k0, .uset x1 i1 y1 k1 =>
      if !(IR.aeqv ρ x0 x1 && i0 == i1 && IR.aeqv ρ y0 y1) then return none else b0 := k0; b1 := k1
    | .sset x0 i0 o0 y0 t0 k0, .sset x1 i1 o1 y1 t1 k1 =>
      if !(IR.aeqv ρ x0 x1 && i0 == i1 && o0 == o1 && IR.aeqv ρ y0 y1 && t0 == t1) then return none
      b0 := k0; b1 := k1
    | .setTag x0 i0 k0, .setTag x1 i1 k1 =>
      if !(IR.aeqv ρ x0 x1 && i0 == i1) then return none else b0 := k0; b1 := k1
    | .del x0 k0, .del x1 k1 => if !(IR.aeqv ρ x0 x1) then return none else b0 := k0; b1 := k1
    | .jdecl j0 p0 v0 k0, .jdecl j1 p1 v1 k1 =>
      if p0.size != p1.size then return none
      let some jmps1 := irBodyEq ρ (jMap.insert j0.idx j1.idx) jmps0 k0 k1 | return none
      let (sites, jmps2) := (jmps1[(j0.idx, j1.idx)]?.getD #[], jmps1.erase (j0.idx, j1.idx))
      let tryV (ρv : IR.IndexRenaming) := irBodyEq ρv jMap jmps2 v0 v1
      if (List.range p0.size).all (fun i => p0[i]!.ty == p1[i]!.ty) &&
          sites.all fun (a0, a1) => a0 == a1 then
        let mut ρId := ρ
        for i in [:p0.size] do ρId := IR.addVarRename ρId p0[i]!.x.idx p1[i]!.x.idx
        if let some r := tryV ρId then return some r
      return (findJpPerm p0 p1 sites tryV ρ 0 (Array.replicate p1.size false) 32).1
    | .case n0 x0 _ alts0, .case n1 x1 _ alts1 =>
      if !(n0 == n1 && IR.aeqv ρ x0 x1 && alts0.size == alts1.size) then return none
      let mut jmps := jmps0
      for i in [:alts0.size] do match alts0[i]!, alts1[i]! with
        | .ctor c0 a0, .ctor c1 a1 =>
          if c0 != c1 then return none
          let some j' := irBodyEq ρ jMap jmps a0 a1 | return none
          jmps := j'
        | .default a0, .default a1 =>
          let some j' := irBodyEq ρ jMap jmps a0 a1 | return none
          jmps := j'
        | _, _ => return none
      return some jmps
    | .jmp j0 ys0, .jmp j1 ys1 =>
      if ys0.size != ys1.size || jMap[j0.idx]?.getD j0.idx != j1.idx then return none
      return some (jmps0.insert (j0.idx, j1.idx)
        ((jmps0[(j0.idx, j1.idx)]?.getD #[]).push (ys0.map (renIRArg ρ), ys1)))
    | .ret y0, .ret y1 => return if IR.aeqv ρ y0 y1 then some jmps0 else none
    | .unreachable, .unreachable => return some jmps0 | _, _ => return none
  return none
public inductive MutSiteA where
  | oset (i : Nat) | uset (i : Nat) | sset (op : String) (w : Nat) (b : Nat) | setTag (tg : Nat)
  deriving BEq, Hashable
public structure BlkFrameA where
  (tok : Option Nat) (savedFresh : Std.HashMap String (Nat × Nat × Nat))
  (savedReuse savedKilled savedFreed : Std.HashSet String) (savedKillToks : Std.HashSet Nat)
  (savedAliases : Std.HashMap String (Std.HashSet String) := {})
  (savedAliasExcl : Std.HashMap String (Std.HashSet Nat) := {})
  (savedMutToks : Std.HashSet Nat := {})
  (elseMerge : Option (Std.HashMap String (Nat × Nat × Nat) × Std.HashSet String ×
    Std.HashSet String × Std.HashSet String × Std.HashSet Nat ×
    Std.HashMap String (Std.HashSet String) × Std.HashMap String (Std.HashSet Nat) ×
    Std.HashSet Nat × Bool) := none)
  deriving Inhabited
public structure ModCData where
  (ptrMap valFun fnMap : Std.HashMap String String := {})
  (valMap : Std.HashMap String (String × String) := {})
  (valRefs fnDeps : Std.HashMap String (Array String) := {})
  (localDeclSyms staticDecls exportDecls onceDecls onceUsed onceBare : Std.HashSet String := {})
  (extProtos initCalls rtInitCalls mtInitCalls allInitCalls initVals rtInitVals mtInitVals
    allInitVals rtImpCalls mtImpCalls : Array String := #[])
  (initOrder metaInitOrder allInitOrder : Std.HashMap String Nat := {})
  (rtInitPairs mtInitPairs allInitPairs : Array (String × Option String) := #[])
  (rtSawLeanInit allSawLeanInit allSawTailSelfRet : Bool := false)
  (objInitVals scalarInitVals persisted : Std.HashSet String := {})
  (rtInitFn mtInitFn allInitFn : Option String := none)
  allImpCalls : Array String := #[]
  badMutFns : Array String := #[]
  exclFns : Array String := #[]
  delFns : Array String := #[]
  mutByFn : Std.HashMap String (Array MutSiteA) := {}
  badInit : Std.HashSet String := {}
  hasBannedStr : Bool := false
  hasMain : Bool := false
  initOk : Bool := true
private initialize modCCacheMu :
    Std.Mutex (Std.HashMap (SearchPath × Name × Bool) (Option ModCData)) ← Std.Mutex.new {}
private def punctTokA : UInt8 → Option String
  | 40 => some "(" | 41 => some ")" | 44 => some "," | 59 => some ";" | 61 => some "="
  | 123 => some "{" | 125 => some "}" | 42 => some "*" | 38 => some "&" | 33 => some "!"
  | 58 => some ":" | 91 => some "[" | 93 => some "]" | 60 => some "<" | 62 => some ">"
  | 43 => some "+" | 45 => some "-" | 46 => some "." | 47 => some "/" | _ => none
private def isWsByteA (b : UInt8) : Bool :=
  b == 32 || b == 9 || b == 10 || b == 13 || b == 12 || b == 11
private def isIdByteA (b : UInt8) : Bool :=
  (b >= 48 && b <= 57) || (b >= 65 && b <= 90) || (b >= 97 && b <= 122) || b == 95
public def tokC (s : String) : Array String := Id.run do
  let n := s.rawEndPos.byteIdx
  let mut (out, i) : Array String × Nat := (#[], 0)
  while h : i < n do
    let b := s.getUTF8Byte ⟨i⟩ h
    if isWsByteA b then i := i + 1
    else if b == 34 || b == 39 then
      let st := i
      i := i + 1
      while h2 : i < n do
        let d := s.getUTF8Byte ⟨i⟩ h2
        i := i + 1
        if d == 92 && i < n then i := i + 1
        else if d == b then break
      out := out.push (String.Pos.Raw.extract s ⟨st⟩ ⟨i⟩)
    else if isIdByteA b then
      let st := i
      i := i + 1
      while h2 : i < n do
        if isIdByteA (s.getUTF8Byte ⟨i⟩ h2) then i := i + 1 else break
      out := out.push (String.Pos.Raw.extract s ⟨st⟩ ⟨i⟩)
    else
      let st := i
      i := i + 1
      if b >= 128 then
        while h2 : i < n do
          if (s.getUTF8Byte ⟨i⟩ h2 &&& 0xc0) == 0x80 then i := i + 1 else break
        out := out.push (String.Pos.Raw.extract s ⟨st⟩ ⟨i⟩)
      else
        out := out.push ((punctTokA b).getD (String.Pos.Raw.extract s ⟨st⟩ ⟨i⟩))
  return out
private def checkWholeModInitOrder (pM : Std.HashMap String String)
    (vM : Std.HashMap String (String × String)) (fM : Std.HashMap String String)
    (iO : Std.HashMap String Nat) (badI : Std.HashSet String) : Bool := Id.run do
  if !badI.isEmpty then return false
  if iO.isEmpty then return true
  let mut adj : Std.HashMap String (Int × Array String) := {}
  let getAdj (cur : String) (a : Std.HashMap String (Int × Array String)) :
      (Int × Array String) × Std.HashMap String (Int × Array String) :=
    match a[cur]? with
    | some v => (v, a)
    | none =>
      let res := match fM[cur]? <|> (vM[cur]?.map (·.2)) with
        | none => (-1, #[])
        | some bd => Id.run do
          let mut (mx, es, seen) : Int × Array String × Std.HashSet String := (-1, #[], {})
          let pushE (t : String) (es : Array String) (sn : Std.HashSet String) :=
            if sn.contains t then (es, sn) else (es.push t, sn.insert t)
          for tk in tokC bd do
            if let some dP := iO[tk]? then
              if Int.ofNat dP > mx then mx := Int.ofNat dP
            if fM.contains tk || vM.contains tk then
              let (e', s') := pushE tk es seen; es := e'; seen := s'
            if let some g := pM[tk]? then
              let (e', s') := pushE g es seen; es := e'; seen := s'
            if tk.endsWith "_once" then
              let ib := "_init_" ++ (tk.dropEnd 5).toString
              if fM.contains ib then
                let (e', s') := pushE ib es seen; es := e'; seen := s'
          return (mx, es)
      (res, a.insert cur res)
  let mut (nextIdx, idxM, lowM, onStk, tarStk, maxR) :
      Nat × Std.HashMap String Nat × Std.HashMap String Nat × Std.HashSet String ×
        Array String × Std.HashMap String Int := (0, {}, {}, {}, #[], {})
  for (s0, _) in iO do
    let root := "_init_" ++ s0
    if idxM.contains root then continue
    let ((_, rEs), adj0) := getAdj root adj; adj := adj0
    idxM := idxM.insert root nextIdx; lowM := lowM.insert root nextIdx; nextIdx := nextIdx + 1
    onStk := onStk.insert root; tarStk := tarStk.push root
    let mut dfs : Array (String × Array String × Nat) := #[(root, rEs, 0)]
    while !dfs.isEmpty do
      let (u, es, k) := dfs.back!
      dfs := dfs.pop
      if h : k < es.size then
        dfs := dfs.push (u, es, k + 1)
        let w := es[k]
        match idxM[w]? with
        | none =>
          let ((_, wEs), adj1) := getAdj w adj; adj := adj1
          idxM := idxM.insert w nextIdx; lowM := lowM.insert w nextIdx; nextIdx := nextIdx + 1
          onStk := onStk.insert w; tarStk := tarStk.push w
          dfs := dfs.push (w, wEs, 0)
        | some wIdx =>
          if onStk.contains w then
            let uLow := lowM[u]!; if wIdx < uLow then lowM := lowM.insert u wIdx
      else
        if !dfs.isEmpty then
          let (par, _, _) := dfs.back!
          let (uLow, pLow) := (lowM[u]!, lowM[par]!)
          if uLow < pLow then lowM := lowM.insert par uLow
        if lowM[u]! == idxM[u]! then
          let mut comp : Array String := #[]
          while !tarStk.isEmpty do
            let v := tarStk.back!; tarStk := tarStk.pop
            onStk := onStk.erase v; comp := comp.push v
            if v == u then break
          let mut mC : Int := -1
          for v in comp do
            let (dm, vEs) := adj[v]!.1 |> fun x => (x, adj[v]!.2)
            if dm > mC then mC := dm
            for w in vEs do
              if let some wm := maxR[w]? then
                if wm > mC then mC := wm
          for v in comp do maxR := maxR.insert v mC
  for (s0, pos) in iO do
    if maxR["_init_" ++ s0]?.getD (-1) >= Int.ofNat pos then return false
  return true
public def isCIdent (s : String) : Bool := Id.run do
  let bs := s.toUTF8; let n := bs.size; if n == 0 then return false
  let b0 := bs.get! 0
  if !((b0 >= 65 && b0 <= 90) || (b0 >= 97 && b0 <= 122) || b0 == 95) then return false
  for i in [1:n] do
    let b := bs.get! i
    if !((b >= 48 && b <= 57) || (b >= 65 && b <= 90) || (b >= 97 && b <= 122) || b == 95) then
      return false
  return true
private def stripStrC (ln : String) : Option String := Id.run do
  let bs := ln.toUTF8
  let n := bs.size
  let mut out : ByteArray := ByteArray.emptyWithCapacity n
  let mut i : Nat := 0
  while i < n do
    let b := bs.get! i
    if b == 0 || b == 13 then return none
    if b == 34 || b == 39 then
      let q := b
      i := i + 1
      let mut closed := false
      while i < n do
        let d := bs.get! i
        if d == 0 || d == 13 then return none
        i := i + 1
        if d == 92 then
          if i >= n then return none
          i := i + 1
        else if d == q then
          closed := true; break
      if !closed then return none
      out := out.push 34; out := out.push 34
    else
      out := out.push b
      i := i + 1
  if n > 0 && bs.get! (n - 1) == 92 then return none
  return String.fromUTF8? out
private def hasSubC (s sub : String) : Bool := (s.splitOn sub).length > 1
private def singleBalancedBrace (rhs : String) : Bool := Id.run do
  let bs := rhs.toUTF8
  let n := bs.size
  if n < 2 || bs.get! 0 != 123 || bs.get! (n - 1) != 125 then return false
  let mut d : Int := 0
  for i in [:n] do
    let b := bs.get! i
    if b == 123 then d := d + 1
    else if b == 125 then
      d := d - 1
      if d < 0 || (d == 0 && i + 1 != n) then return false
  return d == 0
private def isEmitHeader := AuditAxiomsCEmit.isEmitHeaderE
private def validValTypes : Array String :=
  #["double", "float", "uint8_t", "uint16_t", "uint32_t", "uint64_t", "size_t", "lean_object*"]
private def validParamTypes : Array String :=
  #["double", "float", "uint8_t", "uint16_t", "uint32_t", "uint64_t", "size_t", "lean_object*",
    "lean_object**", "const lean_object*", "int", "char**", "char **"]
private def validGroundTypes : Array String :=
  #["lean_ctor_object", "lean_string_object", "lean_closure_object", "lean_array_object",
    "lean_sarray_object"]
private def badCToks : Array String :=
  #["asm", "__asm", "__asm__", "__attribute__", "__attribute", "_Pragma", "__extension__"]
private def splitLinesFastA (src : String) : Array String := Id.run do
  let n := src.rawEndPos.byteIdx; let mut (out, st, i) : Array String × Nat × Nat := (#[], 0, 0)
  while h : i < n do
    if src.getUTF8Byte ⟨i⟩ h == 10 then
      out := out.push (String.Pos.Raw.extract src ⟨st⟩ ⟨i⟩); i := i + 1; st := i
    else i := i + 1
  if st < n || out.isEmpty then out := out.push (String.Pos.Raw.extract src ⟨st⟩ ⟨n⟩)
  return out
private structure LineScanA where
  (lBrace rBrace hashCnt semiCnt eqCnt lpCnt rpCnt : Nat := 0)
  (hasCmt hasBadEsc hasLit : Bool := false) (toks : Array String := #[])
private def isBadCTokA (inFn : Bool) (tk : String) : Bool :=
  badCToks.contains tk || (inFn && tk == "extern")
private def scanLineA (ln : String) (inFn wantToks : Bool) : Option LineScanA := Id.run do
  let n := ln.rawEndPos.byteIdx
  if h0 : n > 0 then
    if ln.getUTF8Byte ⟨n - 1⟩ (by show n - 1 < n; omega) == 92 then return none
  let mut (lb, rb, hc, sc, ec, lpc, rpc) : Nat × Nat × Nat × Nat × Nat × Nat × Nat :=
    (0, 0, 0, 0, 0, 0, 0)
  let mut (hasCmt, hasBad, hasLit) : Bool × Bool × Bool := (false, false, false)
  let mut ts : Array String := #[]
  let mut prev : UInt8 := 0
  let mut i := 0
  while h : i < n do
    let b := ln.getUTF8Byte ⟨i⟩ h
    if b == 0 || b == 13 then return none
    if b == 34 || b == 39 then
      hasLit := true
      i := i + 1
      let mut closed := false
      while h2 : i < n do
        let d := ln.getUTF8Byte ⟨i⟩ h2
        if d == 0 || d == 13 then return none
        i := i + 1
        if d == 92 then
          if i >= n then return none
          i := i + 1
        else if d == b then closed := true; break
      if !closed then return none
      prev := 34
      if wantToks then ts := ts.push "\"\""
    else
      if (prev == 91 && b == 91) || (prev == 93 && b == 93) || (prev == 60 && b == 37) ||
          (prev == 37 && b == 62) || (prev == 60 && b == 58) || (prev == 58 && b == 62) ||
          (prev == 37 && b == 58) || (prev == 63 && b == 63) || (prev == 47 && b == 47) then
        hasBad := true
      if (prev == 47 && b == 42) || (prev == 42 && b == 47) then hasCmt := true
      if isWsByteA b then prev := b; i := i + 1
      else if isIdByteA b then
        let st := i
        i := i + 1
        while h2 : i < n do
          if isIdByteA (ln.getUTF8Byte ⟨i⟩ h2) then i := i + 1 else break
        prev := 0
        if wantToks then
          let tk := String.Pos.Raw.extract ln ⟨st⟩ ⟨i⟩
          if (b == 97 || b == 95 || b == 101) && isBadCTokA inFn tk then hasBad := true
          ts := ts.push tk
        else if b == 97 || b == 95 || b == 101 then
          if isBadCTokA inFn (String.Pos.Raw.extract ln ⟨st⟩ ⟨i⟩) then hasBad := true
      else
        if b == 123 then lb := lb + 1
        else if b == 125 then rb := rb + 1
        else if b == 35 then hc := hc + 1
        else if b == 59 then sc := sc + 1
        else if b == 61 then ec := ec + 1
        else if b == 40 then lpc := lpc + 1
        else if b == 41 then rpc := rpc + 1
        let st := i
        i := i + 1
        if b >= 128 then
          while h2 : i < n do
            if (ln.getUTF8Byte ⟨i⟩ h2 &&& 0xc0) == 0x80 then i := i + 1 else break
          prev := 0
          if wantToks then ts := ts.push (String.Pos.Raw.extract ln ⟨st⟩ ⟨i⟩)
        else
          prev := b
          if wantToks then ts := ts.push ((punctTokA b).getD (String.Pos.Raw.extract ln ⟨st⟩ ⟨i⟩))
  return some { lBrace := lb, rBrace := rb, hashCnt := hc, semiCnt := sc, eqCnt := ec,
                lpCnt := lpc, rpCnt := rpc, hasCmt, hasBadEsc := hasBad, hasLit, toks := ts }
private def isValidCParam (needName : Bool) (raw : String) : Bool :=
  let seg := raw.trimAscii.toString; if seg.isEmpty then false
  else if !needName && validParamTypes.contains seg then true else
    let ws := (seg.splitOn " ").filter (!·.isEmpty)
    ws.length >= 2 && isCIdent ws.getLast! && validParamTypes.contains (" ".intercalate ws.dropLast)
private def isValidCParamList (needName : Bool) (pstr : String) : Bool :=
  let ps := pstr.trimAscii.toString; ps.isEmpty || ps == "void" ||
    (ps.splitOn ",").all (isValidCParam needName)
private def isUnboxInitResRhs (rhs : String) : Bool :=
  #["lean_unbox", "lean_unbox_usize", "lean_unbox_uint32", "lean_unbox_uint64",
    "lean_unbox_float", "lean_unbox_float32"].any (rhs == s!"{·}(lean_io_result_get_value(res));")
public def isEmitCBuiltinIdent (tk : String) : Bool :=
  tk.startsWith "v_" || tk.startsWith "_tmp_" ||
  (("if else switch case default goto return break sizeof void double float uint8_t uint16_t" ++
    " uint32_t uint64_t size_t lean_object _start _args _aargs LEAN_EXPORT static").splitOn " "
    ).contains tk || (tk.startsWith "lean_" && let r := (tk.drop 5).toString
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
public def scalarSetWidthA : String → Nat
  | "lean_ctor_set_uint8" => 1 | "lean_ctor_set_uint16" => 2
  | "lean_ctor_set_uint32" | "lean_ctor_set_float32" => 4
  | "lean_ctor_set_uint64" | "lean_ctor_set_usize" | "lean_ctor_set_float" => 8 | _ => 0
public def parseCtorAllocArgsA (rhs : Array String) : Option (Nat × Nat × Nat × Nat) :=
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
public def parseSsetOffPairA : Array String → Option (Nat × Nat)
  | #[k] => k.toNat?.map (0, ·)
  | #["sizeof", "(", "void", "*", ")", "*", n] => n.toNat?.map (·, 0)
  | #["sizeof", "(", "void", "*", ")", "*", n, "+", k] =>
    match n.toNat?, k.toNat? with | some w, some b => some (w, b) | _, _ => none
  | _ => none
private def isClosedAuxNameA : Name → Bool
  | .str p s => s.startsWith "_closed_" || isClosedAuxNameA p
  | .num p _ => isClosedAuxNameA p | .anonymous => false
private def irTypeToSsetOpA : IR.IRType → Option String
  | .float => some "lean_ctor_set_float" | .float32 => some "lean_ctor_set_float32"
  | .uint8 => some "lean_ctor_set_uint8" | .uint16 => some "lean_ctor_set_uint16"
  | .uint32 => some "lean_ctor_set_uint32" | .uint64 => some "lean_ctor_set_uint64" | _ => none
private structure IRMutInfoA where
  (hasMut hasDel : Bool := false) (sites : Std.HashSet MutSiteA := {})
private def collectIRMutInfoA (bd : IR.FnBody) : IRMutInfoA := Id.run do
  let mut (stk, hasMut, hasDel, sites) :
      Array IR.FnBody × Bool × Bool × Std.HashSet MutSiteA := (#[bd], false, false, {})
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
      hasMut := true; if let some op := irTypeToSsetOpA ty then sites := sites.insert (.sset op w b)
      stk := stk.push k
    | .setTag _ tg k => hasMut := true; sites := sites.insert (.setTag tg); stk := stk.push k
    | .del _ k => hasDel := true; stk := stk.push k
    | .jdecl _ _ u k => stk := (stk.push k).push u
    | .case _ _ _ as => stk := as.foldl (·.push ·.body) stk
    | x => if !x.isTerminal then stk := stk.push x.body
  return ⟨hasMut, hasDel, sites⟩
private def isScalarCTyA (t : String) : Bool :=
  #["uint8_t", "uint16_t", "uint32_t", "uint64_t", "size_t", "double", "float"].contains t
private def findAssignEqIdxA (ts : Array String) : Option (Option Nat) := Id.run do
  let mut hit : Option Nat := none
  for k in [:ts.size] do
    if ts[k]! == "=" then
      let prev := if k > 0 then ts[k - 1]! else ""
      let nxt := if k + 1 < ts.size then ts[k + 1]! else ""
      if prev != "=" && prev != "!" && prev != "<" && prev != ">" && nxt != "=" then
        if hit.isSome then return none
        hit := some k
  return some hit
private def isReadOnlyPrimA : String → Bool
  | "lean_ctor_get" | "lean_ctor_get_usize" | "lean_ctor_get_uint8" | "lean_ctor_get_uint16"
  | "lean_ctor_get_uint32" | "lean_ctor_get_uint64" | "lean_ctor_get_float"
  | "lean_ctor_get_float32" | "lean_obj_tag" | "lean_is_scalar" | "lean_is_exclusive"
  | "lean_ctor_release" | "lean_array_get_size" | "lean_array_size"
  | "lean_array_fget_borrowed" | "lean_array_get_borrowed" | "lean_array_uget_borrowed" => true
  | _ => false
private def isCfTokA : String → Bool
  | "{" | "}" | "else" | "if" | "switch" | "case" | "default" | "goto" | "break"
  | "return" => true
  | _ => false
private structure CfgTrackA where
  (expectBrace sawStart : Bool := false) (openLbls : Array (String × Nat) := #[])
  (closedLbls lblHadOuterTok backGotoTgts fnParams declVars startFreed mutOrExclVars :
    Std.HashSet String := {}) (lblEntryTok : Std.HashMap String Nat := {})
  (lblMutSites : Std.HashMap String (Array (String × Option Nat × Bool)) := {})
  (lblEdges : Std.HashMap String (Array String) := {})
  (aliases : Std.HashMap String (Std.HashSet String) := {})
  (aliasExcl : Std.HashMap String (Std.HashSet Nat) := {})
  (gotoAliasExcl : Std.HashMap String (Std.HashMap String (Std.HashSet Nat)) := {})
  (mutatedToks : Std.HashSet Nat := {}) (gotoMutToks : Std.HashMap String (Std.HashSet Nat) := {})
private def unlinkAliasA (al : Std.HashMap String (Std.HashSet String)) (v : String) :
    Std.HashMap String (Std.HashSet String) :=
  match al[v]? with
  | none => al
  | some ps =>
    ps.fold (init := al.erase v) fun m p =>
      match m[p]? with
      | some s => let s' := s.erase v; if s'.isEmpty then m.erase p else m.insert p s'
      | none => m
private def linkAliasA (al0 : Std.HashMap String (Std.HashSet String)) (lhs src : String) :
    Std.HashMap String (Std.HashSet String) :=
  if lhs == src then al0
  else
    let al := unlinkAliasA al0 lhs
    let grp := (al[src]?.getD {}).insert src
    grp.fold (init := al.insert lhs grp) fun m p => m.insert p ((m[p]?.getD {}).insert lhs)
private def mergeAliasExclA (a b : Std.HashMap String (Std.HashSet Nat)) :
    Std.HashMap String (Std.HashSet Nat) :=
  if a.isEmpty then b else if b.isEmpty then a
  else b.fold (init := a) fun m k s =>
    m.insert k (s.fold (·.insert ·) (m[k]?.getD {}))
private def mergeAliasesA (a b : Std.HashMap String (Std.HashSet String)) :
    Std.HashMap String (Std.HashSet String) :=
  if a.isEmpty then b else if b.isEmpty then a
  else b.fold (init := a) fun m k s =>
    m.insert k (s.fold (·.insert ·) (m[k]?.getD {}))
private def markExclAliasesA (cfg : CfgTrackA) (obj : String) (tk : Nat) : CfgTrackA :=
  match cfg.aliases[obj]? with
  | none => { cfg with mutOrExclVars := cfg.mutOrExclVars.insert obj }
  | some ps =>
    let ae := ps.fold (init := cfg.aliasExcl) fun m a =>
      if a == obj then m else m.insert a ((m[a]?.getD {}).insert tk)
    { cfg with aliasExcl := ae, mutOrExclVars := cfg.mutOrExclVars.insert obj }
private def hasLblCycleA (edges : Std.HashMap String (Array String)) : Bool := Id.run do
  if edges.isEmpty then return false
  let mut st : Std.HashMap String UInt8 := {}
  let mut stk : Array (String × Nat) := #[]
  for (u0, _) in edges do
    if u0 == "_start" || st.contains u0 then continue
    st := st.insert u0 1; stk := stk.push (u0, 0)
    while !stk.isEmpty do
      let (u, k) := stk.back!; stk := stk.pop
      let ns := edges[u]?.getD #[]
      if h : k < ns.size then
        stk := stk.push (u, k + 1)
        let w := ns[k]
        if w == "_start" then continue
        match st[w]? with
        | some 1 => return true
        | some 2 => continue
        | _ => st := st.insert w 1; stk := stk.push (w, 0)
      else st := st.insert u 2
  return false
private def markOuterMutLblsA (cfg : CfgTrackA) (v : String) (tk? : Option Nat) (isRe : Bool) :
    CfgTrackA :=
  if cfg.openLbls.isEmpty then cfg
  else
    let s := cfg.openLbls.foldl (init := cfg.lblMutSites) fun m (lb, _) =>
      m.insert lb ((m[lb]?.getD #[]).push (v, tk?, isRe))
    { cfg with lblMutSites := s }
private structure FnScanStA where
  (fnEx fnHasDel fnBadS terminated : Bool := false) (fnTok : Nat := 0)
  (freshCtors : Std.HashMap String (Nat × Nat × Nat) := {})
  (curReuse fnReset fnResetPois curKilled curFreed : Std.HashSet String := {})
  (gotoReuse : Std.HashMap String (Std.HashSet String) := {}) (curLbl : Option String := none)
  (usedReuseAtLbl : Array (String × String) := #[])
  (fnShv fnExAl fnCloses : Std.HashMap String Nat := {}) (killedToks : Std.HashSet Nat := {})
  (gotoKilled :
    Std.HashMap String (Std.HashSet String × Std.HashSet String × Std.HashSet Nat) := {})
  (fnStk : Array BlkFrameA := #[]) (fnPend : Option Nat := none)
  (lastPre : Option BlkFrameA := none)
  (pendElseMerge lastEnd : Option (Std.HashMap String (Nat × Nat × Nat) × Std.HashSet String ×
    Std.HashSet String × Std.HashSet String × Std.HashSet Nat ×
    Std.HashMap String (Std.HashSet String) × Std.HashMap String (Std.HashSet Nat) ×
    Std.HashSet Nat × Bool) := none) (exclMuts : Array MutSiteA := #[]) (cfg : CfgTrackA := {})
private def isTokActiveA (st : FnScanStA) (t : Nat) : Bool :=
  !st.killedToks.contains t && st.fnStk.any (·.tok == some t)
private def isVarExclNowA (st : FnScanStA) (v : String) : Bool :=
  !st.curKilled.contains v && !st.curFreed.contains v && (st.fnExAl[v]?.any (isTokActiveA st))
private def isVarReuseNowA (st : FnScanStA) (v : String) : Bool :=
  !st.curKilled.contains v && !st.curFreed.contains v && st.curReuse.contains v &&
    (st.fnExAl[v]?.all (!st.killedToks.contains ·))
private def killVarA (st : FnScanStA) (v : String) (killExclTok : Bool) (isFree : Bool := false) :
    FnScanStA := match st with
  | { fnEx, fnHasDel, fnBadS, freshCtors, curReuse, gotoReuse, curLbl, usedReuseAtLbl, fnShv,
      fnExAl, fnReset, fnResetPois, fnCloses, curKilled, curFreed, killedToks, gotoKilled, fnStk,
      fnPend, fnTok, terminated, pendElseMerge, lastPre, lastEnd, exclMuts, cfg } =>
    let killedToks := match fnExAl[v]? with
      | some t => if killExclTok || fnStk.any (·.tok == some t) || fnReset.contains v then
          killedToks.insert t else killedToks | none => killedToks
    let freshCtors := if freshCtors.isEmpty then freshCtors else freshCtors.erase v
    let curReuse := if curReuse.isEmpty then curReuse else curReuse.erase v
    let fnCloses := if fnCloses.isEmpty then fnCloses else fnCloses.erase v
    let curFreed := if isFree then curFreed.insert v else curFreed
    { fnEx, fnHasDel, fnBadS, freshCtors, curReuse, gotoReuse, curLbl, usedReuseAtLbl, fnShv,
      fnExAl, fnReset, fnResetPois, fnCloses, curKilled := curKilled.insert v, curFreed, killedToks,
      gotoKilled, fnStk, fnPend, fnTok, terminated, pendElseMerge, lastPre, lastEnd, exclMuts, cfg }
private def killCallArgsA (st0 : FnScanStA) (args : Array String) : FnScanStA :=
  args.foldl (init := st0) fun st t =>
    if t.startsWith "v_" || t.startsWith "_tmp_" then killVarA st t true else st
private def eraseUsedClosesA (cl : Std.HashMap String Nat) (ts : Array String) :
    Std.HashMap String Nat := if cl.isEmpty then cl else
  ts.foldl (init := cl) fun m t => if m.contains t then m.erase t else m
private def liveReuseSetA (st : FnScanStA) : Std.HashSet String :=
  st.curReuse.fold (init := {}) fun s v => if isVarReuseNowA st v then s.insert v else s
private def checkReadAliasA (st : FnScanStA) (v : String) : FnScanStA :=
  if st.cfg.aliasExcl.isEmpty then st else match st.cfg.aliasExcl[v]? with
    | none => st | some tks => { st with
        killedToks := tks.fold (·.insert ·) st.killedToks,
        fnBadS := st.fnBadS || tks.any st.cfg.mutatedToks.contains }
private def checkReadToksA (st : FnScanStA) (ts : Array String) : FnScanStA :=
  if st.cfg.aliasExcl.isEmpty then st
  else ts.foldl (init := st) fun s t => if t.startsWith "v_" then checkReadAliasA s t else s
private def recordGotoKillA (st : FnScanStA) (lbl : String) : Option FnScanStA :=
  if lbl == "_start" then some { st with
      terminated := true, fnCloses := {},
      cfg := { st.cfg with startFreed := st.curFreed.fold (·.insert ·) st.cfg.startFreed } }
  else if st.cfg.openLbls.any (·.1 == lbl) then none
  else
    let (prevV, prevF, prevT) := st.gotoKilled[lbl]?.getD ({}, {}, {})
    let (v', f', t') := (st.curKilled.fold (·.insert ·) prevV, st.curFreed.fold (·.insert ·) prevF,
      st.killedToks.fold (·.insert ·) prevT)
    let curR := liveReuseSetA st
    let r' := match st.gotoReuse[lbl]? with
      | none => curR
      | some prevR => prevR.fold (init := {}) fun s x => if curR.contains x then s.insert x else s
    let src := st.curLbl.getD "_start"; let es := st.cfg.lblEdges[src]?.getD #[]
    let es' := if es.contains lbl then es else es.push lbl
    let bg' := if st.cfg.closedLbls.contains lbl then st.cfg.backGotoTgts.insert lbl
      else st.cfg.backGotoTgts
    let gae' := st.cfg.gotoAliasExcl.insert lbl
      (mergeAliasExclA (st.cfg.gotoAliasExcl[lbl]?.getD {}) st.cfg.aliasExcl)
    let gmt' := st.cfg.gotoMutToks.insert lbl
      (st.cfg.mutatedToks.fold (·.insert ·) (st.cfg.gotoMutToks[lbl]?.getD {}))
    let cfg' := { st.cfg with backGotoTgts := bg', lblEdges := st.cfg.lblEdges.insert src es',
                              gotoAliasExcl := gae', gotoMutToks := gmt' }
    some { st with gotoKilled := st.gotoKilled.insert lbl (v', f', t'),
                   gotoReuse := st.gotoReuse.insert lbl r', terminated := true, fnCloses := {},
                   cfg := cfg' }
private def enterBlockA (st : FnScanStA) : FnScanStA :=
  let fr : BlkFrameA := ⟨st.fnPend, st.freshCtors, st.curReuse, st.curKilled, st.curFreed,
    st.killedToks, st.cfg.aliases, st.cfg.aliasExcl, st.cfg.mutatedToks, st.pendElseMerge⟩
  { st with
    fnStk := st.fnStk.push fr, fnPend := none, pendElseMerge := none, lastPre := none,
    lastEnd := none, fnCloses := {}, terminated := false,
    cfg := { st.cfg with expectBrace := false } }
private def exitBlockA (st : FnScanStA) : FnScanStA :=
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
      else (mergeAliasesA fr.savedAliases st.cfg.aliases,
        mergeAliasExclA fr.savedAliasExcl st.cfg.aliasExcl,
        st.cfg.mutatedToks.fold (·.insert ·) fr.savedMutToks)
    let (endK, endF, endKT) := if st.terminated then (fr.savedKilled, fr.savedFreed,
        fr.savedKillToks) else (st.curKilled.fold (·.insert ·) fr.savedKilled,
        st.curFreed.fold (·.insert ·) fr.savedFreed,
        st.killedToks.fold (·.insert ·) fr.savedKillToks)
    let endR : Std.HashSet String := if st.terminated then fr.savedReuse
      else fr.savedReuse.fold (init := {}) fun s v =>
        if st.curReuse.contains v && !endK.contains v && !endF.contains v then s.insert v else s
    let endFresh : Std.HashMap String (Nat × Nat × Nat) := if st.terminated then fr.savedFresh
      else if fr.savedFresh.isEmpty || st.freshCtors.isEmpty then {}
      else fr.savedFresh.fold (init := {}) fun m v info =>
        if !endK.contains v && !endF.contains v && st.freshCtors[v]? == some info then
          m.insert v info else m
    match fr.elseMerge with
    | some (ifFresh, ifR, ifK, ifF, ifKT, ifAl, ifAE, ifMT, ifTerm) =>
      let (k', f', kt', term') := (ifK.fold (·.insert ·) endK, ifF.fold (·.insert ·) endF,
        ifKT.fold (·.insert ·) endKT, ifTerm && st.terminated)
      let (al', ae', mt') := if term' then (fr.savedAliases, fr.savedAliasExcl, fr.savedMutToks)
        else if ifTerm then (endAl, endAE, endMT) else if st.terminated then (ifAl, ifAE, ifMT)
        else (mergeAliasesA ifAl endAl, mergeAliasExclA ifAE endAE, endMT.fold (·.insert ·) ifMT)
      let r' := if ifTerm then endR else if st.terminated then ifR else ifR.fold (init := {})
        fun s v => if endR.contains v && !k'.contains v && !f'.contains v then s.insert v else s
      let fc' : Std.HashMap String (Nat × Nat × Nat) := if ifTerm then endFresh
        else if st.terminated then ifFresh else if ifFresh.isEmpty || endFresh.isEmpty then {}
        else ifFresh.fold (init := {}) fun m v info =>
          if !k'.contains v && !f'.contains v && endFresh[v]? == some info then m.insert v info
          else m
      let cfg' := { st.cfg with openLbls := oLbls, closedLbls := cLbls, aliases := al',
                                aliasExcl := ae', mutatedToks := mt' }
      { st with
        fnStk := stk', freshCtors := fc', curReuse := r', curLbl := curLbl', curKilled := k',
        curFreed := f', killedToks := kt', fnCloses := {}, terminated := term', lastPre := none,
        lastEnd := none, cfg := cfg' }
    | none =>
      { st with
        fnStk := stk', freshCtors := endFresh, curReuse := endR, curLbl := curLbl',
        curKilled := endK, curFreed := endF, killedToks := endKT, fnCloses := {},
        terminated := st.terminated, lastPre := some fr,
        cfg := { st.cfg with openLbls := oLbls, closedLbls := cLbls, aliases := endAl,
                             aliasExcl := endAE, mutatedToks := endMT },
        lastEnd := some (endFresh, endR, endK, endF, endKT, endAl, endAE, endMT, st.terminated) }
private def stepElseA (st : FnScanStA) : FnScanStA := match st.lastPre, st.lastEnd with
  | some fr, some endInfo => { st with
      freshCtors := fr.savedFresh, curReuse := fr.savedReuse, curKilled := fr.savedKilled,
      curFreed := fr.savedFreed, killedToks := fr.savedKillToks, pendElseMerge := some endInfo,
      lastPre := none, lastEnd := none, fnCloses := {}, terminated := false,
      cfg := { st.cfg with expectBrace := true, aliases := fr.savedAliases,
                           aliasExcl := fr.savedAliasExcl, mutatedToks := fr.savedMutToks } }
  | _, _ => { st with
      pendElseMerge := none, lastPre := none, lastEnd := none, fnCloses := {},
      terminated := false, cfg := { st.cfg with expectBrace := true } }
private def isNumLitLocalA (s : String) : Bool :=
  let s := ((s.dropEndWhile fun c =>
    c == 'u' || c == 'U' || c == 'l' || c == 'L' || c == 'f' || c == 'F')).toString
  if s.isEmpty then false
  else if s.startsWith "0x" || s.startsWith "0X" then
    let h := (s.drop 2).toString
    !h.isEmpty && h.all fun c => c.isDigit || ('a' <= c && c <= 'f') || ('A' <= c && c <= 'F')
  else s.all fun c => c.isDigit || c == '.'
private def checkCtorSetMutA (st0 : FnScanStA) (ts : Array String) : FnScanStA :=
  if ts.size < 6 || !ts[0]!.startsWith "lean_ctor_set" || ts[1]! != "(" ||
      !isCIdent ts[2]! || ts[3]! != "," || ts[ts.size - 2]! != ")" || ts[ts.size - 1]! != ";" then
    { st0 with fnBadS := true }
  else
    let (op, dst) := (ts[0]!, ts[2]!)
    let isFr := !st0.curKilled.contains dst && !st0.curFreed.contains dst &&
      st0.freshCtors.contains dst
    let isExDirect := isVarExclNowA st0 dst
    let isExReuse := !isFr && !isExDirect && isVarReuseNowA st0 dst
    let isEx := isExDirect || isExReuse
    let st0 := if !isFr && isEx then
        let mToks := match st0.fnExAl[dst]? with
          | some t => st0.cfg.mutatedToks.insert t | none => st0.cfg.mutatedToks
        let cfg1 := markOuterMutLblsA st0.cfg dst st0.fnExAl[dst]? isExReuse
        { st0 with cfg := { cfg1 with mutatedToks := mToks,
                                      mutOrExclVars := cfg1.mutOrExclVars.insert dst } }
      else st0
    let st0 := if isExReuse then
        match st0.curLbl with
        | some l => { st0 with usedReuseAtLbl := st0.usedReuseAtLbl.push (l, dst) }
        | none => st0
      else st0
    if !isFr && !isEx then { st0 with fnBadS := true }
    else if op == "lean_ctor_set" then
      match ts with
      | #["lean_ctor_set", "(", _, ",", ix, ",", fv, ")", ";"] =>
        match ix.toNat? with
        | none => { st0 with fnBadS := true }
        | some iN =>
          let frInfo? := if isFr then st0.freshCtors[dst]? else none
          let st1 := if fv.startsWith "v_" || fv.startsWith "_tmp_" then killVarA st0 fv true
            else st0
          if let some (nObjs, _, _) := frInfo? then
            if iN < nObjs && fv != dst then st1 else { st1 with fnBadS := true }
          else
            if fv != dst then { st1 with exclMuts := st1.exclMuts.push (.oset iN) }
            else { st1 with fnBadS := true }
      | #["lean_ctor_set", "(", _, ",", ix, ",", "lean_box", "(", "0", ")", ")", ";"] =>
        match ix.toNat? with
        | none => { st0 with fnBadS := true }
        | some iN =>
          if isFr then
            let (nObjs, _, _) := st0.freshCtors[dst]!
            if iN < nObjs then st0 else { st0 with fnBadS := true }
          else { st0 with exclMuts := st0.exclMuts.push (.oset iN) }
      | _ => { st0 with fnBadS := true }
    else if op == "lean_ctor_set_tag" then
      match ts with
      | #["lean_ctor_set_tag", "(", _, ",", tg, ")", ";"] =>
        match tg.toNat? with
        | some tgN =>
          if tgN >= 244 then { st0 with fnBadS := true }
          else if isFr then st0
          else { st0 with exclMuts := st0.exclMuts.push (.setTag tgN) }
        | none => { st0 with fnBadS := true }
      | _ => { st0 with fnBadS := true }
    else if op == "lean_ctor_set_usize" then
      match ts with
      | #["lean_ctor_set_usize", "(", _, ",", ix, ",", _, ")", ";"] =>
        match ix.toNat? with
        | none => { st0 with fnBadS := true }
        | some iN =>
          if isFr then
            let (nObjs, nUsize, _) := st0.freshCtors[dst]!
            if nObjs <= iN && iN < nObjs + nUsize then st0 else { st0 with fnBadS := true }
          else { st0 with exclMuts := st0.exclMuts.push (.uset iN) }
      | _ => { st0 with fnBadS := true }
    else
      let w := scalarSetWidthA op
      if w == 0 || ts.size < 8 || ts[ts.size - 4]! != "," then { st0 with fnBadS := true }
      else match parseSsetOffPairA (ts.extract 4 (ts.size - 4)) with
        | none => { st0 with fnBadS := true }
        | some (wOff, bOff) =>
          if isFr then
            let (nObjs, nUsize, nSsize) := st0.freshCtors[dst]!
            if wOff == nObjs + nUsize && bOff + w <= nSsize then st0
            else { st0 with fnBadS := true }
          else { st0 with exclMuts := st0.exclMuts.push (.sset op wOff bOff) }
private def updAssignLhsA (st : FnScanStA) (lh : String) (rhs : Array String) : FnScanStA :=
  let st := checkReadToksA st rhs
  let (isBox0, isAllocCtor, isVarAssign, isAllocClos) := (rhs == #["lean_box", "(", "0", ")", ";"],
    rhs.size >= 8 && rhs[0]! == "lean_alloc_ctor", rhs.size == 2 && rhs[1]! == ";",
    rhs.size == 14 && rhs[0]! == "lean_alloc_closure")
  let st := if !isBox0 && !isAllocCtor && !isVarAssign && !isAllocClos && rhs.size >= 3 &&
      rhs[1]! == "(" && !isReadOnlyPrimA rhs[0]! then killCallArgsA st (rhs.extract 2 rhs.size)
    else st
  match st with
  | { fnEx, fnHasDel, fnBadS, freshCtors, curReuse, gotoReuse, curLbl, usedReuseAtLbl, fnShv,
      fnExAl, fnReset, fnResetPois, fnCloses, curKilled, curFreed, killedToks, gotoKilled, fnStk,
      fnPend, fnTok, terminated, pendElseMerge, lastPre, lastEnd, exclMuts, cfg } =>
    let fnShv := if fnShv.isEmpty then fnShv else fnShv.erase lh
    let curKilled := if curKilled.isEmpty then curKilled else curKilled.erase lh
    let curFreed := if curFreed.isEmpty then curFreed else curFreed.erase lh
    let fnCloses := if fnCloses.isEmpty then fnCloses else fnCloses.erase lh
    let cfgClr := { cfg with aliases := unlinkAliasA cfg.aliases lh,
                             aliasExcl := cfg.aliasExcl.erase lh }
    let mk (b : Bool) (fc : Std.HashMap String (Nat × Nat × Nat)) (cr fr fp : Std.HashSet String)
        (ea cl : Std.HashMap String Nat) (sh : Std.HashMap String Nat) (cg : CfgTrackA) :
        FnScanStA :=
      { fnEx, fnHasDel, fnBadS := b, freshCtors := fc, curReuse := cr, gotoReuse, curLbl,
        usedReuseAtLbl, fnShv := sh, fnExAl := ea, fnReset := fr, fnResetPois := fp, fnCloses := cl,
        curKilled, curFreed, killedToks, gotoKilled, fnStk, fnPend, fnTok, terminated,
        pendElseMerge, lastPre, lastEnd, exclMuts, cfg := cg }
    let eFC := if freshCtors.isEmpty then freshCtors else freshCtors.erase lh
    let eCR := if curReuse.isEmpty then curReuse else curReuse.erase lh
    let eEA := if fnExAl.isEmpty then fnExAl else fnExAl.erase lh
    let eFR := if fnReset.isEmpty then fnReset else fnReset.erase lh
    if isAllocCtor then match parseCtorAllocArgsA rhs with
      | some (_, nO, nU, nS) =>
        mk fnBadS (freshCtors.insert lh (nO, nU, nS)) eCR eFR (fnResetPois.insert lh) eEA fnCloses
          fnShv cfgClr
      | none => mk true freshCtors curReuse fnReset fnResetPois fnExAl fnCloses fnShv cfgClr
    else if isBox0 then mk fnBadS eFC eCR fnReset fnResetPois fnExAl fnCloses fnShv cfgClr
    else match rhs with
    | #[src, ";"] =>
      let fnCloses := if fnCloses.isEmpty then fnCloses else fnCloses.erase src
      if isCIdent src && (src.startsWith "v_" || src.startsWith "_tmp_") then
        let sh := match fnShv[src]? with | some t => fnShv.insert lh t | none => fnShv
        let srcOk := !curKilled.contains src && !curFreed.contains src
        let srcExTok? := if srcOk then fnExAl[src]? else none
        let tOk := srcExTok?.any fun t => !killedToks.contains t && fnStk.any (·.tok == some t)
        let srcFrInfo? := if srcOk then freshCtors[src]? else none
        let srcRe := srcOk && curReuse.contains src && (fnExAl[src]?.all (!killedToks.contains ·))
        let (ea, fr, fp) := if tOk && !fnResetPois.contains lh then
            (eEA.insert lh srcExTok?.get!, fnReset.insert lh, fnResetPois)
          else (eEA, eFR, fnResetPois.insert lh)
        let fc := match srcFrInfo? with
          | some info => (freshCtors.erase src).insert lh info | none => eFC
        let cr := if tOk || srcFrInfo?.isSome || srcRe then curReuse.insert lh else eCR
        let (al', ae0) := (linkAliasA cfg.aliases lh src, cfg.aliasExcl.erase lh)
        let ae' := if tOk && lh != src then
            ae0.insert src ((ae0[src]?.getD {}).insert srcExTok?.get!)
          else match ae0[src]? with | some tks => ae0.insert lh tks | none => ae0
        mk fnBadS fc cr fr fp ea fnCloses sh { cfg with aliases := al', aliasExcl := ae' }
      else mk fnBadS eFC eCR eFR (fnResetPois.insert lh) eEA fnCloses fnShv cfgClr
    | #["lean_alloc_closure", "(", "(", "void", "*", ")", "(", fn, ")", ",", ar, ",",
        nf, ")", ";"] =>
      let cl := match ar.toNat?, nf.toNat? with
        | some _, some nfN => if isCIdent fn then fnCloses.insert lh nfN else fnCloses
        | _, _ => fnCloses
      mk fnBadS eFC eCR eFR (fnResetPois.insert lh) eEA cl fnShv cfgClr
    | _ =>
      mk fnBadS eFC eCR eFR (fnResetPois.insert lh) eEA (eraseUsedClosesA fnCloses rhs) fnShv cfgClr
private def stepFnLineA (allowMultiSemi : Bool) (ts : Array String) (st0 : FnScanStA) :
    Option (FnScanStA × Option (Option String)) := Id.run do
  if ts.isEmpty then return some (st0, none)
  -- STRICT brace rule (`[R7-P0-3]` / `[R311-P0-2]` / `[R312-P0-4]`): MUST be `"{"`!
  if st0.fnPend.isSome || st0.cfg.expectBrace || st0.pendElseMerge.isSome then
    if ts == #["{"] then return some (enterBlockA st0, none)
    else return none
  if ts == #["{"] then return some (enterBlockA st0, none)
  if ts == #["}"] then return some (exitBlockA st0, none)
  if ts == #["else"] then return some (stepElseA st0, none)
  let st0 := { st0 with lastPre := none, lastEnd := none, pendElseMerge := none }
  let hasBrace := ts.contains "{" || ts.contains "}"
  let hasEq := ts.contains "="
  let semis := ts.foldl (fun c t => if t == ";" then c + 1 else c) 0
  let decls? := if !hasEq && !hasBrace then AuditAxiomsCEmit.parsePureDeclLineE ts else none
  let isDecl := decls?.isSome
  let isAargs := hasBrace && ts.size >= 8 && ts[0]! == "lean_object" && ts[1]! == "*" &&
    ts[2]! == "_aargs" && ts[3]! == "[" && ts[4]! == "]" && ts[5]! == "=" &&
    ts[6]! == String.singleton '{'
  if !isDecl && !allowMultiSemi then
    if semis > 1 then return none
    if !isAargs && ts.size > 1 && hasBrace then return none
    if ts[0]? == some "(" then return none
  if let some decls := decls? then
    let mut dv := st0.cfg.declVars
    for (_, cv) in decls do
      if dv.contains cv then return none
      dv := dv.insert cv
    return some ({ st0 with cfg := { st0.cfg with declVars := dv } }, none)
  let mut st := st0
  let hasOnce := ts.any (fun t => t.startsWith "lean_" && t.endsWith "_once")
  let mut onceBase? : Option String := none
  if hasOnce then
    match ts with
    | #[_, "=", op, "(", "&", s1, ",", "&", sO, ",", iS, ")", ";"] =>
      if op.startsWith "lean_" && op.endsWith "_once" && isCIdent s1 &&
          sO == s1 ++ "_once" && iS == "_init_" ++ s1 then
        onceBase? := some s1
      else return none
    | _ => return none
  if !st.fnCloses.isEmpty then
    let hasCf := hasBrace || ts.any isCfTokA
    let isLbl := ts.size == 2 && ts[1]! == ":" && isCIdent ts[0]!
    if hasCf || isLbl then st := { st with fnCloses := {} }
  if (ts.size == 2 && ts[1]! == ":" && isCIdent ts[0]!) ||
      (ts.size == 3 && ts[0]! == "case" && ts[2]! == ":" && ts[1]!.toNat?.isSome) then
    let lbl := ts[0]!
    let isCaseOrDef := lbl == "case" || lbl == "default"
    if lbl == "_start" && (!st.fnStk.isEmpty || st.cfg.sawStart) then return none
    if !isCaseOrDef && lbl != "_start" &&
        (st.cfg.openLbls.any (·.1 == lbl) || st.cfg.closedLbls.contains lbl) then return none
    let (baseK, baseF, baseKT) :=
      if !st.terminated then (st.curKilled, st.curFreed, st.killedToks)
      else if isCaseOrDef then
        match st.fnStk.back? with
        | some fr => (fr.savedKilled, fr.savedFreed, fr.savedKillToks)
        | none => ({}, {}, {})
      else ({}, {}, {})
    let (gkV, gkF, gkT) := if isCaseOrDef || lbl == "_start" then ({}, {}, {})
      else st.gotoKilled[lbl]?.getD ({}, {}, {})
    let k' := gkV.fold (·.insert ·) baseK
    let f' := gkF.fold (·.insert ·) baseF
    let kt' := gkT.fold (·.insert ·) baseKT
    let r' := if isCaseOrDef || lbl == "_start" then
        if !st.terminated then st.curReuse
        else if isCaseOrDef then (st.fnStk.back?.map (·.savedReuse)).getD {} else {}
      else if st.terminated then st.gotoReuse[lbl]?.getD {}
      else match st.gotoReuse[lbl]? with
        | some gr => st.curReuse.fold (init := ({} : Std.HashSet String)) fun s x =>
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
          | some gae => if st.terminated then gae else mergeAliasExclA st.cfg.aliasExcl gae
          | none => if st.terminated then {} else st.cfg.aliasExcl
        let mt' := match st.cfg.gotoMutToks[lbl]? with
          | some gmt => if st.terminated then gmt else st.cfg.mutatedToks.fold (·.insert ·) gmt
          | none => if st.terminated then {} else st.cfg.mutatedToks
        { st.cfg with expectBrace := true, openLbls := st.cfg.openLbls.push (lbl, st.fnStk.size),
                      lblHadOuterTok := ht', lblEntryTok := st.cfg.lblEntryTok.insert lbl st.fnTok,
                      aliasExcl := ae', mutatedToks := mt' }
    return some ({ st with freshCtors := {}, curReuse := r', curLbl := curLbl', fnCloses := {},
                           curKilled := k', curFreed := f', killedToks := kt',
                           terminated := false, cfg := cfg' }, some onceBase?)
  if ts == #["break", ";"] then
    return some ({ st with fnCloses := {}, terminated := true }, some onceBase?)
  match ts with
  | #["goto", lb, ";"] =>
    let some st1 := recordGotoKillA st lb | return none
    return some (st1, some onceBase?)
  | #["return", v, ";"] =>
    let st0' := if v.startsWith "v_" then checkReadAliasA st v else st
    let st1 := if v.startsWith "v_" || v.startsWith "_tmp_" then killVarA st0' v true else st0'
    return some ({ st1 with terminated := true, fnCloses := {} }, some onceBase?)
  | #["lean_internal_panic_unreachable", "(", ")", ";"] =>
    return some ({ st with terminated := true, fnCloses := {} }, some onceBase?)
  | _ => pure ()
  if ts.contains "lean_del_object" then
    match ts with
    | #["lean_del_object", "(", v, ")", ";"] =>
      let isFrDel := st.freshCtors.contains v
      let isExDDel := !isFrDel && isVarExclNowA st v
      let isReDel := !isFrDel && !isExDDel && isVarReuseNowA st v
      let okDel := !st.curKilled.contains v && !st.curFreed.contains v &&
        (isFrDel || isExDDel || isReDel ||
          (st.fnReset.contains v && !st.fnResetPois.contains v &&
            (st.fnExAl[v]?.all (!st.killedToks.contains ·))))
      if !okDel then return some ({ st with fnBadS := true }, some onceBase?)
      let st0' := if isReDel then
          match st.curLbl with
          | some l => { st with usedReuseAtLbl := st.usedReuseAtLbl.push (l, v) }
          | none => st
        else st
      let mToks := match st0'.fnExAl[v]? with
        | some t => st0'.cfg.mutatedToks.insert t | none => st0'.cfg.mutatedToks
      let cfg1 := if isFrDel then st0'.cfg else markOuterMutLblsA st0'.cfg v st0'.fnExAl[v]? isReDel
      let mVs := cfg1.mutOrExclVars.insert v
      let st0'' := { st0' with cfg := { cfg1 with mutatedToks := mToks, mutOrExclVars := mVs } }
      let st1 := killVarA st0'' v true true
      return some ({ st1 with fnHasDel := true }, some onceBase?)
    | _ => return some ({ st with fnBadS := true }, some onceBase?)
  if ts.any (fun t => t.startsWith "lean_inc" || t.startsWith "lean_dec") then
    match ts with
    | #[op, "(", v, ")", ";"] | #[op, "(", v, ",", _, ")", ";"] =>
      let stR := checkReadAliasA st v
      if op == "lean_inc" || op == "lean_inc_ref" || op == "lean_inc_n" || op == "lean_inc_ref_n"
          then
        return some (killVarA stR v true false, some onceBase?)
      else if op == "lean_dec" || op == "lean_dec_ref" || op == "lean_dec_ref_known" then
        return some (killVarA stR v false true, some onceBase?)
    | _ => return none
  if ts.contains "lean_is_exclusive" then
    st := { st with fnEx := true }
    match ts with
    | #[lh, "=", "!", "lean_is_exclusive", "(", obj, ")", ";"] =>
      if isCIdent lh && isCIdent obj then
        let tk := st.fnTok + 1
        let k' := st.curKilled.erase lh
        let k'' := if st.curFreed.contains obj then k' else k'.erase obj
        let cfg0 := { st.cfg with
          aliases := unlinkAliasA st.cfg.aliases lh,
          aliasExcl := st.cfg.aliasExcl.erase lh }
        let cfg1 := markExclAliasesA cfg0 obj tk
        st := { st with
          fnTok := tk, fnShv := st.fnShv.insert lh tk,
          fnExAl := st.fnExAl.insert obj tk, freshCtors := st.freshCtors.erase lh,
          fnReset := st.fnReset.erase lh, fnResetPois := st.fnResetPois.insert lh,
          fnCloses := (st.fnCloses.erase lh).erase obj,
          curKilled := k'', curFreed := st.curFreed.erase lh, cfg := cfg1 }
    | #["if", "(", "lean_is_exclusive", "(", obj, ")", ")"] =>
      if isCIdent obj then
        let tk := st.fnTok + 1
        let k' := if st.curFreed.contains obj then st.curKilled else st.curKilled.erase obj
        st := { st with fnTok := tk, fnExAl := st.fnExAl.insert obj tk,
                        curKilled := k', fnPend := some tk,
                        cfg := markExclAliasesA st.cfg obj tk }
    | _ =>
      if hasEq then
        if let some (some eqIdx) := findAssignEqIdxA ts then
          if eqIdx == 1 && isCIdent ts[0]! then
            let lh := ts[0]!
            let cfg0 := { st.cfg with
              aliases := unlinkAliasA st.cfg.aliases lh,
              aliasExcl := st.cfg.aliasExcl.erase lh }
            st := { st with
              fnShv := st.fnShv.erase lh, fnExAl := st.fnExAl.erase lh,
              freshCtors := st.freshCtors.erase lh, fnReset := st.fnReset.erase lh,
              fnResetPois := st.fnResetPois.insert lh, fnCloses := st.fnCloses.erase lh,
              curKilled := st.curKilled.erase lh, cfg := cfg0 }
  else if hasEq then match ts with
    | #["if", "(", v, "=", "=", "0", ")"] =>
      if let some t := st.fnShv[v]? then st := { st with fnPend := some t }
    | _ =>
      match findAssignEqIdxA ts with
      | none => if !allowMultiSemi then return none
      | some none => pure ()
      | some (some eqIdx) =>
        if isAargs then
          let inn := ts.extract 6 ts.size
          st := checkReadToksA st inn
          st := killCallArgsA st inn
          st := { st with fnCloses := eraseUsedClosesA st.fnCloses inn }
        else
          let lhOpt : Option (String × Array String) :=
            if eqIdx == 1 && isCIdent ts[0]! then some (ts[0]!, ts.extract 2 ts.size)
            else if eqIdx == 3 && ts[0]! == "lean_object" && ts[1]! == "*" &&
                ((ts.size == 9 && ts[2]!.startsWith "v_" && ts[4]! == "_args" &&
                  ts[5]! == "[" && ts[6]!.toNat?.isSome && ts[7]! == "]" && ts[8]! == ";") ||
                 ts[2]!.startsWith "_tmp_") then
              some (ts[2]!, ts.extract 4 ts.size)
            else if eqIdx == 2 && isScalarCTyA ts[0]! && ts[1]!.startsWith "_tmp_" then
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
                isCIdent rhs[j]! && rhs[j + 1]! == "(" && !isScalarCTyA rhs[j]! &&
                rhs[j]! != "lean_object" && rhs[j]! != "void" && rhs[j]! != "sizeof"
              if hasParenCall then return none
            st := updAssignLhsA st lh rhs
  if ts.any (·.startsWith "lean_ctor_set") then
    st := checkReadToksA st (ts.extract 3 ts.size)
    st := checkCtorSetMutA st ts
    if !st.fnCloses.isEmpty then
      st := { st with fnCloses := eraseUsedClosesA st.fnCloses (ts.extract 3 ts.size) }
  if ts.contains "lean_closure_set" then
    st := checkReadToksA st (ts.extract 3 ts.size)
    let okCl := match ts with
      | #["lean_closure_set", "(", rv, ",", ix, ",", fv, ")", ";"] =>
        match st.fnCloses[rv]?, ix.toNat? with
        | some nfN, some iN => iN < nfN && rv != fv
        | _, _ => false
      | #["lean_closure_set", "(", rv, ",", ix, ",", "lean_box", "(", lt, ")", ")", ";"] =>
        match st.fnCloses[rv]?, ix.toNat? with
        | some nfN, some iN => iN < nfN && isNumLitLocalA lt
        | _, _ => false
      | _ => false
    if !okCl then st := { st with fnBadS := true }
    else if ts.size == 8 then
      let fv := ts[6]!
      let st1 := if fv.startsWith "v_" || fv.startsWith "_tmp_" then killVarA st fv true else st
      st := { st1 with fnCloses := st1.fnCloses.erase fv }
  if !hasBrace && (ts[0]? == some "if" || ts[0]? == some "switch") &&
      !(allowMultiSemi && ts.back? == some ";") then
    st := { st with cfg := { st.cfg with expectBrace := true } }
  if hasBrace then
    for tk in ts do
      if tk == "{" then st := enterBlockA st
      else if tk == "}" then st := exitBlockA st
  return some (st, some onceBase?)
private structure InitAcc where
  st : Nat := 0
  sawBody : Bool := false
  pendP : Option String := none
  pendCall : Option String := none
  rtSawLeanInit : Bool := false
  allSawLeanInit : Bool := false
  allSawTailSelfRet : Bool := false
  rtIO : Std.HashMap String Nat := {}
  mtIO : Std.HashMap String Nat := {}
  allIO : Std.HashMap String Nat := {}
  rtC : Nat := 0
  mtC : Nat := 0
  allC : Nat := 0
  rtCalls : Array String := #[]
  mtCalls : Array String := #[]
  allCalls : Array String := #[]
  rtVals : Array String := #[]
  mtVals : Array String := #[]
  allVals : Array String := #[]
  rtPairs : Array (String × Option String) := #[]
  mtPairs : Array (String × Option String) := #[]
  allPairs : Array (String × Option String) := #[]
  objVals : Std.HashSet String := {}
  scVals : Std.HashSet String := {}
  pers : Std.HashSet String := {}
  rtImps : Array String := #[]
  mtImps : Array String := #[]
  allImps : Array String := #[]
  badI : Std.HashSet String := {}
private def addPhasePair (mode : Nat) (fn : String) (val? : Option String) (a : InitAcc) :
    InitAcc :=
  if mode == 2 then { a with rtPairs := a.rtPairs.push (fn, val?) }
  else if mode == 3 then { a with mtPairs := a.mtPairs.push (fn, val?) }
  else { a with allPairs := a.allPairs.push (fn, val?) }
private def addPhaseVal (mode : Nat) (s : String) (a : InitAcc) : InitAcc :=
  if mode == 2 then
    { a with rtVals := if a.rtVals.contains s then a.rtVals else a.rtVals.push s }
  else if mode == 3 then
    { a with mtVals := if a.mtVals.contains s then a.mtVals else a.mtVals.push s }
  else { a with allVals := if a.allVals.contains s then a.allVals else a.allVals.push s }
private def stepInitBody (mode : Nat) (fnName ln : String) (a : InitAcc) : Option InitAcc := do
  if ln.startsWith "lean_mark_persistent(" && ln.endsWith ");" then
    let sym := ((ln.drop 21).dropEnd 2).toString
    if isCIdent sym && a.pendP == some sym then
      return { a with pers := a.pers.insert sym, pendP := none }
    else none
  let a := { a with pendP := none }
  if ln == "return lean_io_result_mk_ok(lean_box(0));" then
    return { a with st := 99 }
  else if mode == 6 && !a.sawBody && ln == s!"return {fnName}(builtin);" then
    return { a with allSawTailSelfRet := true, st := 99 }
  else if ln.startsWith "res = " && ln.endsWith "(builtin);" then
    if a.sawBody then none
    let fn := ((ln.drop 6).dropEnd 10).toString
    let okPfx :=
      if mode == 2 || mode == 3 then fn.startsWith "runtime_initialize_"
      else fn.startsWith "initialize_" || fn.startsWith "runtime_initialize_" ||
        fn.startsWith "meta_initialize_"
    if !isCIdent fn || !okPfx then none
    let a' :=
      if mode == 2 then { a with rtImps := a.rtImps.push fn }
      else if mode == 3 then { a with mtImps := a.mtImps.push fn }
      else { a with allImps := a.allImps.push fn }
    return { a' with st := 10 }
  else if ln.startsWith "res = " && ln.endsWith "();" then
    let fn := ((ln.drop 6).dropEnd 3).toString
    if !isCIdent fn then none
    let a' :=
      if mode == 2 then
        { a with rtCalls := if a.rtCalls.contains fn then a.rtCalls else a.rtCalls.push fn }
      else if mode == 3 then
        { a with mtCalls := if a.mtCalls.contains fn then a.mtCalls else a.mtCalls.push fn }
      else
        { a with allCalls := if a.allCalls.contains fn then a.allCalls else a.allCalls.push fn }
    return { a' with pendCall := some fn, sawBody := true, st := 20 }
  else match ln.splitOn " = _init_" with
    | [s, tl] =>
      if !isCIdent s || tl != s ++ "();" then none
      if mode == 2 then
        if a.rtIO.contains s then return { a with badI := a.badI.insert s, sawBody := true }
        else return { a with rtIO := a.rtIO.insert s a.rtC, rtC := a.rtC + 1,
                             sawBody := true, pendP := some s }
      else if mode == 3 then
        if a.mtIO.contains s then return { a with badI := a.badI.insert s, sawBody := true }
        else return { a with mtIO := a.mtIO.insert s a.mtC, mtC := a.mtC + 1,
                             sawBody := true, pendP := some s }
      else
        if a.allIO.contains s then return { a with badI := a.badI.insert s, sawBody := true }
        else return { a with allIO := a.allIO.insert s a.allC, allC := a.allC + 1,
                             sawBody := true, pendP := some s }
    | _ => none
private def stepInitFnLine (mode : Nat) (fnName ln : String) (a : InitAcc) : Option InitAcc := do
  if ln.isEmpty then return a
  let gVar := if mode == 2 then "_G_runtime_initialized"
    else if mode == 3 then "_G_meta_initialized" else "_G_initialized"
  match a.st with
  | 0 =>
    if ln == "lean_object * res;" || ln == "lean_object* res;" then return { a with st := 1 }
    else none
  | 1 =>
    if ln == s!"if ({gVar}) return lean_io_result_mk_ok(lean_box(0));" then
      return { a with st := 2 }
    else none
  | 2 => if ln == s!"{gVar} = true;" then return { a with st := 3 } else none
  | 3 =>
    if mode != 3 && (ln == "lean_initialize_runtime_module();" || ln == "lean_initialize();") then
      if mode == 2 then return { a with rtSawLeanInit := true, st := 4 }
      else return { a with allSawLeanInit := true, st := 4 }
    else stepInitBody mode fnName ln { a with st := 4 }
  | 4 => stepInitBody mode fnName ln a
  | 10 =>
    if ln == "if (lean_io_result_is_error(res)) return res;" then return { a with st := 11 }
    else none
  | 11 => if ln == "lean_dec_ref(res);" then return { a with st := 4 } else none
  | 20 =>
    if ln == "if (lean_io_result_is_error(res)) return res;" then return { a with st := 21 }
    else none
  | 21 =>
    let some fn := a.pendCall | none
    if ln == "lean_dec_ref(res);" then
      return addPhasePair mode fn none { a with pendCall := none, st := 4 }
    else match ln.splitOn " = " with
      | [s, rhs] =>
        if !isCIdent s then none
        let a1 := addPhaseVal mode s a
        if rhs == "lean_io_result_get_value(res);" then
          return { a1 with objVals := a1.objVals.insert s, pendP := some s, st := 22 }
        else if isUnboxInitResRhs rhs then
          let a2 := addPhasePair mode fn (some s) { a1 with pendCall := none }
          return { a2 with scVals := a2.scVals.insert s, st := 23 }
        else none
      | _ => none
  | 22 =>
    let some fn := a.pendCall | none
    let some s := a.pendP | none
    if ln == "lean_dec_ref(res);" then
      return addPhasePair mode fn (some s) { a with pendCall := none, pendP := none, st := 4 }
    else if ln == s!"lean_mark_persistent({s});" then
      let a1 := addPhasePair mode fn (some s) { a with pendCall := none, pendP := none }
      return { a1 with pers := a1.pers.insert s, st := 23 }
    else none
  | 23 => if ln == "lean_dec_ref(res);" then return { a with st := 4 } else none
  | _ => none
private def isValidMainStmt (inMain : Bool) (ln : String) : Bool :=
  if !inMain then
    #[ "", "lean_object* in = lean_box(0);", "int i = argc;", "while (i > 1) {",
       "lean_object* n;", "i--;",
       "n = lean_alloc_ctor(1,2,0); lean_ctor_set(n, 0, lean_mk_string(argv[i])); " ++
         "lean_ctor_set(n, 1, in);",
       "in = n;", "}", "return _lean_main(in);", "return _lean_main();" ].contains ln
  else
    #[ "", "#if defined(WIN32) || defined(_WIN32)", "SetErrorMode(SEM_FAILCRITICALERRORS);",
       "SetConsoleOutputCP(CP_UTF8);", "#endif", "lean_object* res;",
       "argv = lean_setup_args(argc, argv);", "lean_io_mark_end_initialization();",
       "if (lean_io_result_is_ok(res)) {", "lean_dec_ref(res);", "lean_init_task_manager();",
       "res = lean_run_main(&run_main, argc, argv);", "}", "lean_finalize_task_manager();",
       "int ret = lean_unbox_uint32(lean_io_result_get_value(res));", "int ret = 0;",
       "return ret;", "} else {", "lean_io_result_show_error(res);", "return 1;" ].contains ln ||
    (ln.startsWith "res = " && ln.endsWith "(1 /* builtin */);" &&
      let fn := ((ln.drop 6).dropEnd 18).toString
      isCIdent fn && (fn.startsWith "runtime_initialize_" || fn.startsWith "initialize_"))
private def isLeanQbeNativeInlineLine (ln : String) : Bool :=
  ln == "extern void pthread_jit_write_protect_np(int) __attribute__((weak));" ||
  match ln.splitOn " = ({ extern " with
  | [lhs, rhs] =>
    isCIdent lhs &&
    (rhs == "void *mmap(void*, size_t, int, int, int, long);" ||
     rhs == "int mprotect(void*, size_t, int);" ||
     rhs == "void *memcpy(void*, const void*, size_t);" ||
     (rhs.startsWith "int munmap(void*, size_t); munmap((void*)" && rhs.endsWith ");" &&
       match ((rhs.drop 41).dropEnd 2).toString.splitOn ", " with
       | [a, b] => isCIdent a && isCIdent b
       | _ => false))
  | _ => false
private def parseValMeta (ty nsRhs : String) : Option (Option String × Array String) := Id.run do
  let ts := tokC nsRhs
  let n := ts.size
  let mut mfun? : Option String := none
  let mut refs : Array String := #[]
  let mut k : Nat := 0
  while k < n do
    if k + 7 < n && ts[k]! == "." && ts[k + 1]! == "m_fun" && ts[k + 2]! == "=" &&
        ts[k + 3]! == "(" && ts[k + 4]! == "void" && ts[k + 5]! == "*" && ts[k + 6]! == ")" then
      if ts[k + 7]! == "(" && k + 9 < n && ts[k + 9]! == ")" && isCIdent ts[k + 8]! then
        mfun? := some ts[k + 8]!; k := k + 10; continue
      else if isCIdent ts[k + 7]! then
        mfun? := some ts[k + 7]!; k := k + 8; continue
      else return none
    if k + 1 < n && ts[k]! == "&" && isCIdent ts[k + 1]! then
      if !refs.contains ts[k + 1]! then refs := refs.push ts[k + 1]!
      k := k + 2; continue
    if k + 4 < n && ts[k]! == "(" && ts[k + 1]! == "lean_object" && ts[k + 2]! == "*" &&
        ts[k + 3]! == ")" then
      if isCIdent ts[k + 4]! then
        if !refs.contains ts[k + 4]! then refs := refs.push ts[k + 4]!
      else if ts[k + 4]! == "(" && k + 6 < n && isCIdent ts[k + 5]! && ts[k + 6]! == ")" then
        if !refs.contains ts[k + 5]! then refs := refs.push ts[k + 5]!
    k := k + 1
  if ty == "lean_closure_object" && mfun?.isNone then return none
  return some (mfun?, refs)
private def parseModC (m : Name) (pkg? : Option String) (alInitExt : Bool) (src : String)
    (checkInit := false) (allowNativeInline := false) : ModCData := Id.run do
  let hasBannedStr := AuditAxiomsCEmit.hasBannedCompExtCStr m pkg? alInitExt src
  let rawLines := splitLinesFastA src
  let lines := if rawLines.back? == some "" then rawLines.pop else rawLines
  let mut pM : Std.HashMap String String := {}
  let mut vM : Std.HashMap String (String × String) := {}
  let mut vFun : Std.HashMap String String := {}
  let mut vRef : Std.HashMap String (Array String) := {}
  let mut fM : Std.HashMap String String := {}
  let mut fDeps : Std.HashMap String (Array String) := {}
  let mut curDeps : Std.HashSet String := {}
  let mut lDecls : Std.HashSet String := {}
  let mut statD : Std.HashSet String := {}
  let mut expD : Std.HashSet String := {}
  let mut onceD : Std.HashSet String := {}
  let mut onceUsed : Std.HashSet String := {}
  let mut onceBare : Std.HashSet String := {}
  let mut extP : Array String := #[]
  let mut iAcc : InitAcc := {}
  let mut rtFn? : Option String := none
  let mut mtFn? : Option String := none
  let mut allFn? : Option String := none
  let mut (fnSt, badMut, exclFns, delFns, mutByFn) :
      FnScanStA × Array String × Array String × Array String ×
      Std.HashMap String (Array MutSiteA) := ({}, #[], #[], #[], {})
  let mut syntaxOk : Bool := isEmitHeader lines
  if !syntaxOk then return { initOk := false }
  -- mode: 0=top, 1=fn, 2=rtInit, 3=metaInit, 4=run_main, 5=main, 6=allInit
  let mut (mode, cS, cBLns, dep, sawSetup, sawRunMain, hasMain) :
      Nat × String × Array String × Int × Bool × Bool × Bool :=
      (0, "", #[], 0, false, false, false)
  let bodyEnd := lines.size - 3
  let mut skipUntil : Nat := 0
  for idx in [15:bodyEnd] do
    if idx < skipUntil then continue
    let ln := lines[idx]!.trimAscii.toString
    if mode == 1 && !cS.startsWith "_init_" && fnSt.fnPend.isNone && !fnSt.cfg.expectBrace &&
        fnSt.pendElseMerge.isNone && ln.contains '{' then
      if let some (cnt, lh, arr, off, val?) := AuditAxiomsCEmit.matchByteArrayLEBlockE lines idx
          then
        if idx + cnt <= bodyEnd then
          for k in [:cnt] do cBLns := cBLns.push lines[idx + k]!.trimAscii.toString
          let st0 := { fnSt with lastPre := none, lastEnd := none, pendElseMerge := none,
                                 fnCloses := {} }
          let rToks := match val? with
            | some v => #["__bale_set", "(", arr, ",", off, ",", v, ")", ";"]
            | none => #[arr, "+", off, ";"]
          fnSt := updAssignLhsA st0 lh rToks; skipUntil := idx + cnt; continue
    let some ls := scanLineA ln (mode != 0) (mode == 1) | syntaxOk := false; break
    let isNatInl := allowNativeInline && mode == 1 && !cS.startsWith "_init_" &&
      isLeanQbeNativeInlineLine ln
    if !isNatInl && ls.hasBadEsc then syntaxOk := false; break
    let dB : Int := Int.ofNat ls.lBrace - Int.ofNat ls.rBrace
    if mode != 0 then
      if mode != 4 && mode != 5 then
        if ls.hashCnt > 0 || ls.hasCmt then syntaxOk := false; break
      else
        if ls.hashCnt > 0 && ln != "#if defined(WIN32) || defined(_WIN32)" && ln != "#endif"
          then syntaxOk := false; break
        if ls.hasCmt then
          let some ns := stripStrC ln | syntaxOk := false; break
          let ns2 := String.intercalate "" (ns.splitOn "/* builtin */")
          if hasSubC ns2 "/*" || hasSubC ns2 "*/" then syntaxOk := false; break
        if !isValidMainStmt (mode == 5) ln then syntaxOk := false; break
      if mode == 1 then
        cBLns := cBLns.push ln
        let ts := ls.toks
        let allowM := allowNativeInline && !cS.startsWith "_init_"
        match stepFnLineA allowM ts fnSt with
        | none => syntaxOk := false; break
        | some (fnSt', obOpt) =>
          fnSt := fnSt'
          match obOpt with
          | none =>
            for tk in ts do
              if isCIdent tk && !isEmitCBuiltinIdent tk then curDeps := curDeps.insert tk
          | some onceBase? =>
            if let some s1 := onceBase? then onceUsed := onceUsed.insert s1
            let ob := onceBase?.getD ""
            for tk in ts do
              if isCIdent tk && !isEmitCBuiltinIdent tk then
                curDeps := curDeps.insert tk
                if onceBase? != some tk && tk != "_init_" ++ ob && tk != ob ++ "_once" then
                  onceBare := onceBare.insert tk
      else if mode == 2 || mode == 3 || mode == 6 then
        if ln == "}" && dB == -1 && dep == 1 then
          if iAcc.st != 99 then syntaxOk := false; break
        else
          if dB != 0 || ls.lBrace > 0 || ls.rBrace > 0 then syntaxOk := false; break
          match stepInitFnLine mode cS ln iAcc with
          | none => syntaxOk := false; break
          | some nxt => iAcc := nxt
      dep := dep + dB
      if dep <= 0 then
        if dep < 0 then syntaxOk := false; break
        if mode == 1 then
          if fnSt.fnPend.isSome || fnSt.cfg.expectBrace || fnSt.pendElseMerge.isSome ||
              hasLblCycleA fnSt.cfg.lblEdges then syntaxOk := false; break
          let badReuse := fnSt.usedReuseAtLbl.any fun (l, v) =>
            !(fnSt.gotoReuse[l]?.any (·.contains v)) ||
            fnSt.gotoKilled[l]?.any (fun (k, f, _) => k.contains v || f.contains v)
          let badBack := fnSt.cfg.backGotoTgts.any fun lb =>
            fnSt.cfg.lblHadOuterTok.contains lb ||
            (fnSt.cfg.lblMutSites[lb]?.getD #[]).any fun (v, tk?, _) =>
              let isInnerTok := tk?.any (· > fnSt.cfg.lblEntryTok[lb]?.getD 0)
              fnSt.gotoKilled[lb]?.any fun (k, f, kt) =>
                f.contains v || (!isInnerTok && (k.contains v || tk?.any kt.contains))
          let badStartF := fnSt.cfg.startFreed.any fun v =>
            fnSt.cfg.fnParams.contains v && fnSt.cfg.mutOrExclVars.contains v
          if fnSt.fnBadS || badReuse || badBack || badStartF then badMut := badMut.push cS
          if fnSt.fnEx then exclFns := exclFns.push cS
          if fnSt.fnHasDel then delFns := delFns.push cS
          if !fnSt.exclMuts.isEmpty then mutByFn := mutByFn.insert cS fnSt.exclMuts
          fM := fM.insert cS (String.intercalate "\n" cBLns.toList)
          fDeps := fDeps.insert cS curDeps.toArray; curDeps := {}
        mode := 0
    else if ln.isEmpty then
      continue
    else if sawSetup && (ln == "#if defined(WIN32) || defined(_WIN32)" ||
        ln == "#include <windows.h>" || ln == "#endif") then
      continue
    else if ls.hashCnt > 0 || ls.hasCmt then
      syntaxOk := false; break
    else if ln.startsWith "LEAN_EXPORT const lean_object* " ||
        ln.startsWith "static const lean_object* " then
      let pLen := if ln.startsWith "LEAN_EXPORT " then 31 else 26
      let r0 := (ln.drop pLen).toString
      if !r0.endsWith ";" || ls.semiCnt != 1 || ls.lBrace > 0 ||
          ls.rBrace > 0 then syntaxOk := false; break
      let r1 := (r0.dropEnd 1).toString
      match r1.splitOn " = " with
      | [s, r] =>
        if !isCIdent s || !r.startsWith "(const lean_object*)&" then syntaxOk := false; break
        let t := (r.drop 21).toString
        if !isCIdent t || pM.contains s then syntaxOk := false; break
        pM := pM.insert s t
      | _ => syntaxOk := false; break
    else if ln.startsWith "static const " && ln.endsWith ";" then
      if ls.semiCnt != 1 then syntaxOk := false; break
      let some ns := if ls.hasLit then stripStrC ln else some ln | syntaxOk := false; break
      match ((ns.drop 13).dropEnd 1).toString.splitOn " = " with
      | lhs :: nsRs =>
        let nsRhs := String.intercalate " = " nsRs
        match lhs.splitOn " " with
        | [ty, vs] =>
          if !validGroundTypes.contains ty || !isCIdent vs || vM.contains vs ||
              !singleBalancedBrace nsRhs then syntaxOk := false; break
          let some (mf?, rfs) := parseValMeta ty nsRhs | syntaxOk := false; break
          if let some mf := mf? then vFun := vFun.insert vs mf
          if !rfs.isEmpty then vRef := vRef.insert vs rfs
          match ((ln.drop 13).dropEnd 1).toString.splitOn " = " with
          | _ :: rawRs => vM := vM.insert vs (ty, String.intercalate " = " rawRs)
          | _ => syntaxOk := false; break
        | _ => syntaxOk := false; break
      | _ => syntaxOk := false; break
    else if ln.startsWith "static lean_once_cell_t " &&
        ln.endsWith " = LEAN_ONCE_CELL_INITIALIZER;" then
      let nm := ((ln.drop 24).dropEnd 30).toString
      if !isCIdent nm || !nm.endsWith "_once" then syntaxOk := false; break
      let base := (nm.dropEnd 5).toString
      onceD := onceD.insert base
    else if ln == "static bool _G_initialized = false;" ||
        ln == "static bool _G_runtime_initialized = false;" ||
        ln == "static bool _G_meta_initialized = false;" then
      continue
    else if (ln.endsWith "){" || ln.endsWith ") {") && ls.semiCnt == 0 && dB == 1 &&
        ls.lBrace == 1 && ls.rBrace == 0 then
      if ln == "lean_object* run_main(int argc, char ** argv) {" then
        if !sawSetup || sawRunMain then syntaxOk := false; break
        mode := 4; sawRunMain := true; dep := dB
      else if ln == "int main(int argc, char ** argv) {" then
        if !sawSetup || !sawRunMain || hasMain then syntaxOk := false; break
        mode := 5; hasMain := true; dep := dB
      else if (ln.startsWith "LEAN_EXPORT " || ln.startsWith "static ") &&
          ls.lpCnt == 1 && ls.rpCnt == 1 then
        let isStatic := ln.startsWith "static "
        let s0 := ((ln.drop (if isStatic then 7 else 12)).dropEnd 1).toString.trimAscii.toString
        if !s0.endsWith ")" then syntaxOk := false; break
        match (s0.dropEnd 1).toString.splitOn "(" with
        | [hdr, pStr] =>
          match hdr.splitOn " " with
          | [ty, sym] =>
            if !validValTypes.contains ty || !isCIdent sym then syntaxOk := false; break
            if sym.startsWith "runtime_initialize_" then
              if isStatic || ty != "lean_object*" || pStr != "uint8_t builtin" || rtFn?.isSome then
                syntaxOk := false; break
              rtFn? := some sym; mode := 2; cS := sym; dep := dB
              iAcc := { iAcc with st := 0, sawBody := false, pendP := none, pendCall := none }
            else if sym.startsWith "meta_initialize_" then
              if isStatic || ty != "lean_object*" || pStr != "uint8_t builtin" || mtFn?.isSome then
                syntaxOk := false; break
              mtFn? := some sym; mode := 3; cS := sym; dep := dB
              iAcc := { iAcc with st := 0, sawBody := false, pendP := none, pendCall := none }
            else if sym.startsWith "initialize_" then
              if isStatic || ty != "lean_object*" || pStr != "uint8_t builtin" || allFn?.isSome then
                syntaxOk := false; break
              allFn? := some sym; mode := 6; cS := sym; dep := dB
              iAcc := { iAcc with st := 0, sawBody := false, pendP := none, pendCall := none }
            else
              if isStatic then
                if !sym.startsWith "_init_" || pStr != "void" then syntaxOk := false; break
              else if !isValidCParamList true pStr then syntaxOk := false; break
              if fM.contains sym then syntaxOk := false; break
              let pNames : Std.HashSet String := (pStr.splitOn ",").foldl (init := {}) fun a seg =>
                match ((seg.trimAscii.toString.splitOn " ").filter (!·.isEmpty)).getLast? with
                | some v => if v.startsWith "v_" then a.insert v else a | none => a
              mode := 1; cS := sym; cBLns := #[ln]; curDeps := {}
              fnSt := { cfg := { fnParams := pNames, declVars := pNames } }
              dep := dB
          | _ => syntaxOk := false; break
        | _ => syntaxOk := false; break
      else syntaxOk := false; break
    else if ln == "char ** lean_setup_args(int argc, char ** argv);" then
      if sawSetup then syntaxOk := false; break
      sawSetup := true
    else if ln.endsWith ";" && ls.semiCnt == 1 && ls.eqCnt == 0 &&
        ls.lBrace == 0 && ls.rBrace == 0 then
      let s0 := (ln.dropEnd 1).toString
      let (pfx, s1) :=
        if s0.startsWith "LEAN_EXPORT " then (1, (s0.drop 12).toString)
        else if s0.startsWith "extern " then (2, (s0.drop 7).toString)
        else if s0.startsWith "static " then (3, (s0.drop 7).toString)
        else (0, s0)
      let (lp, rp) := (ls.lpCnt, ls.rpCnt)
      if lp == 0 && rp == 0 then
        match s1.splitOn " " with
        | [ty, nm] =>
          if !validValTypes.contains ty || !isCIdent nm then syntaxOk := false; break
          if pfx == 1 then lDecls := lDecls.insert nm; expD := expD.insert nm
          else if pfx == 3 then lDecls := lDecls.insert nm; statD := statD.insert nm
          else extP := extP.push nm
        | _ => syntaxOk := false; break
      else if lp == 1 && rp == 1 && s1.endsWith ")" then
        match (s1.dropEnd 1).toString.splitOn "(" with
        | [hdr, pStr] =>
          match hdr.splitOn " " with
          | [ty, nm] =>
            if !isCIdent nm then syntaxOk := false; break
            if ty == "void" then
              if pfx != 0 || !(nm == "lean_initialize" ||
                  nm == "lean_initialize_runtime_module") ||
                  !(pStr.isEmpty || pStr == "void") then syntaxOk := false; break
            else
              if !validValTypes.contains ty || !isValidCParamList false pStr then
                syntaxOk := false; break
              if pfx == 1 then lDecls := lDecls.insert nm; expD := expD.insert nm
              else if pfx == 3 then lDecls := lDecls.insert nm; statD := statD.insert nm
              else extP := extP.push nm
          | _ => syntaxOk := false; break
        | _ => syntaxOk := false; break
      else syntaxOk := false; break
    else
      syntaxOk := false; break
  if dep != 0 || mode != 0 || sawSetup != hasMain || sawRunMain != hasMain then syntaxOk := false
  let rtOrd := if rtFn?.isSome then iAcc.rtIO else iAcc.allIO
  let initOk := syntaxOk && if checkInit then
    checkWholeModInitOrder pM vM fM rtOrd iAcc.badI &&
    checkWholeModInitOrder pM vM fM iAcc.mtIO iAcc.badI else true
  return { ptrMap := pM, valMap := vM, valFun := vFun, valRefs := vRef, fnMap := fM,
           fnDeps := fDeps, localDeclSyms := lDecls, staticDecls := statD, exportDecls := expD,
           onceDecls := onceD, onceUsed, onceBare, extProtos := extP,
           initOrder := rtOrd, metaInitOrder := iAcc.mtIO, allInitOrder := iAcc.allIO,
           initCalls := iAcc.rtCalls ++ iAcc.mtCalls ++ iAcc.allCalls,
           rtInitCalls := iAcc.rtCalls, mtInitCalls := iAcc.mtCalls, allInitCalls := iAcc.allCalls,
           initVals := iAcc.rtVals ++ iAcc.mtVals ++ iAcc.allVals,
           rtInitVals := iAcc.rtVals, mtInitVals := iAcc.mtVals, allInitVals := iAcc.allVals,
           rtInitPairs := iAcc.rtPairs, mtInitPairs := iAcc.mtPairs, allInitPairs := iAcc.allPairs,
           rtSawLeanInit := iAcc.rtSawLeanInit, allSawLeanInit := iAcc.allSawLeanInit,
           allSawTailSelfRet := iAcc.allSawTailSelfRet,
           objInitVals := iAcc.objVals, scalarInitVals := iAcc.scVals,
           persisted := iAcc.pers, rtInitFn := rtFn?, mtInitFn := mtFn?, allInitFn := allFn?,
           rtImpCalls := iAcc.rtImps, mtImpCalls := iAcc.mtImps, allImpCalls := iAcc.allImps,
           badMutFns := badMut, exclFns, delFns, mutByFn,
           badInit := iAcc.badI, hasBannedStr, hasMain, initOk }
public def isTrustedRepoInitMod (m : Name) : Bool :=
  let (q, f) := (`LeanQbe.T, `LeanQbe.T.Logic)
  let h p (xs : Array Name) := xs.any (p ++ · == m)
  h `Kraken #[`Attribute, `ForLean, `SyntaxAffixed, `Tactics] ||
  h (q ++ `Native) #[`Std3GuardElab, `Std3GuardC, `Std3GuardCInit, `ExecConfigElab, `Qbe3WpElab,
    `QbePhoasJitBridgeElab] ||
  h (f ++ `FrameCalc) #[`C0Stepper, `C0StepperCore, `C0StepperFcallTactics, `C0StepperTactics,
    `FastProp, `HeadCore, `Heap, `KStep, `Registry, `Repack, `Rules, `SessionTactics, `Tactic,
    `WnfAttr, `WnfTacticsCore, `Std.Addr, `Std.AddrCanon, `Std.BytesAttr, `Std.C0, `Std.List] ||
  h (f ++ `FrameCalcExt) #[`MonoPool, `SimpRecipeTactics, `StateLensSyntax, `StateLensTactics] ||
  h f #[`BvBitTactics, `C0GrindTactics, `C0StepAttr, `LimbGrindSyntax, `LimbGrindTactics,
    `Rep.FrameCalcTactics, `Rep.RepSimpAttr] ||
  h (q ++ `Examples.Flint.Proofs) #[`CaHeap, `CaTailKit, `FrameCalcKit, `QqbarHeap,
    `QqbarRootsHeap] || h `BvDecideQbe #[`AriscaRunExec, `BvSolveRunExec, `CecFFI, `FFI, `Prover] ||
  h q #[`IselStepAttr, `StepSimpAttr, `Bootstrap0.Codec0Kit, `FastInterp.AttestBridge,
    `Frontend.C0.Elab, `Frontend.C0.Cpp.RodataElab, `Examples.Cpc.Rare.Tactics,
    `Examples.Kissat.Proofs.Lib.ArrSetAutoSyntax, `Examples.Kissat.Proofs.Lib.ArrSetAutoTactics,
    `Examples.Kissat.Proofs.Lib.ArrSetSimpAttr, `Examples.Kissat.Proofs.Lib.ProofPreludeSyntax,
    `Examples.NumOpt.Proofs.Tactics, `Examples.NumOpt.Src.HeaderElab,
    `Examples.Quartz.Bao1x.Arch.QuartzSimpAttr, `Examples.Quartz.Elab.QuartzTermSyntax] ||
  #[`LeanQbe.Bedrock2.Notation, `LeanQbeAttest, `BvDecideQbePlugin,
    `LeanQbeTest.T.FrameCalc.LetStepper, `Bao1xNetlist.JitCecCore, `Bao1xBioNetlist.BioModuleCec,
    `Examples.NativeCec.FastBvMiter, `SundanceTactic.Derive, `SundanceTactic.Preprocess,
    `SundanceTactic.Solve, `SundanceTactic.Tactic].contains m
public def isValidModPkg (m : Name) (p? : Option String) : Bool := p?.all fun p =>
  let r := m.getRoot
  (p == "LeanQbe" && #[`LeanQbe, `Kraken, `LeanQbeAmd64, `LeanQbeArm64, `LeanQbeCore,
    `LeanQbeBootstrap0, `LeanQbeBedrock2, `LeanQbeClaimsCore, `LeanQbeClaimsX64,
    `LeanQbeClaimsArm64, `KrakenAArch64, `KrakenRISCV, `LeanQbeXed, `Claims, `Att2Intel,
    `Bedrock2C].contains r) || (p == "tier1" && #[`Tier1, `Bao1xNetlist, `Bao1xBioNetlist,
    `Bao1xOssBusNetlist, `TinySilicon, `SundanceTactic, `Examples].contains r) ||
  (p == "leanqbe_attest" && m == `LeanQbeAttest) ||
  (p == "leanqbe_native" && m == `LeanQbeNative) ||
  (p == "bv_decide_qbe" && #[`BvDecideQbe, `BvDecideQbePlugin].contains r) || (p == "wordloop" &&
    #[`WordLoop, `WordLoopExec, `WordLoopAxioms, `WordLoopCollatz, `WordLoopMemBase, `WordLoopMem,
      `WordLoopMemDemo].contains r)
public def findModCPathA (sp : SearchPath) (m : Name) : IO (Option System.FilePath) := do
  let some o ← sp.findWithExt "olean" m | return none
  let s := o.toString; let c1 := System.FilePath.mk ((s.dropEnd 6).toString ++ ".c")
  if ← c1.pathExists then return some c1
  let ps := s.splitOn "/lib/lean/"
  if ps.length >= 2 then
    let c2 := System.FilePath.mk (String.intercalate "/lib/lean/" ps.dropLast ++ "/ir/" ++
      (ps.getLast!.dropEnd 6).toString ++ ".c")
    if ← c2.pathExists then return some c2
  return none
public def loadModC (m : Name) (allowNativeInline := false)
    (pkg? : Option String := none) : IO (Option ModCData) := do
  let sp ← Lean.searchPathRef.get; let key := (sp, m, allowNativeInline)
  if let some hit ← modCCacheMu.atomically (return (← get)[key]?) then return hit
  let res : Option ModCData ← match ← findModCPathA sp m with
    | some p =>
      let alInitExt := isTrustedRepoInitMod m && pkg?.any fun q =>
        #["LeanQbe", "tier1", "bv_decide_qbe", "leanqbe_attest"].contains q
      some <$> (parseModC m pkg? alInitExt · true allowNativeInline) <$> IO.FS.readFile p
    | none => pure none
  modCCacheMu.atomically (modify fun mp =>
    (if mp.size >= 1024 then {} else mp).insert (sp, m, allowNativeInline) res)
  return res
public def stripConstCast (dC cC : ModCData) (ts : Array String) : Array String := Id.run do
  let n := ts.size
  let mut (out, i) : Array String × Nat := (#[], 0)
  while i < n do
    if i + 8 < n && ts[i]! == "(" && ts[i + 1]! == "(" && ts[i + 2]! == "lean_object" &&
        ts[i + 3]! == "*" && ts[i + 4]! == ")" && ts[i + 5]! == "(" &&
        ts[i + 7]! == ")" && ts[i + 8]! == ")" &&
        (dC.ptrMap.contains ts[i + 6]! || cC.ptrMap.contains ts[i + 6]!) then
      out := out.push ts[i + 6]!
      i := i + 9
    else
      out := out.push ts[i]!
      i := i + 1
  return out
public partial def irFapRefs : IR.FnBody → Array Name → Array Name
  | .vdecl _ _ (.fap f _) k, a | .vdecl _ _ (.pap f _) k, a => irFapRefs k (a.push f)
  | .vdecl _ _ _ k, a => irFapRefs k a
  | .jdecl _ _ v k, a => irFapRefs k (irFapRefs v a)
  | .case _ _ _ as, a => as.foldl (fun s x => irFapRefs x.body s) a
  | b, a => if b.isTerminal then a else irFapRefs b.body a
public def parseDeclLine (ln : String) : Option (Array (String × String)) := Id.run do
  if !ln.endsWith ";" || (ln.splitOn "=").length > 1 || (ln.splitOn "(").length > 1 ||
      (ln.splitOn ":").length > 1 || ln.startsWith "goto " || ln.startsWith "return" then
    return none
  let mut out : Array (String × String) := #[]
  for seg0 in ln.splitOn ";" do
    let seg := seg0.trimAscii.toString
    if seg.isEmpty then continue
    let ws := (seg.splitOn " ").filter (!·.isEmpty)
    if ws.length < 2 then return none
    let vn := ws.getLast!
    if !vn.startsWith "v_" then return none
    out := out.push (" ".intercalate ws.dropLast, vn)
  return if out.isEmpty then none else some out
public def parseRcLine (ln : String) : Option (Bool × String × String × String) :=
  match tokC ln with
  | #[op, "(", v, ")", ";"] =>
    if !v.startsWith "v_" then none
    else if op == "lean_inc" || op == "lean_inc_ref" then some (false, op, v, "")
    else if op == "lean_dec" || op == "lean_dec_ref" then some (true, op, v, "")
    else none
  | #[op, "(", v, ",", n, ")", ";"] =>
    if !v.startsWith "v_" || n.isEmpty || !n.all Char.isDigit then none
    else if op == "lean_inc_n" || op == "lean_inc_ref_n" then some (false, op, v, n)
    else if op == "lean_dec_ref_known" then some (true, op, v, n)
    else none
  | _ => none
public def cSymOf (env : Environment) (n : Name) : String :=
  match Lean.getExportNameFor? env n with
  | some (.str .anonymous s) => s
  | _ => if n == `main then "_lean_main" else Lean.getSymbolStem env n
public def stripGroundValSym? (vs : String) : Option String :=
  if vs.endsWith "_value" then some (vs.dropEnd 6).toString
  else
    let ps := vs.splitOn "_value_aux_"
    if ps.length >= 2 then
      let idxS := ps.getLast!
      if !idxS.isEmpty && idxS.all Char.isDigit then
        let base := String.intercalate "_value_aux_" ps.dropLast
        if base.isEmpty then none else some base
      else none
    else none
public def nameAfterLastAtC (n : Name) : Option Name :=
  let rec go : Name → List (Sum String Nat) → Option Name
    | .str _ "_at_", acc =>
      some (acc.foldl (init := Name.anonymous) fun r seg =>
        match seg with | .inl s => .str r s | .inr k => .num r k)
    | .str p s, acc => go p (.inl s :: acc)
    | .num p k, acc => go p (.inr k :: acc)
    | .anonymous, _ => none
  go n []
public def irOwnerOfC (env : Environment) : Name → Name
  | n@(.str p _) | n@(.num p _) =>
    if (env.find? n).isSome then n else irOwnerOfC env p
  | n => n
public def buildModOwnedIR (env : Environment) (getModIR : Nat → Array IR.Decl) (mIdx : Nat) :
    Except String (Std.HashMap String (Name × IR.Decl) × Std.HashSet String) := Id.run do
  let mut owned : Std.HashMap String (Name × IR.Decl) := {}
  let mut extDecls : Std.HashSet String := {}
  for d in getModIR mIdx do
    let s := cSymOf env d.name
    if let some (prev, _) := owned[s]? then
      if prev != d.name then return .error s!"duplicate C symbol {s} ({prev} vs {d.name})"
    owned := owned.insert s (d.name, d)
    if let some ex := Lean.getExternNameFor env `c d.name then extDecls := extDecls.insert ex
  return .ok (owned, extDecls)
public def collectRuntimeModClosure (env : Environment) (roots : Array Name) :
    Std.HashSet Name := Id.run do
  let idxMap : Std.HashMap Name Nat := env.header.moduleNames.size.fold (init := {}) fun i _ m =>
    m.insert env.header.moduleNames[i] i
  let modData := env.header.moduleData
  let mut (vis, stk) : Std.HashSet Name × Array Name := ({}, roots)
  while !stk.isEmpty do
    let m := stk.back!; stk := stk.pop
    if vis.contains m then continue
    vis := vis.insert m
    if let some i := idxMap[m]? then
      if h : i < modData.size then
        for imp in modData[i].imports do
          if !vis.contains imp.module then
            stk := stk.push imp.module
  return vis
public def parseScalarOff? (nObjs : Nat) (ts : Array String) : Option Nat :=
  match ts with
  | #[k] => if nObjs == 0 then k.toNat? else none
  | #["sizeof", "(", "void", "*", ")", "*", n] =>
    if n.toNat? == some nObjs then some 0 else none
  | #["sizeof", "(", "void", "*", ")", "*", n, "+", k] =>
    if n.toNat? == some nObjs then k.toNat? else none
  | _ => none
public def isNumLitC (s : String) : Bool :=
  let s := ((s.dropEndWhile fun c =>
    c == 'u' || c == 'U' || c == 'l' || c == 'L' || c == 'f' || c == 'F')).toString
  if s.isEmpty then false
  else if s.startsWith "0x" || s.startsWith "0X" then
    let h := (s.drop 2).toString
    !h.isEmpty && h.all fun c => c.isDigit || ('a' <= c && c <= 'f') || ('A' <= c && c <= 'F')
  else s.all fun c => c.isDigit || c == '.'
public def parseFnParams (bd : String) : Option (Array String) :=
  let hdr := (bd.splitOn "\n").headD ""
  match hdr.splitOn "(" with
  | [_, rest] =>
    match rest.splitOn ")" with
    | inner :: _ =>
      let inner := inner.trimAscii.toString
      if inner.isEmpty || inner == "void" then some #[]
      else Id.run do
        let mut ps : Array String := #[]
        for seg0 in inner.splitOn "," do
          let ws := (seg0.trimAscii.toString.splitOn " ").filter (!·.isEmpty)
          let some nm := ws.getLast? | return none
          if !nm.startsWith "v_" then return none
          ps := ps.push nm
        return some ps
    | _ => none
  | _ => none
private def addExternIdentsFor (env : Environment) (g : Name) (acc : Std.HashSet String) :
    Std.HashSet String :=
  match Lean.getExternAttrData? env g |>.bind (Lean.getExternEntryFor · `c) with
  | some (.standard _ ex) => acc.insert ex
  | some (.inline _ pat) =>
    (tokC pat).foldl (init := acc) fun s t => if isCIdent t then s.insert t else s
  | _ => acc
private def chkInitCafGlobMutA (dC : ModCData) (bdC : String) : Bool := Id.run do
  let mut gV : Std.HashSet String := {}
  for raw in (bdC.splitOn "\n").drop 1 do
    let ln := raw.trimAscii.toString
    let some ns := stripStrC ln | return false
    let ts := stripConstCast dC {} (tokC ns)
    if ts.isEmpty then continue
    if ts.any (·.startsWith "lean_ctor_set") then
      let dstOk := ts.size >= 6 && ts[0]!.startsWith "lean_ctor_set" && ts[1]! == "(" &&
        isCIdent ts[2]! && !gV.contains ts[2]!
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
private def isBannedCompExtCSymA := AuditAxiomsCEmit.isBannedCompExtCSymE
public def checkModCStructAndDeps (env : Environment) (getModIR : Nat → Array IR.Decl)
    (mIdx : Nat) (m : Name) (dC : ModCData)
    (owned : Std.HashMap String (Name × IR.Decl)) (extDecls : Std.HashSet String)
    (inits : Array (Name × Name)) : Option String := Id.run do
  if dC.hasBannedStr then
    return some s!"forbidden compiler-ext string literal in {m}.c"
  let some md := env.header.moduleData[mIdx]? | return some s!"missing moduleData for {m}"
  let pkg? := env.getModulePackageByIdx? mIdx
  let expRt := Lean.mkModuleInitializationFunctionName m pkg? .runtime
  let expMt := Lean.mkModuleInitializationFunctionName m pkg? .comptime
  let expAll := Lean.mkModuleInitializationFunctionName m pkg? .all
  let mut (expRtImps, expMtImps, expAllImps) :
      Array String × Array String × Array String := (#[], #[], #[])
  for imp in md.imports do
    let some depIdx := env.getModuleIdx? imp.module
      | return some s!"missing import moduleIdx {imp.module} in {m}"
    let depPkg? := env.getModulePackageByIdx? depIdx
    let depRt := Lean.mkModuleInitializationFunctionName imp.module depPkg? .runtime
    let depAll := Lean.mkModuleInitializationFunctionName imp.module depPkg? .all
    if !imp.isMeta then expRtImps := expRtImps.push depRt
    else expMtImps := expMtImps.push depRt
    expAllImps := expAllImps.push depAll
  -- Exact `EmitC.lean:1013-1091` module-init & phase-segregation check (`[R7-P0-2]`, `[R7-P1-2]`).
  if md.isModule then
    let expAllWithSelf := (expAllImps.push expRt).push expMt
    if dC.rtInitFn != some expRt || dC.mtInitFn != some expMt || dC.allInitFn != some expAll then
      return some s!"missing or mismatched module init functions in {m}"
    if !dC.rtSawLeanInit || dC.allSawLeanInit || !dC.allSawTailSelfRet then
      return some s!"invalid legacy/runtime init boilerplate in {m}"
    if !dC.allInitOrder.isEmpty || !dC.allInitCalls.isEmpty || !dC.allInitVals.isEmpty ||
        !dC.allInitPairs.isEmpty then
      return some s!"unexpected CAF/@[init] inside legacy initialize_* of module {m}"
    if dC.rtImpCalls != expRtImps || dC.mtImpCalls != expMtImps ||
        dC.allImpCalls != expAllWithSelf then
      return some s!"missing or out-of-order import init calls in {m}"
  else
    if dC.allInitFn != some expAll || dC.rtInitFn.isSome || dC.mtInitFn.isSome ||
        dC.allSawTailSelfRet || !dC.allSawLeanInit then
      return some s!"invalid non-module init functions in {m}"
    if dC.allImpCalls != expAllImps then
      return some s!"missing or out-of-order non-module import init calls in {m}"
    if !dC.metaInitOrder.isEmpty || !dC.rtInitCalls.isEmpty || !dC.mtInitCalls.isEmpty ||
        !dC.rtInitVals.isEmpty || !dC.mtInitVals.isEmpty then
      return some s!"unexpected phase-split entries in non-module {m}"
  -- Strict `onceDecls` (`[R7-P0-5]`): static closed-term aux only, read via `_once` only!
  let cP := env.checked.get
  for s in dC.onceDecls do
    if !dC.staticDecls.contains s || dC.exportDecls.contains s || !dC.fnMap.contains ("_init_" ++ s)
        || !dC.onceUsed.contains s || dC.onceBare.contains s || dC.initOrder.contains s ||
        dC.metaInitOrder.contains s || dC.allInitOrder.contains s then
      return some s!"invalid/spoofed lean_once_cell_t {s} in {m}"
    match owned[s]? with
    | some (nm, .fdecl _ #[] ..) =>
      if !isClosedAuxNameA nm || (cP.find? nm).isSome then
        return some s!"non-closed-term lean_once_cell_t {nm} in {m}"
    | _ => return some s!"unowned lean_once_cell_t {s} in {m}"
  for (s, _) in dC.initOrder do
    match owned[s]? with
    | some (nm, .fdecl _ #[] rt ..) =>
      if md.isModule && Lean.isMarkedMeta env nm then
        return some s!"meta-marked runtime CAF {nm} in {m}"
      if dC.persisted.contains s != rt.isObj then
        return some s!"lean_mark_persistent mismatch for runtime CAF {nm} in {m}"
      if let some bdC := dC.fnMap["_init_" ++ s]? then
        if !chkInitCafGlobMutA dC bdC then
          return some s!"global mutation inside runtime CAF _init_{s} in {m}"
    | _ => return some s!"unowned runtime CAF {s} in {m}"
  for (s, _) in dC.metaInitOrder do
    match owned[s]? with
    | some (nm, .fdecl _ #[] rt ..) =>
      if !Lean.isMarkedMeta env nm then
        return some s!"non-meta CAF {nm} in meta_initialize of {m}"
      if dC.persisted.contains s != rt.isObj then
        return some s!"lean_mark_persistent mismatch for meta CAF {nm} in {m}"
      if let some bdC := dC.fnMap["_init_" ++ s]? then
        if !chkInitCafGlobMutA dC bdC then
          return some s!"global mutation inside meta CAF _init_{s} in {m}"
    | _ => return some s!"unowned meta CAF {s} in {m}"
  for s in dC.objInitVals do
    match owned[s]? with
    | some (nm, irD) =>
      if !irD.params.isEmpty || irD.resultType.isScalar ||
          dC.persisted.contains s != irD.resultType.isObj then
        return some s!"lean_mark_persistent mismatch for @[init] val {nm} in {m}"
    | none => return some s!"unowned @[init] obj val {s} in {m}"
  for s in dC.scalarInitVals do
    match owned[s]? with
    | some (nm, irD) =>
      if !irD.params.isEmpty || !irD.resultType.isScalar || dC.persisted.contains s then
        return some s!"scalar @[init] val type/persist mismatch for {nm} in {m}"
    | none => return some s!"unowned @[init] scalar val {s} in {m}"
  for (sym, _) in dC.fnMap do
    if sym.startsWith "_init_" then
      let s := (sym.drop 6).toString
      if !dC.onceDecls.contains s then
        let some (nm, _) := owned[s]? | return some s!"unowned _init_ fn {sym} in {m}"
        let inInit := if md.isModule && Lean.isMarkedMeta env nm then
            dC.metaInitOrder.contains s else dC.initOrder.contains s
        if !inInit then return some s!"missing module-init call for CAF {nm} in {m}"
  -- Exact phase-segregated `@[init]` `(fn, val?)` pairing (`[R7-P1-1]` + `[R7-P0-2]`).
  let mut (expRtP, expMtP, initFnSyms) :
      Std.HashSet (String × Option String) × Std.HashSet (String × Option String) ×
      Std.HashSet String := ({}, {}, {})
  for (dN, fN) in inits do
    let fnNm := if fN.isAnonymous then dN else fN
    let fnS := cSymOf env fnNm
    let val? := if fN.isAnonymous then none else some (cSymOf env dN)
    initFnSyms := initFnSyms.insert fnS
    let isMetaD := md.isModule && Lean.isMarkedMeta env dN
    if md.isModule && Lean.isMarkedMeta env fnNm != isMetaD then
      return some s!"@[init] phase mismatch between {dN} and {fnNm} in {m}"
    if isMetaD then expMtP := expMtP.insert (fnS, val?) else expRtP := expRtP.insert (fnS, val?)
  let gotRtP := if md.isModule then dC.rtInitPairs else dC.allInitPairs
  let gotMtP := dC.mtInitPairs
  for (fn, v?) in gotRtP do
    if !owned.contains fn || !expRtP.contains (fn, v?) then
      return some s!"unowned/unregistered runtime @[init] pair ({fn}, {v?}) in {m}"
    if let some sv := v? then if !owned.contains sv then
      return some s!"unowned runtime @[init] val {sv} in {m}"
  for (fn, v?) in gotMtP do
    if !owned.contains fn || !expMtP.contains (fn, v?) then
      return some s!"unowned/unregistered meta @[init] pair ({fn}, {v?}) in {m}"
    if let some sv := v? then if !owned.contains sv then
      return some s!"unowned meta @[init] val {sv} in {m}"
  for p in expRtP do
    if !gotRtP.contains p then
      return some s!"missing runtime @[init] C call/val {p.1}/{p.2} in {m}"
  for p in expMtP do
    if !gotMtP.contains p then
      return some s!"missing meta @[init] C call/val {p.1}/{p.2} in {m}"
  -- Hardened per-function C mutation, exclusivity, and `lean_del_object` IR cross-check
  -- across ALL functions in the module (`[R7-P0-3]` / `[R311-P0-2]` / `[R7-P0-4]`).
  if let some badSym := dC.badMutFns[0]? then
    return some s!"unsafe/unchecked C mutation or del_object in {badSym} ({m})"
  let mut irMutCa : Std.HashMap String IRMutInfoA := {}
  let getIrMut (sym : String) (ca : Std.HashMap String IRMutInfoA) :
      Option (Name × IRMutInfoA) × Std.HashMap String IRMutInfoA :=
    let base := if sym.startsWith "_init_" then (sym.drop 6).toString else sym
    match owned[base]? with
    | some (nm, .fdecl _ _ _ bd _) =>
      match ca[base]? with
      | some info => (some (nm, info), ca)
      | none => let info := collectIRMutInfoA bd; (some (nm, info), ca.insert base info)
    | _ => (none, ca)
  for sym in dC.exclFns do
    let (res?, ca') := getIrMut sym irMutCa; irMutCa := ca'
    match res? with
    | some (nm, info) =>
      if !info.hasMut then return some s!"unbacked C lean_is_exclusive in {nm} ({m})"
    | none => return some s!"unowned C lean_is_exclusive fn {sym} in {m}"
  for sym in dC.delFns do
    let (res?, ca') := getIrMut sym irMutCa; irMutCa := ca'
    match res? with
    | some (nm, info) =>
      if !info.hasDel then return some s!"unbacked C lean_del_object in {nm} ({m})"
    | none => return some s!"unowned C lean_del_object fn {sym} in {m}"
  for (sym, sites) in dC.mutByFn do
    let (res?, ca') := getIrMut sym irMutCa; irMutCa := ca'
    match res? with
    | some (nm, info) =>
      if !info.hasMut || sites.any (!info.sites.contains ·) then
        return some s!"unbacked/OOB C exclusive mutation in {nm} ({m})"
    | none => return some s!"unowned C mutation fn {sym} in {m}"
  let mut allowedTop : Std.HashSet String :=
    ((expRtImps ++ expMtImps ++ expAllImps).foldl (init := ({} : Std.HashSet String))
      (·.insert ·)) |>.insert expRt |>.insert expMt |>.insert expAll
  for (s, _) in owned do allowedTop := allowedTop.insert s
  for s in extDecls do allowedTop := allowedTop.insert s
  for s in initFnSyms do allowedTop := allowedTop.insert s
  for d in getModIR mIdx do
    if let .fdecl _ _ _ bd _ := d then
      for g in irFapRefs bd #[] do
        allowedTop := allowedTop.insert (cSymOf env g)
        if let some ex := Lean.getExternNameFor env `c g then allowedTop := allowedTop.insert ex
  let alInitExt := isTrustedRepoInitMod m && pkg?.any fun p =>
    #["LeanQbe", "tier1", "bv_decide_qbe", "leanqbe_attest"].contains p
  for nm in dC.extProtos do
    if isBannedCompExtCSymA m pkg? alInitExt nm then
      return some s!"forbidden compiler-ext C prototype {nm} in {m}"
    if !allowedTop.contains nm then
      return some s!"unbacked C top-level extern prototype {nm} in {m}"
  let cSym := cSymOf env
  let getIR (fn : Name) : Option IR.Decl :=
    (owned[cSym fn]?.map (·.2)) <|> IR.findEnvDecl env fn
  let getParams (fn : Name) : Option (Array IR.Param) := (getIR fn).map (·.params)
  for (sym, deps) in dC.fnDeps do
    let base := if sym.startsWith "_init_" then (sym.drop 6).toString else sym
    let some (nm, irD@(.fdecl _ _ _ bd _)) := owned[base]?
      | return some s!"unowned C fn body {sym} in {m}"
    if let some bdC := dC.fnMap[sym]? then
      if !AuditAxiomsCEmit.verifyIRFnC env cSym getParams owned.contains dC.ptrMap.contains
          dC.onceDecls.contains irD (bdC.splitOn "\n").toArray then
        return some s!"C vs IR exact EmitC mismatch in {nm} ({m})"
    let mut alS : Std.HashSet String := ({} : Std.HashSet String).insert base |>.insert sym
    for g in irFapRefs bd #[] do
      alS := addExternIdentsFor env g (alS.insert (cSym g))
    for tk in deps do
      if isBannedCompExtCSymA m pkg? alInitExt tk then
        return some s!"forbidden compiler-ext C symbol {tk} in {nm} ({m})"
      let b := if tk.startsWith "_init_" then (tk.drop 6).toString
        else if tk.endsWith "_once" then (tk.dropEnd 5).toString else tk
      if !alS.contains tk && !alS.contains b then
        return some s!"unbacked C call/symbol {tk} in {nm} ({m})"
  if let some badG := AuditAxiomsCEmit.verifyAllStaticGroundC cSym getIR getParams
      owned dC.ptrMap dC.valMap m then
    return some s!"C vs IR exact static-ground mismatch in {badG} ({m})"
  for (vs, mf) in dC.valFun do
    let some base := stripGroundValSym? vs | return some s!"invalid ground val {vs} in {m}"
    let some (nm, .fdecl _ _ _ bd _) := owned[base]?
      | return some s!"unowned ground val {vs} in {m}"
    let mut alS : Std.HashSet String := {}
    let mut (q, sn) : Array Name × Std.HashSet Name := (#[nm], {})
    while !q.isEmpty do
      let x := q.back!; q := q.pop; if sn.contains x then continue else sn := sn.insert x
      let sx := cSymOf env x; alS := alS.insert sx
      if let some (_, .fdecl _ _ _ bx _) := owned[sx]? then
        for g in irFapRefs bx #[] do
          alS := alS.insert (cSymOf env g)
          if owned.contains (cSymOf env g) && !sn.contains g then q := q.push g
    let _ := bd
    if !alS.contains mf then return some s!"unbacked ground closure fn {mf} in {vs} ({m})"
  return none
public def checkGhostModC (env : Environment) (trustedStd initMods : Std.HashSet Name)
    (c : Name) (extraEligible := false) : IO (Option String) := do
  let some mIdx := env.getModuleIdxFor? c | return none
  let some m := env.header.moduleNames[mIdx.toNat]? | return none
  if trustedStd.contains m || initMods.contains m then return none
  if Lean.isExtern env c || (Lean.Compiler.getImplementedBy? env c).isSome ||
      Lean.isMarkedMeta env c then return none
  let eligible : Bool := match env.find? c with
    | some (.defnInfo dv) => dv.safety == .safe || extraEligible
    | some (.opaqueInfo ov) => !ov.isUnsafe || extraEligible
    | _ => false
  if !eligible then return none
  let pkg? := env.getModulePackageByIdx? mIdx.toNat
  let some dC ← loadModC m (m == `LeanQbeNative && pkg? == some "leanqbe_native") pkg?
    | return some s!"missing .c for module {m} (checking {c})"
  if !dC.initOk then return some s!"invalid C init order in module {m} (checking {c})"
  let cSym (n : Name) : String := match Lean.getExportNameFor? env n with
    | some (.str .anonymous s) => s | _ => if n == `main then "_lean_main" else getSymbolStem env n
  let hasSym (s : String) : Bool := dC.ptrMap.contains s || dC.fnMap.contains s ||
    dC.fnMap.contains ("_init_" ++ s) || dC.valMap.contains (s ++ "_value")
  for nm in #[c, c ++ `_boxed, c ++ `_redArg, c ++ `_redArg ++ `_boxed] do
    if !(IR.findEnvDecl env nm matches some (.fdecl ..)) && hasSym (cSym nm) then
      return some s!"ghost C decl {nm} missing from IR.declMapExt in {m}"
  return none
public def isAllowMetaExtA (nm : Name) : Bool :=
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
public def finMetaExtsA (env : Environment) (trustedStd : Std.HashSet Name) : IO Environment := do
  let mns := env.header.moduleNames
  let clrNS := #[`Lean.Compiler.LCNF.Simp.ConstantFold.folderExt, `Lean.Compiler.CSimp.ext,
    `Lean.Compiler.LCNF.baseExt, `Lean.Compiler.LCNF.monoExt, `Lean.Compiler.LCNF.impureSigExt,
    `Lean.Compiler.LCNF.UnreachableBranches.functionSummariesExt]
  (← persistentEnvExtensionsRef.get).foldlM (init := env.setExporting false) fun acc x => do
    let nm := privateToUserName x.name; if !isAllowMetaExtA nm then return acc
    let ee := x.toEnvExtension; let s := ee.getState (asyncMode := .sync) acc
    let xes := if nm == `Lean.Compiler.LCNF.passManagerExt then s.importedEntries.map fun _ => #[]
      else if clrNS.contains nm then
        s.importedEntries.mapIdx fun i a => if mns[i]?.any trustedStd.contains then a else #[]
      else s.importedEntries
    pure <| ee.setState (asyncMode := .sync) (log := .unlogged) acc
      ⟨xes, ← x.addImportedFn xes { env := acc, opts := {} }⟩
public partial def buildStdApMaskA (env : Environment) (getModIR : Nat → Array IR.Decl)
    (trustedStd : Std.HashSet Name) (isSafeMod : Name → Bool) (stdSyms : Std.HashSet String) :
    Std.HashMap String (UInt64 × UInt64) := Id.run do
  let rec scan (pm : Std.HashMap Nat UInt64) (apM : UInt64) (cs : Array (Name × Array UInt64))
      (jm : Std.HashMap Nat (Array UInt64)) : IR.FnBody →
      UInt64 × Array (Name × Array UInt64) × Std.HashMap Nat (Array UInt64)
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
  let ap0 : Std.HashMap Name UInt64 := ({} : Std.HashMap Name UInt64).insert `Lean.Meta.whnf 2
    |>.insert `Lean.Meta.inferType 2
  let mut (apMap, mcMap, calls, conv) : Std.HashMap Name UInt64 × Std.HashMap Name UInt64 ×
      Array (Name × Array (Name × Array UInt64)) × Bool := (ap0, {}, #[], false)
  for j in [:env.header.moduleNames.size] do
    let m := env.header.moduleNames[j]!; if trustedStd.contains m && isSafeMod m then
      for d in getModIR j do if let .fdecl nm xs _ bd _ := d then
        let bPs := (Compiler.LCNF.getDeclCore? env Compiler.LCNF.baseExt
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
  let base : Std.HashMap String (UInt64 × UInt64) :=
    ({} : Std.HashMap String _).insert "lean_whnf" (2, 2) |>.insert "lean_infer_type" (2, 2)
  apMap.fold (init := base) fun acc nm m => let s := cSymOf env nm
    if m != 0 && stdSyms.contains s then acc.insert s (m, mcMap[nm]?.getD 0) else acc
public def betaAppA (v : Expr) (as : Array Expr) (i : Nat) : Expr :=
  if h : i < as.size then match v.consumeMData with
    | .lam _ _ b _ => betaAppA (b.instantiate1 as[i]) as (i + 1)
    | _ => mkAppN v (as.extract i as.size) else v
public def isSortDomA (cP : Kernel.Environment) : Nat → Expr → Bool → Bool
  | 0, _, _ => true
  | f + 1, e0, bigInd => match e0.consumeMData with
    | .forallE _ _ b _ => isSortDomA cP f b bigInd
    | .letE _ _ v b _ => isSortDomA cP f (b.instantiate1 v) bigInd | .lit _ => false
    | e => if e.isSort then true else match e.getAppFn.consumeMData with
      | .lam .. => isSortDomA cP f (betaAppA e.getAppFn.consumeMData e.getAppArgs 0) bigInd
      | .const nm ls => match cP.find? nm with
        | some (.defnInfo dv) =>
          let rec bH : Expr → Expr | .lam _ _ b _ | .mdata _ b => bH b | x => x
          if !bigInd && nm.toString.endsWith ".below" &&
              (cP.find? nm.getPrefix matches some (.inductInfo _)) &&
              (bH dv.value).getAppFn.consumeMData.isConstOf (nm.getPrefix ++ `rec) then false
          else isSortDomA cP f (betaAppA dv.value e.getAppArgs 0) bigInd
        | some (.inductInfo iv) => bigInd &&
          let rec ct : Expr → Expr | .forallE _ _ b _ | .mdata _ b => ct b | y => y
          match ct iv.type with
          | .sort l =>
            !((l.instantiateParams iv.levelParams ls).normalize matches .zero | .succ .zero)
          | _ => true
        | some (.ctorInfo _) => false | _ => true
      | _ => true
public partial def isSafeExtTyA (cP : Kernel.Environment) (seen : Std.HashSet Expr) :
    Nat → Expr → Bool → Bool
  | 0, _, _ => false
  | fuel + 1, e0, inRec =>
    let e := e0.consumeMData; if seen.contains e || e.isLit || (inRec && e.isBVar) then true
    else if inRec && e.isApp && e.getAppFn.consumeMData.isLambda then
      isSafeExtTyA cP seen fuel (betaAppA e.getAppFn.consumeMData e.getAppArgs 0) true
    else if inRec && e.isProj then isSafeExtTyA cP seen fuel e.projExpr! true
    else if inRec && e.isLambda then
      (!e.bindingBody!.hasLooseBVar 0 || !isSortDomA cP 8 e.bindingDomain! false) &&
        isSafeExtTyA cP seen fuel e.bindingBody! true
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
        else if has p1 then as.size >= 1 && isSafeExtTyA cP sn fuel as[0]! inRec
        else if has p2 then as.size >= 2 && isSafeExtTyA cP sn fuel as[0]! inRec &&
          isSafeExtTyA cP sn fuel as[1]! inRec
        else if s.endsWith ".brecOn" then match cP.find? nm.getPrefix with
          | some (.inductInfo v) => !v.isUnsafe && v.numIndices == 0 && as.size == v.numParams + 3
            && isSafeExtTyA cP sn fuel (mkAppN (mkConst nm.getPrefix) (as.extract 0 v.numParams))
              false && isS 1 as[v.numParams]! && isSafeExtTyA cP sn fuel as.back! true
          | _ => false
        else match cP.find? nm with
          | some (.defnInfo dv) =>
            dv.safety != .unsafe && isSafeExtTyA cP sn fuel (betaAppA dv.value as 0) inRec
          | some (.inductInfo iv) => !iv.isUnsafe && as.size >= iv.numParams &&
            iv.ctors.all fun cn => match cP.find? cn with
            | some (.ctorInfo cv) =>
              let rec inst (i : Nat) (t : Expr) : Option Expr :=
                if i < iv.numParams then match t.consumeMData with
                  | .forallE _ _ b _ => inst (i + 1) (b.instantiate1 as[i]!) | _ => none
                else some t
              let rec chkF (t : Expr) : Bool := match t.consumeMData with
                | .forallE _ d b _ => isSafeExtTyA cP sn fuel d false && chkF b
                | t' => t'.getAppFn.consumeMData.isConstOf nm
              (inst 0 cv.type).any chkF | _ => false
          | some (.recInfo rv) => let (m0, m1) := (rv.numParams + rv.numMotives,
              rv.numParams + rv.numMotives + rv.numMinors); let t0 := m1 + 1
            !rv.isUnsafe && rv.numIndices == 0 && as.size >= t0 && isSafeExtTyA cP sn fuel
              (mkAppN (mkConst nm.getPrefix) (as.extract 0 rv.numParams)) false &&
              (as.extract m0 m1 ++ as.extract t0 as.size).all (isSafeExtTyA cP sn fuel · true)
          | _ => false
      | _ => false
public def extKindArA : Option Name → UInt8 × Nat
  | some `Lean.EnvExtension => (1, 1) | some `Lean.PersistentEnvExtension => (2, 3)
  | some `Lean.SimplePersistentEnvExtension => (2, 2) | some `Lean.ScopedEnvExtension => (3, 3)
  | some `Lean.SimpleScopedEnvExtension => (3, 2) | _ => (0, 0)
public def isPureRetTyA (cP : Kernel.Environment) (nPs : Nat) (t0 : Expr) : UInt8 :=
  let ok (e : Expr) := isSafeExtTyA cP {} 48 e false
  let rec cod : Nat → Nat → Expr → Nat × Expr
    | k + 1, p, e => match e.consumeMData with
      | .forallE _ _ b _ => cod k (p + 1) b | e' => (p, e')
    | 0, p, e => (p, e.consumeMData)
  let isPureVal (e0 : Expr) : Bool :=
    let e := e0.consumeMData; let (fn, as) := (e.getAppFn.consumeMData.constName?, e.getAppArgs)
    if fn == some `EST.Out && as.size == 3 then
      ok as[0]! && (as[1]!.consumeMData.isConstOf ``IO.RealWorld || ok as[1]!) && ok as[2]!
    else if fn == some `EStateM.Result && as.size == 3 then ok as[0]! && ok as[1]! && ok as[2]!
    else if fn == some `EIO && as.size == 2 then ok as[0]! && ok as[1]!
    else if fn.any (#[`IO, `BaseIO].contains ·) && as.size == 1 then ok as[0]! else ok e
  let (peeled, c) := cod nPs 0 t0
  let (fn, as) := (c.getAppFn.consumeMData.constName?, c.getAppArgs)
  if fn.any (#[`Lean.Meta.MetaM, `Lean.Core.CoreM, `Lean.AttrM].contains ·) && as.size == 1 &&
      nPs >= peeled + (if fn == some `Lean.Meta.MetaM then 4 else 2) && ok as[0]! then 1
  else if isPureVal c then 2 else 0
public def isStdEnvGetA (fn : String) : Bool := fn.startsWith "l_Lean_getEnv" || fn == "l_get" ||
  (fn.splitOn "_getEnv").length > 1 || fn.startsWith "l_get___" || (("l_Lean_Core_instMonadEnv" ++
    " l_ST_Prim_Ref_get l_ST_Prim_Ref_take l_ST_Prim_Ref_swap l_getThe l_IO_Ref_get l_IO_Ref_take"
    ++ " l_IO_Ref_swap l_StateRefT_x27_get l_StateRefT_x27_modifyGet l_StateT_get" ++
    " l_StateT_modifyGet l_MonadState l_Lean_Core_State_env").splitOn " ").any (fn.startsWith ·)
public def stdModClosKA (op : String) : Option UInt8 := if (("l_Lean_modifyEnv l_Lean_MonadEnv_"
    ++ " l_Lean_modifyGetEnv l_Lean_Core_instMonadEnv").splitOn " ").any (op.startsWith ·) then
    some 5 else if op == "l_modify" || op.startsWith "l_modify___" || (("l_ST_Prim_Ref_modify" ++
      " l_IO_Ref_modify l_StateRefT_x27_modify l_StateT_modify l_MonadState").splitOn " ").any
      (op.startsWith ·) then some 4 else none
public def isPureEnvReadOpA (op : String) : Bool := (op.startsWith "lean_" && (("ctor_get" ++
    " is_exclusive is_scalar obj_tag array_get_size array_size st_ref_set st_ref_put alloc_ctor"
    ++ " alloc_closure").splitOn " ").contains (op.drop 5).toString) || (op.startsWith
    "l_Lean_Environment_" && (("find_x3f contains getModuleIdxFor_x3f header isProjectionFn" ++
      " mainModule imports allImportedModuleNames isModule").splitOn " ").any
      ((op.drop 19).toString.startsWith ·)) || (op.startsWith "l_Lean_" &&
    (op.splitOn "_getState").length > 1) || (("l_Lean_getStructureInfo_x3f" ++
    " l_Lean_instantiateMVarsCore l_Lean_getReducibilityStatusCore" ++
    " l___private_Lean_Environment_0__Lean_EnvExtension_getState").splitOn " ").any
    (op.startsWith ·)
public def envExtKindA (env : Environment) (nm : Name) : UInt8 := if !Lean.isMarkedMeta env nm then
  0 else let cP := env.checked.get; (cP.find? nm).elim 0 fun ci => let t := ci.type.consumeMData
    let ((kd, ar), as) := (extKindArA t.getAppFn.consumeMData.constName?, t.getAppArgs)
    if kd > 0 && as.size == ar && as.all (isSafeExtTyA cP {} 48 · false) then kd else 0
public def normMetaTyA (t : IR.IRType) : IR.IRType := if t == .tobject then .object else t
public partial def normMetaBodyA (getD : Name → Option IR.Decl) (isAux : Name → Bool) :
    IR.FnBody → IR.FnBody
  | .vdecl v t (.fap f #[]) (.inc v' 1 _ p k) => let k' := normMetaBodyA getD isAux k
    let pap? := if v == v' && isAux f then match getD f with
      | some (.fdecl _ #[] _ (.vdecl y _ (.pap g #[]) (.ret (.var y'))) _) =>
        if y == y' then some g else none | _ => none else none
    pap?.elim (.vdecl v (normMetaTyA t) (.fap f #[]) (.inc v' 1 false p k')) fun g =>
      .vdecl v (normMetaTyA t) (.pap g #[]) k'
  | .vdecl v1 t1 (.unbox y1) (.vdecl v2 t2 (.unbox y2) k) =>
    if y1 == y2 && normMetaTyA t1 == normMetaTyA t2 && v1 != y1 then normMetaBodyA getD isAux
      (.vdecl v1 t1 (.unbox y1) (k.mapVars fun z => if z == v2 then v1 else z))
    else .vdecl v1 (normMetaTyA t1) (.unbox y1)
      (normMetaBodyA getD isAux (.vdecl v2 t2 (.unbox y2) k))
  | .vdecl v t e k => .vdecl v (normMetaTyA t) e (normMetaBodyA getD isAux k)
  | .inc v n _ p k => .inc v n false p (normMetaBodyA getD isAux k)
  | .dec v n _ p k => .dec v n false p (normMetaBodyA getD isAux k)
  | .jdecl j ps u k => .jdecl j (ps.map fun p => { p with ty := normMetaTyA p.ty })
      (normMetaBodyA getD isAux u) (normMetaBodyA getD isAux k)
  | .case n v t as =>
    .case n v (normMetaTyA t) (as.map fun a => a.setBody (normMetaBodyA getD isAux a.body))
  | b => if b.isTerminal then b else b.setBody (normMetaBodyA getD isAux b.body)
public def isExactAllowLeanModA (m : Name) : Bool :=
  (("Attributes ScopedEnvExtension Environment MonadEnv ResolveName ReservedNameAction CoreM Log"
    ++ " Elab.InfoTree.Main Meta.Basic Meta.WHNF Meta.InferType Util.Recognizers Structure" ++
    " ReducibilityAttrs ProjFns").splitOn " ").any (m.toString == "Lean." ++ ·)
public def isSafeAttrStdModA (m : Name) : Bool := let s := m.toString
  if m.getRoot == `Init then
    ("Prelude Core GetElem Classical Coe SizeOf WF Meta Meta.Defs".splitOn " ").any (s == "Init."
      ++ ·) || #["Data.", "Control.", "Grind."].any (s.startsWith <| "Init." ++ ·)
  else if m.getRoot == `Std then
    m == `Std || #["Data.", "Classes.", "Internal.List."].any (s.startsWith <| "Std." ++ ·)
  else m.getRoot == `Lean && (isExactAllowLeanModA m || #["Name", "Persistent", "Json"].any
    (s.startsWith <| "Lean.Data." ++ ·) || (("Data.Options Data.Format Data.Position Data.LBool" ++
      " Data.KVMap Data.Trie Data.HashMap Expr Data.HashSet Data.RBMap Data.RBTree Data.SMap" ++
      " Data.OpenDecl Level Syntax Message Exception Declaration LocalContext MetavarContext" ++
      " Modifiers PrivateName").splitOn " ").any (s == "Lean." ++ ·))
public def isSafeAttrLeanPrimA (op : String) : Bool := op.startsWith "lean_" &&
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
public def isExplicitSafeLeanDeclA (mj uOwn : Name) : Bool :=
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
public def isSafeLeanZeroArgA (uOwn : Name) : Bool := let s := uOwn.toString
  s.startsWith "Lean." && (("Options.empty instInhabitedExpr unknownIdentifierMessageTag" ++
    " NameSet.empty NameMap.empty Level.zero MessageData.nil Syntax.missing SourceInfo.none" ++
    " PersistentHashMap.mkEmptyEntriesArray").splitOn " ").contains (s.drop 5).toString
public def isBadAttrStdTypeConstA (d : Name) : Bool :=
  #[`IO, `BaseIO, `Task, `ShareCommon, `Lake].contains d.getRoot || d == `System.FilePath ||
  d == `Lean.Dynlib || (("Std.Internal.UV. Std.Net. Std.Sync. Std.Http. Std.Async. Std.Time." ++
    " Lean.Compiler. Lean.Server. Lean.Widget. Lean.Elab.Frontend Lean.Elab.Command").splitOn
    " ").any (d.toString.startsWith ·)
public def isSafeAttrStdGlobA (g : String) : Bool := g.startsWith "l_Lean_" &&
  (("Options_empty instInhabitedExpr unknownIdentifierMessageTag NameSet_empty" ++
    " ShareCommon_objectFactory Level_zero").splitOn " ").contains (g.drop 7).toString
public def isAttrLocalOrKw (tk : String) : Bool := tk.startsWith "v_" || tk.startsWith "_tmp_" ||
  (("if else switch case default goto return break sizeof void double float uint8_t uint16_t" ++
    " uint32_t uint64_t size_t lean_object _start _args").splitOn " ").contains tk
public def splitCallArgsA (ts : Array String) : Option (Array (Array String)) := Id.run do
  if ts.size < 6 || ts[1]? != some "=" || ts[3]? != some "(" || ts[ts.size - 2]? != some ")" ||
      ts[ts.size - 1]? != some ";" then return none
  let mut (d, cur, out) : Nat × Array String × Array (Array String) := (0, #[], #[])
  for k in [4 : ts.size - 2] do
    let tk := ts[k]!; if tk == "(" then d := d + 1; cur := cur.push tk
    else if tk == ")" then if d == 0 then return none else d := d - 1; cur := cur.push tk
    else if tk == "," && d == 0 then out := out.push cur; cur := #[] else cur := cur.push tk
  return if d != 0 then none else some (if !cur.isEmpty || !out.isEmpty then out.push cur else out)
public def nthCallArgA (ts : Array String) (idx : Nat) : Option String := (splitCallArgsA ts).bind
  fun args => args[idx]?.bind fun a => if a.size == 1 && isCIdent a[0]! then some a[0]! else none
public def gatedEnvExtOpInfoA (s : String) : Option (Nat × UInt8) :=
  let mP (p : String) (xs : Array (String × Nat × UInt8)) :=
    xs.findSome? fun (k, v) => if p ++ k == s then some v else none
  let mk p := mP ("l_Lean_" ++ p)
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
public partial def hasBadEnvExtDeclA (cP : Kernel.Environment) (nm : Name) : Bool :=
  let p0 := Expr.sort .zero; let skip (fn : Name) := let s := fn.toString
    (s.startsWith "Lean." && (("KeyedDeclsAttribute AttributeImpl Environment Meta.SimpExtension" ++
      " Meta.Simp.SimprocExtension Meta.Sym.Simp.SymSimpExtension Core.State Meta.State Expr" ++
      " Core.Context Meta.Context Syntax MessageData Name NameSet").splitOn " "
      ).contains (s.drop 5).toString) || (("Nat Int Bool Char String ByteArray Unit PUnit Empty" ++
      " UInt8 UInt16 UInt32 UInt64 USize Float Float32 BitVec Fin").splitOn " ").contains s
  let rec codT (e : Expr) : Expr := match e.consumeMData with | .forallE _ _ b _ => codT b | e => e
  let rec hT (e : Expr) : Bool := match e.consumeMData with
    | .sort l => !l.isZero | .app f x | .lam _ f x _ | .forallE _ f x _ => hT f || hT x | _ => false
  let rec go (f : Nat) (e0 : Expr) : StateM (Std.HashSet Expr) Bool := let e := e0.consumeMData; do
    if (← get).contains e then return false else if f == 0 then return true
    modify (·.insert e); let f' := f - 1; match e with
    | .forallE _ d b _ | .lam _ d b _ => go f' d <||> go f' (b.instantiate1 p0)
    | .letE _ t v b _ => go f' t <||> go f' v <||> go f' (b.instantiate1 v) | .proj _ _ b => go f' b
    | _ =>
      let (fn, as) := (e.getAppFn.consumeMData, e.getAppArgs)
      if e.isApp && fn.isLambda then return ← go f' (betaAppA fn as 0)
      let fn? := fn.constName?; let (kd, ar) := extKindArA fn?
      if kd > 0 then return !(as.size == ar && as.all (isSafeExtTyA cP {} 48 · false))
      if e.isApp && fn?.isNone then if ← go f' fn then return true
      for a in as do if ← go f' a then return true
      if fn?.any skip then return false
      match fn?.bind cP.find? with
      | some (.defnInfo dv) => if isSortDomA cP 8 dv.type true || hT (codT dv.type) then
          go f' (betaAppA dv.value as 0) else pure false
      | some (.inductInfo i) => if as.size < i.numParams || codT i.type == p0 then pure false else
        i.ctors.anyM fun cn => match cP.find? cn with
        | some (.ctorInfo cv) =>
          let rec inst (k : Nat) (t : Expr) := if k < i.numParams then match t.consumeMData with
            | .forallE _ _ b _ => inst (k + 1) (b.instantiate1 as[k]!) | _ => none else some t
          let rec chkF (t : Expr) : StateM (Std.HashSet Expr) Bool := match t.consumeMData with
            | .forallE _ d b _ => go f' d <||> chkF (b.instantiate1 p0) | _ => pure false
          (inst 0 cv.type).elim (pure false) chkF
        | _ => pure false
      | _ => pure false
  (cP.find? nm).any fun ci => (go 64 ci.type).run' {}
end AuditAxiomsC
