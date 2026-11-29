module

public import LeanQbe.T.Logic.FrameCalc.Std.Addr
public meta import LeanQbe.T.Logic.FrameCalc.Std.Addr
public import LeanQbe.T.Logic.FrameCalc.Std.List
public meta import LeanQbe.T.Logic.FrameCalc.Std.List
public import Kraken.SeparationMem
public import LeanQbe.T.Logic.Mem
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.OpsLemmas

/-!
# `framecalc` standard module: `Bytes`

* `norm` alias `Eq (bs.At a)` ↦ `bytes a bs`, so addresses are atom arguments the E-graph sees;
  repack restores the user's spelling.
* `frameproc` `bytesSlice` on `bytes`: carves the slice a target asks for, reading the length
  from the target or from a coupled pending goal `?bs.length = n`.
* Every slice lemma carries `bs.length ≤ 2 ^ 64` (`List.At` wraps modulo `2 ^ 64`).
-/

set_option autoImplicit false

@[expose] public section

/-- Simp set for record-to-bytes slice and update rewrites in `FC.Bytes.bytesSlice`. -/
register_simp_attr fc_bytes

namespace LeanQbe.T.FC

open Std Std.ExtHashMap LeanQbe.T

/-! Lengths as Grind homomorphism rules (scoped to `LeanQbe.T.FC`): the session solver translates
`List.length` of the module's list operations into arithmetic itself, so length side goals and
address offsets (`a + (Int.toBytes 8 v).length = a + 8`) are decided by the solver alone. Users
extend this by tagging their own length lemmas `[grind hom]`. -/

attribute [scoped grind hom] Int.toBytes_length UInt64.toBytes_length UInt32.toBytes_length
  UInt16.toBytes_length UInt8.toBytes_length

@[framecalc norm] theorem eq_At_eq_bytes (a : BitVec 64) (bs : List UInt8) :
    Eq (bs.At a) = bytes a bs := rfl

@[framecalc norm] theorem eq_UInt64_At (a : BitVec 64) (v : UInt64) :
    Eq (v.At a) = bytes a v.toBytes := rfl
@[framecalc norm] theorem eq_UInt32_At (a : BitVec 64) (v : UInt32) :
    Eq (v.At a) = bytes a v.toBytes := rfl
@[framecalc norm] theorem eq_UInt16_At (a : BitVec 64) (v : UInt16) :
    Eq (v.At a) = bytes a v.toBytes := rfl
@[framecalc norm] theorem eq_UInt8_At (a : BitVec 64) (v : UInt8) :
    Eq (v.At a) = bytes a v.toBytes := rfl

theorem bytes_slice (a : BitVec 64) (bs : List UInt8) (off len : Nat)
    (hlen : off + len ≤ bs.length) (hfit : bs.length ≤ 2 ^ 64) :
    bytes a bs =
      (bytes (a + BitVec.ofNat 64 off) ((bs.drop off).take len) ⋆
        (bytes a (bs.take off) ⋆
         bytes (a + BitVec.ofNat 64 (off + len)) (bs.drop (off + len)))) := by
  have hsplit : bs = bs.take off ++ ((bs.drop off).take len ++ bs.drop (off + len)) := by
    rw [← List.drop_drop, List.take_append_drop, List.take_append_drop]
  have hlen1 : (bs.take off).length = off := List.length_take_of_le (by omega)
  have hlen2 : ((bs.drop off).take len).length = len :=
    List.length_take_of_le (by simp only [List.length_drop]; omega)
  have hlen3 : (bs.drop (off + len)).length = bs.length - (off + len) := List.length_drop
  unfold bytes
  conv => lhs; rw [hsplit]
  rw [Mem.At_append_sep _ _ a (by simp only [List.length_append, hlen1, hlen2, hlen3]; omega)]
  rw [Mem.At_append_sep _ _ _ (by simp only [hlen2, hlen3]; omega)]
  rw [hlen1, hlen2, BitVec.add_assoc, ← BitVec.ofNat_add]
  rw [← sep_assoc, sep_comm (Eq ((List.take off bs).At a)), sep_assoc]

theorem bytes_slice_replace (a : BitVec 64) (bs ys : List UInt8) (off len : Nat)
    (hlen : off + len ≤ bs.length) (hy : ys.length = len) (hfit : bs.length ≤ 2 ^ 64) :
    bytes a (bs.take off ++ ys ++ bs.drop (off + len)) =
      (bytes (a + BitVec.ofNat 64 off) ys ⋆
        (bytes a (bs.take off) ⋆
         bytes (a + BitVec.ofNat 64 (off + len)) (bs.drop (off + len)))) := by
  have hlen1 : (bs.take off).length = off := List.length_take_of_le (by omega)
  have hlen3 : (bs.drop (off + len)).length = bs.length - (off + len) := List.length_drop
  unfold bytes
  rw [List.append_assoc]
  rw [Mem.At_append_sep _ _ a (by simp only [List.length_append, hlen1, hy, hlen3]; omega)]
  rw [Mem.At_append_sep _ _ _ (by simp only [hy, hlen3]; omega)]
  rw [hlen1, hy, BitVec.add_assoc, ← BitVec.ofNat_add]
  rw [← sep_assoc, sep_comm (Eq ((List.take off bs).At a)), sep_assoc]

theorem bytes_prefix (a : BitVec 64) (bs : List UInt8) (len : Nat)
    (hlen : len ≤ bs.length) (hfit : bs.length ≤ 2 ^ 64) :
    bytes a bs = (bytes a (bs.take len) ⋆ bytes (a + BitVec.ofNat 64 len) (bs.drop len)) := by
  have hlen1 : (bs.take len).length = len := List.length_take_of_le hlen
  have hlen2 : (bs.drop len).length = bs.length - len := List.length_drop
  unfold bytes
  conv => lhs; rw [← List.take_append_drop len bs]
  rw [Mem.At_append_sep _ _ a (by omega), hlen1]

theorem bytes_prefix_replace (a : BitVec 64) (bs ys : List UInt8) (len : Nat)
    (hlen : len ≤ bs.length) (hy : ys.length = len) (hfit : bs.length ≤ 2 ^ 64) :
    bytes a (ys ++ bs.drop len) = (bytes a ys ⋆ bytes (a + BitVec.ofNat 64 len) (bs.drop len)) := by
  have hlen2 : (bs.drop len).length = bs.length - len := List.length_drop
  unfold bytes
  rw [Mem.At_append_sep _ _ a (by omega), hy]

/-! Merging (the `bytesMerge` target procedure): adjacent pieces into one buffer. -/

theorem bytes_append_imp (a : BitVec 64) (xs ys : List UInt8)
    (hfit : xs.length + ys.length ≤ 2 ^ 64) (m : Mem 64)
    (h : (bytes a xs ⋆ bytes (a + BitVec.ofNat 64 xs.length) ys) m) : bytes a (xs ++ ys) m := by
  unfold bytes at *
  rw [Mem.At_append_sep xs ys a hfit]
  exact h

theorem bytes_nil (a : BitVec 64) : bytes a [] = emp := by
  funext m
  unfold bytes
  rw [list_At_nil_eq_empty]
  exact propext (eq_comm.trans emp_iff.symm)

theorem bytes_nil_imp (a : BitVec 64) (m : Mem 64) (h : emp m) : bytes a [] m := by
  rw [emp_iff] at h
  subst h
  unfold bytes
  rw [list_At_nil_eq_empty]

theorem bytes_len0_imp (a : BitVec 64) (bs : List UInt8) (h : bs.length = 0)
    (m : Mem 64) (hm : emp m) : bytes a bs m := by
  rw [List.eq_nil_of_length_eq_zero h]
  exact bytes_nil_imp a m hm

/-- A buffer of provable length 0 is `emp` (drops empty leftover source pieces). -/
@[framecalc →] theorem bytes_len0 (a : BitVec 64) (bs : List UInt8) (h : bs.length = 0)
    (m : Mem 64) (hm : bytes a bs m) : emp m := by
  rw [List.eq_nil_of_length_eq_zero h] at hm
  unfold bytes at hm
  rw [list_At_nil_eq_empty] at hm
  exact emp_iff.mpr hm.symm

/-! Balanced-tree `List` & `bytes` helpers for record-to-bytes (`@[fc_bytes]`) projections. -/

theorem drop_take_append_left {α : Type _} (a b : List α) (off len : Nat)
    (h : off + len ≤ a.length) :
    ((a ++ b).drop off).take len = (a.drop off).take len := by
  rw [List.drop_append_of_le_length (by omega),
    List.take_append_of_le_length (by simp only [List.length_drop]; omega)]

theorem drop_take_append_right {α : Type _} (a b : List α) (off len : Nat)
    (h : a.length ≤ off) :
    ((a ++ b).drop off).take len = (b.drop (off - a.length)).take len := by
  rw [List.drop_append, List.drop_of_length_le h, List.nil_append]

theorem take_append_left {α : Type _} (a b : List α) (len : Nat) (h : len ≤ a.length) :
    (a ++ b).take len = a.take len :=
  List.take_append_of_le_length h

theorem drop_take_self {α : Type _} (a : List α) (len : Nat) (h : a.length = len) :
    (a.drop 0).take len = a := by
  rw [List.drop_zero, ← h, List.take_length]

theorem take_self {α : Type _} (a : List α) (len : Nat) (h : a.length = len) :
    a.take len = a := by
  rw [← h, List.take_length]

theorem replace_append_left {α : Type _} (a b v : List α) (off len : Nat)
    (h : off + len ≤ a.length) :
    (a ++ b).take off ++ v ++ (a ++ b).drop (off + len) =
      (a.take off ++ v ++ a.drop (off + len)) ++ b := by
  rw [List.take_append_of_le_length (by omega), List.drop_append_of_le_length h,
    ← List.append_assoc]

theorem replace_append_right {α : Type _} (a b v : List α) (off len : Nat)
    (h : a.length ≤ off) :
    (a ++ b).take off ++ v ++ (a ++ b).drop (off + len) =
      a ++ (b.take (off - a.length) ++ v ++ b.drop (off - a.length + len)) := by
  rw [List.take_append, List.take_of_length_le h, List.drop_append,
    List.drop_of_length_le (by omega), List.nil_append,
    show off + len - a.length = off - a.length + len by omega]
  simp only [List.append_assoc]

theorem prefix_replace_append_left {α : Type _} (a b v : List α) (len : Nat)
    (h : len ≤ a.length) :
    v ++ (a ++ b).drop len = (v ++ a.drop len) ++ b := by
  rw [List.drop_append_of_le_length h, List.append_assoc]

theorem replace_self {α : Type _} (a v : List α) (len : Nat) (h : a.length = len) :
    a.take 0 ++ v ++ a.drop len = v := by
  rw [List.take_zero, List.nil_append, ← h, List.drop_length, List.append_nil]

theorem prefix_replace_self {α : Type _} (a v : List α) (len : Nat) (h : a.length = len) :
    v ++ a.drop len = v := by
  rw [← h, List.drop_length, List.append_nil]

theorem append_take_drop_eq {α : Type _} (a b bs : List α) (k : Nat)
    (ha : a = bs.take k) (hb : b = bs.drop k) : a ++ b = bs := by
  rw [ha, hb, List.take_append_drop]

theorem drop_take_of_take_eq {α : Type _} (bs : List α) (off len1 len2 : Nat)
    (_h : len1 + len2 ≤ bs.length - off) :
    ((bs.drop off).take (len1 + len2)).take len1 = (bs.drop off).take len1 := by
  rw [List.take_take, Nat.min_eq_left (Nat.le_add_right len1 len2)]

theorem drop_drop_of_take_eq {α : Type _} (bs : List α) (off len1 len2 : Nat)
    (_h : len1 + len2 ≤ bs.length - off) :
    ((bs.drop off).take (len1 + len2)).drop len1 = (bs.drop (off + len1)).take len2 := by
  rw [List.drop_take, List.drop_drop, Nat.add_sub_cancel_left]

theorem toBytes_ofInt_ofBytes_eq (n : Nat) (bs : List UInt8) (h : bs.length = n) :
    Int.toBytes n (BitVec.ofInt (8 * n) (Int.ofBytes bs)).toInt = bs := by
  rw [BitVec.toInt_ofInt, show (2 : Nat) ^ (8 * n) = 256 ^ n by
    rw [show (256 : Nat) = 2 ^ 8 by decide, ← Nat.pow_mul]]
  exact Int.toBytes_bmod_ofBytes n bs h

theorem bytes_of_region_bij {R : Type} (toB : R → List UInt8) (fromB : List UInt8 → R)
    (n : Nat) (h : ∀ bs, bs.length = n → toB (fromB bs) = bs) {a : BitVec 64} {m : Mem 64}
    (hm : region a n m) : ∃ s : R, bytes a (toB s) m := by
  obtain ⟨bs, hlen, rfl⟩ := hm
  exact ⟨fromB bs, by unfold bytes; rw [h bs hlen]⟩

theorem bytes_prefix_rw (a : BitVec 64) (bs mid : List UInt8) (len : Nat)
    (hlen : len ≤ bs.length) (hfit : bs.length ≤ 2 ^ 64) (hmid : bs.take len = mid) :
    bytes a bs = (bytes a mid ⋆ bytes (a + BitVec.ofNat 64 len) (bs.drop len)) := by
  rw [← hmid]
  exact bytes_prefix a bs len hlen hfit

theorem bytes_slice_rw (a : BitVec 64) (bs mid : List UInt8) (off len : Nat)
    (hlen : off + len ≤ bs.length) (hfit : bs.length ≤ 2 ^ 64)
    (hmid : (bs.drop off).take len = mid) :
    bytes a bs =
      (bytes (a + BitVec.ofNat 64 off) mid ⋆
        (bytes a (bs.take off) ⋆
         bytes (a + BitVec.ofNat 64 (off + len)) (bs.drop (off + len)))) := by
  rw [← hmid]
  exact bytes_slice a bs off len hlen hfit

theorem bytes_prefix_replace_rw (a : BitVec 64) (bs ys res : List UInt8) (len : Nat)
    (hlen : len ≤ bs.length) (hy : ys.length = len) (hfit : bs.length ≤ 2 ^ 64)
    (hres : ys ++ bs.drop len = res) :
    bytes a res = (bytes a ys ⋆ bytes (a + BitVec.ofNat 64 len) (bs.drop len)) := by
  rw [← hres]
  exact bytes_prefix_replace a bs ys len hlen hy hfit

theorem bytes_slice_replace_rw (a : BitVec 64) (bs ys res : List UInt8) (off len : Nat)
    (hlen : off + len ≤ bs.length) (hy : ys.length = len) (hfit : bs.length ≤ 2 ^ 64)
    (hres : bs.take off ++ ys ++ bs.drop (off + len) = res) :
    bytes a res =
      (bytes (a + BitVec.ofNat 64 off) ys ⋆
        (bytes a (bs.take off) ⋆
         bytes (a + BitVec.ofNat 64 (off + len)) (bs.drop (off + len)))) := by
  rw [← hres]
  exact bytes_slice_replace a bs ys off len hlen hy hfit

end LeanQbe.T.FC

end

public meta section

namespace FC.Bytes

open Lean Meta Elab Tactic

def bytesView? (e : Expr) : Option (Expr × Expr) :=
  if e.isAppOfArity ``LeanQbe.T.bytes 2 then some (e.appFn!.appArg!, e.appArg!) else none

/-- Definitional `Nat` literal addition reducer for `@[fc_bytes]` rewrite matching (folds
`off + len` in `bytes_slice_replace_rw` to a literal without touching non-literal terms). -/
dsimproc natAddLitSimproc ((_ : Nat) + (_ : Nat)) := fun e => do
  if e.isAppOfArity ``HAdd.hAdd 6 then
    if let (some a, some b) := (FC.natLit? (e.getArg! 4), FC.natLit? (e.getArg! 5)) then
      return .done (mkNatLit (a + b))
  return .continue

private def fcBytesLenThms : Array Name :=
  #[``Int.toBytes_length, ``UInt64.toBytes_length, ``UInt32.toBytes_length,
    ``UInt16.toBytes_length, ``UInt8.toBytes_length]

/-- Rewrite a slice or replace expression over `xs` using registered `@[fc_bytes]` theorems.
Returns `none` immediately if `xs` is a list constructor/combinator or no `@[fc_bytes]` theorems
are registered, keeping non-record `bytesSlice` paths at zero overhead. Normalizes only `Nat`
literal sums (`off + len`) and `toBytes` lengths before a single root-level `@[fc_bytes]`
rewrite, so field-slice rules never shadow record-update rules on subterms like `xs.take off`. -/
def rewriteFcBytes? (xs e : Expr) : MetaM (Option (Expr × Expr)) := do
  let fn := xs.getAppFn
  unless fn.isConst do return none
  let fnName := fn.constName!
  if fnName == ``List.cons || fnName == ``List.nil || fnName == ``List.take ||
      fnName == ``List.drop || fnName == ``List.replicate ||
      fnName == ``HAppend.hAppend || fnName == ``List.append then
    return none
  let some ext ← getSimpExtension? `fc_bytes | return none
  let thms ← ext.getTheorems
  if thms.lemmaNames.isEmpty then return none
  let cfg : Simp.Config := {
    zeta := false, beta := false, iota := false, proj := false,
    decide := false, failIfUnchanged := false
  }
  let hasLen := (e.find? (·.isConstOf ``List.length)).isSome
  let hasAdd := (e.find? (·.isConstOf ``HAdd.hAdd)).isSome
  let (e1, pf1?) ←
    if hasLen || hasAdd then
      let mut normThms : Array SimpTheorems := #[]
      if hasLen then
        let mut lenThms : SimpTheorems := {}
        for c in fcBytesLenThms do lenThms ← lenThms.addConst c
        normThms := #[lenThms]
      let simprocs ← ({} : Simp.Simprocs).add ``natAddLitSimproc true
      let normCtx ← Simp.mkContext (config := cfg) (simpTheorems := normThms)
      let (r, _) ← Meta.simp e normCtx (simprocs := #[simprocs])
      pure (r.expr, r.proof?)
    else
      pure (e, none)
  let ctx ← Simp.mkContext (config := cfg) (simpTheorems := #[thms])
  let (res?, _) ← Simp.SimpM.run ctx {} {} do
    match ← Simp.rewrite? e1 thms.post thms.erased "fc_bytes" false with
    | some r => return some r
    | none => Simp.rewrite? e1 thms.pre thms.erased "fc_bytes" false
  let some r := res? | return none
  let pf ← match pf1?, r.proof? with
    | some p1, some p2 => mkEqTrans p1 p2
    | some p1, none => pure p1
    | none, some p2 => pure p2
    | none, none => mkEqRefl r.expr
  return some (r.expr, pf)

/-- The length a target slice asks for: its own length, or a coupled pending goal. -/
def targetLen? (ys : Expr) : FC.GrindContextM (Option Expr) := do
  let ys ← instantiateMVars ys
  unless ys.hasExprMVar do return some (← mkAppM ``List.length #[ys])
  for ty in ← FC.pendingMentioning ys do
    if let some (_, l, r) := ty.eq? then
      if l.isAppOfArity ``List.length 2 && l.appArg! == ys then return some r
      if r.isAppOfArity ``List.length 2 && r.appArg! == ys then return some l
  return none

@[frameproc LeanQbe.T.bytes] def bytesSlice : FC.FrameProc := fun inp => do
  let some (b, xs) := bytesView? inp.src | return .noProgress
  let tgt ← instantiateMVars inp.tgt
  let some (a, ys) := bytesView? tgt | return .noProgress
  if ys.isAppOfArity ``List.nil 1 then return .noProgress
  let some len ← targetLen? ys | return .noProgress
  let off ← match ← FC.Addr.offsetChecked? b a with
    | some off => pure off
    | none =>
      unless ← FC.withCtx (FC.Addr.mayEq b a) do return .noProgress
      if (← FC.proveArgEq? b a).isSome then pure (mkNatLit 0)
      else return .noProgress
  let isZero := FC.natLit? off == some 0
  let xsLen ← mkAppM ``List.length #[xs]
  -- the whole slice needs no carving: Pass 1 matches it
  if isZero then
    if len == xsLen then return .noProgress
    let fastEq ← if (← get).cfg.fastProp then
      pure (← FC.evalNatViaEGraph? len, ← FC.evalNatViaEGraph? xsLen)
    else
      pure (none, none)
    if let (some (n1, _), some (n2, _)) := fastEq then
      if n1 == n2 then return .noProgress
    else if (← FC.discharge? (← mkEq len xsLen)).isSome then
      return .noProgress
  let c1 ← if isZero then mkAppM ``LE.le #[len, xsLen]
    else mkAppM ``LE.le #[← mkAppM ``HAdd.hAdd #[off, len], xsLen]
  let c2 ← mkAppM ``LE.le #[xsLen, ← mkAppM ``HPow.hPow #[mkNatLit 2, mkNatLit 64]]
  let some p1 ← FC.discharge? c1 | return .blocked #[m!"{c1} (guard)"]
  let p2 ← match ← FC.discharge? c2 with
    | some p2 => pure p2
    | none =>
      if (← FC.solverProve? (mkNot c2)).isSome then
        return .blocked #[m!"{c2} (refuted)"]
      FC.newPure c2
  let sc ← FC.getSC
  if isZero then
    let sliceE ← mkAppM ``List.take #[len, xs]
    let eq ← match ← FC.withCtx (rewriteFcBytes? xs sliceE) with
      | some (mid, hmid) =>
        mkAppM ``LeanQbe.T.FC.bytes_prefix_rw #[b, xs, mid, len, p1, p2, hmid]
      | none =>
        mkAppM ``LeanQbe.T.FC.bytes_prefix #[b, xs, len, p1, p2]
    let some (_, _, rhs) := (← inferType eq).eq? | return .noProgress
    let fold : FC.Fold := fun outs => do
      let #[mid, suf] := outs | return none
      let some (_, ys') := bytesView? mid | return none
      let some (_, sufBs) := bytesView? suf | return none
      let dropE ← mkAppM ``List.drop #[len, xs]
      unless sufBs == dropE do return none
      let hy ← mkFreshExprMVar (← mkEq (← mkAppM ``List.length #[ys']) len)
      let repE ← mkAppM ``HAppend.hAppend #[ys', dropE]
      let eq ← match ← rewriteFcBytes? xs repE with
        | some (res, hres) =>
          mkAppM ``LeanQbe.T.FC.bytes_prefix_replace_rw #[b, xs, ys', res, len, p1, hy, p2, hres]
        | none =>
          mkAppM ``LeanQbe.T.FC.bytes_prefix_replace #[b, xs, ys', len, p1, hy, p2]
      let some (_, lhs, rhs) := (← inferType eq).eq? | return none
      return some (lhs, ← FC.eqImp sc.memTy rhs eq, #[hy])
    return .rewrite rhs eq m!"slice {inp.src} at offset 0, length {len}" fold
  let sliceE ← mkAppM ``List.take #[len, ← mkAppM ``List.drop #[off, xs]]
  let eq ← match ← FC.withCtx (rewriteFcBytes? xs sliceE) with
    | some (mid, hmid) =>
      mkAppM ``LeanQbe.T.FC.bytes_slice_rw #[b, xs, mid, off, len, p1, p2, hmid]
    | none =>
      mkAppM ``LeanQbe.T.FC.bytes_slice #[b, xs, off, len, p1, p2]
  let some (_, _, rhs) := (← inferType eq).eq? | return .noProgress
  let fold : FC.Fold := fun outs => do
    let #[mid, pre, suf] := outs | return none
    let some (_, ys') := bytesView? mid | return none
    let some (_, preBs) := bytesView? pre | return none
    let some (_, sufBs) := bytesView? suf | return none
    let takeE ← mkAppM ``List.take #[off, xs]
    let dropE ← mkAppM ``List.drop #[← mkAppM ``HAdd.hAdd #[off, len], xs]
    unless preBs == takeE do return none
    unless sufBs == dropE do return none
    let hy ← mkFreshExprMVar (← mkEq (← mkAppM ``List.length #[ys']) len)
    let repE ← mkAppM ``HAppend.hAppend #[← mkAppM ``HAppend.hAppend #[takeE, ys'], dropE]
    let eq ← match ← rewriteFcBytes? xs repE with
      | some (res, hres) =>
        mkAppM ``LeanQbe.T.FC.bytes_slice_replace_rw
          #[b, xs, ys', res, off, len, p1, hy, p2, hres]
      | none =>
        mkAppM ``LeanQbe.T.FC.bytes_slice_replace #[b, xs, ys', off, len, p1, hy, p2]
    let some (_, lhs, rhs) := (← inferType eq).eq? | return none
    return some (lhs, ← FC.eqImp sc.memTy rhs eq, #[hy])
  return .rewrite rhs eq m!"slice {inp.src} at offset {off}, length {len}" fold

/-- Target procedure for `bytes a ys`: a zero-length target (concrete `[]` / provably empty, or
existential with `len = 0`) is `emp`; otherwise, for existential `bytes a ?Y` whose length is known
from a coupled goal, if a source buffer `bytes b xs` contains `a` at offset `off` (`off < |xs|`)
and `|xs| ≤ off + len` (excluding provably-empty or exact-length prefixes when `off = 0`, and
single-buffer slices `off + len ≤ |xs|` when `off > 0`), split the target at `a + (|xs| - off)` as
`bytes a ?X₁ ⋆ bytes (a + |?X₁|) ?X₂` with `?Y := ?X₁ ++ ?X₂`, so pass 1 and `bytesSlice` handle
the pieces one by one (including possibly-0 trailing/padding pieces). -/
@[frametproc LeanQbe.T.bytes] def bytesMerge : FC.TargetProc := fun inp => do
  let tgt ← instantiateMVars inp.tgt
  let some (a, ys) := bytesView? tgt | return .noProgress
  if ys.isAppOfArity ``List.nil 1 then
    let sc ← FC.getSC
    let imp ← mkAppM ``LeanQbe.T.FC.bytes_nil_imp #[a]
    return .split sc.empE imp m!"empty buffer at {a}"
  let fastProp := (← get).cfg.fastProp
  if !(← FC.isUnknown ys) then
    if ys.hasExprMVar then return .noProgress
    let yl ← mkAppM ``List.length #[ys]
    let p0? ← match (← if fastProp then FC.evalNatViaEGraph? yl else pure none) with
      | some (0, some pf) => pure (some pf)
      | some (0, none) => FC.discharge? (← mkEq yl (mkNatLit 0))
      | some _ => return .noProgress
      | none => FC.discharge? (← mkEq yl (mkNatLit 0))
    let some p0 := p0? | return .noProgress
    let sc ← FC.getSC
    let imp ← mkAppM ``LeanQbe.T.FC.bytes_len0_imp #[a, ys, p0]
    return .split sc.empE imp m!"empty buffer at {a}"
  let some len ← targetLen? ys | return .noProgress
  let listTy ← inferType ys
  let lenNat? ← if fastProp then FC.evalNatViaEGraph? len else pure none
  let isLenZero ← match lenNat? with
    | some (0, _) => pure true
    | some _ => pure false
    | none => pure (← FC.discharge? (← mkEq len (mkNatLit 0))).isSome
  if isLenZero then
    ys.mvarId!.assign (← mkAppOptM ``List.nil #[listTy.appArg!])
    let sc ← FC.getSC
    let imp ← mkAppM ``LeanQbe.T.FC.bytes_nil_imp #[a]
    return .split sc.empE imp m!"empty buffer at {a}"
  -- Try exact-address (`b == a`) sources before offset/equality queries on unrelated bases.
  let mut exactSrcs := #[]
  let mut otherSrcs := #[]
  for s in inp.srcs do
    let some (b, _) := bytesView? s | continue
    if b == a then exactSrcs := exactSrcs.push s else otherSrcs := otherSrcs.push s
  for s in exactSrcs ++ otherSrcs do
    let some (b, xs) := bytesView? s | continue
    let xl ← mkAppM ``List.length #[xs]
    let (isZero, off) ← match ← FC.Addr.offsetChecked? b a with
      | some off =>
        if FC.natLit? off == some 0 then
          pure (true, off)
        else if off.isAppOfArity ``BitVec.toNat 2 then
          if (← FC.proveArgEq? b a).isSome then pure (true, mkNatLit 0) else continue
        else
          pure (false, off)
      | none =>
        unless ← FC.withCtx (FC.Addr.mayEq b a) do continue
        if (← FC.proveArgEq? b a).isSome then pure (true, mkNatLit 0) else continue
    unless isZero do
      if off == xl then continue
      let some _ ← FC.discharge? (← mkAppM ``LT.lt #[off, xl]) | continue
    let endOff ← if isZero then pure len else mkAppM ``HAdd.hAdd #[off, len]
    let some _ ← FC.discharge? (← mkAppM ``LE.le #[xl, endOff]) | continue
    if isZero then
      if xl == len then continue
      let xlNat? ← if fastProp then FC.evalNatViaEGraph? xl else pure none
      match xlNat? with
      | some (0, _) => continue
      | some _ => pure ()
      | none => if (← FC.discharge? (← mkEq xl (mkNatLit 0))).isSome then continue
      match xlNat?, lenNat? with
      | some (n1, _), some (n2, _) => if n1 == n2 then continue
      | _, _ => if (← FC.discharge? (← mkEq xl len)).isSome then continue
    else
      if (← FC.discharge? (← mkAppM ``LE.le #[endOff, xl])).isSome then continue
    let takeLen ← if isZero then pure xl else mkAppM ``HSub.hSub #[xl, off]
    let x1 ← FC.newUnknown listTy `pre
    let x2 ← FC.newUnknown listTy `suf
    ys.mvarId!.assign (← mkAppM ``HAppend.hAppend #[x1, x2])
    -- lengths of the pieces, as coupled goals (they guide matching and slicing)
    discard <| FC.newPure (← mkEq (← mkAppM ``List.length #[x1]) takeLen)
    let remLen ← mkAppM ``HSub.hSub #[len, takeLen]
    discard <| FC.newPure (← mkEq (← mkAppM ``List.length #[x2]) remLen)
    let hfit ← FC.newPure (← mkAppM ``LE.le #[← mkAppM ``HAdd.hAdd
      #[← mkAppM ``List.length #[x1], ← mkAppM ``List.length #[x2]],
      ← mkAppM ``HPow.hPow #[mkNatLit 2, mkNatLit 64]])
    let a2 ← mkAppM ``HAdd.hAdd
      #[a, ← mkAppM ``BitVec.ofNat #[mkNatLit 64, ← mkAppM ``List.length #[x1]]]
    let P ← mkAppM ``Std.ExtHashMap.sep
      #[← mkAppM ``LeanQbe.T.bytes #[a, x1], ← mkAppM ``LeanQbe.T.bytes #[a2, x2]]
    let imp ← mkAppM ``LeanQbe.T.FC.bytes_append_imp #[a, x1, x2, hfit]
    return .split P imp m!"merge at {a}"
  return .noProgress

end FC.Bytes
