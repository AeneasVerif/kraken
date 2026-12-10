module

public import LeanQbe.T.Logic.Mem
public import LeanQbe.T.Logic.BitVec
public meta import Lean

/-!
# `C0Grind`: Spatial-Pruning `grind` & Pure-Kernel Bitfield Automation for C0 WP Proofs

Standalone leaf proof-automation kit unlocking Lean 4 `nightly-2026-11-08`'s built-in `grind`
(`hom := true`, `Init.Grind.Homo.*`, `List` `@[grind =]`) inside C0 weakest-precondition proofs
without exposing `grind`'s `initCore` to large `Mem 64` separation-logic chains or C0 AST terms:

1. **Curated `List.getD`, `List.getElem?`, & `[grind hom]` / `[grind hom_pred]` bridges**:
   * `List.getD` and `List.getElem?` read-over-write rules (`list_getD_set_eq`, `list_getD_set_ne`,
     `list_getD_eq_getElem`, `list_getD_of_length_le`, `List.getElem?_set_self`,
     `List.getElem?_set_ne`, `List.getElem?_eq_getElem`, `Option.getD_some`, `Option.getD_none`)
     registered under `[scoped grind =]`.
   * Missing `[grind hom]` rules (`BitVec.ult_eq_decide`, `BitVec.ule_eq_decide`,
     `BitVec.toNat_not`, `BitVec.zeroExtend_eq_setWidth`, `UInt*.toBitVec_ofBitVec`,
     `USize.toBitVec_ofBitVec`) and `[scoped grind hom_pred]` `usize_toBitVec_size_bounds`.
2. **`c0_grind` tactic** (`c0_grind`, `c0_grind [extra, ...]`, optional `grind` config flags):
   Prunes spatial `Mem 64` / `⋆` / `array` / `array64` / `bytes` / `region` / `cell` / `SepTree` /
   `SlabChain` hypotheses, `wp` / `Env` / `Expr` / C0 program terms, and unreferenced FVars while
   keeping all pure `Prop` hypotheses and the goal's dependency closure, then invokes `grind`
   (`hom := true`).
3. **`c0_bv_bit_grind` tactic** (`c0_bv_bit_grind`, `c0_bv_bit_grind [extra, ...]`):
   Runs the same spatial/AST context pruning, applies `BitVec.eq_of_getLsbD_eq`, projects pure
   `BitVec` equalities and upper bounds to `getLsbD`, decomposes closed bitmask literals (`≤ 64`
   bits) into linear `Nat` bit-range predicates via kernel `Eq.refl`, and closes via `grind` in
   strictly `std3` axioms (`propext`, `Classical.choice`, `Quot.sound`).
4. **`c0_bv_pack` tactic** (`c0_bv_pack`, `c0_bv_pack [extra, ...]`):
   Combines `c0_bv_bit_grind` with `.toNat` bit-field projections
   (`x.toNat % 2^k = (x &&& mask).toNat`, `x.toNat / 2^k = (x >>> k).toNat`, `UInt*.toNat`), finite
   literal-domain splitting, conjunction splitting, and bit-witness disequality closure (`<= std3`).
5. **`c0_omega` tactic** (`c0_omega`, `c0_omega <optConfig>`):
   Runs the same spatial/AST context pruning (`pruneC0Goal`) before invoking `omega`.
-/

set_option autoImplicit false

namespace LeanQbe.T.C0Grind

public section

/-! ## 1. Curated `List.getD` & `BitVec` `grind` Bridges -/

/- Pure `List.getD` read-over-write rules live in `LeanQbe.T.Logic.BitVec`; re-export here for
backward compatibility. -/
export LeanQbe.T (list_getD_set list_getD_set_eq list_getD_set_ne)

theorem list_getD_eq_getElem {α : Type _} {xs : List α} {i : Nat} {d : α}
    (hi : i < xs.length) : xs.getD i d = xs[i]'hi := by
  simp [List.getD_eq_getElem?_getD, hi]

theorem list_getD_of_length_le {α : Type _} {xs : List α} {i : Nat} {d : α}
    (hi : xs.length ≤ i) : xs.getD i d = d := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none hi]

/- `Init.Grind.Homo.BitVec` registers `sle_eq_decide` / `slt_eq_decide` but omits `ule` / `ult`. -/
attribute [grind hom] BitVec.ult_eq_decide BitVec.ule_eq_decide

attribute [scoped grind =]
  Nat.and_two_pow_sub_one_eq_mod
  LeanQbe.T.bv_toNat_and_two_pow_sub_one
  BitVec.toNat_ofNat BitVec.toNat_setWidth BitVec.truncate_eq_setWidth BitVec.setWidth_setWidth
  BitVec.setWidth_setWidth_of_le BitVec.setWidth_add LeanQbe.T.BvHom.setWidth_sub_of_le
  BitVec.setWidth_neg_of_le BitVec.setWidth_not
  list_getD_eq_getElem list_getD_of_length_le list_getD_set_eq list_getD_set_ne
  List.getElem?_set_self List.getElem?_set_ne Option.getD_some Option.getD_none
  List.getElem?_eq_getElem

attribute [scoped grind hom]
  BitVec.toNat_not BitVec.zeroExtend_eq_setWidth BitVec.truncate_eq_setWidth
  BitVec.extractLsb'_toNat LeanQbe.T.BvHom.extractLsb'_zero_eq_setWidth
  BitVec.toNat_allOnes BitVec.toInt_ofInt BitVec.ofInt_toInt BitVec.setWidth_zero
  Int64.toBitVec_ofBitVec
  UInt8.toBitVec_ofBitVec UInt16.toBitVec_ofBitVec
  UInt32.toBitVec_ofBitVec UInt64.toBitVec_ofBitVec
  UInt8.ofBitVec_toBitVec UInt16.ofBitVec_toBitVec
  UInt32.ofBitVec_toBitVec UInt64.ofBitVec_toBitVec
  USize.toBitVec_ofBitVec

attribute [scoped grind hom_pred] LeanQbe.T.BvHom.usize_toBitVec_size_bounds

/-! ## 2. Pure-Kernel `getLsbD` Helpers for `c0_bv_bit_grind` -/

theorem bv_toNat_lt_of_lt {w : Nat} {x y : BitVec w} (h : x < y) : x.toNat < y.toNat :=
  BitVec.lt_def.mp h

theorem bv_toNat_le_of_le {w : Nat} {x y : BitVec w} (h : x ≤ y) : x.toNat ≤ y.toNat :=
  BitVec.le_def.mp h

theorem bv_toNat_lt_of_ult {w : Nat} {x y : BitVec w} (h : x.ult y = true) : x.toNat < y.toNat :=
  BitVec.ult_iff_toNat_lt.mp h

theorem bv_toNat_le_of_ule {w : Nat} {x y : BitVec w} (h : x.ule y = true) : x.toNat ≤ y.toNat :=
  BitVec.ule_iff_toNat_le.mp h

theorem bv_getLsbD_false_of_toNat_lt_two_pow {w k : Nat} {x : BitVec w}
    (hx : x.toNat < 2 ^ k) (j : Nat) (hj : k ≤ j) : x.getLsbD j = false := by
  rw [BitVec.getLsbD]
  exact Nat.testBit_lt_two_pow
    (Nat.lt_of_lt_of_le hx (Nat.pow_le_pow_right (by decide : 0 < 2) hj))

theorem bv_getLsbD_false_of_toNat_lt_ble {w B k : Nat} {x : BitVec w}
    (hx : x.toNat < B) (hble : Nat.ble B (2 ^ k) = true) (j : Nat) (hj : k ≤ j) :
    x.getLsbD j = false :=
  bv_getLsbD_false_of_toNat_lt_two_pow
    (Nat.lt_of_lt_of_le hx (Nat.le_of_ble_eq_true hble)) j hj

theorem bv_getLsbD_false_of_toNat_le_ble {w B k : Nat} {x : BitVec w}
    (hx : x.toNat ≤ B) (hble : Nat.ble (B + 1) (2 ^ k) = true) (j : Nat) (hj : k ≤ j) :
    x.getLsbD j = false :=
  bv_getLsbD_false_of_toNat_lt_two_pow
    (Nat.lt_of_le_of_lt hx (Nat.lt_of_succ_le (Nat.le_of_ble_eq_true hble))) j hj

theorem bv_getLsbD_false_of_toNat_le_two_pow_sub_one {w k : Nat} {x : BitVec w}
    (hx : x.toNat ≤ 2 ^ k - 1) (j : Nat) (hj : k ≤ j) : x.getLsbD j = false := by
  have hpos : 0 < 2 ^ k := Nat.pow_pos (by decide : 0 < 2)
  exact bv_getLsbD_false_of_toNat_lt_two_pow (by omega) j hj

theorem bv_getLsbD_lit_zero {w : Nat} {x : BitVec w} (h : x = 0#w) (j : Nat) :
    x.getLsbD j = false := by rw [h, BitVec.getLsbD_zero]

theorem bv_getLsbD_lit_allOnes {w : Nat} {x : BitVec w} (h : x = BitVec.allOnes w) (j : Nat) :
    x.getLsbD j = decide (j < w) := by rw [h, BitVec.getLsbD_allOnes]

theorem bv_getLsbD_lit_bit {w k : Nat} {x : BitVec w}
    (h : x = BitVec.ofNat w (2 ^ k)) (hk : Nat.ble (k + 1) w = true) (j : Nat) :
    x.getLsbD j = decide (j = k) := by
  have hlt : k < w := Nat.lt_of_succ_le (Nat.le_of_ble_eq_true hk)
  rw [h, BitVec.getLsbD_ofNat, Nat.testBit_two_pow]
  by_cases hjk : j = k
  · subst hjk; simp [hlt]
  · simp [hjk, Ne.symm hjk]

theorem bv_getLsbD_lit_low {w len : Nat} {x : BitVec w}
    (h : x = BitVec.ofNat w (2 ^ len - 1)) (hlen : Nat.ble len w = true) (j : Nat) :
    x.getLsbD j = decide (j < len) := by
  have hle : len ≤ w := Nat.le_of_ble_eq_true hlen
  rw [h, BitVec.getLsbD_ofNat, Nat.testBit_two_pow_sub_one]
  by_cases hj : j < len
  · simp [hj, Nat.lt_of_lt_of_le hj hle]
  · simp [hj]

theorem bv_getLsbD_lit_range {w lo len : Nat} {x : BitVec w}
    (h : x = BitVec.ofNat w ((2 ^ len - 1) <<< lo)) (hlen : Nat.ble (lo + len) w = true)
    (j : Nat) : x.getLsbD j = decide (lo ≤ j ∧ j < lo + len) := by
  have hle : lo + len ≤ w := Nat.le_of_ble_eq_true hlen
  rw [h, BitVec.getLsbD_ofNat, Nat.testBit_shiftLeft, Nat.testBit_two_pow_sub_one]
  by_cases hlo : lo ≤ j
  · by_cases hhi : j < lo + len
    · simp [hlo, hhi, Nat.lt_of_lt_of_le hhi hle, show j - lo < len by omega]
    · simp [hlo, hhi, show ¬ (j - lo < len) by omega]
  · simp [hlo]

theorem bv_getLsbD_lit_or {w a b : Nat} {x : BitVec w}
    (h : x = BitVec.ofNat w (a ||| b)) (j : Nat) :
    x.getLsbD j = ((BitVec.ofNat w a).getLsbD j || (BitVec.ofNat w b).getLsbD j) := by
  rw [h, BitVec.getLsbD_ofNat, BitVec.getLsbD_ofNat, BitVec.getLsbD_ofNat, Nat.testBit_or]
  by_cases hj : j < w <;> simp [hj]

/-! ## 2b. Pure-Kernel `toNat` Bit-Projection Bridges for `c0_bv_pack` -/

theorem bv_toNat_and_const_eq {w m : Nat} (x : BitVec w) :
    x.toNat &&& m = (x &&& BitVec.ofNat w m).toNat := by
  rw [BitVec.toNat_and, BitVec.toNat_ofNat]
  apply Nat.eq_of_testBit_eq; intro i
  rw [Nat.testBit_and, Nat.testBit_and, Nat.testBit_mod_two_pow]
  by_cases hi : i < w
  · simp [hi]
  · have hx : x.toNat.testBit i = false :=
      Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le x.isLt
        (Nat.pow_le_pow_right (by decide) (Nat.le_of_not_lt hi)))
    simp [hx]

theorem bv_toNat_mod_two_pow_eq_and {w k : Nat} (x : BitVec w) :
    x.toNat % 2 ^ k = (x &&& BitVec.ofNat w (2 ^ k - 1)).toNat := by
  rw [← Nat.and_two_pow_sub_one_eq_mod, bv_toNat_and_const_eq]

theorem bv_toNat_mod_const_eq_and {w d k : Nat} (x : BitVec w) (hd : d = 2 ^ k) :
    x.toNat % d = (x &&& BitVec.ofNat w (d - 1)).toNat := by
  subst hd; exact bv_toNat_mod_two_pow_eq_and x

theorem bv_toNat_div_two_pow_eq_ushr {w k : Nat} (x : BitVec w) :
    x.toNat / 2 ^ k = (x >>> k).toNat := by
  rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]

theorem bv_toNat_div_const_eq_ushr {w d k : Nat} (x : BitVec w) (hd : d = 2 ^ k) :
    x.toNat / d = (x >>> k).toNat := by
  subst hd; exact bv_toNat_div_two_pow_eq_ushr x

theorem bv_toNat_eq_setWidth_toNat {w1 w2 : Nat} (x : BitVec w1)
    (h : Nat.ble w1 w2 = true) : x.toNat = (x.setWidth w2).toNat := by
  rw [BitVec.toNat_setWidth]
  exact (Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le x.isLt
    (Nat.pow_le_pow_right (by decide) (Nat.le_of_ble_eq_true h)))).symm

theorem bv_toNat_eq_ofNat_eq {w c : Nat} (x : BitVec w)
    (hc : Nat.ble (c + 1) (2 ^ w) = true) : (x.toNat = c) = (x = BitVec.ofNat w c) := by
  have hlt : c < 2 ^ w := Nat.le_of_ble_eq_true hc
  apply propext
  constructor
  · intro h; apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt, h]
  · intro h; rw [h, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]

theorem bv_ofNat_eq_toNat_eq {w c : Nat} (x : BitVec w)
    (hc : Nat.ble (c + 1) (2 ^ w) = true) : (c = x.toNat) = (BitVec.ofNat w c = x) := by
  have hlt : c < 2 ^ w := Nat.le_of_ble_eq_true hc
  apply propext
  constructor
  · intro h; apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt, h]
  · intro h; rw [← h, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]

theorem uint8_toNat_eq_toBitVec_toNat (x : UInt8) : x.toNat = x.toBitVec.toNat :=
  (UInt8.toNat_toBitVec x).symm

theorem uint16_toNat_eq_toBitVec_toNat (x : UInt16) : x.toNat = x.toBitVec.toNat :=
  (UInt16.toNat_toBitVec x).symm

theorem uint32_toNat_eq_toBitVec_toNat (x : UInt32) : x.toNat = x.toBitVec.toNat :=
  (UInt32.toNat_toBitVec x).symm

theorem uint64_toNat_eq_toBitVec_toNat (x : UInt64) : x.toNat = x.toBitVec.toNat :=
  (UInt64.toNat_toBitVec x).symm

/-! ## 3. Spatial & C0-AST Context Pruning -/

open Lean Meta Elab Tactic

meta initialize heavyHeadHookRef : IO.Ref (Name → Bool) ← IO.mkRef fun _ => false

/-- Register an additional predicate recognizing heavy spatial/domain head constants to prune
in `c0_grind` / `c0_omega` / `c0_bv_bit_grind` / `c0_bv_pack`. -/
meta def registerHeavyHead (p : Name → Bool) : IO Unit :=
  heavyHeadHookRef.modify fun prev n => prev n || p n

private meta def isSpatialOrAstConst (nm : Name) : Bool :=
  match nm with
  | `Mem | `Std.ExtHashMap | `Std.ExtHashMap.sep | `Std.ExtHashMap.emp
  | `Std.ExtHashMap.union | `Std.ExtHashMap.inter | `List.At
  | `LeanQbe.T.cell | `LeanQbe.T.cell64 | `LeanQbe.T.array | `LeanQbe.T.array64
  | `LeanQbe.T.bytes | `LeanQbe.T.region
  | `LeanQbe.T.loadVal | `LeanQbe.T.storeMem | `LeanQbe.T.storeOk
  | `LeanQbe.T.wp | `LeanQbe.T.Func.wp | `LeanQbe.T.Func.spec | `LeanQbe.T.Closed
  | `LeanQbe.T.Op.wp | `LeanQbe.T.Op | `LeanQbe.T.Expr | `LeanQbe.T.Blocks
  | `LeanQbe.T.Func | `LeanQbe.T.Fn | `LeanQbe.T.Module | `LeanQbe.T.Env
  | `LeanQbe.T.Env.ofTable | `LeanQbe.T.Env.Has | `LeanQbe.T.Env.Sat
  | `LeanQbe.T.SegCert | `LeanQbe.T.Spec | `LeanQbe.T.Post | `LeanQbe.T.XPost
  | `LeanQbe.T.Cont | `LeanQbe.T.TableImpl | `LeanQbe.T.SpecEntry
  | `LeanQbe.T.SpecEntry.Impl => true
  | _ =>
    (`LeanQbe.T.SepTree).isPrefixOf nm || (`LeanQbe.T.SlabChain).isPrefixOf nm ||
    (`LeanQbe.T.SlabSeg).isPrefixOf nm || (`LeanQbe.T.Frontend.C0).isPrefixOf nm

private meta def exprHasHeavy (extra : Name → Bool) (heavy : FVarIdSet) (e : Lean.Expr) : Bool :=
  (e.find? fun
    | .const nm _ => isSpatialOrAstConst nm || extra nm
    | .fvar fid => heavy.contains fid
    | _ => false).isSome

private meta def isPrimitiveHead (e : Lean.Expr) : Bool :=
  match e.consumeMData.getAppFn with
  | .const nm _ =>
    nm == ``Nat || nm == ``Int || nm == ``Bool || nm == ``BitVec ||
    nm == ``Eq || nm == ``LE.le || nm == ``LT.lt || nm == ``Ne ||
    nm == ``And || nm == ``Or || nm == ``Not || nm == ``Iff
  | _ => false

private meta def isHeavyDecl (extra : Name → Bool) (heavy : FVarIdSet) (decl : LocalDecl) :
    MetaM Bool := do
  let ty ← instantiateMVars decl.type
  if exprHasHeavy extra heavy ty then return true
  if !isPrimitiveHead ty then
    if exprHasHeavy extra heavy (← whnfR ty) then return true
  if decl.isLet then
    return exprHasHeavy extra heavy (← instantiateMVars decl.value)
  return false

private meta partial def collectFVars (e : Lean.Expr) (acc : FVarIdSet) : FVarIdSet :=
  if !e.hasFVar then acc else
  match e with
  | .fvar fid => acc.insert fid
  | .app f a => collectFVars a (collectFVars f acc)
  | .lam _ t b _ | .forallE _ t b _ => collectFVars b (collectFVars t acc)
  | .letE _ t v b _ => collectFVars b (collectFVars v (collectFVars t acc))
  | .mdata _ b | .proj _ _ b => collectFVars b acc
  | _ => acc

private meta partial def collectSyntaxIdents (stx : Syntax) (acc : NameSet) : NameSet :=
  match stx with
  | .ident _ _ val _ => acc.insert val
  | .node _ _ args => args.foldl (fun s a => collectSyntaxIdents a s) acc
  | _ => acc

private meta def depClosure (lctx : LocalContext) (seeds : FVarIdSet) : FVarIdSet := Id.run do
  let mut closed := seeds
  let mut stack := seeds.toArray
  while !stack.isEmpty do
    let some fid := stack.back? | break
    stack := stack.pop
    if let some d := lctx.find? fid then
      for f in collectFVars d.type (if d.isLet then collectFVars d.value {} else {}) do
        if !closed.contains f then
          closed := closed.insert f; stack := stack.push f
  return closed

/-- Prune spatial `Mem 64` / `⋆` / `SepTree` / `SlabChain`, `wp` / `Env` / `Expr` / C0 AST, and
unreferenced local declarations while keeping all pure `Prop` hypotheses and dependencies. -/
private meta def pruneC0Goal (mvar : MVarId) (paramStxs : Array Syntax) : MetaM MVarId :=
  mvar.withContext do
    let extra ← heavyHeadHookRef.get
    let lctx ← getLCtx
    let mut heavy : FVarIdSet := {}
    for d in lctx do
      if !d.isImplementationDetail then
        if ← isHeavyDecl extra heavy d then
          heavy := heavy.insert d.fvarId
    let pNames := paramStxs.foldl (fun s stx => collectSyntaxIdents stx s) {}
    let mut seeds := collectFVars (← instantiateMVars (← mvar.getType)) {}
    for d in lctx do
      if !d.isImplementationDetail && !heavy.contains d.fvarId then
        if (← isProp d.type) || d.binderInfo == .instImplicit || pNames.contains d.userName then
          seeds := seeds.insert d.fvarId
    let keep := depClosure lctx seeds
    let mut toClear : Array FVarId := #[]
    for d in lctx do
      if !d.isImplementationDetail && !keep.contains d.fvarId then
        toClear := toClear.push d.fvarId
    if toClear.isEmpty then return mvar else mvar.tryClearMany toClear

/-! ## 4. Bitmask Literal `getLsbD` Decomposition & Bound Projection -/

private meta partial def evalClosedBvLit? (e : Lean.Expr) (fuel : Nat := 16) :
    MetaM (Option (Nat × Nat)) := do
  if fuel == 0 then return none
  let e := e.consumeMData
  if e.isAppOfArity ``BitVec.ofNat 2 then
    let some w ← Meta.getNatValue? (e.getArg! 0) | return none
    unless w ≤ 64 do return none
    let some n ← Meta.getNatValue? (e.getArg! 1) | return none
    return some (w, n % 2 ^ w)
  if e.isAppOfArity ``OfNat.ofNat 3 then
    let ty ← whnfR (e.getArg! 0)
    if ty.isAppOfArity ``BitVec 1 then
      let some w ← Meta.getNatValue? ty.appArg! | return none
      unless w ≤ 64 do return none
      let some n ← Meta.getNatValue? (e.getArg! 1) | return none
      return some (w, n % 2 ^ w)
  for (fnNm, tyNm, w) in #[(``UInt8.toBitVec, ``UInt8, 8), (``UInt16.toBitVec, ``UInt16, 16),
      (``UInt32.toBitVec, ``UInt32, 32), (``UInt64.toBitVec, ``UInt64, 64)] do
    if e.isAppOfArity fnNm 1 then
      let u := e.appArg!.consumeMData
      if u.isAppOfArity ``OfNat.ofNat 3 then
        if (← whnfR (u.getArg! 0)).isConstOf tyNm then
          if let some n ← Meta.getNatValue? (u.getArg! 1) then return some (w, n % 2 ^ w)
      if u.isAppOfArity (tyNm ++ `ofNat) 1 then
        if let some n ← Meta.getNatValue? u.appArg! then return some (w, n % 2 ^ w)
  if e.isAppOfArity ``BitVec.allOnes 1 then
    let some w ← Meta.getNatValue? e.appArg! | return none
    unless w ≤ 64 do return none
    return some (w, 2 ^ w - 1)
  if e.isAppOfArity ``Complement.complement 3 then
    let some (w, v) ← evalClosedBvLit? (e.getArg! 2) (fuel - 1) | return none
    return some (w, (2 ^ w - 1) - v)
  let evalBin (op : Nat → Nat → Nat) : MetaM (Option (Nat × Nat)) := do
    let some (w1, v1) ← evalClosedBvLit? (e.getArg! 4) (fuel - 1) | return none
    let some (w2, v2) ← evalClosedBvLit? (e.getArg! 5) (fuel - 1) | return none
    return if w1 == w2 then some (w1, op v1 v2) else none
  if e.isAppOfArity ``HAnd.hAnd 6 then return ← evalBin (· &&& ·)
  if e.isAppOfArity ``HOr.hOr 6 then return ← evalBin (· ||| ·)
  if e.isAppOfArity ``HXor.hXor 6 then return ← evalBin (· ^^^ ·)
  if e.isAppOfArity ``HMod.hMod 6 then
    return ← evalBin (fun a b => if b == 0 then a else a % b)
  if e.isAppOfArity ``HShiftLeft.hShiftLeft 6 || e.isAppOfArity ``HShiftRight.hShiftRight 6 then
    let some (w, v) ← evalClosedBvLit? (e.getArg! 4) (fuel - 1) | return none
    let k? ← match ← Meta.getNatValue? (e.getArg! 5) with
      | some k => pure (some k)
      | none => pure ((← evalClosedBvLit? (e.getArg! 5) (fuel - 1)).map (·.2))
    let some k := k? | return none
    let res :=
      if k ≥ w then 0
      else if e.isAppOfArity ``HShiftLeft.hShiftLeft 6 then (v <<< k) % 2 ^ w else v >>> k
    return some (w, res)
  if let .const nm us := e then
    if !(← isIrreducible nm) then
      if let some (.defnInfo info) := (← getEnv).find? nm then
        if info.safety == .safe && info.levelParams.length == us.length then
          return ← evalClosedBvLit?
            (info.value.instantiateLevelParams info.levelParams us) (fuel - 1)
  let e' ← whnfR e
  if e' != e then evalClosedBvLit? e' (fuel - 1) else return none

private meta def bitRuns (w v : Nat) : List (Nat × Nat) := Id.run do
  let mut runs : List (Nat × Nat) := []
  let mut i : Nat := 0
  while i < w do
    if v.testBit i then
      let lo := i
      while i < w && v.testBit i do i := i + 1
      runs := runs ++ [(lo, i - lo)]
    else i := i + 1
  return runs

/-- Kernel-sound pre-simproc decomposing closed `BitVec w` (`w ≤ 64`) mask `getLsbD` terms into
linear `Nat` bit-range predicates via `Eq.refl`. -/
simproc_decl bvLitGetLsbDSimproc (BitVec.getLsbD _ _) := fun e => do
  if e.hasLooseBVars || !e.isAppOfArity ``BitVec.getLsbD 3 then return .continue
  let (wE, xE, jE) := (e.getArg! 0, e.getArg! 1, e.getArg! 2)
  let some w ← Meta.getNatValue? wE | return .continue
  unless w ≤ 64 do return .continue
  let some (wx, v) ← evalClosedBvLit? xE | return .continue
  unless wx == w do return .continue
  let runs := bitRuns w v
  let tRefl := mkEqRefl (mkConst ``Bool.true)
  match runs with
  | [] =>
    unless ← withDefault (isDefEq xE (mkApp2 (mkConst ``BitVec.ofNat) wE (mkNatLit 0))) do
      return .continue
    let prf := mkApp4 (mkConst ``bv_getLsbD_lit_zero) wE xE (← mkEqRefl xE) jE
    return .done { expr := mkConst ``Bool.false, proof? := some prf }
  | [(0, len)] =>
    if len == w then
      unless ← withDefault (isDefEq xE (mkApp (mkConst ``BitVec.allOnes) wE)) do return .continue
      let rhs ← mkDecide (← mkAppM ``LT.lt #[jE, wE])
      let prf := mkApp4 (mkConst ``bv_getLsbD_lit_allOnes) wE xE (← mkEqRefl xE) jE
      return .done { expr := rhs, proof? := some prf }
    let lenE := mkNatLit len
    unless ← withDefault (isDefEq xE (mkApp2 (mkConst ``BitVec.ofNat) wE (mkNatLit (2 ^ len - 1))))
      do return .continue
    let rhs ← mkDecide (← mkAppM ``LT.lt #[jE, lenE])
    let prf := mkAppN (mkConst ``bv_getLsbD_lit_low) #[wE, lenE, xE, ← mkEqRefl xE, ← tRefl, jE]
    return .done { expr := rhs, proof? := some prf }
  | [(k, 1)] =>
    let kE := mkNatLit k
    unless ← withDefault (isDefEq xE (mkApp2 (mkConst ``BitVec.ofNat) wE (mkNatLit (2 ^ k)))) do
      return .continue
    let rhs ← mkDecide (← mkEq jE kE)
    let prf := mkAppN (mkConst ``bv_getLsbD_lit_bit) #[wE, kE, xE, ← mkEqRefl xE, ← tRefl, jE]
    return .done { expr := rhs, proof? := some prf }
  | [(lo, len)] =>
    let (loE, lenE) := (mkNatLit lo, mkNatLit len)
    unless ← withDefault (isDefEq xE
        (mkApp2 (mkConst ``BitVec.ofNat) wE (mkNatLit ((2 ^ len - 1) <<< lo)))) do
      return .continue
    let hiE ← mkAppM ``HAdd.hAdd #[loE, lenE]
    let prop ← mkAppM ``And #[← mkAppM ``LE.le #[loE, jE], ← mkAppM ``LT.lt #[jE, hiE]]
    let rhs ← mkDecide prop
    let prf := mkAppN (mkConst ``bv_getLsbD_lit_range)
      #[wE, loE, lenE, xE, ← mkEqRefl xE, ← tRefl, jE]
    return .done { expr := rhs, proof? := some prf }
  | (lo, len) :: _ =>
    if runs.length > 16 then return .continue
    let headVal := (2 ^ len - 1) <<< lo
    let tailVal := v ^^^ headVal
    let (aNat, bNat) := (mkNatLit headVal, mkNatLit tailVal)
    let aE := mkApp2 (mkConst ``BitVec.ofNat) wE aNat
    let bE := mkApp2 (mkConst ``BitVec.ofNat) wE bNat
    let targetBv := mkApp2 (mkConst ``BitVec.ofNat) wE (← mkAppM ``HOr.hOr #[aNat, bNat])
    unless ← withDefault (isDefEq xE targetBv) do return .continue
    let rhs := mkApp2 (mkConst ``Bool.or)
      (mkApp3 (mkConst ``BitVec.getLsbD) wE aE jE) (mkApp3 (mkConst ``BitVec.getLsbD) wE bE jE)
    let prf := mkAppN (mkConst ``bv_getLsbD_lit_or) #[wE, aNat, bNat, xE, ← mkEqRefl xE, jE]
    return .visit { expr := rhs, proof? := some prf }

private meta def extractTwoPowExp? (e : Lean.Expr) : MetaM (Option Lean.Expr) := do
  let e := e.consumeMData
  if e.isAppOfArity ``HPow.hPow 6 then
    if (← Meta.getNatValue? (e.getArg! 4)) == some 2 then
      return some (e.getArg! 5)
  return none

private meta def evalNatOrBvToNat? (e : Lean.Expr) : MetaM (Option Nat) := do
  if let some n ← Meta.getNatValue? e then return some n
  let e := e.consumeMData
  if e.isAppOfArity ``BitVec.toNat 2 then
    return (← evalClosedBvLit? (e.getArg! 1)).map (·.2)
  return none

private meta def unwrapEq? (e : Lean.Expr) :
    MetaM (Option (Lean.Expr × Lean.Expr × Lean.Expr)) := do
  let e := (← instantiateMVars e).consumeMData
  if let some r := e.eq? then return some r
  return (← whnfR e).consumeMData.eq?

private meta def asBvToNat? (e : Lean.Expr) : Option (Lean.Expr × Lean.Expr) :=
  let e := e.consumeMData
  if e.isAppOfArity ``BitVec.toNat 2 then
    some (e.getArg! 0, e.getArg! 1)
  else if e.isAppOfArity ``UInt8.toNat 1 then
    some (mkNatLit 8, mkApp (mkConst ``UInt8.toBitVec) e.appArg!)
  else if e.isAppOfArity ``UInt16.toNat 1 then
    some (mkNatLit 16, mkApp (mkConst ``UInt16.toBitVec) e.appArg!)
  else if e.isAppOfArity ``UInt32.toNat 1 then
    some (mkNatLit 32, mkApp (mkConst ``UInt32.toBitVec) e.appArg!)
  else if e.isAppOfArity ``UInt64.toNat 1 then
    some (mkNatLit 64, mkApp (mkConst ``UInt64.toBitVec) e.appArg!)
  else none

private meta def tryExtractToNatBound (hExpr ty : Lean.Expr) :
    MetaM (Option (Lean.Expr × Lean.Expr × Lean.Expr)) := do
  let ty := ty.consumeMData
  let mkBnd (isLt : Bool) (lhs rhs hPrf : Lean.Expr) :
      MetaM (Option (Lean.Expr × Lean.Expr × Lean.Expr)) := do
    let some (wE, xE) := asBvToNat? lhs | return none
    if isLt then
      if let some kE ← extractTwoPowExp? rhs then
        return some (xE, kE, mkApp4 (mkConst ``bv_getLsbD_false_of_toNat_lt_two_pow) wE kE xE hPrf)
      if let some b ← evalNatOrBvToNat? rhs then
        if 0 < b && b ≤ 2 ^ 64 then
          let kE := mkNatLit (if b ≤ 1 then 0 else Nat.log2 (b - 1) + 1)
          return some (xE, kE, mkAppN (mkConst ``bv_getLsbD_false_of_toNat_lt_ble)
            #[wE, rhs, kE, xE, hPrf, ← mkEqRefl (mkConst ``Bool.true)])
    else
      let rhsC := rhs.consumeMData
      if rhsC.isAppOfArity ``HSub.hSub 6 then
        if (← Meta.getNatValue? (rhsC.getArg! 5)) == some 1 then
          if let some kE ← extractTwoPowExp? (rhsC.getArg! 4) then
            return some (xE, kE,
              mkApp4 (mkConst ``bv_getLsbD_false_of_toNat_le_two_pow_sub_one) wE kE xE hPrf)
      if let some b ← evalNatOrBvToNat? rhs then
        if b < 2 ^ 64 then
          let kE := mkNatLit (if b == 0 then 0 else Nat.log2 b + 1)
          return some (xE, kE, mkAppN (mkConst ``bv_getLsbD_false_of_toNat_le_ble)
            #[wE, rhs, kE, xE, hPrf, ← mkEqRefl (mkConst ``Bool.true)])
    return none
  let bvCmp (isLt : Bool) (fn : Name) (a b : Lean.Expr) := do
    mkBnd isLt (← mkAppM ``BitVec.toNat #[a]) (← mkAppM ``BitVec.toNat #[b])
      (← mkAppM fn #[hExpr])
  if ty.isAppOfArity ``LT.lt 4 then
    let α := ty.getArg! 0
    if α.isConstOf ``Nat then return ← mkBnd true (ty.getArg! 2) (ty.getArg! 3) hExpr
    if (← whnfR α).isAppOfArity ``BitVec 1 then
      return ← bvCmp true ``bv_toNat_lt_of_lt (ty.getArg! 2) (ty.getArg! 3)
  if ty.isAppOfArity ``GT.gt 4 && (ty.getArg! 0).isConstOf ``Nat then
    return ← mkBnd true (ty.getArg! 3) (ty.getArg! 2) hExpr
  if ty.isAppOfArity ``LE.le 4 then
    let α := ty.getArg! 0
    if α.isConstOf ``Nat then return ← mkBnd false (ty.getArg! 2) (ty.getArg! 3) hExpr
    if (← whnfR α).isAppOfArity ``BitVec 1 then
      return ← bvCmp false ``bv_toNat_le_of_le (ty.getArg! 2) (ty.getArg! 3)
  if ty.isAppOfArity ``GE.ge 4 && (ty.getArg! 0).isConstOf ``Nat then
    return ← mkBnd false (ty.getArg! 3) (ty.getArg! 2) hExpr
  if let some (_, lhs, rhs) ← unwrapEq? ty then
    if rhs.consumeMData.isConstOf ``Bool.true then
      let lhs := lhs.consumeMData
      if lhs.isAppOfArity ``BitVec.ult 3 then
        return ← bvCmp true ``bv_toNat_lt_of_ult (lhs.getArg! 1) (lhs.getArg! 2)
      if lhs.isAppOfArity ``BitVec.ule 3 then
        return ← bvCmp false ``bv_toNat_le_of_ule (lhs.getArg! 1) (lhs.getArg! 2)
  return none

private meta def injectBitHyps (mvar : MVarId) : MetaM (MVarId × Array FVarId) :=
  mvar.withContext do
    let decls := (← getLCtx).decls.toArray.filterMap id
    let mut cur := mvar
    let mut eqHyps : Array FVarId := #[]
    let mut seenBnd : Std.HashSet (Lean.Expr × Lean.Expr) := {}
    let mut idx : Nat := 0
    for d in decls do
      if d.isImplementationDetail then continue
      let ty ← cur.withContext do instantiateMVars d.type
      let mut handled := false
      if let some (α, lhs, rhs) ← cur.withContext (unwrapEq? ty) then
        let αR ← cur.withContext do whnfR α
        if αR.isAppOfArity ``BitVec 1 && !(lhs.isFVar && rhs.isFVar) && lhs != rhs then
          let wE := αR.appArg!
          let bitEqTy ← cur.withContext do
            withLocalDeclD `_j (mkConst ``Nat) fun j => do
              mkForallFVars #[j] (← mkEq (mkApp3 (mkConst ``BitVec.getLsbD) wE lhs j)
                (mkApp3 (mkConst ``BitVec.getLsbD) wE rhs j))
          let bitEqPrf ← cur.withContext do
            withLocalDeclD `_j (mkConst ``Nat) fun j => do
              let f ← withLocalDeclD `_z α fun z =>
                mkLambdaFVars #[z] (mkApp3 (mkConst ``BitVec.getLsbD) wE z j)
              mkLambdaFVars #[j] (← mkCongrArg f d.toExpr)
          cur ← cur.assert (Name.mkSimple s!"_c0_bit_eq_{idx}") bitEqTy bitEqPrf
          let (fid, cur') ← cur.intro1P
          cur := cur'; eqHyps := eqHyps.push fid; idx := idx + 1; handled := true
      if !handled then
        if let some (xE, kE, prf) ← cur.withContext (tryExtractToNatBound d.toExpr ty) then
          if !seenBnd.contains (xE, kE) then
            seenBnd := seenBnd.insert (xE, kE)
            cur ← cur.assert (Name.mkSimple s!"_c0_bit_bnd_{idx}")
              (← cur.withContext (inferType prf)) prf
            let (_, cur') ← cur.intro1P
            cur := cur'; idx := idx + 1
    return (cur, eqHyps)

private meta def bitGetLsbDConstNames : Array Name := #[
  ``BitVec.getLsbD_and, ``BitVec.getLsbD_or, ``BitVec.getLsbD_xor, ``BitVec.getLsbD_not,
  ``BitVec.getLsbD_shiftLeft, ``BitVec.getLsbD_ushiftRight, ``BitVec.getLsbD_sshiftRight,
  ``BitVec.shiftLeft_eq', ``BitVec.ushiftRight_eq', ``BitVec.sshiftRight_eq',
  ``BitVec.getLsbD_setWidth, ``BitVec.getLsbD_setWidth',
  ``BitVec.getLsbD_signExtend, ``BitVec.msb_eq_getLsbD_last,
  ``BitVec.getLsbD_extractLsb, ``BitVec.getLsbD_extractLsb', ``BitVec.getLsbD_append,
  ``BitVec.getLsbD_zero, ``BitVec.getLsbD_one, ``BitVec.getLsbD_allOnes, ``BitVec.getLsbD_ofNat,
  ``Nat.testBit_and, ``Nat.testBit_or, ``Nat.testBit_xor,
  ``Nat.testBit_shiftLeft, ``Nat.testBit_shiftRight,
  ``Nat.testBit_two_pow_sub_one, ``Nat.testBit_mod_two_pow, ``Nat.testBit_two_pow,
  ``Nat.zero_testBit,
  ``UInt8.toBitVec_and, ``UInt8.toBitVec_or, ``UInt8.toBitVec_xor, ``UInt8.toBitVec_not,
  ``UInt8.toBitVec_shiftLeft, ``UInt8.toBitVec_shiftRight,
  ``UInt8.toBitVec_zero, ``UInt8.toBitVec_one, ``UInt8.toBitVec_ofNat, ``UInt8.toBitVec_ofNat',
  ``UInt8.toBitVec_toUInt16, ``UInt8.toBitVec_toUInt32, ``UInt8.toBitVec_toUInt64,
  ``UInt16.toBitVec_and, ``UInt16.toBitVec_or, ``UInt16.toBitVec_xor, ``UInt16.toBitVec_not,
  ``UInt16.toBitVec_shiftLeft, ``UInt16.toBitVec_shiftRight,
  ``UInt16.toBitVec_zero, ``UInt16.toBitVec_one, ``UInt16.toBitVec_ofNat, ``UInt16.toBitVec_ofNat',
  ``UInt16.toBitVec_toUInt8, ``UInt16.toBitVec_toUInt32, ``UInt16.toBitVec_toUInt64,
  ``UInt32.toBitVec_and, ``UInt32.toBitVec_or, ``UInt32.toBitVec_xor, ``UInt32.toBitVec_not,
  ``UInt32.toBitVec_shiftLeft, ``UInt32.toBitVec_shiftRight,
  ``UInt32.toBitVec_zero, ``UInt32.toBitVec_one, ``UInt32.toBitVec_ofNat, ``UInt32.toBitVec_ofNat',
  ``UInt32.toBitVec_toUInt8, ``UInt32.toBitVec_toUInt16, ``UInt32.toBitVec_toUInt64,
  ``UInt64.toBitVec_and, ``UInt64.toBitVec_or, ``UInt64.toBitVec_xor, ``UInt64.toBitVec_not,
  ``UInt64.toBitVec_shiftLeft, ``UInt64.toBitVec_shiftRight,
  ``UInt64.toBitVec_zero, ``UInt64.toBitVec_one, ``UInt64.toBitVec_ofNat, ``UInt64.toBitVec_ofNat',
  ``UInt64.toBitVec_toUInt8, ``UInt64.toBitVec_toUInt16, ``UInt64.toBitVec_toUInt32
]

private meta structure SimpKitKey where
  mainModule : Name
  numModules : Nat
  deriving BEq, Nonempty

private meta structure SimpKitEntry where
  key      : SimpKitKey
  thms     : SimpTheorems
  simprocs : Simp.Simprocs
  deriving Nonempty

private meta initialize bitSimpKitRef : IO.Ref (Option SimpKitEntry) ← IO.mkRef none

private meta def getOrBuildSimpKit (ref : IO.Ref (Option SimpKitEntry))
    (constNames : Array Name) (simprocName : Name) (post : Bool) :
    MetaM (SimpTheorems × Simp.Simprocs) := do
  let env ← getEnv
  -- Read only eager header fields so async elaboration branches are never blocked.
  let key : SimpKitKey := {
    mainModule := env.header.mainModule
    numModules := env.header.moduleNames.size
  }
  if let some e ← ref.get then
    if e.key == key then
      return (e.thms, e.simprocs)
  let mut thms : SimpTheorems := {}
  for c in constNames do
    thms ← thms.addConst c
  let simprocs ← ({} : Simp.Simprocs).add simprocName post
  let entry : SimpKitEntry := { key, thms, simprocs }
  ref.modifyGet fun
    | some e =>
      if e.key == key then ((e.thms, e.simprocs), some e)
      else ((thms, simprocs), some entry)
    | none => ((thms, simprocs), some entry)

private meta def runSimpKitGoal (mvar : MVarId) (ref : IO.Ref (Option SimpKitEntry))
    (constNames : Array Name) (simprocName : Name) (post : Bool) (maxSteps : Nat)
    (hyps : Array FVarId) : MetaM (Option MVarId) :=
  mvar.withContext do
    let (thms, simprocs) ← getOrBuildSimpKit ref constNames simprocName post
    let ctx ← Simp.mkContext
      (config := { failIfUnchanged := false, zeta := true, zetaDelta := true, maxSteps })
      (simpTheorems := #[thms])
    let (res?, _) ← simpGoal mvar ctx #[simprocs] (simplifyTarget := true) (fvarIdsToSimp := hyps)
    return res?.map (·.2)

private meta def runBitGetLsbDSimp (mvar : MVarId) (hyps : Array FVarId) :
    MetaM (Option MVarId) :=
  runSimpKitGoal mvar bitSimpKitRef bitGetLsbDConstNames ``bvLitGetLsbDSimproc false 100000 hyps

/-! ## 5. `c0_grind`, `c0_bv_bit_grind`, `c0_bv_pack`, and `c0_omega` Tactics -/

/-- Spatial-pruning `grind` for C0 WP proofs: clears `Mem 64` / `⋆` / `SepTree` / `SlabChain` /
`wp` / `Env` / `Expr` / C0 AST hypotheses and unreferenced FVars while keeping all pure `Prop`
hypotheses, then invokes `grind` with `hom := true`. -/
syntax (name := c0Grind) "c0_grind" Parser.Tactic.optConfig
  (" [" withoutPosition(Parser.Tactic.grindParam,*) "]")? : tactic

/-- Spatial-pruning `omega` for C0 WP proofs: clears `Mem 64` / `⋆` / `SepTree` / `SlabChain` /
`wp` / `Env` / `Expr` / C0 AST hypotheses and unreferenced FVars while keeping all pure `Prop`
hypotheses, then invokes `omega`. -/
syntax (name := c0Omega) "c0_omega" Parser.Tactic.optConfig : tactic

/-- Bit-extensional spatial-pruning `grind` for packed-word, clause-header, and ModRM/SIB/REX
bitfield equalities (`std3` axioms only). Prunes spatial/AST context, applies
`BitVec.eq_of_getLsbD_eq`, projects bit bounds and concrete bitmasks, and closes via `grind`. -/
syntax (name := c0BvBitGrind) "c0_bv_bit_grind" Parser.Tactic.optConfig
  (" [" withoutPosition(Parser.Tactic.grindParam,*) "]")? : tactic

/-- Bitfield pack/unpack & `.toNat` bit-projection closer (`<= std3`). Combines `c0_bv_bit_grind`
with `(x &&& (2^k - 1)).toNat = x.toNat % 2^k` and `(x >>> k).toNat = x.toNat / 2^k` projection,
finite literal-domain splitting (`x = 0#w ∨ x = 1#w`), conjunction splitting, and bit-witness
disequality closure. -/
syntax (name := c0BvPack) "c0_bv_pack" Parser.Tactic.optConfig
  (" [" withoutPosition(Parser.Tactic.grindParam,*) "]")? : tactic

private meta def runGrindOnMain (ref : Syntax) (configStx : TSyntax ``Parser.Tactic.optConfig)
    (params? : Option (Syntax.TSepArray ``Parser.Tactic.grindParam ",")) : TacticM Unit := do
  let config ← elabGrindConfig configStx
  evalGrindCore ref { config with hom := true } none params? none (identity := `c0_grind)

elab_rules : tactic
  | `(tactic| c0_grind $configStx:optConfig $[ [ $params?:grindParam,* ] ]?) => do
    let paramRaw := params?.map (·.getElems.map (·.raw)) |>.getD #[]
    let g' ← pruneC0Goal (← getMainGoal) paramRaw
    replaceMainGoal [g']
    runGrindOnMain (← getRef) configStx params?

elab_rules : tactic
  | `(tactic| c0_omega%$tk $configStx:optConfig) => do
    let g' ← pruneC0Goal (← getMainGoal) #[]
    replaceMainGoal [g']
    evalTactic (← `(tactic| omega%$tk $configStx))

private meta def isBitEqConclusion (ty : Lean.Expr) : MetaM Bool :=
  forallTelescopeReducing ty fun _ body => do
    let some (α, _, _) ← unwrapEq? body | return false
    let αR ← whnfR α
    return αR.isAppOfArity ``BitVec 1 || αR.isConstOf ``UInt8 ||
      αR.isConstOf ``UInt16 || αR.isConstOf ``UInt32 || αR.isConstOf ``UInt64

private meta def runBitExtCore (g0 : MVarId) (ref : Syntax)
    (configStx : TSyntax ``Parser.Tactic.optConfig)
    (params? : Option (Syntax.TSepArray ``Parser.Tactic.grindParam ",")) : TacticM Unit := do
  let mut g := g0
  if let some (α, _, _) ← g.withContext (unwrapEq? (← g.getType)) then
    let αR ← g.withContext do whnfR α
    let uintEq? :=
      if αR.isConstOf ``UInt8 then some ``UInt8.eq_of_toBitVec_eq
      else if αR.isConstOf ``UInt16 then some ``UInt16.eq_of_toBitVec_eq
      else if αR.isConstOf ``UInt32 then some ``UInt32.eq_of_toBitVec_eq
      else if αR.isConstOf ``UInt64 then some ``UInt64.eq_of_toBitVec_eq
      else none
    if let some uEq := uintEq? then
      if let [g1] ← g.apply (mkConst uEq) then g := g1
  if let some (α, _, _) ← g.withContext (unwrapEq? (← g.getType)) then
    if (← g.withContext (whnfR α)).isAppOfArity ``BitVec 1 then
      let [gExt] ← g.apply (mkConst ``BitVec.eq_of_getLsbD_eq)
        | throwError "c0_bv_bit_grind: failed to apply BitVec.eq_of_getLsbD_eq"
      let (_, g1) ← gExt.intro1P
      let (_, g2) ← g1.intro1P
      let (g3, eqHyps) ← injectBitHyps g2
      match ← runBitGetLsbDSimp g3 eqHyps with
      | none => replaceMainGoal []; return
      | some g4 =>
        replaceMainGoal [g4]
        runGrindOnMain ref configStx params?
        return
  replaceMainGoal [g]
  runGrindOnMain ref configStx params?

elab_rules : tactic
  | `(tactic| c0_bv_bit_grind $configStx:optConfig $[ [ $params?:grindParam,* ] ]?) => do
    let paramRaw := params?.map (·.getElems.map (·.raw)) |>.getD #[]
    let mut g ← getMainGoal
    let tgt0 ← g.withContext do instantiateMVars (← g.getType)
    let tgt0C := tgt0.consumeMData
    let tgt0R := (← g.withContext (whnfR tgt0C)).consumeMData
    if tgt0C.isForall || tgt0C.isLet || tgt0R.isForall then
      if ← g.withContext (isBitEqConclusion tgt0C) then
        g := (← g.intros).2
    g ← pruneC0Goal g paramRaw
    runBitExtCore g (← getRef) configStx params?

/-- Post-simproc turning `x.toNat % D` and `x.toNat / D` for concrete power-of-two `D = 2 ^ k`
into `(x &&& BitVec.ofNat w (D - 1)).toNat` and `(x >>> k).toNat`, and lifting
`(x : BitVec w).toNat = c` (`c < 2 ^ w`) to `x = BitVec.ofNat w c`. -/
simproc_decl packNatProjSimproc (_) := fun e => do
  let e0 := e.consumeMData
  if e0.hasLooseBVars then return .continue
  let pow2Exp? (dE : Lean.Expr) : MetaM (Option (Nat × Nat)) := do
    let some d ← Meta.getNatValue? dE | return none
    if d > 0 && d ≤ 2 ^ 64 && (d &&& (d - 1)) == 0 then
      let k := d.log2
      if 2 ^ k == d then return some (d, k)
    return none
  if e0.isAppOfArity ``HMod.hMod 6 && (e0.getArg! 0).isConstOf ``Nat then
    let lhs := (e0.getArg! 4).consumeMData
    let rhs := e0.getArg! 5
    if lhs.isAppOfArity ``BitVec.toNat 2 then
      let wE := lhs.getArg! 0; let xE := lhs.getArg! 1
      if let some (d, k) ← pow2Exp? rhs then
        let maskE := mkApp2 (mkConst ``BitVec.ofNat) wE (mkNatLit (d - 1))
        let andE ← mkAppM ``HAnd.hAnd #[xE, maskE]
        let outE := mkApp2 (mkConst ``BitVec.toNat) wE andE
        let prf := mkAppN (mkConst ``bv_toNat_mod_const_eq_and)
          #[wE, rhs, mkNatLit k, xE, ← mkEqRefl rhs]
        return .done { expr := outE, proof? := some prf }
  if e0.isAppOfArity ``HDiv.hDiv 6 && (e0.getArg! 0).isConstOf ``Nat then
    let lhs := (e0.getArg! 4).consumeMData
    let rhs := e0.getArg! 5
    if lhs.isAppOfArity ``BitVec.toNat 2 then
      let wE := lhs.getArg! 0; let xE := lhs.getArg! 1
      if let some (_, k) ← pow2Exp? rhs then
        let shE ← mkAppM ``HShiftRight.hShiftRight #[xE, mkNatLit k]
        let outE := mkApp2 (mkConst ``BitVec.toNat) wE shE
        let prf := mkAppN (mkConst ``bv_toNat_div_const_eq_ushr)
          #[wE, rhs, mkNatLit k, xE, ← mkEqRefl rhs]
        return .done { expr := outE, proof? := some prf }
  if let some (α, lhs, rhs) := e0.eq? then
    if α.isConstOf ``Nat then
      let l0 := lhs.consumeMData; let r0 := rhs.consumeMData
      if l0.isAppOfArity ``BitVec.toNat 2 && !r0.isAppOfArity ``BitVec.toNat 2 then
        let wE := l0.getArg! 0; let xE := l0.getArg! 1
        if let some w ← Meta.getNatValue? wE then
          if w ≤ 64 then
            if let some c ← Meta.getNatValue? r0 then
              if c < 2 ^ w && r0 == mkNatLit c then
                let bvLit := mkApp2 (mkConst ``BitVec.ofNat) wE r0
                let outE ← mkEq xE bvLit
                let prf := mkAppN (mkConst ``bv_toNat_eq_ofNat_eq)
                  #[wE, r0, xE, ← mkEqRefl (mkConst ``Bool.true)]
                return .done { expr := outE, proof? := some prf }
      if r0.isAppOfArity ``BitVec.toNat 2 && !l0.isAppOfArity ``BitVec.toNat 2 then
        let wE := r0.getArg! 0; let xE := r0.getArg! 1
        if let some w ← Meta.getNatValue? wE then
          if w ≤ 64 then
            if let some c ← Meta.getNatValue? l0 then
              if c < 2 ^ w && l0 == mkNatLit c then
                let bvLit := mkApp2 (mkConst ``BitVec.ofNat) wE l0
                let outE ← mkEq bvLit xE
                let prf := mkAppN (mkConst ``bv_ofNat_eq_toNat_eq)
                  #[wE, l0, xE, ← mkEqRefl (mkConst ``Bool.true)]
                return .done { expr := outE, proof? := some prf }
  return .continue

private meta initialize packSimpKitRef : IO.Ref (Option SimpKitEntry) ← IO.mkRef none

private meta def packToNatConstNames : Array Name := #[
  ``bv_toNat_mod_two_pow_eq_and,
  ``bv_toNat_div_two_pow_eq_ushr,
  ``bv_toNat_and_const_eq,
  ``uint8_toNat_eq_toBitVec_toNat,
  ``uint16_toNat_eq_toBitVec_toNat,
  ``uint32_toNat_eq_toBitVec_toNat,
  ``uint64_toNat_eq_toBitVec_toNat
]

private meta def runPackToNatSimp (mvar : MVarId) : MetaM (Option MVarId) :=
  mvar.withContext do
    let mut hyps : Array FVarId := #[]
    for d in (← getLCtx) do
      if d.isImplementationDetail || d.isAuxDecl then continue
      let ty ← instantiateMVars d.type
      if let some (α, _, _) := ty.consumeMData.eq? then
        if α.isConstOf ``Nat then
          hyps := hyps.push d.fvarId
    runSimpKitGoal mvar packSimpKitRef packToNatConstNames ``packNatProjSimproc true 50000 hyps

private meta def reduceNatToNatEqGoal (g : MVarId) : MetaM MVarId :=
  g.withContext do
    let some (α, lhs, rhs) ← unwrapEq? (← g.getType) | return g
    if !α.isConstOf ``Nat then return g
    let l0 := lhs.consumeMData; let r0 := rhs.consumeMData
    if !l0.isAppOfArity ``BitVec.toNat 2 || !r0.isAppOfArity ``BitVec.toNat 2 then return g
    let (w1E, aE) := (l0.getArg! 0, l0.getArg! 1)
    let (w2E, bE) := (r0.getArg! 0, r0.getArg! 1)
    if ← withDefault (isDefEq w1E w2E) then
      let newTy ← mkEq aE bE
      let mNew ← mkFreshExprSyntheticOpaqueMVar newTy
      let f ← withLocalDeclD `_z (mkApp (mkConst ``BitVec) w1E) fun z =>
        mkLambdaFVars #[z] (mkApp2 (mkConst ``BitVec.toNat) w1E z)
      g.assign (← mkCongrArg f mNew)
      return mNew.mvarId!
    let some w1 ← Meta.getNatValue? w1E | return g
    let some w2 ← Meta.getNatValue? w2E | return g
    if w1 ≤ w2 then
      let aWide := mkApp3 (mkConst ``BitVec.setWidth) w1E w2E aE
      let newTy ← mkEq aWide bE
      let mNew ← mkFreshExprSyntheticOpaqueMVar newTy
      let f ← withLocalDeclD `_z (mkApp (mkConst ``BitVec) w2E) fun z =>
        mkLambdaFVars #[z] (mkApp2 (mkConst ``BitVec.toNat) w2E z)
      let pfWide ← mkCongrArg f mNew
      let pfLift := mkAppN (mkConst ``bv_toNat_eq_setWidth_toNat)
        #[w1E, w2E, aE, ← mkEqRefl (mkConst ``Bool.true)]
      g.assign (← mkEqTrans pfLift pfWide)
      return mNew.mvarId!
    else
      let bWide := mkApp3 (mkConst ``BitVec.setWidth) w2E w1E bE
      let newTy ← mkEq aE bWide
      let mNew ← mkFreshExprSyntheticOpaqueMVar newTy
      let f ← withLocalDeclD `_z (mkApp (mkConst ``BitVec) w1E) fun z =>
        mkLambdaFVars #[z] (mkApp2 (mkConst ``BitVec.toNat) w1E z)
      let pfWide ← mkCongrArg f mNew
      let pfLift := mkAppN (mkConst ``bv_toNat_eq_setWidth_toNat)
        #[w2E, w1E, bE, ← mkEqRefl (mkConst ``Bool.true)]
      g.assign (← mkEqTrans pfWide (← mkEqSymm pfLift))
      return mNew.mvarId!

private meta partial def matchLitOrHyp? (ty : Lean.Expr) (fuel : Nat := 4) :
    MetaM (Option (FVarId × Nat)) := do
  let ty := ty.consumeMData
  if ty.isAppOfArity ``Or 2 then
    if fuel == 0 then return none
    let some (fid1, n1) ← matchLitOrHyp? (ty.getArg! 0) (fuel - 1) | return none
    let some (fid2, n2) ← matchLitOrHyp? (ty.getArg! 1) (fuel - 1) | return none
    return if fid1 == fid2 && n1 + n2 ≤ 4 then some (fid1, n1 + n2) else none
  let some (α, lhs, rhs) ← unwrapEq? ty | return none
  let αR ← whnfR α
  if !(αR.isAppOfArity ``BitVec 1 || αR.isConstOf ``UInt8 || αR.isConstOf ``UInt16 ||
      αR.isConstOf ``UInt32 || αR.isConstOf ``UInt64) then return none
  let l0 := lhs.consumeMData
  if !l0.isFVar then return none
  if αR.isAppOfArity ``BitVec 1 then
    if (← evalClosedBvLit? rhs).isSome then return some (l0.fvarId!, 1)
  else if (← Meta.getNatValue? rhs).isSome || rhs.isAppOfArity ``OfNat.ofNat 3 then
    return some (l0.fvarId!, 1)
  return none

private meta partial def splitFiniteLitOrs (g : MVarId) (depth : Nat := 3) :
    MetaM (List MVarId) := do
  if depth == 0 then return [g]
  let cand? ← g.withContext do
    let tgtFVars := collectFVars (← instantiateMVars (← g.getType)) {}
    let mut found : Option FVarId := none
    for d in (← getLCtx) do
      if d.isImplementationDetail || d.isAuxDecl then continue
      let ty ← instantiateMVars d.type
      if ty.consumeMData.isAppOfArity ``Or 2 then
        if let some (xfid, _) ← matchLitOrHyp? ty then
          if tgtFVars.contains xfid then
            found := some d.fvarId
            break
    pure found
  let some orFid := cand? | return [g]
  let subgoals ← g.cases orFid
  let mut out : List MVarId := []
  for sg in subgoals do
    let mut cur := sg.mvarId
    if sg.fields.size == 1 && sg.fields[0]!.isFVar then
      cur ← try subst cur sg.fields[0]!.fvarId! catch _ => pure cur
    out := out ++ (← splitFiniteLitOrs cur (depth - 1))
  return out

private meta partial def splitAndGoals (g : MVarId) : MetaM (List MVarId) := do
  let ty := (← g.withContext (instantiateMVars (← g.getType))).consumeMData
  if ty.isAppOfArity ``And 2 then
    if let [g1, g2] ← g.apply (mkConst ``And.intro) then
      return (← splitAndGoals g1) ++ (← splitAndGoals g2)
  return [g]

private meta partial def collectMaskWitnessBits (w : Nat) (e : Lean.Expr)
    (acc : Array Nat) : MetaM (Array Nat) := do
  let e := e.consumeMData
  if let some (wx, v) ← evalClosedBvLit? e then
    if wx == w then
      let mut out := acc
      for (lo, len) in bitRuns w v do
        if lo < w && !out.contains lo then out := out.push lo
        if lo + len < w && !out.contains (lo + len) then out := out.push (lo + len)
      return out
  match e with
  | .app f a =>
    let acc ← collectMaskWitnessBits w f acc
    collectMaskWitnessBits w a acc
  | _ => return acc

private meta def tryCloseBvNe? (g : MVarId) (ref : Syntax)
    (configStx : TSyntax ``Parser.Tactic.optConfig)
    (params? : Option (Syntax.TSepArray ``Parser.Tactic.grindParam ",")) : TacticM Bool := do
  let tgt := (← g.withContext (instantiateMVars (← g.getType))).consumeMData
  let nePair? ← g.withContext do
    if tgt.isAppOfArity ``Ne 3 then
      return some (tgt.getArg! 0, tgt.getArg! 1, tgt.getArg! 2)
    if let some inner := tgt.not? then
      return ← unwrapEq? inner
    return none
  let some (α, _, _) := nePair? | return false
  let αR ← g.withContext do whnfR α
  let isWord := αR.isAppOfArity ``BitVec 1 || αR.isConstOf ``UInt8 ||
    αR.isConstOf ``UInt16 || αR.isConstOf ``UInt32 || αR.isConstOf ``UInt64
  if !isWord then return false
  let saved ← saveState
  try
    let (hFid, g1) ← g.intro1P
    let mut cur := g1
    let mut extraHyps : Array FVarId := #[]
    let bvEq? ← cur.withContext do
      let hDecl ← hFid.getDecl
      let some (_, lhs, rhs) ← unwrapEq? hDecl.type | return none
      if αR.isAppOfArity ``BitVec 1 then
        return some (αR.appArg!, lhs, rhs, hDecl.toExpr)
      let toBvFn? :=
        if αR.isConstOf ``UInt8 then some (8, ``UInt8.toBitVec)
        else if αR.isConstOf ``UInt16 then some (16, ``UInt16.toBitVec)
        else if αR.isConstOf ``UInt32 then some (32, ``UInt32.toBitVec)
        else if αR.isConstOf ``UInt64 then some (64, ``UInt64.toBitVec)
        else none
      let some (w, fn) := toBvFn? | return none
      let f ← withLocalDeclD `_u αR fun u => mkLambdaFVars #[u] (mkApp (mkConst fn) u)
      return some (mkNatLit w, mkApp (mkConst fn) lhs, mkApp (mkConst fn) rhs,
        ← mkCongrArg f hDecl.toExpr)
    if let some (wE, lhsBv, rhsBv, prfEq) := bvEq? then
      if let some w ← Meta.getNatValue? wE then
        if w > 0 && w ≤ 64 then
          let mut bits : Array Nat := #[0, w - 1]
          bits ← cur.withContext (collectMaskWitnessBits w lhsBv bits)
          bits ← cur.withContext (collectMaskWitnessBits w rhsBv bits)
          for idx in [:bits.size] do
            let b := bits[idx]!
            if b < w then
              let jE := mkNatLit b
              let prfBit ← cur.withContext do
                let f ← withLocalDeclD `_z (mkApp (mkConst ``BitVec) wE) fun z =>
                  mkLambdaFVars #[z] (mkApp3 (mkConst ``BitVec.getLsbD) wE z jE)
                mkCongrArg f prfEq
              let tyBit ← cur.withContext (inferType prfBit)
              cur ← cur.assert (Name.mkSimple s!"_c0_ne_bit_{idx}") tyBit prfBit
              let (bfid, cur') ← cur.intro1P
              cur := cur'; extraHyps := extraHyps.push bfid
    let (g2, eqHyps) ← injectBitHyps cur
    match ← runBitGetLsbDSimp g2 (eqHyps ++ extraHyps) with
    | none => replaceMainGoal []; return true
    | some g3 =>
      replaceMainGoal [g3]
      runGrindOnMain ref configStx params?
      return (← getUnsolvedGoals).isEmpty
  catch _ =>
    restoreState saved
    return false

private meta partial def isPackIntroTarget (ty : Lean.Expr) (sawBinder : Bool := false) :
    MetaM Bool := do
  let e := ty.consumeMData
  if e.isAppOfArity ``Ne 3 || e.not?.isSome then return sawBinder
  match e with
  | .forallE _ _ body _ =>
    withLocalDeclD `_x (e.bindingDomain!) fun x => isPackIntroTarget (body.instantiate1 x) true
  | .letE _ t v body _ =>
    withLetDecl `_x t v fun x => isPackIntroTarget (body.instantiate1 x) true
  | _ =>
    if !sawBinder then return false
    if e.isAppOfArity ``And 2 || e.isAppOfArity ``Ne 3 || e.not?.isSome then return true
    if (← unwrapEq? e).isSome then return true
    if e.isAppOfArity ``LT.lt 4 || e.isAppOfArity ``LE.le 4 ||
        e.isAppOfArity ``GT.gt 4 || e.isAppOfArity ``GE.ge 4 then return true
    return false

private meta partial def introPackBinders (g : MVarId) : MetaM MVarId := do
  let ty := (← g.withContext (instantiateMVars (← g.getType))).consumeMData
  if ty.isAppOfArity ``Ne 3 || ty.not?.isSome then return g
  if ty.isForall || ty.isLet then
    let (_, g') ← g.intro1P
    return ← introPackBinders g'
  return g

private meta def solveSinglePackGoal (g0 : MVarId) (ref : Syntax)
    (configStx : TSyntax ``Parser.Tactic.optConfig)
    (params? : Option (Syntax.TSepArray ``Parser.Tactic.grindParam ",")) : TacticM Unit := do
  let some g1 ← runPackToNatSimp g0 | do replaceMainGoal []; return
  let g2 ← reduceNatToNatEqGoal g1
  if ← tryCloseBvNe? g2 ref configStx params? then return
  runBitExtCore g2 ref configStx params?

elab_rules : tactic
  | `(tactic| c0_bv_pack $configStx:optConfig $[ [ $params?:grindParam,* ] ]?) => do
    let ref ← getRef
    let paramRaw := params?.map (·.getElems.map (·.raw)) |>.getD #[]
    let mut g ← getMainGoal
    let tgt0 ← g.withContext do instantiateMVars (← g.getType)
    if ← g.withContext (isPackIntroTarget tgt0) then
      g ← introPackBinders g
    g ← pruneC0Goal g paramRaw
    let andGoals ← splitAndGoals g
    let mut leafGoals : List MVarId := []
    for ag in andGoals do
      leafGoals := leafGoals ++ (← splitFiniteLitOrs ag)
    for lg in leafGoals do
      setGoals [lg]
      solveSinglePackGoal lg ref configStx params?
    setGoals []

end

end LeanQbe.T.C0Grind
