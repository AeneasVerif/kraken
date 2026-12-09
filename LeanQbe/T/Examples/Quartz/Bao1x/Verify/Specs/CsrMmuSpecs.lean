/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Arch.VexRiscv.CsrTrap
public import LeanQbe.T.Examples.Quartz.Bao1x.Arch.VexRiscv.Mmu

@[expose] public section

/-!
# Deep Sv32 MMU V2 & Privileged CSR Event-Patch Specifications
(`LeanQbe.T.Examples.Quartz.Bao1x.Verify.Specs.CsrMmuSpecs`)

Machine-checked (`<= std3`, `0` `sorry`, `0` `native_decide`, `0` warnings) architectural
specifications proved directly against the live silicon-CEC-verified Quartz V2 modules:
  - `LeanQbe.T.Examples.Quartz.Bao1x.Arch.VexRiscv.Mmu` (`831` FF, 32/32 CEC PASS, Decision 17
  `itlbFault`/`dtlbFault`)
  - `LeanQbe.T.Examples.Quartz.Bao1x.Arch.VexRiscv.CsrTrap` (`709` FF, 5/5 CEC PASS, Decision 16
  event-patch merge)

## Contents
1. **`Mmu` Deep Sv32 Translation, Flush/Drop & PTW Invariants:**
   - `sv32TagMatch_spec`, `tlbMatch_singleHit_spec`, `tlbMatch_miss_spec`
   - `sv32Translate_itlb_spec`, `sv32Translate_dtlb_spec` (4 KiB & 4 MiB superpages,
     `MXR`/`SUM`/user-page permissions, `isIoRangeHi3`, bypass identity, miss refill)
   - `mmu_tlbDropFaults_clears_exc` (`contextSwitching = 1 ∧ doRefill = 0` clears faulted ways)
   - `mmu_ptwState_isArch_preserved` (both `stepPtwBody` and `mmuNext` preserve `PtwState.isArch`)
2. **`CsrTrap` Deep Privileged & Decision 16 Event-Patch Specs:**
   - `csrTrap_wbTrapXret_spec` & `csrTrap_redirect_mutex` (exact 5-way redirect mutual
     exclusion + `wbRedo` override under `PrivMode.isArch`)
   - `csrTrap_eventPatchMerge_spec` (Decision 16 centerpiece directly on `csrTrapNextFn`:
     `MRET` incl. `MPRV` clear when `MPP ≠ M`, `SRET` incl. `MPRV` clear, M-trap entry,
     S-trap entry, and `mcycle`/`minstret` counter increments)
3. **Compile-time `!isUnsafe` & `<= std3` (`Lean.collectAxioms`) audit gate.**
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.Specs.CsrMmuSpecs

open LeanQbe.T.Examples.Quartz
open LeanQbe.T.Examples.Quartz.Backend
open LeanQbe.T.Examples.Quartz.Bao1x.Arch
open LeanQbe.T.Examples.Quartz.Bao1x.Arch.Soc.AddrMap
open LeanQbe.T.Examples.Quartz.Bao1x.Arch.VexRiscv

/-! ## 0. Shared 1-Bit & `QVec` Helpers -/

@[inline] def is1 (b : BitVec 1) : Bool := b != 0#1
@[inline] def b1 (p : Bool) : BitVec 1 := BitVec.ofBool p

private theorem bv1_ofBool_ne_zero (p : Bool) : (BitVec.ofBool p != 0#1) = p := by
  cases p <;> rfl

private theorem bv1_zero_ne_zero : (0#1 != 0#1) = false := rfl
private theorem bv1_one_ne_zero : (1#1 != 0#1) = true := rfl
private theorem bv1_notb_zero : BitVec.ofBool (0#1 == 0#1) = 1#1 := rfl
private theorem bv1_notb_one : BitVec.ofBool (1#1 == 0#1) = 0#1 := rfl
private theorem bv1_one_or (x : BitVec 1) : 1#1 ||| x = 1#1 := by revert x; decide
private theorem bv1_zero_or (x : BitVec 1) : 0#1 ||| x = x := by revert x; decide
private theorem bv1_one_and (x : BitVec 1) : 1#1 &&& x = x := by revert x; decide
private theorem bv1_ofBool_true : BitVec.ofBool true = 1#1 := rfl
private theorem bv1_ofBool_false : BitVec.ofBool false = 0#1 := rfl

private theorem qvec_getD_modify_same {α : Type} (d : α) :
    ∀ {n : Nat} (v : QVec α n) (i : Nat) (f : α → α), i < n →
      (v.modify i f).getD d i = f (v.getD d i)
  | 0, .nil, _, _, hi => absurd hi (Nat.not_lt_zero _)
  | _ + 1, .cons _ _, 0, _, _ => rfl
  | _ + 1, .cons _ tl, i + 1, f, hi => qvec_getD_modify_same d tl i f (Nat.lt_of_succ_lt_succ hi)

private theorem qvec_getD_modify_ne {α : Type} (d : α) :
    ∀ {n : Nat} (v : QVec α n) (i j : Nat) (f : α → α), i ≠ j →
      (v.modify i f).getD d j = v.getD d j
  | 0, .nil, _, _, _, _ => rfl
  | _ + 1, .cons _ _, 0, 0, _, hne => absurd rfl hne
  | _ + 1, .cons _ _, 0, _ + 1, _, _ => rfl
  | _ + 1, .cons _ _, _ + 1, 0, _, _ => rfl
  | _ + 1, .cons _ tl, i + 1, j + 1, f, hne =>
    qvec_getD_modify_ne d tl i j f (fun h => hne (congrArg Nat.succ h))

private theorem qMapArray_getD_lt {t : QType}
    (u : Nat → QExpr QType.interp QType.interpFn t → QEExpr QType.interp QType.interpFn t) :
    ∀ (n : Nat), n ≤ 8 →
      ∀ (a : QExpr QType.interp QType.interpFn (.array t 8)) (i : Nat), i < n →
        ((qMapArray 3 u n a).interp).getD t.default i =
          (u i (.var (a.interp.getD t.default i))).interp
  | 0, _, _, _, hi => absurd hi (Nat.not_lt_zero _)
  | k + 1, hk, a, i, hi => by
    dsimp only [qMapArray, QEExpr.interp, QExpr.interp, QPath.get, QPath.upd, QPath.plug,
      QBinop.interp]
    have hMod : (BitVec.ofNat 3 k).toNat = k := by
      simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le (Nat.lt_succ_self k) hk)]
    rw [hMod]
    by_cases hik : i < k
    · rw [qMapArray_getD_lt u k (Nat.le_of_succ_le hk) _ i hik]
      dsimp only [QExpr.interp]
      rw [qvec_getD_modify_ne t.default a.interp k i _ (Nat.ne_of_gt hik)]
    · have heq : i = k := by omega
      subst i
      have hNotMod : ∀ (m : Nat), m ≤ k →
          ∀ (x : QExpr QType.interp QType.interpFn (.array t 8)),
            ((qMapArray 3 u m x).interp).getD t.default k = x.interp.getD t.default k := by
        intro m
        induction m with
        | zero => intro _ x; rfl
        | succ m' ih =>
          intro hm x
          dsimp only [qMapArray, QEExpr.interp, QExpr.interp, QPath.get, QPath.upd, QPath.plug,
            QBinop.interp]
          have hM' : (BitVec.ofNat 3 m').toNat = m' := by
            simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : m' < 8)]
          rw [hM', ih (Nat.le_of_succ_le hm)]
          dsimp only [QExpr.interp]
          exact qvec_getD_modify_ne t.default x.interp m' k _ (by omega)
      rw [hNotMod k (Nat.le_refl k)]
      dsimp only [QExpr.interp]
      exact qvec_getD_modify_same t.default a.interp k _ (by omega)

/-! ## 1. `Mmu` Deep Sv32 Translation, Drop-Faults & PTW `isArch` Specs -/

section MmuSpecs

open LeanQbe.T.Examples.Quartz.Bao1x.Arch.VexRiscv.Mmu

/-- Plain-Lean Sv32 tag comparator (4 KiB page or 4 MiB superpage) on `Sv32Tag`. -/
def sv32TagMatchRef (tag : Sv32Tag.qtype.interp) (vaVpn1 vaVpn0 : BitVec 10) : BitVec 1 :=
  b1 (is1 tag.1 && (tag.2.2.1 == vaVpn1) && (is1 tag.2.1 || (tag.2.2.2.1 == vaVpn0)))

/-- **Theorem (`sv32TagMatch_spec`):** `sv32TagMatch` computes `sv32TagMatchRef`. -/
theorem sv32TagMatch_spec (tag : Sv32Tag.qtype.interp) (vaVpn1 vaVpn0 : BitVec 10) :
    (sv32TagMatch (var := QType.interp) (fn := QType.interpFn)
      (.var tag) (.var vaVpn1) (.var vaVpn0)).interp =
      sv32TagMatchRef tag vaVpn1 vaVpn0 := by
  rcases tag with ⟨valid, superPage, vpn1, vpn0, ⟨⟩⟩
  dsimp only [sv32TagMatch, sv32TagMatchRef, QExpr.interp, QPath.get,
    QType.structGetAt, QBinop.interp, is1, b1]
  have hBool : ∀ (a b : BitVec 1) (c d : Bool),
      (a &&& (BitVec.ofBool c &&& (b ||| BitVec.ofBool d))) =
        BitVec.ofBool ((a != 0#1) && c && ((b != 0#1) || d)) := by
    decide
  exact hBool valid superPage (vpn1 == vaVpn1) (vpn0 == vaVpn0)

/-- Indexed accessor into an 8-way `TlbWay` array. -/
def tlbWayGet (ways : (QType.array TlbWay.qtype 8).interp) (i : Fin 8) : TlbWay.qtype.interp :=
  ways.getD (QType.default TlbWay.qtype) i.val

/-- Software discipline (`TlbSingleHitDiscipline`): at most one of the 8 TLB ways matches
`sv32TagMatchRef` for a given `(vpn1, vpn0)`. -/
def TlbSingleHitDiscipline (ways : (QType.array TlbWay.qtype 8).interp) (vpn1 vpn0 : BitVec 10)
  : Prop :=
  ∀ i j : Fin 8,
    sv32TagMatchRef (tlbWayGet ways i).1 vpn1 vpn0 = 1#1 →
    sv32TagMatchRef (tlbWayGet ways j).1 vpn1 vpn0 = 1#1 →
    i = j

/-- **Theorem (`tlbMatch_singleHit_spec`):** Under `TlbSingleHitDiscipline`, if way `k : Fin 8`
matches `(vpn1, vpn0)`, `tlbMatch` (OR-of-indices way selection) returns `(1#1, way[k], ())`. -/
theorem tlbMatch_singleHit_spec
    (ways : (QType.array TlbWay.qtype 8).interp) (vpn1 vpn0 : BitVec 10)
    (hDisc : TlbSingleHitDiscipline ways vpn1 vpn0)
    (k : Fin 8) (hHit : sv32TagMatchRef (tlbWayGet ways k).1 vpn1 vpn0 = 1#1) :
    (tlbMatch (var := QType.interp) (fn := QType.interpFn)
      (.var ways) (.var vpn1) (.var vpn0)).interp = (1#1, tlbWayGet ways k, ()) := by
  have hOther : ∀ j : Fin 8, j ≠ k → sv32TagMatchRef (tlbWayGet ways j).1 vpn1 vpn0 = 0#1 := by
    intro j hj
    rcases QType.bool_cases (sv32TagMatchRef (tlbWayGet ways j).1 vpn1 vpn0) with h0 | h1
    · exact h0
    · exact absurd (hDisc j k h1 hHit) hj
  have hM (i : Fin 8) :
      (sv32TagMatch (var := QType.interp) (fn := QType.interpFn)
        (.var (tlbWayGet ways i).1) (.var vpn1) (.var vpn0)).interp =
        if i = k then 1#1 else 0#1 := by
    rw [sv32TagMatch_spec]
    by_cases hik : i = k
    · subst hik; simp [hHit]
    · simp [hik, hOther i hik]
  have m0 := hM 0; have m1 := hM 1; have m2 := hM 2; have m3 := hM 3
  have m4 := hM 4; have m5 := hM 5; have m6 := hM 6; have m7 := hM 7
  dsimp only [tlbMatch, QEExpr.interp, QExpr.interp, QPath.get, QPath.upd, QPath.plug,
    List.nil_append, List.cons_append, QType.structGetAt, QType.structUpdAt, QBinop.interp,
    TlbMatchRes.qtype]
  simp only [show (0#3).toNat = 0 from rfl, show (1#3).toNat = 1 from rfl,
    show (2#3).toNat = 2 from rfl, show (3#3).toNat = 3 from rfl,
    show (4#3).toNat = 4 from rfl, show (5#3).toNat = 5 from rfl,
    show (6#3).toNat = 6 from rfl, show (7#3).toNat = 7 from rfl,
    QType.default, QType.defaultStruct]
  dsimp only [sv32TagMatch, tlbWayGet, QExpr.interp, QPath.get, QType.structGetAt,
    QBinop.interp, TlbWay.qtype, Sv32Tag.qtype, QType.default, QType.defaultStruct]
    at m0 m1 m2 m3 m4 m5 m6 m7
  simp only [show (0 : Fin 8).val = 0 from rfl, show (1 : Fin 8).val = 1 from rfl,
    show (2 : Fin 8).val = 2 from rfl, show (3 : Fin 8).val = 3 from rfl,
    show (4 : Fin 8).val = 4 from rfl, show (5 : Fin 8).val = 5 from rfl,
    show (6 : Fin 8).val = 6 from rfl, show (7 : Fin 8).val = 7 from rfl] at m0 m1 m2 m3 m4 m5 m6 m7
  dsimp only [tlbWayGet, TlbWay.qtype, Sv32Tag.qtype, QType.default, QType.defaultStruct]
  rw [m0, m1, m2, m3, m4, m5, m6, m7]
  rcases k with ⟨kv, hkv⟩
  match kv, hkv with
  | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ =>
    simp

/-- **Theorem (`tlbMatch_miss_spec`):** If no way matches `(vpn1, vpn0)`, `tlbMatch`
returns `hit = 0#1`. -/
theorem tlbMatch_miss_spec
    (ways : (QType.array TlbWay.qtype 8).interp) (vpn1 vpn0 : BitVec 10)
    (hMiss : ∀ i : Fin 8, sv32TagMatchRef (tlbWayGet ways i).1 vpn1 vpn0 = 0#1) :
    (tlbMatch (var := QType.interp) (fn := QType.interpFn)
      (.var ways) (.var vpn1) (.var vpn0)).interp.1 = 0#1 := by
  have hM (i : Fin 8) :
      (sv32TagMatch (var := QType.interp) (fn := QType.interpFn)
        (.var (tlbWayGet ways i).1) (.var vpn1) (.var vpn0)).interp = 0#1 := by
    rw [sv32TagMatch_spec]; exact hMiss i
  have m0 := hM 0; have m1 := hM 1; have m2 := hM 2; have m3 := hM 3
  have m4 := hM 4; have m5 := hM 5; have m6 := hM 6; have m7 := hM 7
  dsimp only [tlbMatch, QEExpr.interp, QExpr.interp, QPath.get, QPath.upd, QPath.plug,
    List.nil_append, List.cons_append, QType.structGetAt, QType.structUpdAt, QBinop.interp,
    TlbMatchRes.qtype]
  simp only [show (0#3).toNat = 0 from rfl, show (1#3).toNat = 1 from rfl,
    show (2#3).toNat = 2 from rfl, show (3#3).toNat = 3 from rfl,
    show (4#3).toNat = 4 from rfl, show (5#3).toNat = 5 from rfl,
    show (6#3).toNat = 6 from rfl, show (7#3).toNat = 7 from rfl,
    QType.default, QType.defaultStruct]
  dsimp only [sv32TagMatch, tlbWayGet, QExpr.interp, QPath.get, QType.structGetAt,
    QBinop.interp, TlbWay.qtype, Sv32Tag.qtype, QType.default, QType.defaultStruct]
    at m0 m1 m2 m3 m4 m5 m6 m7
  simp only [show (0 : Fin 8).val = 0 from rfl, show (1 : Fin 8).val = 1 from rfl,
    show (2 : Fin 8).val = 2 from rfl, show (3 : Fin 8).val = 3 from rfl,
    show (4 : Fin 8).val = 4 from rfl, show (5 : Fin 8).val = 5 from rfl,
    show (6 : Fin 8).val = 6 from rfl, show (7 : Fin 8).val = 7 from rfl] at m0 m1 m2 m3 m4 m5 m6 m7
  rw [m0, m1, m2, m3, m4, m5, m6, m7]
  rfl

/-- Plain-Lean Sv32 effective translation-active predicate (`allowMprv = false` ITLB, `true` DTLB).
-/
def sv32ReqMmuRef (allowMprv : Bool) (satpMode mprv bypass godmode : BitVec 1)
    (priv mpp : BitVec 2) : Bool :=
  let effPriv := if is1 godmode then 3#2 else priv
  if allowMprv then
    !is1 bypass && is1 satpMode && ((effPriv != 3#2) || (is1 mprv && (mpp != 3#2)))
  else
    is1 satpMode && (effPriv != 3#2)

/-- Plain-Lean Sv32 PPN computation (4 KiB page vs 4 MiB superpage). -/
def sv32EntryPaddrHiRef (e : TlbWay.qtype.interp) (vaVpn0 : BitVec 10) : BitVec 20 :=
  BitVec.cast (by decide : 10 + 10 = 20)
    (e.2.1 ++ (if is1 e.1.2.1 then vaVpn0 else e.2.2.1))

/-- Plain-Lean Sv32 permission/entry fault check (`entry.exception ∨ U-in-S-no-SUM ∨ S-in-U`). -/
def sv32EntryFaultRef (e : TlbWay.qtype.interp) (effPriv : BitVec 2) (sum : BitVec 1) : Bool :=
  let allowUser := e.2.2.2.2.2.2.1
  let entryExc  := e.2.2.2.2.2.2.2.1
  is1 entryExc || (is1 allowUser && (effPriv == 1#2) && !is1 sum) ||
    (!is1 allowUser && (effPriv == 0#2))

/-- Plain-Lean Baochip-1x PMA IO-region predicate matching `isIoRangeHi3`. -/
def isIoRangeHi3Ref (hi3 : BitVec 3) : BitVec 1 :=
  (isIoRangeHi3 (var := QType.interp) (fn := QType.interpFn) (.var hi3)).interp

private theorem sv32ItlbPaging_eq_ref (satpMode godmode : BitVec 1) (priv : BitVec 2) :
    satpMode &&&
      BitVec.ofBool (BitVec.ofBool ((if (godmode != 0#1) = true then 3#2 else priv) == 3#2) ==
        0#1) =
      b1 (sv32ReqMmuRef false satpMode 0#1 0#1 godmode priv 0#2) := by
  revert satpMode godmode priv; decide

private theorem sv32DtlbPaging_eq_ref (satpMode mprv bypass godmode : BitVec 1) (priv mpp
  : BitVec 2) :
    BitVec.ofBool (bypass == 0#1) &&&
      (satpMode &&&
        (BitVec.ofBool (BitVec.ofBool ((if (godmode != 0#1) = true then 3#2 else priv) == 3#2) ==
          0#1) |||
          mprv &&& BitVec.ofBool (BitVec.ofBool (mpp == 3#2) == 0#1))) =
      b1 (sv32ReqMmuRef true satpMode mprv bypass godmode priv mpp) := by
  revert satpMode mprv bypass godmode priv mpp; decide

private theorem sv32Fault_eq_ref (a b c : BitVec 1) (p : BitVec 2) :
    (a ||| ((b &&& (BitVec.ofBool (p == 1#2) &&& BitVec.ofBool (c == 0#1))) |||
            (BitVec.ofBool (b == 0#1) &&& BitVec.ofBool (p == 0#2)))) =
    BitVec.ofBool ((a != 0#1) || ((b != 0#1) && (p == 1#2) && !(c != 0#1)) ||
      (!(b != 0#1) && (p == 0#2))) := by
  revert a b c p; decide

private theorem itlbRsp_eval_eq
    (ways : (QType.array TlbWay.qtype 8).interp)
    (satpMode sum godmode : BitVec 1) (priv : BitVec 2) (vaHi : BitVec 20)
    (hit : BitVec 1) (ent : TlbWay.qtype.interp)
    (hLu : (tlbMatch (var := QType.interp) (fn := QType.interpFn)
      (.var ways) (.var (vaHi.extractLsb' 10 10)) (.var (vaHi.extractLsb' 0 10))).interp = (hit,
        ent, ())) :
    let effPriv := if (godmode != 0#1) = true then 3#2 else priv
    let req := satpMode &&& BitVec.ofBool (BitVec.ofBool (effPriv == 3#2) == 0#1)
    let fault := ent.2.2.2.2.2.2.2.1 |||
      ((ent.2.2.2.2.2.2.1 &&& (BitVec.ofBool (effPriv == 1#2) &&& BitVec.ofBool (sum == 0#1))) |||
       (BitVec.ofBool (ent.2.2.2.2.2.2.1 == 0#1) &&& BitVec.ofBool (effPriv == 0#2)))
    let paddrHi := if (req != 0#1) = true then
      BitVec.cast (by decide : 10 + 10 = 20)
        (ent.2.1 ++ if (ent.1.2.1 != 0#1) = true then vaHi.extractLsb' 0 10 else ent.2.2.1)
      else vaHi
    (itlbRsp (var := QType.interp) (fn := QType.interpFn)
      (.var ways) (.var satpMode) (.var sum) (.var godmode) (.var priv) (.var vaHi)).interp =
      (BitVec.ofBool (req == 0#1) ||| ent.2.2.2.2.2.1,
       req, req &&& (hit &&& fault), req &&& BitVec.ofBool (hit == 0#1), paddrHi, ()) := by
  let lu := (tlbMatch (var := QType.interp) (fn := QType.interpFn)
    (.var ways) (.var (vaHi.extractLsb' 10 10)) (.var (vaHi.extractLsb' 0 10))).interp
  have hDef : (itlbRsp (var := QType.interp) (fn := QType.interpFn)
      (.var ways) (.var satpMode) (.var sum) (.var godmode) (.var priv) (.var vaHi)).interp =
      (let effPriv := if (godmode != 0#1) = true then 3#2 else priv
       let req := satpMode &&& BitVec.ofBool (BitVec.ofBool (effPriv == 3#2) == 0#1)
       let ent' := lu.2.1
       let hit' := lu.1
       let fault := ent'.2.2.2.2.2.2.2.1 |||
         ((ent'.2.2.2.2.2.2.1 &&& (BitVec.ofBool (effPriv == 1#2) &&&
           BitVec.ofBool (sum == 0#1))) |||
          (BitVec.ofBool (ent'.2.2.2.2.2.2.1 == 0#1) &&& BitVec.ofBool (effPriv == 0#2)))
       let paddrHi := if (req != 0#1) = true then
         BitVec.cast (by decide : 10 + 10 = 20)
           (ent'.2.1 ++ if (ent'.1.2.1 != 0#1) = true then vaHi.extractLsb' 0 10 else ent'.2.2.1)
         else vaHi
       (BitVec.ofBool (req == 0#1) ||| ent'.2.2.2.2.2.1,
        req, req &&& (hit' &&& fault), req &&& BitVec.ofBool (hit' == 0#1), paddrHi, ())) := rfl
  rw [hDef]
  dsimp only [lu]
  rw [hLu]

private theorem dtlbRsp_eval_eq
    (ways : (QType.array TlbWay.qtype 8).interp)
    (satpMode sum mxr mprv bypass godmode isWrite : BitVec 1)
    (priv mpp : BitVec 2) (vaHi : BitVec 20)
    (hit : BitVec 1) (ent : TlbWay.qtype.interp)
    (hLu : (tlbMatch (var := QType.interp) (fn := QType.interpFn)
      (.var ways) (.var (vaHi.extractLsb' 10 10)) (.var (vaHi.extractLsb' 0 10))).interp = (hit,
        ent, ())) :
    let effPriv := if (godmode != 0#1) = true then 3#2 else priv
    let req := BitVec.ofBool (bypass == 0#1) &&&
      (satpMode &&&
        (BitVec.ofBool (BitVec.ofBool (effPriv == 3#2) == 0#1) |||
          mprv &&& BitVec.ofBool (BitVec.ofBool (mpp == 3#2) == 0#1)))
    let fault := ent.2.2.2.2.2.2.2.1 |||
      ((ent.2.2.2.2.2.2.1 &&& (BitVec.ofBool (effPriv == 1#2) &&& BitVec.ofBool (sum == 0#1))) |||
       (BitVec.ofBool (ent.2.2.2.2.2.2.1 == 0#1) &&& BitVec.ofBool (effPriv == 0#2)))
    let paddrHi := if (req != 0#1) = true then
      BitVec.cast (by decide : 10 + 10 = 20)
        (ent.2.1 ++ if (ent.1.2.1 != 0#1) = true then vaHi.extractLsb' 0 10 else ent.2.2.1)
      else vaHi
    (dtlbRsp (var := QType.interp) (fn := QType.interpFn)
      (.var ways) (.var satpMode) (.var sum) (.var mxr) (.var mprv) (.var bypass)
      (.var godmode) (.var isWrite) (.var priv) (.var mpp) (.var vaHi)).interp =
      (isIoRangeHi3Ref (paddrHi.extractLsb' 17 3) ||| (godmode &&& BitVec.ofBool (isWrite == 0#1)),
       req,
       BitVec.ofBool (req == 0#1) ||| ent.2.2.2.2.1,
       BitVec.ofBool (req == 0#1) ||| (ent.2.2.2.1 ||| (mxr &&& ent.2.2.2.2.2.1)),
       req &&& (hit &&& fault),
       req &&& BitVec.ofBool (hit == 0#1),
       paddrHi, ()) := by
  let lu := (tlbMatch (var := QType.interp) (fn := QType.interpFn)
    (.var ways) (.var (vaHi.extractLsb' 10 10)) (.var (vaHi.extractLsb' 0 10))).interp
  have hDef : (dtlbRsp (var := QType.interp) (fn := QType.interpFn)
      (.var ways) (.var satpMode) (.var sum) (.var mxr) (.var mprv) (.var bypass)
      (.var godmode) (.var isWrite) (.var priv) (.var mpp) (.var vaHi)).interp =
      (let effPriv := if (godmode != 0#1) = true then 3#2 else priv
       let req := BitVec.ofBool (bypass == 0#1) &&&
         (satpMode &&&
           (BitVec.ofBool (BitVec.ofBool (effPriv == 3#2) == 0#1) |||
             mprv &&& BitVec.ofBool (BitVec.ofBool (mpp == 3#2) == 0#1)))
       let ent' := lu.2.1
       let hit' := lu.1
       let fault := ent'.2.2.2.2.2.2.2.1 |||
         ((ent'.2.2.2.2.2.2.1 &&& (BitVec.ofBool (effPriv == 1#2) &&&
           BitVec.ofBool (sum == 0#1))) |||
          (BitVec.ofBool (ent'.2.2.2.2.2.2.1 == 0#1) &&& BitVec.ofBool (effPriv == 0#2)))
       let paddrHi := if (req != 0#1) = true then
         BitVec.cast (by decide : 10 + 10 = 20)
           (ent'.2.1 ++ if (ent'.1.2.1 != 0#1) = true then vaHi.extractLsb' 0 10 else ent'.2.2.1)
         else vaHi
       (isIoRangeHi3Ref (paddrHi.extractLsb' 17 3) ||| (godmode &&& BitVec.ofBool (isWrite == 0#1)),
        req,
        BitVec.ofBool (req == 0#1) ||| ent'.2.2.2.2.1,
        BitVec.ofBool (req == 0#1) ||| (ent'.2.2.2.1 ||| (mxr &&& ent'.2.2.2.2.2.1)),
        req &&& (hit' &&& fault),
        req &&& BitVec.ofBool (hit' == 0#1),
        paddrHi, ())) := rfl
  rw [hDef]
  dsimp only [lu]
  rw [hLu]

/-- **Theorem (`sv32Translate_itlb_spec`):** Directly on live `itlbRsp` (under
`TlbSingleHitDiscipline`):
1. `¬reqMmu` → identity `paddrHi = vaHi`, `allowExecute = 1#1`, `isPaging = 0#1`, `exception = 0#1`,
`refilling = 0#1`.
2. `reqMmu` + unique hit at way `k` → exact 4 KiB / 4 MiB superpage PPN, `isPaging = 1#1`,
   `refilling = 0#1`, `allowExecute = way[k].allowExecute`, `exception = sv32EntryFaultRef way[k]
   effPriv sum`.
3. `reqMmu` + miss → `isPaging = 1#1`, `exception = 0#1`, `refilling = 1#1`. -/
theorem sv32Translate_itlb_spec
    (ways : (QType.array TlbWay.qtype 8).interp)
    (satpMode sum godmode : BitVec 1) (priv : BitVec 2) (vaHi : BitVec 20)
    (hDisc : TlbSingleHitDiscipline ways (vaHi.extractLsb' 10 10) (vaHi.extractLsb' 0 10)) :
    let out := (itlbRsp (var := QType.interp) (fn := QType.interpFn)
      (.var ways) (.var satpMode) (.var sum) (.var godmode) (.var priv) (.var vaHi)).interp
    let effPriv := if is1 godmode then 3#2 else priv
    let reqMmu  := sv32ReqMmuRef false satpMode 0#1 0#1 godmode priv 0#2
    (reqMmu = false → out = (1#1, 0#1, 0#1, 0#1, vaHi, ())) ∧
    (reqMmu = true → ∀ k : Fin 8,
      sv32TagMatchRef (tlbWayGet ways k).1 (vaHi.extractLsb' 10 10) (vaHi.extractLsb' 0 10) = 1#1 →
      let e := tlbWayGet ways k
      out = (e.2.2.2.2.2.1, 1#1, b1 (sv32EntryFaultRef e effPriv sum), 0#1,
             sv32EntryPaddrHiRef e (vaHi.extractLsb' 0 10), ())) ∧
    (reqMmu = true → (∀ i : Fin 8,
      sv32TagMatchRef (tlbWayGet ways i).1 (vaHi.extractLsb' 10 10) (vaHi.extractLsb' 0 10) = 0#1) →
      out.2.1 = 1#1 ∧ out.2.2.1 = 0#1 ∧ out.2.2.2.1 = 1#1) := by
  have hReq := sv32ItlbPaging_eq_ref satpMode godmode priv
  refine ⟨?_, ?_, ?_⟩
  · intro hNoReq
    rcases hPair : (tlbMatch (var := QType.interp) (fn := QType.interpFn)
      (.var ways) (.var (vaHi.extractLsb' 10 10)) (.var (vaHi.extractLsb' 0 10))).interp with ⟨hit,
        ent, ⟨⟩⟩
    have hEval := itlbRsp_eval_eq ways satpMode sum godmode priv vaHi hit ent hPair
    dsimp only at hEval
    rw [hEval, hReq, hNoReq]
    simp only [b1, bv1_ofBool_false, bv1_zero_ne_zero, bv1_notb_zero, BitVec.zero_and, bv1_one_or,
      Bool.false_eq_true, ↓reduceIte]
    rfl
  · intro hYesReq k hHit
    have hLu :=
      tlbMatch_singleHit_spec ways (vaHi.extractLsb' 10 10) (vaHi.extractLsb' 0 10) hDisc k hHit
    have hEval := itlbRsp_eval_eq ways satpMode sum godmode priv vaHi 1#1 (tlbWayGet ways k) hLu
    dsimp only at hEval
    rw [hEval, hReq, hYesReq]
    dsimp only [sv32EntryFaultRef, sv32EntryPaddrHiRef, is1, b1]
    simp only [bv1_ofBool_true, bv1_one_ne_zero, bv1_notb_one, bv1_zero_or, bv1_one_and,
      ↓reduceIte, sv32Fault_eq_ref]
    rfl
  · intro hYesReq hMiss
    have hLu := tlbMatch_miss_spec ways (vaHi.extractLsb' 10 10) (vaHi.extractLsb' 0 10) hMiss
    rcases hPair : (tlbMatch (var := QType.interp) (fn := QType.interpFn)
      (.var ways) (.var (vaHi.extractLsb' 10 10)) (.var (vaHi.extractLsb' 0 10))).interp with ⟨hit,
        ent, ⟨⟩⟩
    rw [hPair] at hLu; dsimp only at hLu; subst hLu
    have hEval := itlbRsp_eval_eq ways satpMode sum godmode priv vaHi 0#1 ent hPair
    dsimp only at hEval
    rw [hEval, hReq, hYesReq]
    simp only [b1, bv1_ofBool_true, bv1_notb_zero, BitVec.zero_and, BitVec.and_zero]
    exact ⟨trivial, trivial, by decide⟩

/-- **Theorem (`sv32Translate_dtlb_spec`):** Directly on live `dtlbRsp` (under
`TlbSingleHitDiscipline`):
1. `¬reqMmu` → identity `paddrHi = vaHi`, `isIoAccess = isIoRangeHi3Ref (vaHi[19:17]) ||| (godmode
&&& !isWrite)`,
   `isPaging = 0#1`, `allowWrite = 1#1`, `allowRead = 1#1`, `exception = 0#1`, `refilling = 0#1`.
2. `reqMmu` + unique hit at way `k` → exact 4 KiB / 4 MiB superpage PPN `paHi`,
   `isIoAccess = isIoRangeHi3Ref (paHi[19:17]) ||| (godmode &&& !isWrite)`, `isPaging = 1#1`,
   `allowWrite = way[k].allowWrite`, `allowRead = way[k].allowRead ||| (mxr &&&
   way[k].allowExecute)`,
   `exception = sv32EntryFaultRef way[k] effPriv sum`, `refilling = 0#1`.
3. `reqMmu` + miss → `isPaging = 1#1`, `exception = 0#1`, `refilling = 1#1`. -/
theorem sv32Translate_dtlb_spec
    (ways : (QType.array TlbWay.qtype 8).interp)
    (satpMode sum mxr mprv bypass godmode isWrite : BitVec 1)
    (priv mpp : BitVec 2) (vaHi : BitVec 20)
    (hDisc : TlbSingleHitDiscipline ways (vaHi.extractLsb' 10 10) (vaHi.extractLsb' 0 10)) :
    let out := (dtlbRsp (var := QType.interp) (fn := QType.interpFn)
      (.var ways) (.var satpMode) (.var sum) (.var mxr) (.var mprv) (.var bypass)
      (.var godmode) (.var isWrite) (.var priv) (.var mpp) (.var vaHi)).interp
    let effPriv := if is1 godmode then 3#2 else priv
    let reqMmu  := sv32ReqMmuRef true satpMode mprv bypass godmode priv mpp
    (reqMmu = false →
      out = (isIoRangeHi3Ref (vaHi.extractLsb' 17 3) |||
        (godmode &&& BitVec.ofBool (isWrite == 0#1)),
             0#1, 1#1, 1#1, 0#1, 0#1, vaHi, ())) ∧
    (reqMmu = true → ∀ k : Fin 8,
      sv32TagMatchRef (tlbWayGet ways k).1 (vaHi.extractLsb' 10 10) (vaHi.extractLsb' 0 10) = 1#1 →
      let e := tlbWayGet ways k
      let paHi := sv32EntryPaddrHiRef e (vaHi.extractLsb' 0 10)
      out = (isIoRangeHi3Ref (paHi.extractLsb' 17 3) |||
        (godmode &&& BitVec.ofBool (isWrite == 0#1)),
             1#1, e.2.2.2.2.1, e.2.2.2.1 ||| (mxr &&& e.2.2.2.2.2.1),
             b1 (sv32EntryFaultRef e effPriv sum), 0#1, paHi, ())) ∧
    (reqMmu = true → (∀ i : Fin 8,
      sv32TagMatchRef (tlbWayGet ways i).1 (vaHi.extractLsb' 10 10) (vaHi.extractLsb' 0 10) = 0#1) →
      out.2.1 = 1#1 ∧ out.2.2.2.2.1 = 0#1 ∧ out.2.2.2.2.2.1 = 1#1) := by
  have hReq := sv32DtlbPaging_eq_ref satpMode mprv bypass godmode priv mpp
  refine ⟨?_, ?_, ?_⟩
  · intro hNoReq
    rcases hPair : (tlbMatch (var := QType.interp) (fn := QType.interpFn)
      (.var ways) (.var (vaHi.extractLsb' 10 10)) (.var (vaHi.extractLsb' 0 10))).interp with ⟨hit,
        ent, ⟨⟩⟩
    have hEval :=
      dtlbRsp_eval_eq ways satpMode sum mxr mprv bypass godmode isWrite priv mpp vaHi hit ent hPair
    dsimp only at hEval
    rw [hEval, hReq, hNoReq]
    simp only [b1, bv1_ofBool_false, bv1_zero_ne_zero, bv1_notb_zero, BitVec.zero_and, bv1_one_or,
      Bool.false_eq_true, ↓reduceIte]
    rfl
  · intro hYesReq k hHit
    have hLu :=
      tlbMatch_singleHit_spec ways (vaHi.extractLsb' 10 10) (vaHi.extractLsb' 0 10) hDisc k hHit
    have hEval :=
      dtlbRsp_eval_eq ways satpMode sum mxr mprv bypass godmode isWrite priv mpp vaHi 1#1 (tlbWayGet
        ways k) hLu
    dsimp only at hEval
    rw [hEval, hReq, hYesReq]
    dsimp only [sv32EntryFaultRef, sv32EntryPaddrHiRef, is1, b1]
    simp only [bv1_ofBool_true, bv1_one_ne_zero, bv1_notb_one, bv1_zero_or, bv1_one_and,
      ↓reduceIte, sv32Fault_eq_ref]
    rfl
  · intro hYesReq hMiss
    have hLu := tlbMatch_miss_spec ways (vaHi.extractLsb' 10 10) (vaHi.extractLsb' 0 10) hMiss
    rcases hPair : (tlbMatch (var := QType.interp) (fn := QType.interpFn)
      (.var ways) (.var (vaHi.extractLsb' 10 10)) (.var (vaHi.extractLsb' 0 10))).interp with ⟨hit,
        ent, ⟨⟩⟩
    rw [hPair] at hLu; dsimp only at hLu; subst hLu
    have hEval :=
      dtlbRsp_eval_eq ways satpMode sum mxr mprv bypass godmode isWrite priv mpp vaHi 0#1 ent hPair
    dsimp only at hEval
    rw [hEval, hReq, hYesReq]
    simp only [b1, bv1_ofBool_true, bv1_notb_zero, BitVec.zero_and, BitVec.and_zero]
    exact ⟨trivial, trivial, by decide⟩

/-- **Theorem (`mmu_tlbDropFaults_clears_exc`):** Directly on live `updateBankBody`:
when `contextSwitching = 1#1` and `doRefill = 0#1`, every way with `oldWay.exception = 1#1` has its
`tag.valid` cleared to `0#1`. -/
theorem mmu_tlbDropFaults_clears_exc
    (rst clearAll : BitVec 1) (refEnt : TlbWay.qtype.interp) (bank : TlbBankState.qtype.interp) :
    let updWayFn : QType.interpFn UpdWayIn.qtype TlbWay.qtype :=
      fun a => (updWayBody (var := QType.interp) (fn := QType.interpFn) (.var a)).interp
    let bank' := (updateBankBody updWayFn (.var (rst, clearAll, 1#1, 0#1, refEnt, bank, ()))).interp
    ∀ i : Fin 8, (tlbWayGet bank.1 i).2.2.2.2.2.2.2.1 = 1#1 → (tlbWayGet bank'.1 i).1.1 = 0#1 := by
  rcases bank with ⟨ways, repl, ⟨⟩⟩
  dsimp only [updateBankBody, tlbWayGet, QEExpr.interp, QExpr.interp, QPath.get, QPath.upd,
    QType.structGetAt, QType.structUpdAt, TlbBankState.qtype]
  intro ⟨iv, hiv⟩ hExc
  rw [qMapArray_getD_lt _ 8 (Nat.le_refl 8) _ iv hiv]
  dsimp only [updWayBody, QEExpr.interp, QExpr.interp, QPath.get, QPath.upd,
    QType.structGetAt, QType.structUpdAt, QUnop.interp, QBinop.interp,
    UpdWayIn.qtype, TlbWay.qtype, Sv32Tag.qtype, QType.default, QType.defaultStruct]
  dsimp only [Fin.val_mk, TlbWay.qtype, Sv32Tag.qtype, QType.default, QType.defaultStruct] at hExc
  rw [hExc]
  have hAux : ∀ a b c : BitVec 1,
      BitVec.ofBool (a == 0#1) &&& (0#1 &&& b |||
        BitVec.ofBool (1#1 &&& 1#1 == 0#1) &&& c) = 0#1 := by
    decide
  exact hAux _ _ _

/-- Bit-level equivalence of `PtwState.isArch`: `state.ule 4#3 = true` (`idle..l0Rsp`). -/
def ptwStateIsArchBv (s : BitVec 3) : Prop := s.ule 4#3 = true

private theorem ptwState_isArch_step_aux
    (rst want0 want1 cmdRdy rspValid rspRedo leafOrExc : BitVec 1) (st : BitVec 3)
    (hArch : rst = 1#1 ∨ st.ule 4#3 = true) :
    let sN : BitVec 3 :=
      if (rst != 0#1) = true then 0#3
      else if (BitVec.ofBool (st == 0#3) != 0#1) = true then
        if ((want0 ||| want1) != 0#1) = true then 1#3 else 0#3
      else if (BitVec.ofBool (st == 1#3) != 0#1) = true then
        if (cmdRdy != 0#1) = true then 2#3 else 1#3
      else if (BitVec.ofBool (st == 2#3) != 0#1) = true then
        if (rspValid != 0#1) = true then
          (if (rspRedo != 0#1) = true then 1#3 else if (leafOrExc != 0#1) = true then 0#3 else 3#3)
        else 2#3
      else if (BitVec.ofBool (st == 3#3) != 0#1) = true then
        if (cmdRdy != 0#1) = true then 4#3 else 3#3
      else if (BitVec.ofBool (st == 4#3) ||| (BitVec.ofBool (st == 5#3) |||
                (BitVec.ofBool (st == 6#3) ||| BitVec.ofBool (st == 7#3))) != 0#1) = true then
        if (rspValid != 0#1) = true then (if (rspRedo != 0#1) = true then 3#3 else 0#3) else st
      else st
    sN.ule 4#3 = true := by
  rcases QType.bool_cases rst with rfl | rfl
  · have hSt : st.ule 4#3 = true := hArch.resolve_left (by decide)
    have hCases : st = 0#3 ∨ st = 1#3 ∨ st = 2#3 ∨ st = 3#3 ∨ st = 4#3 := by
      revert st hSt; decide
    rcases hCases with rfl | rfl | rfl | rfl | rfl
    · simp only [show (0#1 != 0#1) = false from rfl,
      show (BitVec.ofBool (0#3 == 0#3) != 0#1) = true from rfl,
        Bool.false_eq_true, ↓reduceIte]
      rcases QType.bool_cases want0 with rfl | rfl <;>
      rcases QType.bool_cases want1 with rfl | rfl <;> decide
    · simp only [show (0#1 != 0#1) = false from rfl,
      show (BitVec.ofBool (1#3 == 0#3) != 0#1) = false from rfl,
        show (BitVec.ofBool (1#3 == 1#3) != 0#1) = true from rfl, Bool.false_eq_true, ↓reduceIte]
      rcases QType.bool_cases cmdRdy with rfl | rfl <;> decide
    · simp only [show (0#1 != 0#1) = false from rfl,
      show (BitVec.ofBool (2#3 == 0#3) != 0#1) = false from rfl,
        show (BitVec.ofBool (2#3 == 1#3) != 0#1) = false from rfl,
        show (BitVec.ofBool (2#3 == 2#3) != 0#1) = true from rfl, Bool.false_eq_true, ↓reduceIte]
      rcases QType.bool_cases rspValid with rfl | rfl <;>
      rcases QType.bool_cases rspRedo with rfl | rfl <;>
      rcases QType.bool_cases leafOrExc with rfl | rfl <;> decide
    · simp only [show (0#1 != 0#1) = false from rfl,
      show (BitVec.ofBool (3#3 == 0#3) != 0#1) = false from rfl,
        show (BitVec.ofBool (3#3 == 1#3) != 0#1) = false from rfl,
        show (BitVec.ofBool (3#3 == 2#3) != 0#1) = false from rfl,
        show (BitVec.ofBool (3#3 == 3#3) != 0#1) = true from rfl, Bool.false_eq_true, ↓reduceIte]
      rcases QType.bool_cases cmdRdy with rfl | rfl <;> decide
    · simp only [show (0#1 != 0#1) = false from rfl,
      show (BitVec.ofBool (4#3 == 0#3) != 0#1) = false from rfl,
        show (BitVec.ofBool (4#3 == 1#3) != 0#1) = false from rfl,
        show (BitVec.ofBool (4#3 == 2#3) != 0#1) = false from rfl,
        show (BitVec.ofBool (4#3 == 3#3) != 0#1) = false from rfl,
        show (BitVec.ofBool (4#3 == 4#3) ||| (BitVec.ofBool (4#3 == 5#3) |||
               (BitVec.ofBool (4#3 == 6#3) ||| BitVec.ofBool (4#3 == 7#3))) != 0#1) = true from rfl,
        Bool.false_eq_true, ↓reduceIte]
      rcases QType.bool_cases rspValid with rfl | rfl <;>
      rcases QType.bool_cases rspRedo with rfl | rfl <;> decide
  · simp only [show (1#1 != 0#1) = true from rfl, ↓reduceIte]; decide

@[inline] def asPtwBv3 (x : PtwState.qtype.interp) : BitVec 3 := x

private theorem stepPtwBody_isArch_preserved
    (rst want0 want1 : BitVec 1) (ptw : PtwStateRec.qtype.interp) (late : MmuLateIn.qtype.interp)
    (hArch : rst = 1#1 ∨ ptwStateIsArchBv (asPtwBv3 ptw.1)) :
    ptwStateIsArchBv (asPtwBv3 (stepPtwBody (var := QType.interp) (fn := QType.interpFn)
      (.var (rst, ptw, late, want0, want1, ()))).interp.1.1) := by
  let ptwSt := asPtwBv3 ptw.1
  let rv    := ptw.2.2.2.2.2.2.1.1
  let re    := ptw.2.2.2.2.2.2.1.2.1
  let rrd   := ptw.2.2.2.2.2.2.1.2.2.1
  let pte   := ptw.2.2.2.2.2.2.1.2.2.2.1
  let px    := pte.2.2.2.1
  let pw    := pte.2.2.2.2.1
  let pr    := pte.2.2.2.2.2.1
  let pv    := pte.2.2.2.2.2.2.1
  let pNoExc := late.2.2.1
  let eNS    := late.2.2.2.1
  let eVal   := late.2.2.2.2.1
  let mVal   := late.2.2.2.2.2.1
  let mEn    := late.2.2.2.2.2.2.1
  let lVal   := late.2.2.2.2.2.2.2.1
  let dcRef  := late.2.2.2.2.2.2.2.2.1
  let rdy := BitVec.ofBool (dcRef == 0#1) &&& (eNS &&& (BitVec.ofBool (eVal == 0#1) &&&
    (BitVec.ofBool (mVal == 0#1) &&& (BitVec.ofBool (lVal == 0#1) &&& pNoExc))))
  let loe := pr ||| (pw ||| (px ||| (BitVec.ofBool (pv == 0#1) ||| re)))
  have hDef :
      asPtwBv3 (stepPtwBody (var := QType.interp) (fn := QType.interpFn)
        (.var (rst, ptw, late, want0, want1, ()))).interp.1.1 =
      (if (rst != 0#1) = true then 0#3
       else if (BitVec.ofBool (ptwSt == 0#3) != 0#1) = true then
         if ((want0 ||| want1) != 0#1) = true then 1#3 else 0#3
       else if (BitVec.ofBool (ptwSt == 1#3) != 0#1) = true then
         if (rdy != 0#1) = true then 2#3 else 1#3
       else if (BitVec.ofBool (ptwSt == 2#3) != 0#1) = true then
         if (rv != 0#1) = true then
           (if (rrd != 0#1) = true then 1#3 else if (loe != 0#1) = true then 0#3 else 3#3)
         else 2#3
       else if (BitVec.ofBool (ptwSt == 3#3) != 0#1) = true then
         if (rdy != 0#1) = true then 4#3 else 3#3
       else if (BitVec.ofBool (ptwSt == 4#3) ||| (BitVec.ofBool (ptwSt == 5#3) |||
                 (BitVec.ofBool (ptwSt == 6#3) |||
                   BitVec.ofBool (ptwSt == 7#3))) != 0#1) = true then
         if (rv != 0#1) = true then (if (rrd != 0#1) = true then 3#3 else 0#3) else ptwSt
       else ptwSt) := rfl
  dsimp only [ptwStateIsArchBv] at hArch ⊢
  rw [hDef]
  exact ptwState_isArch_step_aux rst want0 want1 rdy rv rrd loe ptwSt hArch

/-- **Theorem (`mmu_ptwState_isArch_preserved`):** Directly on live `stepPtwBody` and
`mmuNext`:
1. Synchronous reset (`rst = 1#1`) establishes `ptwNext.state = idle` (`≤ 4#3`).
2. Whenever `rst = 1#1 ∨ st.ptw.state.ule 4#3 = true`, `mmuNext` preserves `ptwNext.state.ule 4#3 =
true`
   (i.e. `PtwState.isArch`). -/
theorem mmu_ptwState_isArch_preserved
    (rst : BitVec 1) (st : MmuState.qtype.interp)
    (comb : MmuLookupOut.qtype.interp) (late : MmuLateIn.qtype.interp)
    (hArch : rst = 1#1 ∨ ptwStateIsArchBv (asPtwBv3 st.2.2.1.1)) :
    ptwStateIsArchBv (asPtwBv3 (mmuNext.eval (rst, st, comb, late)).2.2.1.1) := by
  have hProj :
      asPtwBv3 (mmuNext.eval (rst, st, comb, late)).2.2.1.1 =
      asPtwBv3 (stepPtwBody (var := QType.interp) (fn := QType.interpFn)
        (.var (rst, st.2.2.1, late,
               late.2.2.2.2.2.2.2.2.2.1 &&& comb.1.2.2.2.1,
               late.2.2.2.2.2.1 &&& (late.2.2.2.2.2.2.1 &&& comb.2.1.2.2.2.2.2.1),
                 ()))).interp.1.1 := rfl
  dsimp only [ptwStateIsArchBv] at hArch ⊢
  rw [hProj]
  exact stepPtwBody_isArch_preserved rst _ _ st.2.2.1 late hArch

end MmuSpecs

/-! ## 2. `CsrTrap` Deep Privileged & Decision 16 Event-Patch Merge Specs -/

section CsrTrapSpecs

open LeanQbe.T.Examples.Quartz.Bao1x.Arch.VexRiscv.CsrTrap

/-- Plain-Lean 12-bit exception delegation lookup matching `medelegHit`. -/
def medelegHitRef (med : BitVec 12) (code : BitVec 4) : BitVec 1 :=
  if code == 0#4 then med.extractLsb' 0 1
  else if code == 1#4 then med.extractLsb' 1 1
  else if code == 2#4 then med.extractLsb' 2 1
  else if code == 4#4 then med.extractLsb' 3 1
  else if code == 5#4 then med.extractLsb' 4 1
  else if code == 6#4 then med.extractLsb' 5 1
  else if code == 7#4 then med.extractLsb' 6 1
  else if code == 8#4 then med.extractLsb' 7 1
  else if code == 9#4 then med.extractLsb' 8 1
  else if code == 12#4 then med.extractLsb' 9 1
  else if code == 13#4 then med.extractLsb' 10 1
  else if code == 15#4 then med.extractLsb' 11 1
  else 0#1

private theorem medelegHit_spec (med : BitVec 12) (code : BitVec 4) :
    (medelegHit (var := QType.interp) (fn := QType.interpFn)
      (.var med) (.var code)).interp = medelegHitRef med code := by
  dsimp only [medelegHit, medelegHitRef, QExpr.interp, QUnop.interp,
    QBinop.interp, QExpr.bfalse]
  simp only [bv1_ofBool_ne_zero]

/-- Plain-Lean WriteBack trap/XRET/redo reference output for `trapDetectBody`. -/
structure WbTrapXretRefOut where
  irqActive      : BitVec 1
  asyncIrqFire   : BitVec 1
  anyTrap        : BitVec 1
  mTrapEnter     : BitVec 1
  sTrapEnter     : BitVec 1
  wbIsXret       : BitVec 1
  mretRaw        : BitVec 1
  sretRaw        : BitVec 1
  wbRedo         : BitVec 1
  doMTrapJump    : BitVec 1
  doSTrapJump    : BitVec 1
  doMretJump     : BitVec 1
  doSretJump     : BitVec 1
  doWbPcRedoJump : BitVec 1
  deriving DecidableEq, Repr

/-- Plain-Lean specification of `trapDetectBody` for architectural `effPriv ≠ 2#2`. -/
def wbTrapXretRef
    (effPriv : BitVec 2) (hadException irqValid irqTargetPrivM : BitVec 1)
    (excPend3_1 : BitVec 3) (libPcValid2 dbgHalt dbgStep : BitVec 1)
    (medeleg : BitVec 12) (excCode : BitVec 4)
    (wbValid wbMemEn dcWbRedo : BitVec 1)
    (wbEnvCtrl : BitVec 3) (wbInst29_28 : BitVec 2) : WbTrapXretRefOut :=
  let irqActiveB    := is1 irqValid && !(is1 dbgHalt || is1 dbgStep)
  let asyncIrqFireB := irqActiveB && (excPend3_1 == 0#3) && is1 libPcValid2
  let anyTrapB      := is1 hadException || asyncIrqFireB
  let medHitB       := is1 (medelegHitRef medeleg excCode)
  let tgtSB         :=
    if is1 hadException then (medHitB && (effPriv != 3#2)) else !is1 irqTargetPrivM
  let mTrapEnterB   := anyTrapB && !tgtSB
  let sTrapEnterB   := anyTrapB && tgtSB
  let wbIsXretB     := is1 wbValid && (wbEnvCtrl == 1#3)
  let xretV28B      := wbIsXretB && is1 (wbInst29_28.extractLsb' 0 1)
  let mretRawB      := xretV28B && is1 (wbInst29_28.extractLsb' 1 1)
  let sretRawB      := xretV28B && !is1 (wbInst29_28.extractLsb' 1 1)
  let wbRedoB       := is1 wbValid && is1 wbMemEn && is1 dcWbRedo
  let jumpB         := (anyTrapB || wbIsXretB) && !wbRedoB
  { irqActive      := b1 irqActiveB
  , asyncIrqFire   := b1 asyncIrqFireB
  , anyTrap        := b1 anyTrapB
  , mTrapEnter     := b1 mTrapEnterB
  , sTrapEnter     := b1 sTrapEnterB
  , wbIsXret       := b1 wbIsXretB
  , mretRaw        := b1 mretRawB
  , sretRaw        := b1 sretRawB
  , wbRedo         := b1 wbRedoB
  , doMTrapJump    := b1 (jumpB && !xretV28B && !tgtSB)
  , doSTrapJump    := b1 (jumpB && !xretV28B && tgtSB)
  , doMretJump     := b1 (jumpB && mretRawB)
  , doSretJump     := b1 (jumpB && sretRawB)
  , doWbPcRedoJump := b1 wbRedoB }

private theorem td_irq_aux (hadExc irqV excZero lib2 dbgH dbgS : BitVec 1) :
    let irqB   := is1 irqV && !(is1 dbgH || is1 dbgS)
    let asyncB := irqB && is1 excZero && is1 lib2
    let anyB   := is1 hadExc || asyncB
    (irqV &&& BitVec.ofBool ((dbgH ||| dbgS) == 0#1)) = b1 irqB ∧
    ((irqV &&& BitVec.ofBool ((dbgH ||| dbgS) == 0#1)) &&& (excZero &&& lib2)) = b1 asyncB ∧
    (hadExc ||| ((irqV &&& BitVec.ofBool ((dbgH |||
      dbgS) == 0#1)) &&& (excZero &&& lib2))) = b1 anyB := by
  revert hadExc irqV excZero lib2 dbgH dbgS; decide

private theorem td_tgt_aux (effPriv : BitVec 2) (hLegal : effPriv ≠ 2#2)
    (hadExc irqTgtM medHit : BitVec 1) (anyB : Bool) :
    let delegTarget : BitVec 2 := if (medHit != 0#1) = true then 1#2 else 3#2
    let target : BitVec 2 :=
      if (hadExc != 0#1) = true then
        (if (BitVec.ofBool (BitVec.ule delegTarget effPriv) !=
          0#1) = true then effPriv else delegTarget)
      else
        (if (irqTgtM != 0#1) = true then 3#2 else 1#2)
    let tgtSB := if is1 hadExc then (is1 medHit && (effPriv != 3#2)) else !is1 irqTgtM
    BitVec.ofBool (target == 3#2) = b1 (!tgtSB) ∧
    BitVec.ofBool (target == 1#2) = b1 tgtSB ∧
    target.extractLsb' 1 1 = b1 (!tgtSB) ∧
    (b1 anyB &&& BitVec.ofBool (target == 3#2)) = b1 (anyB && !tgtSB) ∧
    (b1 anyB &&& BitVec.ofBool (target == 1#2)) = b1 (anyB && tgtSB) := by
  revert effPriv hLegal hadExc irqTgtM medHit anyB; decide

private theorem td_xret_aux (wbV wbM dcR isXr : BitVec 1) (inst29_28 : BitVec 2) :
    let xretB := is1 wbV && is1 isXr
    let v28B  := xretB && is1 (inst29_28.extractLsb' 0 1)
    let mretB := v28B && is1 (inst29_28.extractLsb' 1 1)
    let sretB := v28B && !is1 (inst29_28.extractLsb' 1 1)
    let redoB := is1 wbV && is1 wbM && is1 dcR
    (wbV &&& isXr) = b1 xretB ∧
    ((wbV &&& isXr) &&& inst29_28.extractLsb' 0 1) = b1 v28B ∧
    (((wbV &&& isXr) &&& inst29_28.extractLsb' 0 1) &&& inst29_28.extractLsb' 1 1) = b1 mretB ∧
    (((wbV &&& isXr) &&& inst29_28.extractLsb' 0 1) &&&
      BitVec.ofBool (inst29_28.extractLsb' 1 1 == 0#1)) = b1 sretB ∧
    (wbV &&& (wbM &&& dcR)) = b1 redoB := by
  revert wbV wbM dcR isXr inst29_28; decide

private theorem td_redir_aux (anyB xretB redoB v28B mretB sretB tgtSB : Bool) :
    let jumpB := (anyB || xretB) && !redoB
    let jumpV := (b1 anyB ||| b1 xretB) &&& BitVec.ofBool (b1 redoB == 0#1)
    (jumpV &&& (BitVec.ofBool (b1 v28B == 0#1) &&& b1 (!tgtSB))) = b1 (jumpB && !v28B && !tgtSB) ∧
    (jumpV &&& (BitVec.ofBool (b1 v28B == 0#1) &&& b1 tgtSB)) = b1 (jumpB && !v28B && tgtSB) ∧
    (jumpV &&& b1 mretB) = b1 (jumpB && mretB) ∧
    (jumpV &&& b1 sretB) = b1 (jumpB && sretB) := by
  revert anyB xretB redoB v28B mretB sretB tgtSB; decide

/-- **Theorem (`csrTrap_wbTrapXret_spec`):** Directly on live `trapDetectBody`:
under architectural privilege `effPriv ≠ 2#2` (`(PrivMode.ofQ effPriv).isArch`), `trapDetectBody`
equals `wbTrapXretRef` (exact `target := max(effPriv, delegTarget)` clamp, `wbRedo` priority,
and 5-way redirect strobes). -/
theorem csrTrap_wbTrapXret_spec
    (effPriv : BitVec 2) (hLegal : effPriv ≠ 2#2)
    (hadException irqValid irqTargetPrivM : BitVec 1)
    (excPend3_1 : BitVec 3) (libPcValid2 dbgHalt dbgStep : BitVec 1)
    (medeleg : BitVec 12) (excCode : BitVec 4)
    (wbValid wbMemEn dcWbRedo : BitVec 1)
    (wbEnvCtrl : BitVec 3) (wbInst29_28 : BitVec 2) :
    let inp : TrapDetectIn.interp :=
      (effPriv, hadException, irqValid, irqTargetPrivM, excPend3_1, libPcValid2,
       dbgHalt, dbgStep, medeleg, excCode, wbValid, wbMemEn, dcWbRedo, wbEnvCtrl, wbInst29_28, ())
    let out := (trapDetectBody (var := QType.interp) (fn := QType.interpFn) inp).interp
    let ref := wbTrapXretRef effPriv hadException irqValid irqTargetPrivM excPend3_1
                 libPcValid2 dbgHalt dbgStep medeleg excCode wbValid wbMemEn dcWbRedo
                 wbEnvCtrl wbInst29_28
    out = (ref.irqActive, ref.asyncIrqFire, ref.anyTrap, ref.mTrapEnter, ref.sTrapEnter,
           ref.wbIsXret, ref.mretRaw, ref.sretRaw, ref.wbRedo,
           (ref.doMTrapJump, ref.doSTrapJump, ref.doMretJump, ref.doSretJump, ref.doWbPcRedoJump,
             ()), ()) := by
  have hDef :
      (trapDetectBody (var := QType.interp) (fn := QType.interpFn)
        (effPriv, hadException, irqValid, irqTargetPrivM, excPend3_1, libPcValid2,
         dbgHalt, dbgStep, medeleg, excCode, wbValid, wbMemEn, dcWbRedo, wbEnvCtrl, wbInst29_28,
           ())).interp =
      (let irqActive    := irqValid &&& BitVec.ofBool ((dbgHalt ||| dbgStep) == 0#1)
       let asyncIrqFire := irqActive &&& (BitVec.ofBool (excPend3_1 == 0#3) &&& libPcValid2)
       let anyTrap      := hadException ||| asyncIrqFire
       let medHit       := (medelegHit (var := QType.interp) (fn :=
         QType.interpFn) (.var medeleg) (.var excCode)).interp
       let delegTarget : BitVec 2 := if (medHit != 0#1) = true then 1#2 else 3#2
       let target : BitVec 2 :=
         if (hadException != 0#1) = true then
           (if (BitVec.ofBool (BitVec.ule delegTarget effPriv) !=
             0#1) = true then effPriv else delegTarget)
         else
           (if (irqTargetPrivM != 0#1) = true then 3#2 else 1#2)
       let tgtIsM       := BitVec.ofBool (target == 3#2)
       let tgtIsS       := BitVec.ofBool (target == 1#2)
       let tp1          := target.extractLsb' 1 1
       let wbIsXret     := wbValid &&& BitVec.ofBool (wbEnvCtrl == 1#3)
       let xretV28      := wbIsXret &&& wbInst29_28.extractLsb' 0 1
       let mretRaw      := xretV28 &&& wbInst29_28.extractLsb' 1 1
       let sretRaw      := xretV28 &&& BitVec.ofBool (wbInst29_28.extractLsb' 1 1 == 0#1)
       let wbRedo       := wbValid &&& (wbMemEn &&& dcWbRedo)
       let csrJumpValid := (anyTrap ||| wbIsXret) &&& BitVec.ofBool (wbRedo == 0#1)
       (irqActive, asyncIrqFire, anyTrap, anyTrap &&& tgtIsM, anyTrap &&& tgtIsS,
        wbIsXret, mretRaw, sretRaw, wbRedo,
        (csrJumpValid &&& (BitVec.ofBool (xretV28 == 0#1) &&& tp1),
         csrJumpValid &&& (BitVec.ofBool (xretV28 == 0#1) &&& tgtIsS),
         csrJumpValid &&& mretRaw,
         csrJumpValid &&& sretRaw,
         wbRedo, ()), ())) := rfl
  have ⟨hIrq, hAsync, hAny⟩ := td_irq_aux hadException irqValid
    (BitVec.ofBool (excPend3_1 == 0#3)) libPcValid2 dbgHalt dbgStep
  have ⟨_, hTgtS, hTp1, hMTr, hSTr⟩ := td_tgt_aux effPriv hLegal hadException irqTargetPrivM
    (medelegHitRef medeleg excCode)
    (is1 hadException || (is1 irqValid && !(is1 dbgHalt ||
      is1 dbgStep)) && is1 (BitVec.ofBool (excPend3_1 == 0#3)) && is1 libPcValid2)
  have ⟨hXret, hV28, hMret, hSret, hRedo⟩ := td_xret_aux wbValid wbMemEn dcWbRedo
    (BitVec.ofBool (wbEnvCtrl == 1#3)) wbInst29_28
  dsimp only [wbTrapXretRef]
  rw [hDef]; dsimp only []
  rw [medelegHit_spec]
  rw [hAny, hAsync, hIrq, hMret, hSret, hV28, hXret, hRedo]
  rw [hMTr, hSTr, hTgtS, hTp1]
  have ⟨hRM, hRS, hRMr, hRSr⟩ := td_redir_aux
    (is1 hadException || (is1 irqValid && !(is1 dbgHalt ||
      is1 dbgStep)) && is1 (BitVec.ofBool (excPend3_1 == 0#3)) && is1 libPcValid2)
    (is1 wbValid && is1 (BitVec.ofBool (wbEnvCtrl == 1#3)))
    (is1 wbValid && is1 wbMemEn && is1 dcWbRedo)
    ((is1 wbValid && is1 (BitVec.ofBool (wbEnvCtrl == 1#3))) && is1 (wbInst29_28.extractLsb' 0 1))
    (((is1 wbValid && is1 (BitVec.ofBool (wbEnvCtrl == 1#3))) &&
      is1 (wbInst29_28.extractLsb' 0 1)) && is1 (wbInst29_28.extractLsb' 1 1))
    (((is1 wbValid && is1 (BitVec.ofBool (wbEnvCtrl == 1#3))) &&
      is1 (wbInst29_28.extractLsb' 0 1)) && !is1 (wbInst29_28.extractLsb' 1 1))
    (if is1 hadException then is1 (medelegHitRef medeleg excCode) &&
      (effPriv != 3#2) else !is1 irqTargetPrivM)
  rw [hRM, hRS, hRMr, hRSr]
  simp only [is1, bv1_ofBool_ne_zero, Bool.and_assoc]
  rfl

/-- **Theorem (`csrTrap_redirect_mutex`):** Directly on live `trapDetectBody`
under `effPriv ≠ 2#2`:
1. All 5 WriteBack PC-redirect strobes (`doMTrapJump`, `doSTrapJump`, `doMretJump`, `doSretJump`,
   `doWbPcRedoJump`) are pairwise mutually exclusive.
2. Whenever `wbRedo = 1#1`, `wbJump = (0#1, 0#1, 0#1, 0#1, 1#1, ())` (`wbRedo` overrides all
traps/XRETs). -/
theorem csrTrap_redirect_mutex
    (effPriv : BitVec 2) (hLegal : effPriv ≠ 2#2)
    (hadException irqValid irqTargetPrivM : BitVec 1)
    (excPend3_1 : BitVec 3) (libPcValid2 dbgHalt dbgStep : BitVec 1)
    (medeleg : BitVec 12) (excCode : BitVec 4)
    (wbValid wbMemEn dcWbRedo : BitVec 1)
    (wbEnvCtrl : BitVec 3) (wbInst29_28 : BitVec 2) :
    let inp : TrapDetectIn.interp :=
      (effPriv, hadException, irqValid, irqTargetPrivM, excPend3_1, libPcValid2,
       dbgHalt, dbgStep, medeleg, excCode, wbValid, wbMemEn, dcWbRedo, wbEnvCtrl, wbInst29_28, ())
    let r := (trapDetectBody (var := QType.interp) (fn :=
      QType.interpFn) inp).interp.2.2.2.2.2.2.2.2.2.1
    let (mT, sT, mR, sR, redo, _) := r
    ((mT = 1#1 → sT = 0#1 ∧ mR = 0#1 ∧ sR = 0#1 ∧ redo = 0#1) ∧
     (sT = 1#1 → mT = 0#1 ∧ mR = 0#1 ∧ sR = 0#1 ∧ redo = 0#1) ∧
     (mR = 1#1 → mT = 0#1 ∧ sT = 0#1 ∧ sR = 0#1 ∧ redo = 0#1) ∧
     (sR = 1#1 → mT = 0#1 ∧ sT = 0#1 ∧ mR = 0#1 ∧ redo = 0#1) ∧
     (redo = 1#1 → mT = 0#1 ∧ sT = 0#1 ∧ mR = 0#1 ∧ sR = 0#1)) ∧
    ((is1 wbValid && is1 wbMemEn && is1 dcWbRedo) = true → r = (0#1, 0#1, 0#1, 0#1, 1#1, ())) := by
  have h := csrTrap_wbTrapXret_spec effPriv hLegal hadException irqValid irqTargetPrivM excPend3_1
    libPcValid2 dbgHalt dbgStep medeleg excCode wbValid wbMemEn dcWbRedo wbEnvCtrl wbInst29_28
  dsimp only [] at h ⊢
  rw [h]
  dsimp only [wbTrapXretRef]
  refine ⟨?_, ?_⟩
  · have hMutex : ∀ (anyB xretB redoB b28 b29 tgtSB : Bool),
        let j := (anyB || xretB) && !redoB
        let v28 := xretB && b28
        let mT := b1 (j && !v28 && !tgtSB)
        let sT := b1 (j && !v28 && tgtSB)
        let mR := b1 (j && (v28 && b29))
        let sR := b1 (j && (v28 && !b29))
        let rd := b1 redoB
        (mT = 1#1 → sT = 0#1 ∧ mR = 0#1 ∧ sR = 0#1 ∧ rd = 0#1) ∧
        (sT = 1#1 → mT = 0#1 ∧ mR = 0#1 ∧ sR = 0#1 ∧ rd = 0#1) ∧
        (mR = 1#1 → mT = 0#1 ∧ sT = 0#1 ∧ sR = 0#1 ∧ rd = 0#1) ∧
        (sR = 1#1 → mT = 0#1 ∧ sT = 0#1 ∧ mR = 0#1 ∧ rd = 0#1) ∧
        (rd = 1#1 → mT = 0#1 ∧ sT = 0#1 ∧ mR = 0#1 ∧ sR = 0#1) := by
      intro anyB xretB redoB b28 b29 tgtSB
      cases anyB <;> cases xretB <;> cases redoB <;> cases b28 <;> cases b29 <;> cases tgtSB <;>
        decide
    exact hMutex _ _ _ _ _ _
  · intro hRedo
    simp only [hRedo, Bool.not_true, Bool.and_false, Bool.false_and, b1]
    rfl

/-! ### 2.2 Decision 16 Centerpiece: `csrTrap_eventPatchMerge_spec` -/

private theorem bv64_reassemble (x : BitVec 64) :
    BitVec.cast (by decide : 32 + 32 = 64) (x.extractLsb' 32 32 ++ x.extractLsb' 0 32) = x := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_cast, BitVec.getLsbD_append, BitVec.getLsbD_extractLsb']
  by_cases h : i < 32
  · simp [h, Nat.zero_add]
  · have h2 : i - 32 < 32 := by omega
    have h3 : 32 + (i - 32) = i := by omega
    simp [h, h2, h3]

@[inline] def asBv2 (x : PrivMode.qtype.interp) : BitVec 2 := x
@[inline] def asBv3 (x : IrqCode.qtype.interp) : BitVec 3 := x

/-- Predicate asserting that the Execute-stage Zicsr write strobe in `csrTrapNextFn` is `0#1`. -/
def csrWrFireOf (arg : CsrTrapNextIn.interp) : BitVec 1 :=
  let effPriv := asBv2 arg.2.2.1.1
  let ctrl    := arg.2.2.2.2.1
  let exe     := arg.2.2.2.2.2.2.2.1
  let exeNotStuck := BitVec.ofBool (ctrl.2.2.1 == 0#1)
  let csrPrivOk   := BitVec.ofBool (BitVec.ule (exe.2.2.2.2.2.1.extractLsb' 28 2) effPriv)
  exe.1 &&& (exeNotStuck &&& (exe.2.1 &&& (exe.2.2.2.1 &&& csrPrivOk)))

set_option maxHeartbeats 800000 in
private theorem csrTrapNext_file_noRst_noWr
    (arg : CsrTrapNextIn.interp)
    (hNoRst : arg.1 = 0#1)
    (hNoWr  : csrWrFireOf arg = 0#1) :
    let st    := arg.2.1
    let cf    := st.1
    let cm    := st.2.1
    let ms    := cf.2.1
    let ep    := cm.2.2.1
    let pi    := cm.1
    let early := arg.2.2.1
    let effP  := early.1
    let wt    := early.2.2.2.2.2.2.2.1
    let mTrapE := wt.2.2.2.1
    let sTrapE := wt.2.2.2.2.1
    let mretR  := wt.2.2.2.2.2.2.1
    let sretR  := wt.2.2.2.2.2.2.2.1
    let wbRedo := wt.2.2.2.2.2.2.2.2.1
    let wbDcE  := early.2.2.2.2.2.2.1
    let ctrl   := arg.2.2.2.2.1
    let wb     := arg.2.2.2.2.2.2.2.2.1
    let f'     := (csrTrapNextMod.eval arg).1
    let clrMprv := sretR ||| (mretR &&& BitVec.ofBool (BitVec.ofBool (asBv2 ms.1 == 3#2) == 0#1))
    let trapCode4 := if (ep.2.2.2.1 != 0#1) = true then ep.2.1
                     else BitVec.cast (by decide : 3 + 1 = 4) (asBv3 pi.2.2.1 ++ 1#1)
    let minstretInc := wb.1 &&& (BitVec.ofBool (ctrl.2.2.2.2.1 == 0#1) &&&
      (BitVec.ofBool (wbRedo == 0#1) &&& BitVec.ofBool (wbDcE == 0#1)))
    ∃ ic' : IrqCsrsState.interp, f' =
      (if (mretR != 0#1) = true then ms.1
       else if (sretR != 0#1) = true then BitVec.cast (by decide : 1 + 1 = 2) (0#1 ++ ms.2.1)
       else if (mTrapE != 0#1) = true then 3#2
       else if (sTrapE != 0#1) = true then 1#2
       else cf.1,
       (if (mretR != 0#1) = true then 0#2 else if (mTrapE != 0#1) = true then effP else ms.1,
        if (sretR != 0#1) = true then 0#1 else if (sTrapE !=
          0#1) = true then (asBv2 effP).extractLsb' 0 1 else ms.2.1,
        if (mretR != 0#1) = true then ms.2.2.2.1 else if (mTrapE !=
          0#1) = true then 0#1 else ms.2.2.1,
        if (mretR != 0#1) = true then 1#1 else if (mTrapE !=
          0#1) = true then ms.2.2.1 else ms.2.2.2.1,
        if (sretR != 0#1) = true then ms.2.2.2.2.2.1 else if (sTrapE !=
          0#1) = true then 0#1 else ms.2.2.2.2.1,
        if (sretR != 0#1) = true then 1#1 else if (sTrapE !=
          0#1) = true then ms.2.2.2.2.1 else ms.2.2.2.2.2.1,
        ms.2.2.2.2.2.2.1,
        ms.2.2.2.2.2.2.2.1,
        if (clrMprv != 0#1) = true then 0#1 else ms.2.2.2.2.2.2.2.2.1, ()),
       cf.2.2.1,
       cf.2.2.2.1,
       (cf.2.2.2.2.1.1,
        cf.2.2.2.2.1.2.1,
        if (mTrapE != 0#1) = true then wb.2.2.1 else cf.2.2.2.2.1.2.2.1,
        if (mTrapE != 0#1) = true then BitVec.ofBool (ep.2.2.2.1 == 0#1) else cf.2.2.2.2.1.2.2.2.1,
        if (mTrapE != 0#1) = true then trapCode4 else cf.2.2.2.2.1.2.2.2.2.1,
        if ((mTrapE &&& ep.2.2.2.1) != 0#1) = true then ep.2.2.1 else cf.2.2.2.2.1.2.2.2.2.2.1,
        cf.2.2.2.2.1.2.2.2.2.2.2.1, ()),
       (cf.2.2.2.2.2.1.1,
        cf.2.2.2.2.2.1.2.1,
        if (sTrapE != 0#1) = true then wb.2.2.1 else cf.2.2.2.2.2.1.2.2.1,
        if (sTrapE != 0#1) = true then BitVec.ofBool (ep.2.2.2.1 ==
          0#1) else cf.2.2.2.2.2.1.2.2.2.1,
        if (sTrapE != 0#1) = true then trapCode4 else cf.2.2.2.2.2.1.2.2.2.2.1,
        if ((sTrapE &&& ep.2.2.2.1) != 0#1) = true then ep.2.2.1 else cf.2.2.2.2.2.1.2.2.2.2.2.1,
        cf.2.2.2.2.2.1.2.2.2.2.2.2.1, ()),
       ic',
       cf.2.2.2.2.2.2.2.1,
       cf.2.2.2.2.2.2.2.2.1 + 1#64,
       if (minstretInc !=
         0#1) = true then cf.2.2.2.2.2.2.2.2.2.1 + 1#64 else cf.2.2.2.2.2.2.2.2.2.1,
       ()) := by
  let rst   := arg.1
  let cf    := arg.2.1.1
  let cm    := arg.2.1.2.1
  let ms    := cf.2.1
  let ep    := cm.2.2.1
  let pi    := cm.1
  let oh    := cm.2.2.2.1
  let early := arg.2.2.1
  let effP  := early.1
  let wbDcE := early.2.2.2.2.2.2.1
  let wt    := early.2.2.2.2.2.2.2.1
  let mTrapE := wt.2.2.2.1
  let sTrapE := wt.2.2.2.2.1
  let mretR  := wt.2.2.2.2.2.2.1
  let sretR  := wt.2.2.2.2.2.2.2.1
  let wbRedo := wt.2.2.2.2.2.2.2.2.1
  let wdata  := arg.2.2.2.1.1
  let ctrl   := arg.2.2.2.2.1
  let wb     := arg.2.2.2.2.2.2.2.2.1
  let wr     := csrWrFireOf arg
  let wrMst  := wr &&& oh.extractLsb' 9 1
  let wrSst  := wr &&& (oh.extractLsb' 9 1 ||| oh.extractLsb' 0 1)
  let wrSatp := wr &&& oh.extractLsb' 8 1
  let wrMed  := wr &&& oh.extractLsb' 11 1
  let wrMisa := wr &&& oh.extractLsb' 10 1
  let wMpp   := wdata.extractLsb' 11 2
  let clrMprv := sretR ||| (mretR &&& BitVec.ofBool (BitVec.ofBool (asBv2 ms.1 == 3#2) == 0#1))
  let trapCode4 := if (ep.2.2.2.1 != 0#1) = true then ep.2.1
                   else BitVec.cast (by decide : 3 + 1 = 4) (asBv3 pi.2.2.1 ++ 1#1)
  let minstretInc := wb.1 &&& (BitVec.ofBool (ctrl.2.2.2.2.1 == 0#1) &&&
    (BitVec.ofBool (wbRedo == 0#1) &&& BitVec.ofBool (wbDcE == 0#1)))
  let minstretBase :=
    if (minstretInc != 0#1) = true then cf.2.2.2.2.2.2.2.2.2.1 + 1#64 else cf.2.2.2.2.2.2.2.2.2.1
  let mcycInc := cf.2.2.2.2.2.2.2.2.1 + 1#64
  let wMed := BitVec.cast (by decide : 1 + (2 + (6 + 3)) = 12)
    (wdata.extractLsb' 15 1 ++ (wdata.extractLsb' 12 2 ++ (wdata.extractLsb' 4 6 ++
      wdata.extractLsb' 0 3)))
  have hDef : (csrTrapNextMod.eval arg).1 =
      (if (rst != 0#1) = true then 3#2
       else if (mretR != 0#1) = true then ms.1
       else if (sretR != 0#1) = true then BitVec.cast (by decide : 1 + 1 = 2) (0#1 ++ ms.2.1)
       else if (mTrapE != 0#1) = true then 3#2
       else if (sTrapE != 0#1) = true then 1#2
       else cf.1,
       (if (rst != 0#1) = true then 3#2
        else if ((wrMst &&&
          BitVec.ofBool (BitVec.ofBool (wMpp == 2#2) == 0#1)) != 0#1) = true then wMpp
        else if (mretR != 0#1) = true then 0#2 else if (mTrapE != 0#1) = true then effP else ms.1,
        if (rst != 0#1) = true then 1#1 else if (wrSst != 0#1) = true then wdata.extractLsb' 8 1
        else if (sretR != 0#1) = true then 0#1 else if (sTrapE !=
          0#1) = true then (asBv2 effP).extractLsb' 0 1 else ms.2.1,
        if (rst != 0#1) = true then 0#1 else if (wrMst != 0#1) = true then wdata.extractLsb' 3 1
        else if (mretR != 0#1) = true then ms.2.2.2.1 else if (mTrapE !=
          0#1) = true then 0#1 else ms.2.2.1,
        if (rst != 0#1) = true then 0#1 else if (wrMst != 0#1) = true then wdata.extractLsb' 7 1
        else if (mretR != 0#1) = true then 1#1 else if (mTrapE !=
          0#1) = true then ms.2.2.1 else ms.2.2.2.1,
        if (rst != 0#1) = true then 0#1 else if (wrSst != 0#1) = true then wdata.extractLsb' 1 1
        else if (sretR != 0#1) = true then ms.2.2.2.2.2.1 else if (sTrapE !=
          0#1) = true then 0#1 else ms.2.2.2.2.1,
        if (rst != 0#1) = true then 0#1 else if (wrSst != 0#1) = true then wdata.extractLsb' 5 1
        else if (sretR != 0#1) = true then 1#1 else if (sTrapE !=
          0#1) = true then ms.2.2.2.2.1 else ms.2.2.2.2.2.1,
        if (rst != 0#1) = true then 0#1 else if (wrSst !=
          0#1) = true then wdata.extractLsb' 19 1 else ms.2.2.2.2.2.2.1,
        if (rst != 0#1) = true then 0#1 else if (wrSst !=
          0#1) = true then wdata.extractLsb' 18 1 else ms.2.2.2.2.2.2.2.1,
        if (rst != 0#1) = true then 0#1 else if (wrSst != 0#1) = true then wdata.extractLsb' 17 1
        else if (clrMprv != 0#1) = true then 0#1 else ms.2.2.2.2.2.2.2.2.1, ()),
       (if (rst != 0#1) = true then 0#1 else if (wrSatp !=
         0#1) = true then wdata.extractLsb' 31 1 else cf.2.2.1.1,
        if (rst != 0#1) = true then 0#9 else if (wrSatp !=
          0#1) = true then wdata.extractLsb' 22 9 else cf.2.2.1.2.1,
        if (rst != 0#1) = true then 0#22 else if (wrSatp !=
          0#1) = true then wdata.extractLsb' 0 22 else cf.2.2.1.2.2.1, ()),
       if (rst != 0#1) = true then 0#12 else if (wrMed != 0#1) = true then wMed else cf.2.2.2.1,
       (if (rst != 0#1) = true then 0x18000000#30 else if ((wr &&&
         oh.extractLsb' 14 1) != 0#1) = true then wdata.extractLsb' 2 30 else cf.2.2.2.2.1.1,
        if (rst != 0#1) = true then 0#2 else if ((wr &&&
          oh.extractLsb' 14 1) != 0#1) = true then wdata.extractLsb' 0 2 else cf.2.2.2.2.1.2.1,
        if ((wr &&&
          oh.extractLsb' 16 1) != 0#1) = true then wdata else if (mTrapE !=
            0#1) = true then wb.2.2.1 else cf.2.2.2.2.1.2.2.1,
        if ((wr &&&
          oh.extractLsb' 17 1) != 0#1) = true then wdata.extractLsb' 31 1 else if (mTrapE !=
            0#1) = true then BitVec.ofBool (ep.2.2.2.1 == 0#1) else cf.2.2.2.2.1.2.2.2.1,
        if ((wr &&&
          oh.extractLsb' 17 1) != 0#1) = true then wdata.extractLsb' 0 4 else if (mTrapE !=
            0#1) = true then trapCode4 else cf.2.2.2.2.1.2.2.2.2.1,
        if ((wr &&& oh.extractLsb' 18 1) != 0#1) = true then wdata else if ((mTrapE &&&
          ep.2.2.2.1) != 0#1) = true then ep.2.2.1 else cf.2.2.2.2.1.2.2.2.2.2.1,
        if ((wr &&& oh.extractLsb' 15 1) != 0#1) = true then wdata else cf.2.2.2.2.1.2.2.2.2.2.2.1,
          ()),
       (if ((wr &&&
         oh.extractLsb' 2 1) != 0#1) = true then wdata.extractLsb' 2 30 else cf.2.2.2.2.2.1.1,
        if ((wr &&&
          oh.extractLsb' 2 1) != 0#1) = true then wdata.extractLsb' 0 2 else cf.2.2.2.2.2.1.2.1,
        if ((wr &&&
          oh.extractLsb' 4 1) != 0#1) = true then wdata else if (sTrapE !=
            0#1) = true then wb.2.2.1 else cf.2.2.2.2.2.1.2.2.1,
        if ((wr &&&
          oh.extractLsb' 5 1) != 0#1) = true then wdata.extractLsb' 31 1 else if (sTrapE !=
            0#1) = true then BitVec.ofBool (ep.2.2.2.1 == 0#1) else cf.2.2.2.2.2.1.2.2.2.1,
        if ((wr &&&
          oh.extractLsb' 5 1) != 0#1) = true then wdata.extractLsb' 0 4 else if (sTrapE !=
            0#1) = true then trapCode4 else cf.2.2.2.2.2.1.2.2.2.2.1,
        if ((wr &&& oh.extractLsb' 6 1) != 0#1) = true then wdata else if ((sTrapE &&&
          ep.2.2.2.1) != 0#1) = true then ep.2.2.1 else cf.2.2.2.2.2.1.2.2.2.2.2.1,
        if ((wr &&&
          oh.extractLsb' 3 1) != 0#1) = true then wdata else cf.2.2.2.2.2.1.2.2.2.2.2.2.1, ()),
       (csrTrapNextMod.eval arg).1.2.2.2.2.2.2.1,
       (if (rst != 0#1) = true then 1#2 else if (wrMisa !=
         0#1) = true then wdata.extractLsb' 30 2 else cf.2.2.2.2.2.2.2.1.1,
        if (rst != 0#1) = true then 0#26 else if (wrMisa !=
          0#1) = true then wdata.extractLsb' 0 26 else cf.2.2.2.2.2.2.2.1.2.1, ()),
       if (rst != 0#1) = true then 0#64
       else BitVec.cast (by decide : 32 + 32 = 64)
         ((if ((wr &&&
           oh.extractLsb' 23 1) != 0#1) = true then wdata else mcycInc.extractLsb' 32 32) ++
          (if ((wr &&&
            oh.extractLsb' 21 1) != 0#1) = true then wdata else mcycInc.extractLsb' 0 32)),
       if (rst != 0#1) = true then 0#64
       else BitVec.cast (by decide : 32 + 32 = 64)
         ((if ((wr &&&
           oh.extractLsb' 24 1) != 0#1) = true then wdata else minstretBase.extractLsb' 32 32) ++
          (if ((wr &&&
            oh.extractLsb' 22 1) != 0#1) = true then wdata else minstretBase.extractLsb' 0 32)),
       ()) := rfl
  refine ⟨(csrTrapNextMod.eval arg).1.2.2.2.2.2.2.1, hDef.trans ?_⟩
  have hSimp : ∀ (r w : BitVec 1), r = 0#1 → w = 0#1 →
      (if (r != 0#1) = true then 3#2
       else if (mretR != 0#1) = true then ms.1
       else if (sretR != 0#1) = true then BitVec.cast (by decide : 1 + 1 = 2) (0#1 ++ ms.2.1)
       else if (mTrapE != 0#1) = true then 3#2
       else if (sTrapE != 0#1) = true then 1#2
       else cf.1,
       (if (r != 0#1) = true then 3#2
        else if (((w &&& oh.extractLsb' 9 1) &&&
          BitVec.ofBool (BitVec.ofBool (wMpp == 2#2) == 0#1)) != 0#1) = true then wMpp
        else if (mretR != 0#1) = true then 0#2 else if (mTrapE != 0#1) = true then effP else ms.1,
        if (r != 0#1) = true then 1#1 else if ((w &&& (oh.extractLsb' 9 1 |||
          oh.extractLsb' 0 1)) != 0#1) = true then wdata.extractLsb' 8 1
        else if (sretR != 0#1) = true then 0#1 else if (sTrapE !=
          0#1) = true then (asBv2 effP).extractLsb' 0 1 else ms.2.1,
        if (r != 0#1) = true then 0#1 else if ((w &&&
          oh.extractLsb' 9 1) != 0#1) = true then wdata.extractLsb' 3 1
        else if (mretR != 0#1) = true then ms.2.2.2.1 else if (mTrapE !=
          0#1) = true then 0#1 else ms.2.2.1,
        if (r != 0#1) = true then 0#1 else if ((w &&&
          oh.extractLsb' 9 1) != 0#1) = true then wdata.extractLsb' 7 1
        else if (mretR != 0#1) = true then 1#1 else if (mTrapE !=
          0#1) = true then ms.2.2.1 else ms.2.2.2.1,
        if (r != 0#1) = true then 0#1 else if ((w &&& (oh.extractLsb' 9 1 |||
          oh.extractLsb' 0 1)) != 0#1) = true then wdata.extractLsb' 1 1
        else if (sretR != 0#1) = true then ms.2.2.2.2.2.1 else if (sTrapE !=
          0#1) = true then 0#1 else ms.2.2.2.2.1,
        if (r != 0#1) = true then 0#1 else if ((w &&& (oh.extractLsb' 9 1 |||
          oh.extractLsb' 0 1)) != 0#1) = true then wdata.extractLsb' 5 1
        else if (sretR != 0#1) = true then 1#1 else if (sTrapE !=
          0#1) = true then ms.2.2.2.2.1 else ms.2.2.2.2.2.1,
        if (r != 0#1) = true then 0#1 else if ((w &&& (oh.extractLsb' 9 1 |||
          oh.extractLsb' 0 1)) != 0#1) = true then wdata.extractLsb' 19 1 else ms.2.2.2.2.2.2.1,
        if (r != 0#1) = true then 0#1 else if ((w &&& (oh.extractLsb' 9 1 |||
          oh.extractLsb' 0 1)) != 0#1) = true then wdata.extractLsb' 18 1 else ms.2.2.2.2.2.2.2.1,
        if (r != 0#1) = true then 0#1 else if ((w &&& (oh.extractLsb' 9 1 |||
          oh.extractLsb' 0 1)) != 0#1) = true then wdata.extractLsb' 17 1
        else if (clrMprv != 0#1) = true then 0#1 else ms.2.2.2.2.2.2.2.2.1, ()),
       (if (r != 0#1) = true then 0#1 else if ((w &&&
         oh.extractLsb' 8 1) != 0#1) = true then wdata.extractLsb' 31 1 else cf.2.2.1.1,
        if (r != 0#1) = true then 0#9 else if ((w &&&
          oh.extractLsb' 8 1) != 0#1) = true then wdata.extractLsb' 22 9 else cf.2.2.1.2.1,
        if (r != 0#1) = true then 0#22 else if ((w &&&
          oh.extractLsb' 8 1) != 0#1) = true then wdata.extractLsb' 0 22 else cf.2.2.1.2.2.1, ()),
       if (r != 0#1) = true then 0#12 else if ((w &&&
         oh.extractLsb' 11 1) != 0#1) = true then wMed else cf.2.2.2.1,
       (if (r != 0#1) = true then 0x18000000#30 else if ((w &&&
         oh.extractLsb' 14 1) != 0#1) = true then wdata.extractLsb' 2 30 else cf.2.2.2.2.1.1,
        if (r != 0#1) = true then 0#2 else if ((w &&&
          oh.extractLsb' 14 1) != 0#1) = true then wdata.extractLsb' 0 2 else cf.2.2.2.2.1.2.1,
        if ((w &&&
          oh.extractLsb' 16 1) != 0#1) = true then wdata else if (mTrapE !=
            0#1) = true then wb.2.2.1 else cf.2.2.2.2.1.2.2.1,
        if ((w &&&
          oh.extractLsb' 17 1) != 0#1) = true then wdata.extractLsb' 31 1 else if (mTrapE !=
            0#1) = true then BitVec.ofBool (ep.2.2.2.1 == 0#1) else cf.2.2.2.2.1.2.2.2.1,
        if ((w &&&
          oh.extractLsb' 17 1) != 0#1) = true then wdata.extractLsb' 0 4 else if (mTrapE !=
            0#1) = true then trapCode4 else cf.2.2.2.2.1.2.2.2.2.1,
        if ((w &&& oh.extractLsb' 18 1) != 0#1) = true then wdata else if ((mTrapE &&&
          ep.2.2.2.1) != 0#1) = true then ep.2.2.1 else cf.2.2.2.2.1.2.2.2.2.2.1,
        if ((w &&& oh.extractLsb' 15 1) != 0#1) = true then wdata else cf.2.2.2.2.1.2.2.2.2.2.2.1,
          ()),
       (if ((w &&&
         oh.extractLsb' 2 1) != 0#1) = true then wdata.extractLsb' 2 30 else cf.2.2.2.2.2.1.1,
        if ((w &&&
          oh.extractLsb' 2 1) != 0#1) = true then wdata.extractLsb' 0 2 else cf.2.2.2.2.2.1.2.1,
        if ((w &&&
          oh.extractLsb' 4 1) != 0#1) = true then wdata else if (sTrapE !=
            0#1) = true then wb.2.2.1 else cf.2.2.2.2.2.1.2.2.1,
        if ((w &&&
          oh.extractLsb' 5 1) != 0#1) = true then wdata.extractLsb' 31 1 else if (sTrapE !=
            0#1) = true then BitVec.ofBool (ep.2.2.2.1 == 0#1) else cf.2.2.2.2.2.1.2.2.2.1,
        if ((w &&&
          oh.extractLsb' 5 1) != 0#1) = true then wdata.extractLsb' 0 4 else if (sTrapE !=
            0#1) = true then trapCode4 else cf.2.2.2.2.2.1.2.2.2.2.1,
        if ((w &&& oh.extractLsb' 6 1) != 0#1) = true then wdata else if ((sTrapE &&&
          ep.2.2.2.1) != 0#1) = true then ep.2.2.1 else cf.2.2.2.2.2.1.2.2.2.2.2.1,
        if ((w &&& oh.extractLsb' 3 1) != 0#1) = true then wdata else cf.2.2.2.2.2.1.2.2.2.2.2.2.1,
          ()),
       (csrTrapNextMod.eval arg).1.2.2.2.2.2.2.1,
       (if (r != 0#1) = true then 1#2 else if ((w &&&
         oh.extractLsb' 10 1) != 0#1) = true then wdata.extractLsb' 30 2 else cf.2.2.2.2.2.2.2.1.1,
        if (r != 0#1) = true then 0#26 else if ((w &&&
          oh.extractLsb' 10 1) !=
            0#1) = true then wdata.extractLsb' 0 26 else cf.2.2.2.2.2.2.2.1.2.1, ()),
       if (r != 0#1) = true then 0#64
       else BitVec.cast (by decide : 32 + 32 = 64)
         ((if ((w &&&
           oh.extractLsb' 23 1) != 0#1) = true then wdata else mcycInc.extractLsb' 32 32) ++
          (if ((w &&&
            oh.extractLsb' 21 1) != 0#1) = true then wdata else mcycInc.extractLsb' 0 32)),
       if (r != 0#1) = true then 0#64
       else BitVec.cast (by decide : 32 + 32 = 64)
         ((if ((w &&&
           oh.extractLsb' 24 1) != 0#1) = true then wdata else minstretBase.extractLsb' 32 32) ++
          (if ((w &&&
            oh.extractLsb' 22 1) != 0#1) = true then wdata else minstretBase.extractLsb' 0 32)),
       ()) =
      (if (mretR != 0#1) = true then ms.1
       else if (sretR != 0#1) = true then BitVec.cast (by decide : 1 + 1 = 2) (0#1 ++ ms.2.1)
       else if (mTrapE != 0#1) = true then 3#2
       else if (sTrapE != 0#1) = true then 1#2
       else cf.1,
       (if (mretR != 0#1) = true then 0#2 else if (mTrapE != 0#1) = true then effP else ms.1,
        if (sretR != 0#1) = true then 0#1 else if (sTrapE !=
          0#1) = true then (asBv2 effP).extractLsb' 0 1 else ms.2.1,
        if (mretR != 0#1) = true then ms.2.2.2.1 else if (mTrapE !=
          0#1) = true then 0#1 else ms.2.2.1,
        if (mretR != 0#1) = true then 1#1 else if (mTrapE !=
          0#1) = true then ms.2.2.1 else ms.2.2.2.1,
        if (sretR != 0#1) = true then ms.2.2.2.2.2.1 else if (sTrapE !=
          0#1) = true then 0#1 else ms.2.2.2.2.1,
        if (sretR != 0#1) = true then 1#1 else if (sTrapE !=
          0#1) = true then ms.2.2.2.2.1 else ms.2.2.2.2.2.1,
        ms.2.2.2.2.2.2.1,
        ms.2.2.2.2.2.2.2.1,
        if (clrMprv != 0#1) = true then 0#1 else ms.2.2.2.2.2.2.2.2.1, ()),
       cf.2.2.1,
       cf.2.2.2.1,
       (cf.2.2.2.2.1.1,
        cf.2.2.2.2.1.2.1,
        if (mTrapE != 0#1) = true then wb.2.2.1 else cf.2.2.2.2.1.2.2.1,
        if (mTrapE != 0#1) = true then BitVec.ofBool (ep.2.2.2.1 == 0#1) else cf.2.2.2.2.1.2.2.2.1,
        if (mTrapE != 0#1) = true then trapCode4 else cf.2.2.2.2.1.2.2.2.2.1,
        if ((mTrapE &&& ep.2.2.2.1) != 0#1) = true then ep.2.2.1 else cf.2.2.2.2.1.2.2.2.2.2.1,
        cf.2.2.2.2.1.2.2.2.2.2.2.1, ()),
       (cf.2.2.2.2.2.1.1,
        cf.2.2.2.2.2.1.2.1,
        if (sTrapE != 0#1) = true then wb.2.2.1 else cf.2.2.2.2.2.1.2.2.1,
        if (sTrapE != 0#1) = true then BitVec.ofBool (ep.2.2.2.1 ==
          0#1) else cf.2.2.2.2.2.1.2.2.2.1,
        if (sTrapE != 0#1) = true then trapCode4 else cf.2.2.2.2.2.1.2.2.2.2.1,
        if ((sTrapE &&& ep.2.2.2.1) != 0#1) = true then ep.2.2.1 else cf.2.2.2.2.2.1.2.2.2.2.2.1,
        cf.2.2.2.2.2.1.2.2.2.2.2.2.1, ()),
       (csrTrapNextMod.eval arg).1.2.2.2.2.2.2.1,
       cf.2.2.2.2.2.2.2.1,
       mcycInc,
       minstretBase,
       ()) := by
    intro r w hr hw; subst hr; subst hw
    simp only [bv1_zero_ne_zero, BitVec.zero_and, Bool.false_eq_true, ↓reduceIte, bv64_reassemble]
    rfl
  exact hSimp rst wr hNoRst hNoWr

/-- **Theorem (`csrTrap_eventPatchMerge_spec`, Decision 16 Centerpiece):**
Directly on live `csrTrapNextFn` (`csrTrapNextMod.eval`), when `rst = 0#1`,
`csrWrFire = 0#1`, and at most one of `{mretRaw, sretRaw, mTrapEnter, sTrapEnter}` fires:
1. **`MRET` (`mretRaw = 1#1`, others `0#1`):** `privilege' = ms.mpp`, `mstatus'.mpp = user`,
   `mstatus'.mie = ms.mpie`, `mstatus'.mpie = 1#1`, `mstatus'.mprv = if ms.mpp ≠ machine then 0#1
   else ms.mprv`,
   while `sstatus` fields (`spp`, `sie`, `spie`, `mxr`, `sum`), `satp`, `medeleg`, `mTrap`, `sTrap`
   are preserved.
2. **`SRET` (`sretRaw = 1#1`, others `0#1`):** `privilege' = 0#1 ++ ms.spp`, `mstatus'.spp = 0#1`,
   `mstatus'.sie = ms.spie`, `mstatus'.spie = 1#1`, `mstatus'.mprv = 0#1`,
   while `mstatus` M-fields (`mpp`, `mie`, `mpie`, `mxr`, `sum`), `satp`, `medeleg`, `mTrap`,
   `sTrap` are preserved.
3. **M-trap entry (`mTrapEnter = 1#1`, others `0#1`):** `privilege' = machine`, `mstatus'.mpp =
effPriv`,
   `mstatus'.mpie = ms.mie`, `mstatus'.mie = 0#1`, `mTrap'.epc = wb.pc`, `mTrap'.causeIrq =
   !hadException`,
   `mTrap'.causeCode = if hadException then excCode else (pi.code ++ 1#1)`,
   `mTrap'.tval = if hadException then excBadAddr else mTrap.tval`, while `sTrap`, `satp`, `medeleg`
   are preserved.
4. **S-trap entry (`sTrapEnter = 1#1`, others `0#1`):** `privilege' = supervisor`, `mstatus'.spp =
effPriv[0]`,
   `mstatus'.spie = ms.sie`, `mstatus'.sie = 0#1`, `sTrap'.epc = wb.pc`, `sTrap'.causeIrq =
   !hadException`,
   `sTrap'.causeCode = if hadException then excCode else (pi.code ++ 1#1)`,
   `sTrap'.tval = if hadException then excBadAddr else sTrap.tval`, while `mTrap`, `satp`, `medeleg`
   are preserved.
5. **Counters:** `mcycle' = cf.mcycle + 1#64` and `minstret'` increments by `1#64` iff
   `wb.isValid && !ctrl.wbStuck && !wt.wbRedo && !wbDcExc`. -/
theorem csrTrap_eventPatchMerge_spec
    (arg : CsrTrapNextIn.interp)
    (hNoRst : arg.1 = 0#1)
    (hNoWr  : csrWrFireOf arg = 0#1) :
    let cf     := arg.2.1.1
    let cm     := arg.2.1.2.1
    let ms     := cf.2.1
    let ep     := cm.2.2.1
    let pi     := cm.1
    let effP   := arg.2.2.1.1
    let wbDcE  := arg.2.2.1.2.2.2.2.2.2.1
    let wt     := arg.2.2.1.2.2.2.2.2.2.2.1
    let mTrapE := wt.2.2.2.1
    let sTrapE := wt.2.2.2.2.1
    let mretR  := wt.2.2.2.2.2.2.1
    let sretR  := wt.2.2.2.2.2.2.2.1
    let wbRedo := wt.2.2.2.2.2.2.2.2.1
    let ctrl   := arg.2.2.2.2.1
    let wb     := arg.2.2.2.2.2.2.2.2.1
    let f'     := (csrTrapNextMod.eval arg).1
    let trapCode4 := if is1 ep.2.2.2.1 then ep.2.1
                     else BitVec.cast (by decide : 3 + 1 = 4) (asBv3 pi.2.2.1 ++ 1#1)
    let minstretInc := is1 wb.1 && !is1 ctrl.2.2.2.2.1 && !is1 wbRedo && !is1 wbDcE
    -- (1) Single-event MRET
    (mretR = 1#1 → sretR = 0#1 → mTrapE = 0#1 → sTrapE = 0#1 →
      f'.1 = ms.1 ∧
      f'.2.1 = (0#2, ms.2.1, ms.2.2.2.1, 1#1, ms.2.2.2.2.1, ms.2.2.2.2.2.1,
                ms.2.2.2.2.2.2.1, ms.2.2.2.2.2.2.2.1,
                if asBv2 ms.1 != 3#2 then 0#1 else ms.2.2.2.2.2.2.2.2.1, ()) ∧
      f'.2.2.1 = cf.2.2.1 ∧ f'.2.2.2.1 = cf.2.2.2.1 ∧
      f'.2.2.2.2.1 = cf.2.2.2.2.1 ∧ f'.2.2.2.2.2.1 = cf.2.2.2.2.2.1) ∧
    -- (2) Single-event SRET
    (mretR = 0#1 → sretR = 1#1 → mTrapE = 0#1 → sTrapE = 0#1 →
      f'.1 = BitVec.cast (by decide : 1 + 1 = 2) (0#1 ++ ms.2.1) ∧
      f'.2.1 = (ms.1, 0#1, ms.2.2.1, ms.2.2.2.1, ms.2.2.2.2.2.1, 1#1,
                ms.2.2.2.2.2.2.1, ms.2.2.2.2.2.2.2.1, 0#1, ()) ∧
      f'.2.2.1 = cf.2.2.1 ∧ f'.2.2.2.1 = cf.2.2.2.1 ∧
      f'.2.2.2.2.1 = cf.2.2.2.2.1 ∧ f'.2.2.2.2.2.1 = cf.2.2.2.2.2.1) ∧
    -- (3) Single-event M-trap entry
    (mretR = 0#1 → sretR = 0#1 → mTrapE = 1#1 → sTrapE = 0#1 →
      f'.1 = 3#2 ∧
      f'.2.1 = (effP, ms.2.1, 0#1, ms.2.2.1, ms.2.2.2.2.1, ms.2.2.2.2.2.1,
                ms.2.2.2.2.2.2.1, ms.2.2.2.2.2.2.2.1, ms.2.2.2.2.2.2.2.2.1, ()) ∧
      f'.2.2.1 = cf.2.2.1 ∧ f'.2.2.2.1 = cf.2.2.2.1 ∧
      f'.2.2.2.2.1 = (cf.2.2.2.2.1.1, cf.2.2.2.2.1.2.1, wb.2.2.1,
                      BitVec.ofBool (ep.2.2.2.1 == 0#1), trapCode4,
                      if is1 ep.2.2.2.1 then ep.2.2.1 else cf.2.2.2.2.1.2.2.2.2.2.1,
                      cf.2.2.2.2.1.2.2.2.2.2.2.1, ()) ∧
      f'.2.2.2.2.2.1 = cf.2.2.2.2.2.1) ∧
    -- (4) Single-event S-trap entry
    (mretR = 0#1 → sretR = 0#1 → mTrapE = 0#1 → sTrapE = 1#1 →
      f'.1 = 1#2 ∧
      f'.2.1 = (ms.1, (asBv2 effP).extractLsb' 0 1, ms.2.2.1, ms.2.2.2.1, 0#1, ms.2.2.2.2.1,
                ms.2.2.2.2.2.2.1, ms.2.2.2.2.2.2.2.1, ms.2.2.2.2.2.2.2.2.1, ()) ∧
      f'.2.2.1 = cf.2.2.1 ∧ f'.2.2.2.1 = cf.2.2.2.1 ∧
      f'.2.2.2.2.1 = cf.2.2.2.2.1 ∧
      f'.2.2.2.2.2.1 = (cf.2.2.2.2.2.1.1, cf.2.2.2.2.2.1.2.1, wb.2.2.1,
                        BitVec.ofBool (ep.2.2.2.1 == 0#1), trapCode4,
                        if is1 ep.2.2.2.1 then ep.2.2.1 else cf.2.2.2.2.2.1.2.2.2.2.2.1,
                        cf.2.2.2.2.2.1.2.2.2.2.2.2.1, ())) ∧
    -- (5) Hardware counters (`mcycle` & `minstret`)
    (f'.2.2.2.2.2.2.2.2.1 = cf.2.2.2.2.2.2.2.2.1 + 1#64 ∧
     f'.2.2.2.2.2.2.2.2.2.1 =
       if minstretInc then cf.2.2.2.2.2.2.2.2.2.1 + 1#64 else cf.2.2.2.2.2.2.2.2.2.1) := by
  have ⟨ic', hFile⟩ := csrTrapNext_file_noRst_noWr arg hNoRst hNoWr
  have hMprvMret : ∀ (mpp : BitVec 2),
      ((0#1 |||
        (1#1 &&& BitVec.ofBool (BitVec.ofBool (mpp == 3#2) == 0#1))) != 0#1) = (mpp != 3#2) := by
    decide
  have hInstCond : ∀ (a b c d : BitVec 1),
      ((a &&& (BitVec.ofBool (b == 0#1) &&& (BitVec.ofBool (c == 0#1) &&&
        BitVec.ofBool (d == 0#1)))) != 0#1) =
        (is1 a && !is1 b && !is1 c && !is1 d) := by
    decide
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · -- (1) MRET
    intro hM hS hMT0 hST0
    rw [hFile]; dsimp only []
    rw [hM, hS, hMT0, hST0]
    simp only [bv1_one_ne_zero, bv1_zero_ne_zero, BitVec.zero_and, Bool.false_eq_true, ↓reduceIte,
      hMprvMret]
    exact ⟨trivial, rfl, trivial, trivial, rfl, rfl⟩
  · -- (2) SRET
    intro hM hS hMT0 hST0
    rw [hFile]; dsimp only []
    rw [hM, hS, hMT0, hST0]
    simp only [bv1_one_ne_zero, bv1_zero_ne_zero, BitVec.zero_and, bv1_one_or, Bool.false_eq_true,
      ↓reduceIte]
    exact ⟨rfl, rfl, trivial, trivial, rfl, rfl⟩
  · -- (3) M-trap entry
    intro hM hS hMT1 hST0
    rw [hFile]; dsimp only []
    rw [hM, hS, hMT1, hST0]
    simp only [bv1_one_ne_zero, bv1_zero_ne_zero, BitVec.zero_and, bv1_zero_or, bv1_one_and,
      Bool.false_eq_true, ↓reduceIte, is1]
    exact ⟨rfl, rfl, trivial, trivial, rfl, rfl⟩
  · -- (4) S-trap entry
    intro hM hS hMT0 hST1
    rw [hFile]; dsimp only []
    rw [hM, hS, hMT0, hST1]
    simp only [bv1_one_ne_zero, bv1_zero_ne_zero, BitVec.zero_and, bv1_zero_or, bv1_one_and,
      Bool.false_eq_true, ↓reduceIte, is1]
    exact ⟨rfl, rfl, trivial, trivial, rfl, rfl⟩
  · -- (5) Counters
    rw [hFile]; dsimp only []
    simp only [hInstCond]
    exact ⟨trivial, trivial⟩

end CsrTrapSpecs


end LeanQbe.T.Examples.Quartz.Bao1x.Verify.Specs.CsrMmuSpecs

end
