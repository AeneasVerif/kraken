/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivIndLoopsSemEarlyBase
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalcExt.OomFrame
import LeanQbe.T.Logic.FrameCalcExt.GrindPacks
import LeanQbe.T.Logic.C0Grind
import LeanQbe.T.Logic.FrameCalc.WnfTactics
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.Bytes
import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# Wave-E6 Stage-0 Post-`mkIndFreshName` Tail & `StInv 0` Semantics
(`SingleFile/UnivIndLoopsSemEarlyStage0`)

Architecture-free (`0` ISA imports `#eval` guard, `0` `@[extern]`, `0` `unsafe`, `0`
`maxHeartbeats`, `<= std3`, `100%` direct `#assert_std3` on ALL public declarations, `0` `sorry`)
shard discharging `MR 107`'s `hMid` (the post-`lk_ind_mk_ind_fresh_name` tail of
`lk_ind_state_new` on `lkIndPreK 13`):

1. **Exact Array / Zero-Init Loop Walk (`lkU64Array_eq_array64_early`, `lkU64Array_snoc_early`,
   `lkIndStateNewZeroLoop_arrays_compiled`, `lkIndStateNewTail_sem0_compiled`)**:
   - Composes with `MR 107`'s `StateNew.lkIndStateNewTail_pin_compiled` and accumulates the exact
     zeroed `nindices` (`array64`), `m_has_projs` (`bytes`), and `m_has_eta` (`bytes`) arrays on
     every non-null return `self ≠ 0#64`!
2. **Exact Growable `ind_types` Push & Loop Walk (`lkIndObjVecPushOwnedSpec_buf_pres`,
   `lkIndStateNewTypesLoop_sem0_compiled`)**:
   - Walks `lkIndObjVecPushOwnedSpec` across ALL 3 paths (`sz ≠ cap` in-place, `data = 0` initial
     `c0_mheap_malloc`, `data ≠ 0` `c0_mheap_realloc`), and walks `lkIndStateNewTypesLoop` on
     `lkIndPreK 13` (`lk_list_head`, `lk_ind_objvec_push_borrowed`, OOM destroy, `lk_list_tail`),
     pinning `lkIndObjVecBufMem` and `sfIndStateNewPinMem`!
3. **Complete Stage-0 `hMid` Discharger & `StInv 0` Assembly (`sfIndStage0_midTail_compiled`,
   `sfIndStage0_stateNew_sem0_compiled`)**:
   - Wires `lk_ngen_init` + `lk_dec` + `lk_decl_induct_types` + `lkIndStateNewTypesLoop` +
     `lkIndStateNewTail` into `MR 107`'s `sfIndStage0_stateNew_compiled` to produce concrete
     `SfIndEarlySt0` pinning `pool`, `envPtr`, `opsPtr`, `lpsP`, `np`, `ind_types`, and zeroed
     arrays!
-/

set_option framecalc.check true
set_option autoImplicit false

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivIndLoopsSemEarlyStage0

open Std.ExtHashMap LeanQbe.T LeanQbe.T.FC LeanQbe.T.FC.Ext LeanQbe.T.Rep LeanQbe.T.Native
open LeanQbe.T.Std.Alloc.Spec LeanQbe.T.Std.Alloc.Growable.Spec.MultiHeap
open LeanQbe.T.Examples.LeanKernel.Spec
open LeanQbe.T.Examples.LeanKernel.Spec.Model
open LeanQbe.T.Examples.LeanKernel.Runtime.LeanObj
open LeanQbe.T.Examples.LeanKernel.Runtime.Spec
open LeanQbe.T.Examples.LeanKernel.Core.Spec
open LeanQbe.T.Examples.LeanKernel.TypeChecker.LocalCtxProofs
open LeanQbe.T.Examples.LeanKernel.Env
open LeanQbe.T.Examples.LeanKernel.Env.Spec
open LeanQbe.T.Examples.LeanKernel.Env.Decl
open LeanQbe.T.Examples.LeanKernel.Env.QuotProofs
  (lkCps lkCps_mono SpecMono lkIncSpec_mono lkDecCoreSpec_mono)
open LeanQbe.T.Examples.LeanKernel.Env.ProofsDecl
open LeanQbe.T.Examples.LeanKernel.Env.Inductive
open LeanQbe.T.Examples.LeanKernel.Env.InductiveProofs
open LeanQbe.T.Examples.LeanKernel.Env.InductiveWp
open LeanQbe.T.Examples.LeanKernel.Env.InductiveWp2
open LeanQbe.T.Examples.LeanKernel.Env.InductiveWp3
open LeanQbe.T.Examples.LeanKernel.Env.InductiveWp4
open LeanQbe.T.Examples.LeanKernel.Env.InductiveWp5
open LeanQbe.T.Examples.LeanKernel.Env.InductiveWp6
open LeanQbe.T.Examples.LeanKernel.Env.InductiveWp7
open LeanQbe.T.Examples.LeanKernel.Env.InductiveCicBridge
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddDeclCoreWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddDeclIndWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddIndSnapWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddIndCoreSoundBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddIndCoreEntry7Base
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddIndCoreEntry7Stages
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivArenaDriverWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivArenaDriverWpPlain
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivArenaTotalSafetyWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivIndStagesInner7Base
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivIndStagesInner7StateNew
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivIndStagesInner7Top
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivIndStagesLoops7Base
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivIndStagesLoops7Callees
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivIndStagesLoops7Top
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivIndLoopsSemEarly
open scoped LeanQbe.T.FC LeanQbe.T.BvHom LeanQbe.T.FC.Ext

-- Architecture-free import guard: zero ISA imports permitted.
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "SingleFile.UnivIndLoopsSemEarlyStage0 leaked arch imports: {arch.toList}"

local notation "ty1" => ([i64] : List Ty)
local notation "ty2" => ([i64, i64] : List Ty)
local notation "ty3" => ([i64, i64, i64] : List Ty)

/-! ## Private BitVec, Bytes, & Frame Helpers -/

private theorem bv64_add_ofNat_s0 (a : BitVec 64) (m n : Nat) :
    a + BitVec.ofNat 64 m + BitVec.ofNat 64 n = a + BitVec.ofNat 64 (m + n) := by
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.toNat_add, Nat.add_assoc]

private theorem cell_i8_zero_to_byte_s0 (a : BitVec 64) :
    cell (t := i8) a 0#8 = bytes a [0] := by
  funext m
  simp only [cell, bytes, toBits, i8]
  have hb : Int.toBytes (Ty.bits 8).bytes (BitVec.setWidth (8 * (Ty.bits 8).bytes) 0#8).toInt =
      [0] := by decide
  rw [hb]

private theorem bytes_cons_zero_s0 {a : BitVec 64} {n : Nat} {m : Mem 64}
    (hfit : n + 1 ≤ 2 ^ 64)
    (h : (cell (t := i8) a 0#8 ⋆ bytes (a + 1#64) (List.replicate n 0)) m) :
    bytes a (List.replicate (n + 1) 0) m := by
  rw [cell_i8_zero_to_byte_s0] at h
  have hrep : List.replicate (n + 1) (0 : UInt8) = [0] ++ List.replicate n 0 := rfl
  rw [hrep]
  exact bytes_append_imp a [0] (List.replicate n 0) (by simpa [Nat.add_comm] using hfit) m h

private theorem region_split_cell64_s0 {a : BitVec 64} {n : Nat} {m : Mem 64}
    (hge : 8 ≤ n) (hfit : n ≤ 2 ^ 64) (hr : region a n m) :
    ∃ v : BitVec 64, (cell64 a v ⋆ region (a + 8#64) (n - 8)) m := by
  have heq := region_merge_eq (a := a) (n1 := 8) (n2 := n - 8) (n := n) (by omega) hfit
  rw [← heq] at hr
  rcases sep_iff.mp hr with ⟨m1, m2, hu, hd, h1, h2⟩
  obtain ⟨v, hv⟩ := region_to_cell_bits (b := 8) h1
  exact ⟨v, sep_iff.mpr ⟨m1, m2, hu, hd, hv, h2⟩⟩

private theorem region_split_cell8_s0 {a : BitVec 64} {n : Nat} {m : Mem 64}
    (hge : 1 ≤ n) (hfit : n ≤ 2 ^ 64) (hr : region a n m) :
    ∃ v : BitVec 8, (cell (t := i8) a v ⋆ region (a + 1#64) (n - 1)) m := by
  have heq := region_merge_eq (a := a) (n1 := 1) (n2 := n - 1) (n := n) (by omega) hfit
  rw [← heq] at hr
  rcases sep_iff.mp hr with ⟨m1, m2, hu, hd, h1, h2⟩
  obtain ⟨v, hv⟩ := region_to_cell_bits (b := 1) h1
  exact ⟨v, sep_iff.mpr ⟨m1, m2, hu, hd, hv, h2⟩⟩

private theorem region_to_bytes_ex_s0 {a : BitVec 64} {n : Nat} {m : Mem 64}
    (hr : region a n m) : ∃ bs : List UInt8, bs.length = n ∧ bytes a bs m := by
  rcases hr with ⟨bs, hlen, hm⟩
  exact ⟨bs, hlen, hm.symm⟩

private theorem bytes_agree_len_s0 {p : BitVec 64} {bs1 bs2 : List UInt8}
    {R1 R2 : Mem 64 → Prop} {m : Mem 64} (hlen : bs1.length = bs2.length)
    (hfit : bs1.length ≤ 2 ^ 64)
    (hm1 : (bytes p bs1 ⋆ R1) m) (hm2 : (bytes p bs2 ⋆ R2) m) : bs1 = bs2 := by
  apply List.ext_getElem hlen
  intro i h1 h2
  have e1 := load_bytes_at h1 hfit hm1
  have e2 := load_bytes_at h2 (hlen ▸ hfit) hm2
  have hbv : bs1[i].toBitVec = bs2[i].toBitVec := by
    simpa [UInt8.toBitVec] using Option.some.inj (e1.symm.trans e2)
  exact UInt8.ofBitVec_toBitVec bs1[i] ▸ UInt8.ofBitVec_toBitVec bs2[i] ▸
    congrArg UInt8.ofBitVec hbv

private theorem hasFixedDom_objVec_cell_s0 (v data sz cap addr old : BitVec 64) :
    HasFixedDom (lkIndObjVecMem v data sz cap ⋆ cell64 addr old)
      (fun k => (∃ i < 24, k = v + BitVec.ofNat 64 i) ∨
        (∃ i < 8, k = addr + BitVec.ofNat 64 i)) :=
  hasFixedDom_sep (hasFixedDom_objVec_early v data sz cap) (hasFixedDom_cell64 addr old)

private theorem objVec_cell_write_frame_s0 {v d1 s1 c1 d2 s2 c2 d' s' c' addr o1 o2 o' : BitVec 64}
    {P R : Mem 64 → Prop} {m : Mem 64}
    (hP : ((lkIndObjVecMem v d1 s1 c1 ⋆ cell64 addr o1) ⋆ P) m)
    (hR : ((lkIndObjVecMem v d2 s2 c2 ⋆ cell64 addr o2) ⋆ R) m) :
    d1 = d2 ∧ s1 = s2 ∧ c1 = c2 ∧ o1 = o2 ∧
    ∃ R' : Mem 64 → Prop, ((lkIndObjVecMem v d1 s1 c1 ⋆ cell64 addr o1) ⋆ R') m ∧
      ∀ m', ((lkIndObjVecMem v d' s' c' ⋆ cell64 addr o') ⋆ R') m' →
        ((lkIndObjVecMem v d' s' c' ⋆ cell64 addr o') ⋆ R) m' ∧
        ((lkIndObjVecMem v d' s' c' ⋆ cell64 addr o') ⋆ P) m' := by
  have hd : d1 = d2 :=
    sfLoopCell64_agree (by dsimp only [lkIndObjVecMem] at hP; fperm hP)
      (by dsimp only [lkIndObjVecMem] at hR; fperm hR)
  have hs : s1 = s2 :=
    sfLoopCell64_agree (by dsimp only [lkIndObjVecMem] at hP; fperm hP)
      (by dsimp only [lkIndObjVecMem] at hR; fperm hR)
  have hc : c1 = c2 :=
    sfLoopCell64_agree (by dsimp only [lkIndObjVecMem] at hP; fperm hP)
      (by dsimp only [lkIndObjVecMem] at hR; fperm hR)
  have ho : o1 = o2 :=
    sfLoopCell64_agree (by fperm hP) (by fperm hR)
  subst d2; subst s2; subst c2; subst o2
  obtain ⟨mP, hmP, hPmP⟩ := sep_tighten_r hP
  obtain ⟨mR, hmR, hRmR⟩ := sep_tighten_r hR
  have hmEq := sep_fixedDom_cancel (hasFixedDom_objVec_cell_s0 v d1 s1 c1 addr o1)
    (hasFixedDom_objVec_cell_s0 v d1 s1 c1 addr o1) hmP hmR
  exact ⟨rfl, rfl, rfl, rfl, Eq mP, hmP, fun m' hm' =>
    ⟨sep_mono_r (fun _ h => h ▸ (hmEq ▸ hRmR)) hm',
     sep_mono_r (fun _ h => h ▸ hPmP) hm'⟩⟩

private theorem mWr64_step_s0 {a old v : BitVec 64} {P K K' : Mem 64 → Prop} {m : Mem 64}
    (hm : (cell64 a old ⋆ P) m)
    (h : Env.InductiveWp5.mWr64 a v K m)
    (hk : ∀ m', K m' → (cell64 a v ⋆ P) m' → K' m') :
    Env.InductiveWp5.mWr64 a v K' m :=
  wp5_mWr64_update hm h fun m' hP' hk' => hk m' hk' hP'

private theorem mWr8_step_s0 {a : BitVec 64} {old v : BitVec 8}
    {P K K' : Mem 64 → Prop} {m : Mem 64}
    (hm : (cell (t := i8) a old ⋆ P) m)
    (h : Env.InductiveWp5.mWr8 a v K m)
    (hk : ∀ m', K m' → (cell (t := i8) a v ⋆ P) m' → K' m') :
    Env.InductiveWp5.mWr8 a v K' m := by
  rcases h with ⟨old2, R, hm2, hk2⟩
  obtain ⟨rfl, R', hmR', hUpd⟩ := sfLoopCell8_write_frame (v := v) hm hm2
  exact ⟨old, R', hmR', fun m' hm' => let ⟨hR, hP⟩ := hUpd m' hm'; hk m' (hk2 m' hR) hP⟩

private theorem cMalloc_pres_s0 {Γext : Env} {Ψ : RoState → CodeSpecEnv} {ro : RoState}
    {rt n : BitVec 64} {F : Mem 64 → Prop} {mx : Mem 64} {K : BitVec 64 → Mem 64 → Prop}
    (_hpos : 0 < n.toNat)
    (hMH : ∃ regs live, (MultiHeapInv rt regs live ⋆ F) mx)
    (hc : Env.InductiveWp5.cMalloc (lkIndPreK 13 Γext Ψ ro) rt n K mx) :
    Env.InductiveWp5.cMalloc (lkIndPreK 13 Γext Ψ ro) rt n
      (fun p my => K p my ∧
        (∃ regs' live' R', (MultiHeapInv rt regs' live' ⋆ F ⋆ R') my) ∧
        (p ≠ 0#64 → ∃ regs' live' R',
          (MultiHeapInv rt regs' live' ⋆ region p n.toNat ⋆ F ⋆ R') my)) mx := by
  rcases hMH with ⟨regs0, live0, hm0⟩
  rcases hc with ⟨Q0, hc0, hQ0⟩
  obtain ⟨Q1, hMal1, hQ1⟩ := lkIndPre13_unwrap_malloc hc0
  rcases hMal1 with ⟨regs1, live1, R1, hm1, hres⟩
  obtain ⟨mF, hmF, hFmF⟩ := sep_tighten_r hm0
  obtain ⟨mR1, hmR1, hR1m⟩ := sep_tighten_r hm1
  obtain ⟨rfl, rfl, hEqM⟩ := multiHeapInv_det_split hmF hmR1
  refine ⟨fun (p, ()) my => Q1 (p, ()) my ∧
      (∃ regs' live' R', (MultiHeapInv rt regs' live' ⋆ F ⋆ R') my) ∧
      (p ≠ 0#64 → ∃ regs' live' R',
        (MultiHeapInv rt regs' live' ⋆ region p n.toNat ⋆ F ⋆ R') my),
    lkIndPre13_enter_malloc ⟨regs0, live0, Eq mF, hmF, fun p my hbr => by
      rcases hbr with ⟨rfl, hoom, hmy⟩ |
        ⟨regs', cap, hgeom, hpNe, hmod, hle, hcap, h64, hfitC, hlt, hnone, hmy⟩
      · have hmyF : (MultiHeapInv rt regs0 live0 ⋆ F) my := sep_mono_r (fun _ h => h ▸ hFmF) hmy
        refine ⟨hres 0#64 my (Or.inl ⟨rfl, hoom, sep_mono_r (fun _ h => h ▸ (hEqM ▸ hR1m)) hmy⟩),
          ⟨regs0, live0, emp, by rw [sep_emp]; exact hmyF⟩, fun hne => absurd rfl hne⟩
      · refine ⟨hres p my (Or.inr ⟨regs', cap, hgeom, hpNe, hmod, hle, hcap, h64, hfitC, hlt,
          hnone, sep_mono_r (fun _ h => h ▸ (hEqM ▸ hR1m)) hmy⟩), ?_, fun _ => ?_⟩
        · have hmyF : (MultiHeapInv rt regs' (live0.insert p cap) ⋆ region p cap ⋆ F) my :=
            sep_mono_r (fun _ h => h ▸ hFmF) hmy
          exact ⟨regs', live0.insert p cap, region p cap, by fperm hmyF⟩
        · have hmyF : (MultiHeapInv rt regs' (live0.insert p cap) ⋆ region p cap ⋆ F) my :=
            sep_mono_r (fun _ h => h ▸ hFmF) hmy
          have hsp := region_merge_eq (a := p) (n1 := n.toNat) (n2 := cap - n.toNat) (n := cap)
            (by omega) (by omega)
          have hmySp : (MultiHeapInv rt regs' (live0.insert p cap) ⋆
              (region p n.toNat ⋆
                region (p + BitVec.ofNat 64 n.toNat) (cap - n.toNat)) ⋆ F) my := by
            rw [hsp]; exact hmyF
          exact ⟨regs', live0.insert p cap, region (p + BitVec.ofNat 64 n.toNat) (cap - n.toNat),
            by fperm hmySp⟩⟩,
    fun ⟨p, ⟨⟩⟩ my ⟨hq1, hpres, hnn⟩ => ⟨hQ0 (p, ()) my (hQ1 (p, ()) my hq1), hpres, hnn⟩⟩

private theorem lkIndStateNewTypesLoop_mono_s0 {Γc : Env} {rt st : BitVec 64}
    {Q1 Q2 : Post ty1} {K1 K2 : Mem 64 → Prop}
    (hQ : ∀ r m, Q1 r m → Q2 r m) (hK : ∀ m, K1 m → K2 m) :
    ∀ (fuel : Nat) (ts : BitVec 64) (m : Mem 64),
      lkIndStateNewTypesLoop Γc rt st Q1 K1 fuel ts m →
      lkIndStateNewTypesLoop Γc rt st Q2 K2 fuel ts m
  | 0, _, _, ⟨hEnd, hk⟩ => ⟨hEnd, hK _ hk⟩
  | fuel + 1, _, _, ⟨hne, hns, hHead⟩ =>
    ⟨hne, hns, wp5_cCall1_mono (b := i64) hHead fun _ _ hPush =>
      wp5_cCall1_mono (b := i32) hPush fun ok _ hBr => by
        by_cases hok : ok = 0#32
        · rw [ite_eq_left hok] at hBr ⊢
          exact wp5_cCall_mono hBr fun _ _ hq => hQ _ _ hq
        · rw [ite_eq_right hok] at hBr ⊢
          exact wp5_cCall1_mono (b := i64) hBr fun nxt m2 hRec =>
            lkIndStateNewTypesLoop_mono_s0 hQ hK fuel nxt m2 hRec⟩

public section

/-! ## 1. `lkU64Array` / `array64` Bridges & Zero-Init Array Accumulation -/

/-- Exact pointwise equivalence between `lkU64Array` and `array64`. -/
theorem lkU64Array_eq_array64_early (base : BitVec 64) (xs : List (BitVec 64)) :
    lkU64Array base xs = array64 base xs := by
  induction xs generalizing base with
  | nil => rfl
  | cons x rest ih =>
    dsimp only [lkU64Array, array64]
    rw [show base + 8 = base + 8#64 from rfl, ih (base + 8#64)]

/-- Snoc-append a single `64`-bit word at the end of `lkU64Array base xs`. -/
theorem lkU64Array_snoc_early {base x : BitVec 64} {xs : List (BitVec 64)} {m : Mem 64}
    (h : (lkU64Array base xs ⋆ cell64 (base + BitVec.ofNat 64 (xs.length * 8)) x) m) :
    lkU64Array base (xs ++ [x]) m := by
  induction xs generalizing base m with
  | nil =>
    simp only [List.length_nil, Nat.zero_mul, BitVec.add_zero,
      List.nil_append, lkU64Array, emp_sep, sep_emp] at h ⊢
    exact h
  | cons y rest ih =>
    simp only [List.length_cons, List.cons_append, lkU64Array] at h ⊢
    have haddr : base + BitVec.ofNat 64 ((rest.length + 1) * 8) =
        base + 8#64 + BitVec.ofNat 64 (rest.length * 8) := by
      have h1 := bv64_add_ofNat_s0 base 8 (rest.length * 8)
      rw [show (rest.length + 1) * 8 = 8 + rest.length * 8 by omega]
      exact h1.symm
    rw [haddr] at h
    have hrot : (cell64 base y ⋆
        (lkU64Array (base + 8#64) rest ⋆
          cell64 (base + 8#64 + BitVec.ofNat 64 (rest.length * 8)) x)) m := by fperm h
    exact sep_mono_r (fun _ hm' => ih hm') hrot

/-- **Compiled Stage-0 Zero-Init Loop Array Accumulation
(`lkIndStateNewZeroLoop_arrays_compiled`)**:
walks `lkIndStateNewZeroLoop st K fuel i m` and accumulates the exact zeroed `nindices` (`array64`),
`m_has_projs` (`bytes`), and `m_has_eta` (`bytes`) arrays alongside any disjoint frame `P`! -/
theorem lkIndStateNewZeroLoop_arrays_compiled {st nraw praw eraw sz : BitVec 64}
    {P K : Mem 64 → Prop} :
    ∀ (fuel : Nat) (i : BitVec 64) (m : Mem 64),
      i.toNat ≤ sz.toNat →
      sz.toNat * 8 < 2 ^ 64 →
      (cell64 (st + 176#64) sz ⋆ cell64 (st + 144#64) nraw ⋆
       cell64 (st + 272#64) praw ⋆ cell64 (st + 280#64) eraw ⋆
       region (nraw + i * 8#64) ((sz.toNat - i.toNat) * 8) ⋆
       region (praw + i) (sz.toNat - i.toNat) ⋆
       region (eraw + i) (sz.toNat - i.toNat) ⋆ P) m →
      lkIndStateNewZeroLoop st K fuel i m →
      lkIndStateNewZeroLoop st
        (fun m' => K m' ∧
          (cell64 (st + 176#64) sz ⋆ cell64 (st + 144#64) nraw ⋆
           cell64 (st + 272#64) praw ⋆ cell64 (st + 280#64) eraw ⋆
           array64 (nraw + i * 8#64) (List.replicate (sz.toNat - i.toNat) 0#64) ⋆
           bytes (praw + i) (List.replicate (sz.toNat - i.toNat) 0) ⋆
           bytes (eraw + i) (List.replicate (sz.toNat - i.toNat) 0) ⋆ P) m')
        fuel i m
  | 0, i, m, hle, _, hMem, hLoop => by
    dsimp only [lkIndStateNewZeroLoop] at hLoop ⊢
    rcases hLoop with ⟨szG, RG, hmG, hultG, hk⟩
    have hSzEq : szG = sz := sfLoopCell64_agree hmG (by fperm hMem)
    subst szG
    have hge : sz.toNat ≤ i.toNat := by
      simp only [BitVec.ult, decide_eq_false_iff_not, Nat.not_lt] at hultG
      exact hultG
    have hsub : sz.toNat - i.toNat = 0 := by omega
    refine ⟨sz, RG, hmG, hultG, hk, ?_⟩
    rw [hsub] at hMem ⊢
    simp only [Nat.zero_mul, region_zero, List.replicate_zero, array64, bytes_nil] at hMem ⊢
    fperm hMem
  | fuel + 1, i, m, hle, hfit, hMem, hLoop => by
    dsimp only [lkIndStateNewZeroLoop] at hLoop ⊢
    rcases hLoop with ⟨szG, RG, hmG, hultG, h0⟩
    have hSzEq : szG = sz := sfLoopCell64_agree hmG (by fperm hMem)
    subst szG
    have hilt : i.toNat < sz.toNat := by simpa [BitVec.ult] using hultG
    have hi1Nat : (i + 1#64).toNat = i.toNat + 1 := by
      rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl,
        Nat.mod_eq_of_lt (by omega)]
    have hSubSucc : sz.toNat - i.toNat = (sz.toNat - (i + 1#64).toNat) + 1 := by omega
    have hAddN : nraw + i * 8#64 + 8#64 = nraw + (i + 1#64) * 8#64 := by bv_omega
    have hAddP : praw + i + 1#64 = praw + (i + 1#64) := by bv_omega
    have hAddE : eraw + i + 1#64 = eraw + (i + 1#64) := by bv_omega
    have hMemSp : ∃ (vn : BitVec 64) (vp ve : BitVec 8),
        (cell64 (st + 176#64) sz ⋆ cell64 (st + 144#64) nraw ⋆
         cell64 (st + 272#64) praw ⋆ cell64 (st + 280#64) eraw ⋆
         cell64 (nraw + i * 8#64) vn ⋆
         region (nraw + (i + 1#64) * 8#64) ((sz.toNat - (i + 1#64).toNat) * 8) ⋆
         cell (t := i8) (praw + i) vp ⋆
         region (praw + (i + 1#64)) (sz.toNat - (i + 1#64).toNat) ⋆
         cell (t := i8) (eraw + i) ve ⋆
         region (eraw + (i + 1#64)) (sz.toNat - (i + 1#64).toNat) ⋆ P) m := by
      have h1 : (region (nraw + i * 8#64) ((sz.toNat - i.toNat) * 8) ⋆
          (region (praw + i) (sz.toNat - i.toNat) ⋆
           (region (eraw + i) (sz.toNat - i.toNat) ⋆
            (cell64 (st + 176#64) sz ⋆ cell64 (st + 144#64) nraw ⋆
             cell64 (st + 272#64) praw ⋆ cell64 (st + 280#64) eraw ⋆ P)))) m := by fperm hMem
      rcases sep_iff.mp h1 with ⟨mN, mR1, hu1, hd1, hN, hR1⟩
      obtain ⟨vn, hvn⟩ := region_split_cell64_s0 (by omega) (by omega) hN
      have hvn' : (cell64 (nraw + i * 8#64) vn ⋆
          region (nraw + (i + 1#64) * 8#64) ((sz.toNat - (i + 1#64).toNat) * 8)) mN := by
        rw [hAddN, show (sz.toNat - i.toNat) * 8 - 8 = (sz.toNat - (i + 1#64).toNat) * 8 by omega]
          at hvn
        exact hvn
      rcases sep_iff.mp hR1 with ⟨mP, mR2, hu2, hd2, hP, hR2⟩
      obtain ⟨vp, hvp⟩ := region_split_cell8_s0 (by omega) (by omega) hP
      have hvp' : (cell (t := i8) (praw + i) vp ⋆
          region (praw + (i + 1#64)) (sz.toNat - (i + 1#64).toNat)) mP := by
        rw [hAddP, show sz.toNat - i.toNat - 1 = sz.toNat - (i + 1#64).toNat by omega] at hvp
        exact hvp
      rcases sep_iff.mp hR2 with ⟨mE, mR3, hu3, hd3, hE, hR3⟩
      obtain ⟨ve, hve⟩ := region_split_cell8_s0 (by omega) (by omega) hE
      have hve' : (cell (t := i8) (eraw + i) ve ⋆
          region (eraw + (i + 1#64)) (sz.toNat - (i + 1#64).toNat)) mE := by
        rw [hAddE, show sz.toNat - i.toNat - 1 = sz.toNat - (i + 1#64).toNat by omega] at hve
        exact hve
      have hAll := sep_iff.mpr ⟨mN, mR1, hu1, hd1, hvn',
        sep_iff.mpr ⟨mP, mR2, hu2, hd2, hvp',
          sep_iff.mpr ⟨mE, mR3, hu3, hd3, hve', hR3⟩⟩⟩
      exact ⟨vn, vp, ve, by fperm hAll⟩
    rcases hMemSp with ⟨vn, vp, ve, hSp⟩
    refine ⟨sz, RG, hmG, hultG, ?_⟩
    refine wp5_mRd64_pin (by fperm hSp) h0 fun h1 => ?_
    refine mWr64_step_s0 (by fperm hSp) h1 fun m2 h2 hm2 => ?_
    refine wp5_mRd64_pin (by fperm hm2) h2 fun h3 => ?_
    refine mWr8_step_s0 (by fperm hm2) h3 fun m4 h4 hm4 => ?_
    refine wp5_mRd64_pin (by fperm hm4) h4 fun h5 => ?_
    refine mWr8_step_s0 (by fperm hm4) h5 fun m6 h6 hm6 => ?_
    let Pnext : Mem 64 → Prop :=
      cell64 (nraw + i * 8#64) 0#64 ⋆ cell (t := i8) (praw + i) 0#8 ⋆
      cell (t := i8) (eraw + i) 0#8 ⋆ P
    have hNextMem : (cell64 (st + 176#64) sz ⋆ cell64 (st + 144#64) nraw ⋆
        cell64 (st + 272#64) praw ⋆ cell64 (st + 280#64) eraw ⋆
        region (nraw + (i + 1#64) * 8#64) ((sz.toNat - (i + 1#64).toNat) * 8) ⋆
        region (praw + (i + 1#64)) (sz.toNat - (i + 1#64).toNat) ⋆
        region (eraw + (i + 1#64)) (sz.toNat - (i + 1#64).toNat) ⋆ Pnext) m6 := by
      dsimp only [Pnext]; fperm hm6
    have hRec := lkIndStateNewZeroLoop_arrays_compiled (P := Pnext) fuel (i + 1#64) m6
      (by omega) hfit hNextMem h6
    have hMono : ∀ (f : Nat) (j : BitVec 64) (K1 K2 : Mem 64 → Prop) (mx : Mem 64),
        (∀ my, K1 my → K2 my) → lkIndStateNewZeroLoop st K1 f j mx →
        lkIndStateNewZeroLoop st K2 f j mx := by
      intro f; induction f with
      | zero => intro j K1 K2 mx hi hL; exact wp5_mGuard64_lift hL fun _ hk => hi _ hk
      | succ f ih =>
        intro j K1 K2 mx hi hL
        exact wp5_mGuard64_lift hL fun _ hA => wp5_mRd_lift hA fun _ _ hB =>
          wp5_mWr_lift hB fun _ hC => wp5_mRd_lift hC fun _ _ hD =>
            wp5_mWr_lift hD fun _ hE => wp5_mRd_lift hE fun _ _ hF =>
              wp5_mWr_lift hF fun _ hG => ih _ K1 K2 _ hi hG
    refine hMono fuel (i + 1#64) _ _ m6 (fun my ⟨hk, hMy⟩ => ⟨hk, ?_⟩) hRec
    dsimp only [Pnext] at hMy
    rw [hSubSucc]
    have hRepA : array64 (nraw + i * 8#64)
        (List.replicate ((sz.toNat - (i + 1#64).toNat) + 1) 0#64) =
        (cell64 (nraw + i * 8#64) 0#64 ⋆
          array64 (nraw + (i + 1#64) * 8#64)
            (List.replicate (sz.toNat - (i + 1#64).toNat) 0#64)) := by
      rw [List.replicate_succ]; dsimp only [array64]
      rw [show nraw + i * 8#64 + 8 = nraw + i * 8#64 + 8#64 from rfl, hAddN]
    rw [hRepA]
    have hP1 : ((cell (t := i8) (praw + i) 0#8 ⋆
          bytes (praw + i + 1#64) (List.replicate (sz.toNat - (i + 1#64).toNat) 0)) ⋆
        (cell (t := i8) (eraw + i) 0#8 ⋆
          bytes (eraw + i + 1#64) (List.replicate (sz.toNat - (i + 1#64).toNat) 0) ⋆
          cell64 (st + 176#64) sz ⋆ cell64 (st + 144#64) nraw ⋆
          cell64 (st + 272#64) praw ⋆ cell64 (st + 280#64) eraw ⋆
          cell64 (nraw + i * 8#64) 0#64 ⋆
          array64 (nraw + (i + 1#64) * 8#64)
            (List.replicate (sz.toNat - (i + 1#64).toNat) 0#64) ⋆ P)) my := by
      rw [hAddP, hAddE]; fperm hMy
    have hP2 := sep_mono (fun _ h => bytes_cons_zero_s0 (by omega) h) hP1
    have hE1 : ((cell (t := i8) (eraw + i) 0#8 ⋆
          bytes (eraw + i + 1#64) (List.replicate (sz.toNat - (i + 1#64).toNat) 0)) ⋆
        (bytes (praw + i) (List.replicate ((sz.toNat - (i + 1#64).toNat) + 1) 0) ⋆
          cell64 (st + 176#64) sz ⋆ cell64 (st + 144#64) nraw ⋆
          cell64 (st + 272#64) praw ⋆ cell64 (st + 280#64) eraw ⋆
          cell64 (nraw + i * 8#64) 0#64 ⋆
          array64 (nraw + (i + 1#64) * 8#64)
            (List.replicate (sz.toNat - (i + 1#64).toNat) 0#64) ⋆ P)) my := by fperm hP2
    have hE2 := sep_mono (fun _ h => bytes_cons_zero_s0 (by omega) h) hE1
    fperm hE2

/-- **Complete Compiled Stage-0 Tail (`lkIndStateNewTail_sem0_compiled`)**:
walks real compiled `lkIndStateNewTail (lkIndPreK 13 Γext Ψ ro)` across both `sz = 0#64` and
`sz ≠ 0#64` (`3 × c0_mheap_malloc` + OOM rollback + `3 × mWr64` +
`lkIndStateNewZeroLoop_arrays_compiled`), unconditionally producing `self = st`, preserving any
disjoint frame `P`, and yielding exact zeroed `nindices`/`m_has_projs`/`m_has_eta` arrays! -/
theorem lkIndStateNewTail_sem0_compiled {Γext : Env} {Ψ : RoState → CodeSpecEnv} {ro : RoState}
    {rt st sz n0 p0 e0 : BitVec 64} {P : Mem 64 → Prop} {m : Mem 64} {Q : Post ty1}
    (hfit : sz.toNat * 8 < 2 ^ 64)
    (hMH : ∃ regs live R0, (MultiHeapInv rt regs live ⋆ cell64 (st + 176#64) sz ⋆
      cell64 (st + 144#64) n0 ⋆ cell64 (st + 272#64) p0 ⋆ cell64 (st + 280#64) e0 ⋆ P ⋆ R0) m)
    (hTail : lkIndStateNewTail (lkIndPreK 13 Γext Ψ ro) rt st Q m) :
    lkIndStateNewTail (lkIndPreK 13 Γext Ψ ro) rt st
      (fun (self, ()) m' => Q (self, ()) m' ∧
        (self ≠ 0#64 → self = st ∧
          ∃ nraw praw eraw R',
            (cell64 (st + 176#64) sz ⋆ cell64 (st + 144#64) nraw ⋆
             cell64 (st + 272#64) praw ⋆ cell64 (st + 280#64) eraw ⋆
             (if sz ≠ 0#64 then
                array64 nraw (List.replicate sz.toNat 0#64) ⋆
                bytes praw (List.replicate sz.toNat 0) ⋆
                bytes eraw (List.replicate sz.toNat 0)
              else emp) ⋆ P ⋆ R') m')) m := by
  -- Walks `lkIndStateNewTail` explicitly across `sz = 0` and `sz ≠ 0` to preserve `P` AND
  -- accumulate the exact zeroed `nindices`/`m_has_projs`/`m_has_eta` arrays!
  rcases hMH with ⟨regs0, live0, R0, hm0⟩
  dsimp only [lkIndStateNewTail] at hTail ⊢
  refine wp5_mRd64_pin (by fperm hm0) hTail fun h1 => ?_
  by_cases hsz0 : sz = 0#64
  · rw [ite_eq_left hsz0] at h1 ⊢
    refine ⟨h1, fun _ => ⟨rfl, n0, p0, e0, MultiHeapInv rt regs0 live0 ⋆ R0, ?_⟩⟩
    rw [ite_eq_right (fun h => h hsz0)]; fperm hm0
  rw [ite_eq_right hsz0] at h1 ⊢
  have hszPos : 0 < sz.toNat :=
    match Nat.eq_zero_or_pos sz.toNat with
    | Or.inl hz => absurd (BitVec.eq_of_toNat_eq hz) hsz0
    | Or.inr hp => hp
  have hshlEq : (sz <<< (3 : Nat)).toNat = sz.toNat * 8 := by
    rw [BitVec.toNat_shiftLeft]; simp [Nat.shiftLeft_eq]; omega
  have hshlPos : 0 < (sz <<< (3 : Nat)).toNat := by omega
  refine wp5_mRd64_pin (by fperm hm0) h1 fun h2 => ?_
  let FCore : Mem 64 → Prop :=
    cell64 (st + 176#64) sz ⋆ cell64 (st + 144#64) n0 ⋆
    cell64 (st + 272#64) p0 ⋆ cell64 (st + 280#64) e0 ⋆ P ⋆ R0
  refine wp5_cCall_mono (cMalloc_pres_s0 (F := FCore) hshlPos
      ⟨regs0, live0, by dsimp only [FCore]; fperm hm0⟩ h2)
    fun ⟨nraw, ⟨⟩⟩ m3 ⟨h3, ⟨regs1, live1, R1, hm3⟩, hnnN⟩ => ?_
  refine wp5_mRd64_pin (by dsimp only [FCore] at hm3; fperm hm3) h3 fun h4 => ?_
  by_cases hn0 : nraw = 0#64
  · refine wp5_cCall_mono (cMalloc_pres_s0 (F := FCore ⋆ R1) hszPos
        ⟨regs1, live1, by fperm hm3⟩ h4)
      fun ⟨praw, ⟨⟩⟩ m5 ⟨h5, ⟨regs2, live2, R2, hm5⟩, _⟩ => ?_
    refine wp5_mRd64_pin (by dsimp only [FCore] at hm5; fperm hm5) h5 fun h6 => ?_
    refine wp5_cCall_mono (cMalloc_pres_s0 (F := FCore ⋆ R1 ⋆ R2) hszPos
        ⟨regs2, live2, by fperm hm5⟩ h6)
      fun ⟨eraw, ⟨⟩⟩ m7 ⟨h7, _, _⟩ => ?_
    refine wp5_mWr_lift h7 fun m8 h8 => wp5_mWr_lift h8 fun m9 h9 =>
      wp5_mWr_lift h9 fun m10 h10 => ?_
    rw [ite_eq_left (Or.inl hn0)] at h10 ⊢
    exact wp5_cCall_mono h10 fun ⟨⟩ m11 hq => ⟨hq, fun hne => absurd rfl hne⟩
  obtain ⟨regs1', live1', R1', hm3N⟩ := hnnN hn0
  refine wp5_cCall_mono (cMalloc_pres_s0 (F := region nraw (sz <<< (3 : Nat)).toNat ⋆ FCore ⋆ R1')
      hszPos ⟨regs1', live1', by fperm hm3N⟩ h4)
    fun ⟨praw, ⟨⟩⟩ m5 ⟨h5, ⟨regs2, live2, R2, hm5⟩, hnnP⟩ => ?_
  refine wp5_mRd64_pin (by dsimp only [FCore] at hm5; fperm hm5) h5 fun h6 => ?_
  by_cases hp0 : praw = 0#64
  · refine wp5_cCall_mono (cMalloc_pres_s0
        (F := region nraw (sz <<< (3 : Nat)).toNat ⋆ FCore ⋆ R1' ⋆ R2) hszPos
        ⟨regs2, live2, by fperm hm5⟩ h6)
      fun ⟨eraw, ⟨⟩⟩ m7 ⟨h7, _, _⟩ => ?_
    refine wp5_mWr_lift h7 fun m8 h8 => wp5_mWr_lift h8 fun m9 h9 =>
      wp5_mWr_lift h9 fun m10 h10 => ?_
    rw [ite_eq_left (Or.inr (Or.inl hp0))] at h10 ⊢
    exact wp5_cCall_mono h10 fun ⟨⟩ m11 hq => ⟨hq, fun hne => absurd rfl hne⟩
  obtain ⟨regs2', live2', R2', hm5P⟩ := hnnP hp0
  refine wp5_cCall_mono (cMalloc_pres_s0
      (F := region praw sz.toNat ⋆ region nraw (sz <<< (3 : Nat)).toNat ⋆ FCore ⋆ R1' ⋆ R2')
      hszPos ⟨regs2', live2', by fperm hm5P⟩ h6)
    fun ⟨eraw, ⟨⟩⟩ m7 ⟨h7, _, hnnE⟩ => ?_
  by_cases he0 : eraw = 0#64
  · refine wp5_mWr_lift h7 fun m8 h8 => wp5_mWr_lift h8 fun m9 h9 =>
      wp5_mWr_lift h9 fun m10 h10 => ?_
    rw [ite_eq_left (Or.inr (Or.inr he0))] at h10 ⊢
    exact wp5_cCall_mono h10 fun ⟨⟩ m11 hq => ⟨hq, fun hne => absurd rfl hne⟩
  obtain ⟨regs3', live3', R3', hm7E⟩ := hnnE he0
  have hAll7 : (cell64 (st + 144#64) n0 ⋆ cell64 (st + 272#64) p0 ⋆
      cell64 (st + 280#64) e0 ⋆ cell64 (st + 176#64) sz ⋆ region nraw (sz.toNat * 8) ⋆
      region praw sz.toNat ⋆ region eraw sz.toNat ⋆ P ⋆
      (MultiHeapInv rt regs3' live3' ⋆ R0 ⋆ R1' ⋆ R2' ⋆ R3')) m7 := by
    rw [hshlEq] at hm7E; dsimp only [FCore] at hm7E; fperm hm7E
  refine mWr64_step_s0 (by fperm hAll7) h7 fun m8 h8 hm8 => ?_
  refine mWr64_step_s0 (by fperm hm8) h8 fun m9 h9 hm9 => ?_
  refine mWr64_step_s0 (by fperm hm9) h9 fun m10 h10 hm10 => ?_
  have hNone : ¬ (nraw = 0#64 ∨ praw = 0#64 ∨ eraw = 0#64) := fun h => by
    rcases h with rfl | rfl | rfl <;> contradiction
  rw [ite_eq_right hNone] at h10 ⊢
  rcases h10 with ⟨fuel, hLoop⟩
  refine ⟨fuel, ?_⟩
  let Rtail : Mem 64 → Prop := MultiHeapInv rt regs3' live3' ⋆ R0 ⋆ R1' ⋆ R2' ⋆ R3'
  have hLoopMem : (cell64 (st + 176#64) sz ⋆ cell64 (st + 144#64) nraw ⋆
      cell64 (st + 272#64) praw ⋆ cell64 (st + 280#64) eraw ⋆
      region (nraw + 0#64 * 8#64) ((sz.toNat - (0#64 : BitVec 64).toNat) * 8) ⋆
      region (praw + 0#64) (sz.toNat - (0#64 : BitVec 64).toNat) ⋆
      region (eraw + 0#64) (sz.toNat - (0#64 : BitVec 64).toNat) ⋆ (P ⋆ Rtail)) m10 := by
    simp only [BitVec.zero_mul, BitVec.add_zero, BitVec.toNat_ofNat, Nat.zero_mod, Nat.sub_zero]
    dsimp only [Rtail]; fperm hm10
  have hZ := lkIndStateNewZeroLoop_arrays_compiled (P := P ⋆ Rtail) fuel 0#64 m10
    (by simp) hfit hLoopMem hLoop
  have hMono : ∀ (f : Nat) (j : BitVec 64) (K1 K2 : Mem 64 → Prop) (mx : Mem 64),
      (∀ my, K1 my → K2 my) → lkIndStateNewZeroLoop st K1 f j mx →
      lkIndStateNewZeroLoop st K2 f j mx := by
    intro f; induction f with
    | zero => intro j K1 K2 mx hi hL; exact wp5_mGuard64_lift hL fun _ hk => hi _ hk
    | succ f ih =>
      intro j K1 K2 mx hi hL
      exact wp5_mGuard64_lift hL fun _ hA => wp5_mRd_lift hA fun _ _ hB =>
        wp5_mWr_lift hB fun _ hC => wp5_mRd_lift hC fun _ _ hD =>
          wp5_mWr_lift hD fun _ hE => wp5_mRd_lift hE fun _ _ hF =>
            wp5_mWr_lift hF fun _ hG => ih _ K1 K2 _ hi hG
  refine hMono fuel 0#64 _ _ m10 (fun my ⟨hq, hMy⟩ => ⟨hq, fun _ => ⟨rfl, nraw, praw, eraw, ?_⟩⟩) hZ
  simp only [BitVec.zero_mul, BitVec.add_zero, BitVec.toNat_ofNat,
    Nat.zero_mod, Nat.sub_zero] at hMy
  refine ⟨Rtail, ?_⟩
  rw [ite_eq_left hsz0]; fperm hMy

/-! ## 2. Growable `ind_types` Push & `lkIndStateNewTypesLoop` Walk -/

/-- **Complete Growable `lkIndObjVecPushOwnedSpec` Buffer Invariant Preservation**:
handles ALL 3 paths (`sz ≠ cap` in-place, `data = 0` initial `c0_mheap_malloc`, `data ≠ 0`
`c0_mheap_realloc`), preserving any disjoint frame `P` and advancing `lkIndObjVecBufMem` from `xs`
to `xs ++ [o]` on every `ok ≠ 0#32`! -/
theorem lkIndObjVecPushOwnedSpec_buf_pres {rt v data sz cap o : BitVec 64}
    {xs : List (BitVec 64)} {regs : List RegionEntry} {live : AllocMap}
    {P : Mem 64 → Prop} {m : Mem 64} {Q : Post [i32]}
    (hBuf : (lkIndObjVecBufMem rt v data sz cap xs regs live ⋆ P) m)
    (hSpec : lkIndObjVecPushOwnedSpec (rt, v, o, ()) m Q (fun _ _ _ _ => False)) :
    lkIndObjVecPushOwnedSpec (rt, v, o, ()) m
      (fun (ok, ()) m' => Q (ok, ()) m' ∧
        (ok ≠ 0#32 → ∃ regs' live' data' cap',
          (lkIndObjVecBufMem rt v data' (sz + 1#64) cap' (xs ++ [o]) regs' live' ⋆ P) m'))
      (fun _ _ _ _ => False) := by
  rcases hSpec with ⟨d2, s2, c2, R2, hm2, hbr⟩
  by_cases hd0 : data = 0#64
  · subst hd0
    dsimp only [lkIndObjVecBufMem] at hBuf
    rw [ite_eq_left rfl] at hBuf
    obtain ⟨mB, mP, huBP, hdBP, ⟨rfl, rfl, rfl, hmB⟩, hPmP⟩ := sep_iff.mp hBuf
    have hMP : (MultiHeapInv rt regs live ⋆ lkIndObjVecMem v 0#64 0#64 0#64 ⋆ P) m := by
      have hJ := sep_iff.mpr ⟨mB, mP, huBP, hdBP, hmB, hPmP⟩; fperm hJ
    obtain ⟨rfl, rfl, rfl, _, _, _⟩ :=
      sfEarlyObjVec_write_frame (d' := 0#64) (s' := 0#64) (c' := 0#64) (by fperm hMP) hm2
    refine ⟨0#64, 0#64, 0#64, R2, hm2, ?_⟩
    simp only [↓reduceIte, BitVec.ule, BitVec.ult] at hbr ⊢
    rcases hbr with ⟨regs1, live1, Rm, hmM, hres⟩
    obtain ⟨mF, hmF, hFmF⟩ := sep_tighten_r (by fperm hMP :
      (MultiHeapInv rt regs live ⋆ (lkIndObjVecMem v 0#64 0#64 0#64 ⋆ P)) m)
    obtain ⟨mRm, hmRm, hRmm⟩ := sep_tighten_r hmM
    obtain ⟨rfl, rfl, hEqM⟩ := multiHeapInv_det_split hmF hmRm
    refine ⟨regs, live, Eq mF, hmF, fun raw m1 hbr1 => ?_⟩
    rcases hbr1 with ⟨rfl, hoom, hm1⟩ |
      ⟨regs', cap1, hgeom, hrNe, hmod, hle, hcap, h64, hfitC, hlt, hnone, hm1⟩
    · have h0 := hres 0#64 m1 (Or.inl ⟨rfl, hoom, sep_mono_r (fun _ h => h ▸ (hEqM ▸ hRmm)) hm1⟩)
      dsimp only at h0 ⊢
      rw [ite_eq_left rfl] at h0 ⊢
      exact lkDecCoreSpec_mono (rt, o, ()) m1 _ _ _ _ h0
        (fun _ _ hq => ⟨hq, fun hne => absurd rfl hne⟩)
    · have h1 := hres raw m1 (Or.inr ⟨regs', cap1, hgeom, hrNe, hmod, hle, hcap, h64, hfitC, hlt,
        hnone, sep_mono_r (fun _ h => h ▸ (hEqM ▸ hRmm)) hm1⟩)
      dsimp only at h1 ⊢
      rw [ite_eq_right hrNe] at h1 ⊢
      rcases h1 with ⟨old, R1, hmR1, hkR1⟩
      have hm1F : (MultiHeapInv rt regs' (live.insert raw cap1) ⋆ region raw cap1 ⋆
          lkIndObjVecMem v 0#64 0#64 0#64 ⋆ P) m1 := by
        have t := sep_mono_r (fun _ h => h ▸ hFmF) hm1; fperm t
      have hCap64 : 64 ≤ cap1 := by simpa using hle
      obtain ⟨mReg, mRest, huR, hdR, hReg, hRest⟩ := sep_iff.mp
        (by fperm hm1F : (region raw cap1 ⋆ (MultiHeapInv rt regs' (live.insert raw cap1) ⋆
          lkIndObjVecMem v 0#64 0#64 0#64 ⋆ P)) m1)
      obtain ⟨old0, hSp⟩ := region_split_cell64_s0 (by omega) (by omega) hReg
      have hm1Sp : ((lkIndObjVecMem v 0#64 0#64 0#64 ⋆ cell64 (raw + 0#64 * 8#64) old0) ⋆
          (MultiHeapInv rt regs' (live.insert raw cap1) ⋆
            region (raw + 8#64) (cap1 - 8) ⋆ P)) m1 := by
        have hJ := sep_iff.mpr ⟨mReg, mRest, huR, hdR, hSp, hRest⟩
        simp only [BitVec.zero_mul, BitVec.add_zero]; fperm hJ
      obtain ⟨_, _, _, rfl, R', hmR', hUpd⟩ := objVec_cell_write_frame_s0
        (d' := raw) (s' := 1#64) (c' := 8#64) (o' := o) hm1Sp (by fperm hmR1)
      refine ⟨old0, R', by fperm hmR', fun m2 hm2' => ?_⟩
      obtain ⟨hR2, hP2⟩ := hUpd m2 (by fperm hm2')
      refine ⟨hkR1 m2 (by fperm hR2), fun _ => ⟨regs', live.insert raw cap1, raw, 8#64, ?_⟩⟩
      dsimp only [lkIndObjVecBufMem]; rw [ite_eq_right hrNe]
      have hBuf2 : ((MultiHeapInv rt regs' (live.insert raw cap1) ⋆
          lkIndObjVecMem v raw 1#64 8#64 ⋆ lkU64Array raw [o] ⋆
          region (raw + 8#64) (cap1 - 8)) ⋆ P) m2 := by
        simp only [BitVec.zero_mul, BitVec.add_zero] at hP2
        dsimp only [lkU64Array]; fperm hP2
      refine sep_mono (fun _ hmB' => ⟨cap1, ?_, rfl, by decide,
        by simp only [BitVec.toNat_ofNat]; omega, by omega, by simpa using hmB'⟩) hBuf2
      simp [AllocMap.insert]
  · -- `data ≠ 0#64`: either `sz ≠ cap` (in-place) or `sz = cap` (`c0_mheap_realloc`)!
    dsimp only [lkIndObjVecBufMem] at hBuf
    rw [ite_eq_right hd0] at hBuf
    obtain ⟨mB, mP, huBP, hdBP,
      ⟨allocCap, hLive, hLen, hLeCap, hCapAlloc, hAllocLt, hmB⟩, hPmP⟩ := sep_iff.mp hBuf
    have hMP : (MultiHeapInv rt regs live ⋆ lkIndObjVecMem v data sz cap ⋆
        lkU64Array data xs ⋆
        region (data + BitVec.ofNat 64 (sz.toNat * 8)) (allocCap - sz.toNat * 8) ⋆ P) m := by
      have hJ := sep_iff.mpr ⟨mB, mP, huBP, hdBP, hmB, hPmP⟩; fperm hJ
    obtain ⟨rfl, rfl, rfl, _, _, _⟩ :=
      sfEarlyObjVec_write_frame (d' := data) (s' := sz) (c' := cap) (by fperm hMP) hm2
    refine ⟨data, sz, cap, R2, hm2, ?_⟩
    by_cases hfull : sz = cap
    · rw [ite_eq_left hfull] at hbr ⊢
      let ncap := if cap = 0#64 then 8#64 else cap <<< (1 : BitVec 64)
      by_cases hov : ncap.ule cap = true ∨ (0x01000000#64 : BitVec 64).ult ncap = true
      · rw [ite_eq_left hov] at hbr ⊢
        exact lkDecCoreSpec_mono (rt, o, ()) m _ _ _ _ hbr
          (fun _ _ hq => ⟨hq, fun hne => absurd rfl hne⟩)
      · rw [ite_eq_right hov] at hbr ⊢
        rw [ite_eq_right hd0] at hbr ⊢
        dsimp only [lkCps, c0MheapReallocSpec] at hbr ⊢
        rw [ite_eq_right hd0] at hbr ⊢
        rcases hbr with ⟨regs1, live1, Rm, oldCap, bs, hLive1, hbsLen, hmM, hCont⟩
        -- Convert `lkU64Array data xs ⋆ region ...` into `bytes data bsAll` of length `allocCap`!
        have hNcapLe : ncap.toNat ≤ 0x01000000 := by
          have hnot2 : ¬ (0x01000000#64 : BitVec 64).ult ncap = true := fun h => hov (Or.inr h)
          simp only [BitVec.ult, decide_eq_true_eq, Nat.not_lt] at hnot2; exact hnot2
        have hNcapGt : cap.toNat < ncap.toNat := by
          have hnot1 : ¬ ncap.ule cap = true := fun h => hov (Or.inl h)
          simp only [BitVec.ule, decide_eq_true_eq, Nat.not_le] at hnot1; exact hnot1
        have hNewSzNat : (ncap <<< (3 : BitVec 64)).toNat = ncap.toNat * 8 := by
          have hsh : ncap <<< (3 : BitVec 64) = ncap <<< (3 : Nat) := rfl
          rw [hsh, BitVec.toNat_shiftLeft]; simp [Nat.shiftLeft_eq]; omega
        have hNewSzNe : ncap <<< (3 : BitVec 64) ≠ 0#64 := fun h => by
          have ht := congrArg BitVec.toNat h; rw [hNewSzNat] at ht; simp at ht; omega
        have hArrBytes : ∃ bsAll : List UInt8, bsAll.length = allocCap ∧
            bsAll.take (sz.toNat * 8) = bytesOf (t := i64) xs ∧
            (MultiHeapInv rt regs live ⋆ bytes data bsAll ⋆
              lkIndObjVecMem v data sz cap ⋆ P) m := by
          rcases sep_iff.mp (by fperm hMP :
              ((lkU64Array data xs ⋆
                region (data + BitVec.ofNat 64 (sz.toNat * 8)) (allocCap - sz.toNat * 8)) ⋆
                (MultiHeapInv rt regs live ⋆ lkIndObjVecMem v data sz cap ⋆ P)) m)
            with ⟨mBuf, mRest, huB, hdB, hBufM, hRestM⟩
          rcases sep_iff.mp hBufM with ⟨mArr, mTail, huAT, hdAT, hArr, hTail⟩
          rw [lkU64Array_eq_array64_early] at hArr
          have hArrB : bytes data (bytesOf (t := i64) xs) mArr :=
            array64_to_bytes data xs (by omega) mArr hArr
          obtain ⟨bsTail, hTailLen, hTailB⟩ := region_to_bytes_ex_s0 hTail
          have hPreLen : (bytesOf (t := i64) xs).length = sz.toNat * 8 := by
            rw [bytesOf_length]; simp [Ty.bytes, Ty.size, i64, hLen, Nat.mul_comm]
          have hAllB : bytes data (bytesOf (t := i64) xs ++ bsTail) mBuf :=
            bytes_append_imp_len data (bytesOf (t := i64) xs) bsTail (sz.toNat * 8)
              hPreLen (by omega) mBuf (sep_iff.mpr ⟨mArr, mTail, huAT, hdAT, hArrB, hTailB⟩)
          refine ⟨bytesOf (t := i64) xs ++ bsTail, by simp [hPreLen, hTailLen]; omega,
            by rw [List.take_left' hPreLen], ?_⟩
          have hJ := sep_iff.mpr ⟨mBuf, mRest, huB, hdB, hAllB, hRestM⟩; fperm hJ
        rcases hArrBytes with ⟨bsAll, hAllLen, hAllTake, hmBytes⟩
        obtain ⟨mF1, hmF1, hFmF1⟩ := sep_tighten_r (by fperm hmBytes :
          (MultiHeapInv rt regs live ⋆ (bytes data bsAll ⋆ lkIndObjVecMem v data sz cap ⋆ P)) m)
        obtain ⟨mRm1, hmRm1, hRmm1⟩ := sep_tighten_r (by fperm hmM :
          (MultiHeapInv rt regs1 live1 ⋆ (bytes data bs ⋆ Rm)) m)
        obtain ⟨rfl, rfl, hEqM1⟩ := multiHeapInv_det_split hmF1 hmRm1
        have hCapEq : allocCap = oldCap := Option.some.inj (hLive.symm.trans hLive1)
        subst hCapEq
        have hBsEq : bsAll = bs :=
          bytes_agree_len_s0 (hAllLen.trans hbsLen.symm) (by omega)
            (by fperm hmBytes) (by fperm hmM)
        subst hBsEq
        obtain ⟨mF2, hmF2, hFmF2⟩ := sep_tighten_r (by fperm hFmF1 :
          (bytes data bsAll ⋆ (lkIndObjVecMem v data sz cap ⋆ P)) mF1)
        obtain ⟨mRm2, hmRm2, hRmm2⟩ := sep_tighten_r (hEqM1 ▸ hRmm1 : (bytes data bsAll ⋆ Rm) mF1)
        have hEqM2 := sep_fixedDom_cancel (hasFixedDom_bytes data bsAll)
          (hasFixedDom_bytes data bsAll) hmF2 hmRm2
        have hmJoin : (MultiHeapInv rt regs live ⋆ bytes data bsAll ⋆ Eq mF2) m := by
          have h1 := sep_mono_r (fun _ h => h ▸ hmF2) hmF1; fperm h1
        refine ⟨regs, live, Eq mF2, allocCap, bsAll, hLive, hAllLen, hmJoin, ?_⟩
        rw [ite_eq_right hNewSzNe] at hCont ⊢
        intro raw m1 hbr1
        rcases hbr1 with ⟨rfl, hoom, hm1⟩ |
          ⟨regs', newCap, bs', hgeom, hrNe, hmod, hNewLe, hNewCapLe, h16, hmod16, hfitN,
           hnone, hbs'Len, hTakeEq, hm1⟩
        · have h0 := hCont 0#64 m1 (Or.inl ⟨rfl, hoom,
            sep_mono_r (fun _ h2 => h2 ▸ (hEqM2 ▸ hRmm2)) hm1⟩)
          rw [ite_eq_left rfl] at h0 ⊢
          exact lkDecCoreSpec_mono (rt, o, ()) m1 _ _ _ _ h0
            (fun _ _ hq => ⟨hq, fun hne => absurd rfl hne⟩)
        · have h1 := hCont raw m1 (Or.inr ⟨regs', newCap, bs', hgeom, hrNe, hmod, hNewLe,
            hNewCapLe, h16, hmod16, hfitN, hnone, hbs'Len, hTakeEq,
            sep_mono_r (fun _ h2 => h2 ▸ (hEqM2 ▸ hRmm2)) hm1⟩)
          rw [ite_eq_right hrNe] at h1 ⊢
          rcases h1 with ⟨old, R1, hmR1, hkR1⟩
          have hm1F : (MultiHeapInv rt regs' ((live.erase data).insert raw newCap) ⋆
              bytes raw bs' ⋆ lkIndObjVecMem v data sz cap ⋆ P) m1 := by
            have t := sep_mono_r (fun _ h2 => h2 ▸ hFmF2) hm1; fperm t
          -- Split `bytes raw bs'` into `lkU64Array raw xs ⋆ cell64 (raw + sz*8) old0 ⋆ region ...`!
          have hSz8Le : sz.toNat * 8 ≤ min allocCap (ncap <<< (3 : BitVec 64)).toNat := by
            rw [hNewSzNat]; omega
          have hTakeXs : bs'.take (sz.toNat * 8) = bytesOf (t := i64) xs := by
            have h1t := congrArg (List.take (sz.toNat * 8)) hTakeEq
            rw [List.take_take, List.take_take, Nat.min_eq_left hSz8Le] at h1t
            exact h1t.trans hAllTake
          have hSplitBs' : bs' = bytesOf (t := i64) xs ++ bs'.drop (sz.toNat * 8) := by
            rw [← hTakeXs, List.take_append_drop]
          have hPreLen : (bytesOf (t := i64) xs).length = sz.toNat * 8 := by
            rw [bytesOf_length]; simp [Ty.bytes, Ty.size, i64, hLen, Nat.mul_comm]
          have hDropLen : (bs'.drop (sz.toNat * 8)).length = newCap - sz.toNat * 8 := by
            simp [hbs'Len]
          have hNewCapGe : (sz.toNat + 1) * 8 ≤ newCap := by rw [hNewSzNat] at hNewLe; omega
          obtain ⟨mBs, mRest, huBs, hdBs, hBs, hRest⟩ := sep_iff.mp
            (by fperm hm1F : (bytes raw bs' ⋆
              (MultiHeapInv rt regs' ((live.erase data).insert raw newCap) ⋆
                lkIndObjVecMem v data sz cap ⋆ P)) m1)
          rw [hSplitBs', bytes_append_split raw (bytesOf (t := i64) xs) (bs'.drop (sz.toNat * 8))
            (sz.toNat * 8) hPreLen (by rw [← hSplitBs', hbs'Len]; omega)] at hBs
          rcases sep_iff.mp hBs with ⟨mXs, mTail, huXT, hdXT, hXs, hTail⟩
          have hXsArr : lkU64Array raw xs mXs := by
            rw [lkU64Array_eq_array64_early]
            obtain ⟨ws, hwlen, hwb, hEqA⟩ := bytes_to_array64 (p := raw) (k := xs.length)
              (by omega) (by rw [hPreLen, hLen]; omega)
            have hwsEq : ws = xs := bytesOf_i64_inj hwlen hwb
            subst hwsEq
            rw [hEqA] at hXs
            exact hXs
          have hTailReg : region (raw + BitVec.ofNat 64 (sz.toNat * 8))
              (newCap - sz.toNat * 8) mTail :=
            ⟨bs'.drop (sz.toNat * 8), hDropLen, hTail.symm⟩
          obtain ⟨old0, hTailSp⟩ := region_split_cell64_s0 (by omega) (by omega) hTailReg
          have hSzAddr : raw + BitVec.ofNat 64 (sz.toNat * 8) = raw + sz * 8#64 := by
            apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add, BitVec.toNat_mul]
          have hSz1Nat : (sz + 1#64).toNat = sz.toNat + 1 := by
            rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl,
              Nat.mod_eq_of_lt (by omega)]
          have hSz1Addr : raw + BitVec.ofNat 64 (sz.toNat * 8) + 8#64 =
              raw + BitVec.ofNat 64 ((sz + 1#64).toNat * 8) := by
            rw [hSz1Nat, bv64_add_ofNat_s0]; congr 2; omega
          rw [hSz1Addr, show newCap - sz.toNat * 8 - 8 =
            newCap - (sz + 1#64).toNat * 8 by omega] at hTailSp
          have hm1Sp : ((lkIndObjVecMem v data sz cap ⋆ cell64 (raw + sz * 8#64) old0) ⋆
              (MultiHeapInv rt regs' ((live.erase data).insert raw newCap) ⋆ lkU64Array raw xs ⋆
                region (raw + BitVec.ofNat 64 ((sz + 1#64).toNat * 8))
                  (newCap - (sz + 1#64).toNat * 8) ⋆ P)) m1 := by
            rw [hSzAddr] at hTailSp
            have hJ := sep_iff.mpr ⟨mBs, mRest, huBs, hdBs,
              sep_iff.mpr ⟨mXs, mTail, huXT, hdXT, hXsArr, hTailSp⟩, hRest⟩
            fperm hJ
          obtain ⟨_, _, _, rfl, R', hmR', hUpd⟩ := objVec_cell_write_frame_s0
            (d' := raw) (s' := sz + 1#64) (c' := ncap) (o' := o) hm1Sp (by fperm hmR1)
          refine ⟨old0, R', by fperm hmR', fun m2 hm2' => ?_⟩
          obtain ⟨hR2, hP2⟩ := hUpd m2 (by fperm hm2')
          refine ⟨hkR1 m2 (by fperm hR2),
            fun _ => ⟨regs', (live.erase data).insert raw newCap, raw, ncap, ?_⟩⟩
          dsimp only [lkIndObjVecBufMem]; rw [ite_eq_right hrNe]
          have hSnocAddr : raw + sz * 8#64 = raw + BitVec.ofNat 64 (xs.length * 8) := by
            rw [hLen]; exact hSzAddr.symm
          have hSnoc : ((lkU64Array raw xs ⋆ cell64 (raw + BitVec.ofNat 64 (xs.length * 8)) o) ⋆
              (MultiHeapInv rt regs' ((live.erase data).insert raw newCap) ⋆
                lkIndObjVecMem v raw (sz + 1#64) ncap ⋆
                region (raw + BitVec.ofNat 64 ((sz + 1#64).toNat * 8))
                  (newCap - (sz + 1#64).toNat * 8) ⋆ P)) m2 := by
            rw [← hSnocAddr]; fperm hP2
          have hSnoc' := sep_mono (fun _ hmS => lkU64Array_snoc_early hmS) hSnoc
          have hBuf2 : ((MultiHeapInv rt regs' ((live.erase data).insert raw newCap) ⋆
              lkIndObjVecMem v raw (sz + 1#64) ncap ⋆ lkU64Array raw (xs ++ [o]) ⋆
              region (raw + BitVec.ofNat 64 ((sz + 1#64).toNat * 8))
                (newCap - (sz + 1#64).toNat * 8)) ⋆ P) m2 := by fperm hSnoc'
          refine sep_mono (fun _ hmB' => ⟨newCap, ?_, by simp [hLen, hSz1Nat], by omega,
            by rw [hNewSzNat] at hNewLe; omega, by omega, hmB'⟩) hBuf2
          simp [AllocMap.insert]
    · -- `sz ≠ cap` (in-place push!)
      rw [ite_eq_right hfull] at hbr ⊢
      rcases hbr with ⟨old, R1, hmR1, hkR1⟩
      have hSzLtCap : sz.toNat < cap.toNat := by
        rcases Nat.lt_or_eq_of_le hLeCap with hlt | heq
        · exact hlt
        · exact absurd (BitVec.eq_of_toNat_eq heq) hfull
      have hSz1Nat : (sz + 1#64).toNat = sz.toNat + 1 := by
        rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl,
          Nat.mod_eq_of_lt (by omega)]
      have hSzAddr : data + BitVec.ofNat 64 (sz.toNat * 8) = data + sz * 8#64 := by
        apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add, BitVec.toNat_mul]
      have hSz1Addr : data + BitVec.ofNat 64 (sz.toNat * 8) + 8#64 =
          data + BitVec.ofNat 64 ((sz + 1#64).toNat * 8) := by
        rw [hSz1Nat, bv64_add_ofNat_s0]; congr 2; omega
      obtain ⟨mReg, mRest, huR, hdR, hReg, hRest⟩ := sep_iff.mp
        (by fperm hMP :
          (region (data + BitVec.ofNat 64 (sz.toNat * 8)) (allocCap - sz.toNat * 8) ⋆
            (MultiHeapInv rt regs live ⋆ lkIndObjVecMem v data sz cap ⋆
              lkU64Array data xs ⋆ P)) m)
      obtain ⟨old0, hRegSp⟩ := region_split_cell64_s0 (by omega) (by omega) hReg
      rw [hSz1Addr, show allocCap - sz.toNat * 8 - 8 =
        allocCap - (sz + 1#64).toNat * 8 by omega] at hRegSp
      have hmSp : ((lkIndObjVecMem v data sz cap ⋆ cell64 (data + sz * 8#64) old0) ⋆
          (MultiHeapInv rt regs live ⋆ lkU64Array data xs ⋆
            region (data + BitVec.ofNat 64 ((sz + 1#64).toNat * 8))
              (allocCap - (sz + 1#64).toNat * 8) ⋆ P)) m := by
        rw [hSzAddr] at hRegSp
        have hJ := sep_iff.mpr ⟨mReg, mRest, huR, hdR, hRegSp, hRest⟩; fperm hJ
      obtain ⟨_, _, _, rfl, R', hmR', hUpd⟩ := objVec_cell_write_frame_s0
        (d' := data) (s' := sz + 1#64) (c' := cap) (o' := o) hmSp (by fperm hmR1)
      refine ⟨old0, R', by fperm hmR', fun m1 hm1' => ?_⟩
      obtain ⟨hR1, hP1⟩ := hUpd m1 (by fperm hm1')
      refine ⟨hkR1 m1 (by fperm hR1), fun _ => ⟨regs, live, data, cap, ?_⟩⟩
      dsimp only [lkIndObjVecBufMem]; rw [ite_eq_right hd0]
      have hSnocAddr : data + sz * 8#64 = data + BitVec.ofNat 64 (xs.length * 8) := by
        rw [hLen]; exact hSzAddr.symm
      have hSnoc : ((lkU64Array data xs ⋆ cell64 (data + BitVec.ofNat 64 (xs.length * 8)) o) ⋆
          (MultiHeapInv rt regs live ⋆ lkIndObjVecMem v data (sz + 1#64) cap ⋆
            region (data + BitVec.ofNat 64 ((sz + 1#64).toNat * 8))
              (allocCap - (sz + 1#64).toNat * 8) ⋆ P)) m1 := by
        rw [← hSnocAddr]; fperm hP1
      have hSnoc' := sep_mono (fun _ hmS => lkU64Array_snoc_early hmS) hSnoc
      have hBuf1 : ((MultiHeapInv rt regs live ⋆ lkIndObjVecMem v data (sz + 1#64) cap ⋆
          lkU64Array data (xs ++ [o]) ⋆
          region (data + BitVec.ofNat 64 ((sz + 1#64).toNat * 8))
            (allocCap - (sz + 1#64).toNat * 8)) ⋆ P) m1 := by fperm hSnoc'
      exact sep_mono (fun _ hmB' =>
        ⟨allocCap, hLive, by simp [hLen, hSz1Nat], by omega, hCapAlloc, hAllocLt, hmB'⟩) hBuf1

/-- **Compiled Stage-0 `lkIndStateNewTypesLoop` Walk (`lkIndStateNewTypesLoop_sem0_compiled`)**:
walks `lkIndStateNewTypesLoop (lkIndPreK 13 Γext Ψ ro)` by induction on `fuelT`, threading
`lkIndObjVecBufMem rt (st + 168#64)` and any disjoint frame `P` (preserved across `lkIncSpec` of
each inductive-type object header) into the tail continuation `K`! -/
theorem lkIndStateNewTypesLoop_sem0_compiled {Γext : Env} {Ψ : RoState → CodeSpecEnv}
    {ro : RoState} {rt st : BitVec 64} {P : Mem 64 → Prop} {Q : Post ty1}
    {K K' : Mem 64 → Prop}
    (hIncPres : ∀ (hd : BitVec 64) (data sz cap : BitVec 64) (acc : List (BitVec 64))
        (regs : List RegionEntry) (live : AllocMap) (m0 : Mem 64) (Kinc : Post []),
      (lkIndObjVecBufMem rt (st + 168#64) data sz cap acc regs live ⋆ P) m0 →
      lkIncSpec (hd, ()) m0 Kinc (fun _ _ _ _ => False) →
      lkIncSpec (hd, ()) m0 (fun r m1 => Kinc r m1 ∧
        (lkIndObjVecBufMem rt (st + 168#64) data sz cap acc regs live ⋆ P) m1)
        (fun _ _ _ _ => False))
    (hListPres : ∀ (ts : BitVec 64) (xs : List (BitVec 64)) (m0 m1 : Mem 64),
      (∃ R, (P ⋆ R) m0) → (∃ R, (P ⋆ R) m1) →
      LkIndTypeListAt m0 ts xs → LkIndTypeListAt m1 ts xs)
    (hK : ∀ (data sz cap : BitVec 64) (xs : List (BitVec 64)) (regs : List RegionEntry)
        (live : AllocMap) (mEnd : Mem 64),
      (lkIndObjVecBufMem rt (st + 168#64) data sz cap xs regs live ⋆ P) mEnd →
      K mEnd → K' mEnd) :
    ∀ (fuelT : Nat) (ts data sz cap : BitVec 64) (acc rem : List (BitVec 64))
      (regs : List RegionEntry) (live : AllocMap) (m0 : Mem 64),
      acc.length = sz.toNat →
      (acc.length + rem.length) * 8 < 2 ^ 64 →
      LkIndTypeListAt m0 ts rem →
      (lkIndObjVecBufMem rt (st + 168#64) data sz cap acc regs live ⋆ P) m0 →
      lkIndStateNewTypesLoop (lkIndPreK 13 Γext Ψ ro) rt st Q K fuelT ts m0 →
      lkIndStateNewTypesLoop (lkIndPreK 13 Γext Ψ ro) rt st
        (fun (self, ()) mx => Q (self, ()) mx ∧ (self ≠ 0#64 → False)) K' fuelT ts m0
  | 0, ts, data, sz, cap, acc, rem, regs, live, m0, _, _, _, hBuf, ⟨hEnd, hk⟩ =>
    ⟨hEnd, hK data sz cap acc regs live m0 hBuf hk⟩
  | fuelT + 1, ts, data, sz, cap, acc, rem, regs, live, m0, hAccLen, hFit, hList, hBuf,
      ⟨hne, hns, hHead⟩ => by
    cases rem with
    | nil =>
      rcases hList with rfl | hsc
      · exact absurd rfl hne
      · rw [hsc] at hns; cases hns
    | cons hd rest =>
      rcases hList with ⟨_, _, ⟨Rh, hmRh⟩, nxt, ⟨Rt, hmRt⟩, hRest⟩
      refine ⟨hne, hns, ?_⟩
      -- Unwrap `lk_list_head` (`lkFieldGetSpec 0` = read `cell64 (ts + 8#64)`).
      rcases hHead with ⟨Qh, hCh, hQh⟩
      obtain ⟨Qh1, ⟨hd', R1, hm1, hq1⟩, hQh1⟩ := lkIndPre13_unwrap_listHead hCh
      have hHdEq : hd' = hd := sfLoopCell64_agree hm1 hmRh
      subst hd'
      refine ⟨fun (v, ()) mx => Qh1 (v, ()) mx ∧ v = hd ∧ mx = m0,
        lkIndPre13_enter_listHead ⟨hd, R1, hm1, hq1, rfl, rfl⟩,
        fun ⟨v, ⟨⟩⟩ mx ⟨hqh, hv, hmx⟩ => ?_⟩
      subst v; subst mx
      have hPush := hQh (hd, ()) m0 (hQh1 (hd, ()) m0 hqh)
      -- Unwrap `lk_ind_objvec_push_borrowed` (`lkIncSpec` then `lkIndObjVecPushOwnedSpec`).
      rcases hPush with ⟨Qp, hCp, hQp⟩
      obtain ⟨Qp1, hPushS, hQp1⟩ := lkIndPre13_unwrap_objvecPushBorrowed hCp
      dsimp only [lkIndObjVecPushBorrowedSpec] at hPushS
      have hInc1 := hIncPres hd data sz cap acc regs live m0 _ hBuf hPushS
      have hPushPres : lkIndObjVecPushBorrowedSpec (rt, st + 168#64, hd, ()) m0
          (fun (ok, ()) m2 => Qp1 (ok, ()) m2 ∧
            (ok ≠ 0#32 → ∃ regs' live' data' cap',
              (lkIndObjVecBufMem rt (st + 168#64) data' (sz + 1#64) cap' (acc ++ [hd])
                regs' live' ⋆ P) m2)) (fun _ _ _ _ => False) := by
        dsimp only [lkIndObjVecPushBorrowedSpec]
        refine lkIncSpec_mono (hd, ()) m0 _ _ _ _ hInc1 ?_
        rintro ⟨⟩ m1 ⟨hOwned, hBuf1⟩
        exact lkIndObjVecPushOwnedSpec_buf_pres hBuf1 hOwned
      refine ⟨_, lkIndPre13_enter_objvecPushBorrowed hPushPres,
        fun ⟨ok, ⟨⟩⟩ m2 ⟨hqp, hOkBuf⟩ => ?_⟩
      have hBr := hQp (ok, ()) m2 (hQp1 (ok, ()) m2 hqp)
      dsimp only at hBr ⊢
      by_cases hok0 : ok = 0#32
      · rw [ite_eq_left hok0] at hBr ⊢
        exact wp5_cCall_mono hBr fun ⟨⟩ m3 hq => ⟨hq, fun hne' => absurd rfl hne'⟩
      · rw [ite_eq_right hok0] at hBr ⊢
        obtain ⟨regs', live', data', cap', hBuf2⟩ := hOkBuf hok0
        have hP0 : ∃ R, (P ⋆ R) m0 := ⟨_, by fperm hBuf⟩
        have hP2 : ∃ R, (P ⋆ R) m2 := ⟨_, by fperm hBuf2⟩
        have hList2 : LkIndTypeListAt m2 ts (hd :: rest) :=
          hListPres ts (hd :: rest) m0 m2 hP0 hP2
            ⟨hne, hns, ⟨Rh, hmRh⟩, nxt, ⟨Rt, hmRt⟩, hRest⟩
        rcases hList2 with ⟨_, _, _, nxt2, ⟨Rt2, hmRt2⟩, hRest2⟩
        -- Unwrap `lk_list_tail` (`lkFieldGetSpec 1` = read `cell64 (ts + 16#64)`).
        rcases hBr with ⟨Qt, hCt, hQt⟩
        obtain ⟨Qt1, ⟨nxt', R2, hm2, hqt1⟩, hQt1⟩ := lkIndPre13_unwrap_listTail hCt
        have hNxtEq : nxt' = nxt2 := sfLoopCell64_agree hm2 hmRt2
        subst nxt'
        refine ⟨fun (v, ()) mx => Qt1 (v, ()) mx ∧ v = nxt2 ∧ mx = m2,
          lkIndPre13_enter_listTail ⟨nxt2, R2, hm2, hqt1, rfl, rfl⟩,
          fun ⟨v, ⟨⟩⟩ mx ⟨hqt, hv, hmx⟩ => ?_⟩
        subst v; subst mx
        have hRec0 := hQt (nxt2, ()) m2 (hQt1 (nxt2, ()) m2 hqt)
        have hSz1 : (sz + 1#64).toNat = sz.toNat + 1 := by
          rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl,
            Nat.mod_eq_of_lt (by omega)]
        exact lkIndStateNewTypesLoop_sem0_compiled hIncPres hListPres hK
          fuelT nxt2 data' (sz + 1#64) cap' (acc ++ [hd]) rest regs' live' m2
          (by simp [hAccLen, hSz1])
          (by simp only [List.length_append, List.length_cons,
            List.length_nil] at hFit ⊢; omega)
          hRest2 hBuf2 hRec0

/-! ## 3. Stage-0 `hMid` Discharger & Complete `StInv 0` Assembly -/

/-- **Stage-0 Post-`mkIndFreshName` Mid-Tail Discharger (`sfIndStage0_midTail_compiled`)**:
walks the real compiled `lk_ngen_init` → `lk_dec` → `lk_decl_induct_types` →
`lkIndStateNewTypesLoop` → `lkIndStateNewTail` tail on `lkIndPreK 13 Γext Ψ ro`, directly
discharging `MR 107`'s `hMid` shape and producing concrete `SfIndEarlySt0` pinning `pool`,
`envPtr`, `opsPtr`, `lpsP`, `np`, `ind_types`, and zeroed `nindices`/`proj`/`eta` arrays! -/
theorem sfIndStage0_midTail_compiled {Γext : Env} {Ψ : RoState → CodeSpecEnv} {ro : RoState}
    {den : LkHeapDen} {lkenv : LkEnv}
    {rt pool envPtr opsPtr decl' st lpsP npRaw pfx : BitVec 64}
    {lps : List LkName} {np : Nat} {tys : List LkInductiveType}
    {itPtrs : List (BitVec 64)} {Pextra : Mem 64 → Prop}
    {regs : List RegionEntry} {live : AllocMap} {m2 : Mem 64} {Q : Post ty1}
    (hst : st ≠ 0#64) (hpfx : pfx ≠ 0#64)
    (hTysLen : itPtrs.length = tys.length)
    (hFit : itPtrs.length * 8 < 2 ^ 64)
    (hNpEq : (lkUnbox npRaw).toNat = np)
    (hMem2 :
      let Pbase : Mem 64 → Prop :=
        sfIndStateNewPinMem st rt pool envPtr opsPtr lpsP (lkUnbox npRaw) ⋆
        cell64 (st + 144#64) 0#64 ⋆ cell64 (st + 272#64) 0#64 ⋆ cell64 (st + 280#64) 0#64 ⋆ Pextra
      (MultiHeapInv rt regs live ⋆ region (st + 32#64) 16 ⋆
        lkIndObjVecMem (st + 168#64) 0#64 0#64 0#64 ⋆ Pbase) m2)
    (hNgenPres : ∀ (K : Post []),
      let Pbase : Mem 64 → Prop :=
        sfIndStateNewPinMem st rt pool envPtr opsPtr lpsP (lkUnbox npRaw) ⋆
        cell64 (st + 144#64) 0#64 ⋆ cell64 (st + 272#64) 0#64 ⋆ cell64 (st + 280#64) 0#64 ⋆ Pextra
      (MultiHeapInv rt regs live ⋆ region (st + 32#64) 16 ⋆
        lkIndObjVecMem (st + 168#64) 0#64 0#64 0#64 ⋆ Pbase) m2 →
      lkNgenInitSpec (st + 32#64, pfx, ()) m2 K (fun _ _ _ _ => False) →
      lkNgenInitSpec (st + 32#64, pfx, ()) m2
        (fun r m3 => K r m3 ∧
          (MultiHeapInv rt regs live ⋆ lkNameGenMem (st + 32#64) pfx 0#64 ⋆
            lkIndObjVecMem (st + 168#64) 0#64 0#64 0#64 ⋆ Pbase) m3)
        (fun _ _ _ _ => False))
    (hDecPres : ∀ (m3 : Mem 64) (K : Post [i32]),
      let Pbase : Mem 64 → Prop :=
        sfIndStateNewPinMem st rt pool envPtr opsPtr lpsP (lkUnbox npRaw) ⋆
        cell64 (st + 144#64) 0#64 ⋆ cell64 (st + 272#64) 0#64 ⋆ cell64 (st + 280#64) 0#64 ⋆ Pextra
      (MultiHeapInv rt regs live ⋆ lkNameGenMem (st + 32#64) pfx 0#64 ⋆
        lkIndObjVecMem (st + 168#64) 0#64 0#64 0#64 ⋆ Pbase) m3 →
      lkDecCoreSpec (rt, pfx, ()) m3 K (fun _ _ _ _ => False) →
      lkDecCoreSpec (rt, pfx, ()) m3
        (fun r m4 => K r m4 ∧
          ∃ regs4 live4,
            (MultiHeapInv rt regs4 live4 ⋆ lkNameGenMem (st + 32#64) pfx 0#64 ⋆
              lkIndObjVecMem (st + 168#64) 0#64 0#64 0#64 ⋆ Pbase) m4)
        (fun _ _ _ _ => False))
    (hDeclTypes : ∀ m4 ts0, (∃ R, (Pextra ⋆ R) m4) →
      (∃ R, (cell64 (decl' + 24#64) ts0 ⋆ R) m4) → LkIndTypeListAt m4 ts0 itPtrs)
    (hListPres : ∀ ts xs m0 m1, (∃ R, (Pextra ⋆ R) m0) → (∃ R, (Pextra ⋆ R) m1) →
      LkIndTypeListAt m0 ts xs → LkIndTypeListAt m1 ts xs)
    (hIncPres : ∀ (hd data sz cap : BitVec 64) (acc : List (BitVec 64))
        (rg : List RegionEntry) (lv : AllocMap) (m0 : Mem 64) (Kinc : Post []),
      let Pcore : Mem 64 → Prop :=
        sfIndStateNewPinMem st rt pool envPtr opsPtr lpsP (lkUnbox npRaw) ⋆
        lkNameGenMem (st + 32#64) pfx 0#64 ⋆
        cell64 (st + 144#64) 0#64 ⋆ cell64 (st + 272#64) 0#64 ⋆ cell64 (st + 280#64) 0#64 ⋆ Pextra
      (lkIndObjVecBufMem rt (st + 168#64) data sz cap acc rg lv ⋆ Pcore) m0 →
      lkIncSpec (hd, ()) m0 Kinc (fun _ _ _ _ => False) →
      lkIncSpec (hd, ()) m0 (fun r m1 => Kinc r m1 ∧
        (lkIndObjVecBufMem rt (st + 168#64) data sz cap acc rg lv ⋆ Pcore) m1)
        (fun _ _ _ _ => False))
    (hDenOfExtra : ∀ m', (∃ R, (Pextra ⋆ R) m') →
      den.denEnv m' envPtr lkenv ∧ den.denLps m' lpsP lps)
    (hMidSpec :
      Env.InductiveWp5.cCall0 (lkIndPreK 13 Γext Ψ ro) "lk_ngen_init" ty2 (st + 32#64, pfx, ())
        (Env.InductiveWp5.cDec (lkIndPreK 13 Γext Ψ ro) rt pfx <|
          Env.InductiveWp5.cCall1 (lkIndPreK 13 Γext Ψ ro) "lk_decl_induct_types" ty1 i64
            (decl', ()) fun ts0 m3 => ∃ fuelT : Nat,
              lkIndStateNewTypesLoop (lkIndPreK 13 Γext Ψ ro) rt st Q
                (lkIndStateNewTail (lkIndPreK 13 Γext Ψ ro) rt st Q) fuelT ts0 m3) m2) :
    Env.InductiveWp5.cCall0 (lkIndPreK 13 Γext Ψ ro) "lk_ngen_init" ty2 (st + 32#64, pfx, ())
      (Env.InductiveWp5.cDec (lkIndPreK 13 Γext Ψ ro) rt pfx <|
        Env.InductiveWp5.cCall1 (lkIndPreK 13 Γext Ψ ro) "lk_decl_induct_types" ty1 i64
          (decl', ()) fun ts0 m3 => ∃ fuelT : Nat,
            lkIndStateNewTypesLoop (lkIndPreK 13 Γext Ψ ro) rt st
              (fun (self, ()) mx => Q (self, ()) mx ∧
                (self ≠ 0#64 →
                  (∃ R, (sfIndStateNewPinMem self rt pool envPtr opsPtr lpsP
                    (lkUnbox npRaw) ⋆ R) mx) ∧
                  SfIndEarlySt0 den lkenv rt pool envPtr opsPtr self lps np tys mx))
              (lkIndStateNewTail (lkIndPreK 13 Γext Ψ ro) rt st
                (fun (self, ()) mx => Q (self, ()) mx ∧
                  (self ≠ 0#64 →
                    (∃ R, (sfIndStateNewPinMem self rt pool envPtr opsPtr lpsP
                      (lkUnbox npRaw) ⋆ R) mx) ∧
                    SfIndEarlySt0 den lkenv rt pool envPtr opsPtr self lps np tys mx)))
              fuelT ts0 m3) m2 := by
  let Pbase : Mem 64 → Prop :=
    sfIndStateNewPinMem st rt pool envPtr opsPtr lpsP (lkUnbox npRaw) ⋆
    cell64 (st + 144#64) 0#64 ⋆ cell64 (st + 272#64) 0#64 ⋆ cell64 (st + 280#64) 0#64 ⋆ Pextra
  let Pcore : Mem 64 → Prop :=
    sfIndStateNewPinMem st rt pool envPtr opsPtr lpsP (lkUnbox npRaw) ⋆
    lkNameGenMem (st + 32#64) pfx 0#64 ⋆
    cell64 (st + 144#64) 0#64 ⋆ cell64 (st + 272#64) 0#64 ⋆ cell64 (st + 280#64) 0#64 ⋆ Pextra
  -- Step 1: `lk_ngen_init(st + 32#64, pfx)`.
  rcases hMidSpec with ⟨Qn, hCn, hQn⟩
  obtain ⟨Qn1, hNgS, hQn1⟩ := lkIndPre13_unwrap_ngenInit hCn
  have hNgP := hNgenPres Qn1 hMem2 hNgS
  refine ⟨_, lkIndPre13_enter_ngenInit hNgP, fun ⟨⟩ m3 ⟨hqn, hm3⟩ => ?_⟩
  have hDec0 := hQn () m3 (hQn1 () m3 hqn)
  -- Step 2: `lk_dec(rt, pfx)`.
  rcases hDec0 with ⟨Qd, hCd, hQd⟩
  obtain ⟨Qd1, hDecS, hQd1⟩ := lkIndPre13_unwrap_dec hCd
  have hDecP := hDecPres m3 Qd1 hm3 hDecS
  refine ⟨_, lkIndPre13_enter_dec hDecP, fun r m4 ⟨hqd, regs4, live4, hm4⟩ => ?_⟩
  have hDt0 := hQd r m4 (hQd1 r m4 hqd)
  -- Step 3: `lk_decl_induct_types(decl')` (read-only `lkFieldGetSpec 2`).
  rcases hDt0 with ⟨Qt, hCt, hQt⟩
  obtain ⟨Qt1, ⟨ts0, Rdt, hmDt, hqt1⟩, hQt1⟩ := lkIndPre13_unwrap_types hCt
  refine ⟨fun (v, ()) mx => Qt1 (v, ()) mx ∧ v = ts0 ∧ mx = m4,
    lkIndPre13_enter_types ⟨ts0, Rdt, hmDt, hqt1, rfl, rfl⟩,
    fun ⟨v, ⟨⟩⟩ mx ⟨hqt, hv, hmx⟩ => ?_⟩
  subst v; subst mx
  rcases hQt (ts0, ()) m4 (hQt1 (ts0, ()) m4 hqt) with ⟨fuelT, hLoop⟩
  refine ⟨fuelT, ?_⟩
  have hExtra4 : ∃ R, (Pextra ⋆ R) m4 := ⟨_, by fperm hm4⟩
  have hList4 : LkIndTypeListAt m4 ts0 itPtrs := hDeclTypes m4 ts0 hExtra4 ⟨Rdt, hmDt⟩
  have hBuf4 : (lkIndObjVecBufMem rt (st + 168#64) 0#64 0#64 0#64 [] regs4 live4 ⋆ Pcore) m4 := by
    dsimp only [lkIndObjVecBufMem]; rw [ite_eq_left rfl]
    have hSp : ((MultiHeapInv rt regs4 live4 ⋆ lkIndObjVecMem (st + 168#64) 0#64 0#64 0#64) ⋆
        Pcore) m4 := by dsimp only [Pcore]; fperm hm4
    exact sep_mono (fun _ hm => ⟨rfl, rfl, rfl, hm⟩) hSp
  -- Step 4 & 5: walk `lkIndStateNewTypesLoop`, then compose `lkIndStateNewTail_sem0_compiled`!
  have hListPcore : ∀ ts xs m0 m1, (∃ R, (Pcore ⋆ R) m0) → (∃ R, (Pcore ⋆ R) m1) →
      LkIndTypeListAt m0 ts xs → LkIndTypeListAt m1 ts xs := by
    intro ts xs m0 m1 ⟨R0, hm0⟩ ⟨R1, hm1⟩
    exact hListPres ts xs m0 m1 ⟨_, by dsimp only [Pcore] at hm0; fperm hm0⟩
      ⟨_, by dsimp only [Pcore] at hm1; fperm hm1⟩
  have h176 : st + 168#64 + 8#64 = st + 176#64 := by bv_omega
  have h184 : st + 168#64 + 16#64 = st + 184#64 := by bv_omega
  have hLoopEnd : ∀ (data sz cap : BitVec 64) (xs : List (BitVec 64))
      (rg : List RegionEntry) (lv : AllocMap) (mEnd : Mem 64),
      xs.length = sz.toNat → sz.toNat = itPtrs.length →
      (lkIndObjVecBufMem rt (st + 168#64) data sz cap xs rg lv ⋆ Pcore) mEnd →
      lkIndStateNewTail (lkIndPreK 13 Γext Ψ ro) rt st Q mEnd →
      lkIndStateNewTail (lkIndPreK 13 Γext Ψ ro) rt st
        (fun (self, ()) mx => Q (self, ()) mx ∧
          (self ≠ 0#64 →
            (∃ R, (sfIndStateNewPinMem self rt pool envPtr opsPtr lpsP (lkUnbox npRaw) ⋆ R) mx) ∧
            SfIndEarlySt0 den lkenv rt pool envPtr opsPtr self lps np tys mx)) mEnd := by
    intro data sz cap xs rg lv mEnd hXsLen hSzEq hBufEnd hTail
    have hSzFit : sz.toNat * 8 < 2 ^ 64 := by omega
    by_cases hd0 : data = 0#64
    · subst hd0
      dsimp only [lkIndObjVecBufMem] at hBufEnd; rw [ite_eq_left rfl] at hBufEnd
      obtain ⟨mB, mC, huBC, hdBC, ⟨rfl, rfl, rfl, hmB⟩, hCm⟩ := sep_iff.mp hBufEnd
      have hJ := sep_iff.mpr ⟨mB, mC, huBC, hdBC, hmB, hCm⟩
      let Pkeep : Mem 64 → Prop :=
        sfIndStateNewPinMem st rt pool envPtr opsPtr lpsP (lkUnbox npRaw) ⋆
        lkNameGenMem (st + 32#64) pfx 0#64 ⋆ cell64 (st + 168#64) 0#64 ⋆
        cell64 (st + 184#64) 0#64 ⋆ Pextra
      have hMH : ∃ regs live R0, (MultiHeapInv rt regs live ⋆ cell64 (st + 176#64) 0#64 ⋆
          cell64 (st + 144#64) 0#64 ⋆ cell64 (st + 272#64) 0#64 ⋆ cell64 (st + 280#64) 0#64 ⋆
          Pkeep ⋆ R0) mEnd := by
        refine ⟨rg, lv, emp, ?_⟩
        dsimp only [Pkeep, Pcore, lkIndObjVecMem] at hJ ⊢
        rw [h176, h184] at hJ; rw [sep_emp]; fperm hJ
      have hT := lkIndStateNewTail_sem0_compiled (P := Pkeep) hSzFit hMH hTail
      refine lkIndStateNewTail_mono_s7 hT fun ⟨self, ⟨⟩⟩ mx ⟨hq, hnn⟩ => ⟨hq, fun hne => ?_⟩
      obtain ⟨rfl, nraw, praw, eraw, R', hm'⟩ := hnn hne
      have hDen := hDenOfExtra mx ⟨_, by dsimp only [Pkeep] at hm'; fperm hm'⟩
      refine ⟨⟨_, by dsimp only [Pkeep] at hm'; fperm hm'⟩,
        ⟨⟨lpsP, npRaw, pfx, 0#64, 0#64, 0#64, nraw, praw, eraw, []⟩,
          hst, hpfx, ⟨_, by dsimp only [Pkeep] at hm'; fperm hm'⟩,
          ⟨_, by dsimp only [Pkeep] at hm'; fperm hm'⟩,
          ⟨_, by dsimp only [Pkeep, lkIndObjVecMem] at hm' ⊢; rw [h176, h184]; fperm hm'⟩,
          ⟨_, by fperm hm'⟩, rfl, by dsimp only; omega, hSzFit,
          fun h0 => absurd rfl h0, fun h0 => absurd rfl h0, hNpEq, hDen.1, hDen.2⟩⟩
    · dsimp only [lkIndObjVecBufMem] at hBufEnd; rw [ite_eq_right hd0] at hBufEnd
      obtain ⟨mB, mC, huBC, hdBC, ⟨allocCap, _, _, _, _, _, hmB⟩, hCm⟩ := sep_iff.mp hBufEnd
      have hJ := sep_iff.mpr ⟨mB, mC, huBC, hdBC, hmB, hCm⟩
      let Pkeep : Mem 64 → Prop :=
        sfIndStateNewPinMem st rt pool envPtr opsPtr lpsP (lkUnbox npRaw) ⋆
        lkNameGenMem (st + 32#64) pfx 0#64 ⋆ cell64 (st + 168#64) data ⋆
        cell64 (st + 184#64) cap ⋆ lkU64Array data xs ⋆ Pextra
      have hMH : ∃ regs live R0, (MultiHeapInv rt regs live ⋆ cell64 (st + 176#64) sz ⋆
          cell64 (st + 144#64) 0#64 ⋆ cell64 (st + 272#64) 0#64 ⋆ cell64 (st + 280#64) 0#64 ⋆
          Pkeep ⋆ R0) mEnd := by
        refine ⟨rg, lv,
          region (data + BitVec.ofNat 64 (sz.toNat * 8)) (allocCap - sz.toNat * 8), ?_⟩
        dsimp only [Pkeep, Pcore, lkIndObjVecMem] at hJ ⊢; rw [h176, h184] at hJ; fperm hJ
      have hT := lkIndStateNewTail_sem0_compiled (P := Pkeep) hSzFit hMH hTail
      refine lkIndStateNewTail_mono_s7 hT fun ⟨self, ⟨⟩⟩ mx ⟨hq, hnn⟩ => ⟨hq, fun hne => ?_⟩
      obtain ⟨rfl, nraw, praw, eraw, R', hm'⟩ := hnn hne
      have hDen := hDenOfExtra mx ⟨_, by dsimp only [Pkeep] at hm'; fperm hm'⟩
      refine ⟨⟨_, by dsimp only [Pkeep] at hm'; fperm hm'⟩,
        ⟨⟨lpsP, npRaw, pfx, data, sz, cap, nraw, praw, eraw, xs⟩,
          hst, hpfx, ⟨_, by dsimp only [Pkeep] at hm'; fperm hm'⟩,
          ⟨_, by dsimp only [Pkeep] at hm'; fperm hm'⟩,
          ⟨_, by dsimp only [Pkeep, lkIndObjVecMem] at hm' ⊢; rw [h176, h184]; fperm hm'⟩,
          ⟨_, by fperm hm'⟩, hXsLen, by dsimp only; omega, hSzFit,
          fun _ => by
            dsimp only
            exact ⟨cell64 (self + 176#64) sz ⋆ cell64 (self + 144#64) nraw ⋆
              cell64 (self + 272#64) praw ⋆ cell64 (self + 280#64) eraw ⋆
              (if sz ≠ 0#64 then array64 nraw (List.replicate sz.toNat 0#64) ⋆
                bytes praw (List.replicate sz.toNat 0) ⋆ bytes eraw (List.replicate sz.toNat 0)
              else emp) ⋆ sfIndStateNewPinMem self rt pool envPtr opsPtr lpsP (lkUnbox npRaw) ⋆
              lkNameGenMem (self + 32#64) pfx 0#64 ⋆ cell64 (self + 168#64) data ⋆
              cell64 (self + 184#64) cap ⋆ Pextra ⋆ R', by dsimp only [Pkeep] at hm'; fperm hm'⟩,
          fun hszNe => by
            dsimp only at hszNe ⊢
            rw [ite_eq_left hszNe] at hm'
            exact ⟨cell64 (self + 176#64) sz ⋆ cell64 (self + 144#64) nraw ⋆
              cell64 (self + 272#64) praw ⋆ cell64 (self + 280#64) eraw ⋆
              sfIndStateNewPinMem self rt pool envPtr opsPtr lpsP (lkUnbox npRaw) ⋆
              lkNameGenMem (self + 32#64) pfx 0#64 ⋆ cell64 (self + 168#64) data ⋆
              cell64 (self + 184#64) cap ⋆ lkU64Array data xs ⋆ Pextra ⋆ R',
              by dsimp only [Pkeep] at hm'; fperm hm'⟩,
          hNpEq, hDen.1, hDen.2⟩⟩
  -- Thread `acc.length + rem.length = itPtrs.length` across `lkIndStateNewTypesLoop`!
  have hWalk : ∀ (f : Nat) (ts data sz cap : BitVec 64) (acc rem : List (BitVec 64))
      (rg : List RegionEntry) (lv : AllocMap) (m0 : Mem 64),
      acc.length = sz.toNat → acc.length + rem.length = itPtrs.length →
      LkIndTypeListAt m0 ts rem →
      (lkIndObjVecBufMem rt (st + 168#64) data sz cap acc rg lv ⋆ Pcore) m0 →
      lkIndStateNewTypesLoop (lkIndPreK 13 Γext Ψ ro) rt st Q
        (lkIndStateNewTail (lkIndPreK 13 Γext Ψ ro) rt st Q) f ts m0 →
      lkIndStateNewTypesLoop (lkIndPreK 13 Γext Ψ ro) rt st
        (fun (self, ()) mx => Q (self, ()) mx ∧
          (self ≠ 0#64 →
            (∃ R, (sfIndStateNewPinMem self rt pool envPtr opsPtr lpsP (lkUnbox npRaw) ⋆ R) mx) ∧
            SfIndEarlySt0 den lkenv rt pool envPtr opsPtr self lps np tys mx))
        (lkIndStateNewTail (lkIndPreK 13 Γext Ψ ro) rt st
          (fun (self, ()) mx => Q (self, ()) mx ∧
            (self ≠ 0#64 →
              (∃ R, (sfIndStateNewPinMem self rt pool envPtr opsPtr lpsP (lkUnbox npRaw) ⋆ R) mx) ∧
              SfIndEarlySt0 den lkenv rt pool envPtr opsPtr self lps np tys mx)))
        f ts m0 := by
    intro f; induction f with
    | zero =>
      intro ts data sz cap acc rem rg lv m0 hAccLen hSum hL hB ⟨hEnd, hT⟩
      cases rem with
      | nil =>
        simp only [List.length_nil, Nat.add_zero] at hSum
        exact ⟨hEnd, hLoopEnd data sz cap acc rg lv m0 hAccLen (by omega) hB hT⟩
      | cons _ _ =>
        rcases hL with ⟨hne, hns, _⟩
        rcases hEnd with rfl | hsc
        · exact absurd rfl hne
        · rw [hsc] at hns; cases hns
    | succ f ih =>
      intro ts data sz cap acc rem rg lv m0 hAccLen hSum hL hB ⟨hne, hns, hHead⟩
      cases rem with
      | nil =>
        rcases hL with rfl | hsc
        · exact absurd rfl hne
        · rw [hsc] at hns; cases hns
      | cons hd rest =>
        rcases hL with ⟨_, _, ⟨Rh, hmRh⟩, nxt, ⟨Rt, hmRt⟩, hRest⟩
        refine ⟨hne, hns, ?_⟩
        rcases hHead with ⟨Qh, hCh, hQh⟩
        obtain ⟨Qh1, ⟨hd', R1, hm1, hq1⟩, hQh1⟩ := lkIndPre13_unwrap_listHead hCh
        have hHdEq : hd' = hd := sfLoopCell64_agree hm1 hmRh
        subst hd'
        refine ⟨fun (v, ()) mx => Qh1 (v, ()) mx ∧ v = hd ∧ mx = m0,
          lkIndPre13_enter_listHead ⟨hd, R1, hm1, hq1, rfl, rfl⟩,
          fun ⟨v, ⟨⟩⟩ mx ⟨hqh, hv, hmx⟩ => ?_⟩
        subst v; subst mx
        have hPush := hQh (hd, ()) m0 (hQh1 (hd, ()) m0 hqh)
        rcases hPush with ⟨Qp, hCp, hQp⟩
        obtain ⟨Qp1, hPushS, hQp1⟩ := lkIndPre13_unwrap_objvecPushBorrowed hCp
        dsimp only [lkIndObjVecPushBorrowedSpec] at hPushS
        have hInc1 := hIncPres hd data sz cap acc rg lv m0 _ hB hPushS
        have hPushPres : lkIndObjVecPushBorrowedSpec (rt, st + 168#64, hd, ()) m0
            (fun (ok, ()) m2 => Qp1 (ok, ()) m2 ∧
              (ok ≠ 0#32 → ∃ rg' lv' data' cap',
                (lkIndObjVecBufMem rt (st + 168#64) data' (sz + 1#64) cap' (acc ++ [hd])
                  rg' lv' ⋆ Pcore) m2)) (fun _ _ _ _ => False) := by
          dsimp only [lkIndObjVecPushBorrowedSpec]
          refine lkIncSpec_mono (hd, ()) m0 _ _ _ _ hInc1 ?_
          rintro ⟨⟩ m1 ⟨hOwned, hBuf1⟩
          exact lkIndObjVecPushOwnedSpec_buf_pres hBuf1 hOwned
        refine ⟨_, lkIndPre13_enter_objvecPushBorrowed hPushPres,
          fun ⟨ok, ⟨⟩⟩ m2 ⟨hqp, hOkBuf⟩ => ?_⟩
        have hBr := hQp (ok, ()) m2 (hQp1 (ok, ()) m2 hqp)
        dsimp only at hBr ⊢
        by_cases hok0 : ok = 0#32
        · rw [ite_eq_left hok0] at hBr ⊢
          exact wp5_cCall_mono hBr fun ⟨⟩ m3 hq => ⟨hq, fun hne' => absurd rfl hne'⟩
        · rw [ite_eq_right hok0] at hBr ⊢
          obtain ⟨rg', lv', data', cap', hB2⟩ := hOkBuf hok0
          have hL2 := hListPcore ts (hd :: rest) m0 m2 ⟨_, by fperm hB⟩ ⟨_, by fperm hB2⟩
            ⟨hne, hns, ⟨Rh, hmRh⟩, nxt, ⟨Rt, hmRt⟩, hRest⟩
          rcases hL2 with ⟨_, _, _, nxt2, ⟨Rt2, hmRt2⟩, hRest2⟩
          rcases hBr with ⟨Qt', hCt', hQt'⟩
          obtain ⟨Qt1', ⟨nxt', R2, hm2, hqt1'⟩, hQt1'⟩ := lkIndPre13_unwrap_listTail hCt'
          have hNxtEq : nxt' = nxt2 := sfLoopCell64_agree hm2 hmRt2
          subst nxt'
          refine ⟨fun (v, ()) mx => Qt1' (v, ()) mx ∧ v = nxt2 ∧ mx = m2,
            lkIndPre13_enter_listTail ⟨nxt2, R2, hm2, hqt1', rfl, rfl⟩,
            fun ⟨v, ⟨⟩⟩ mx ⟨hqt', hv, hmx⟩ => ?_⟩
          subst v; subst mx
          have hRec0 := hQt' (nxt2, ()) m2 (hQt1' (nxt2, ()) m2 hqt')
          have hSz1 : (sz + 1#64).toNat = sz.toNat + 1 := by
            rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl,
              Nat.mod_eq_of_lt (by omega)]
          exact ih nxt2 data' (sz + 1#64) cap' (acc ++ [hd]) rest rg' lv' m2
            (by simp [hAccLen, hSz1])
            (by simp only [List.length_append, List.length_cons,
                List.length_nil] at hSum ⊢
                omega)
            hRest2 hB2 hRec0
  exact hWalk fuelT ts0 0#64 0#64 0#64 [] itPtrs regs4 live4 m4 rfl (by simp) hList4 hBuf4 hLoop

/-- **Complete End-to-End Stage-0 `lk_ind_state_new` Sem-0 Theorem
(`sfIndStage0_stateNew_sem0_compiled`)**: composes `MR 107`'s `sfIndStage0_stateNew_compiled` with
`sfIndStage0_midTail_compiled` to discharge `lkIndStateNewSpec (lkIndPreK 13 Γext Ψ ro)` into
concrete `SfIndEarlySt0` (`self ≠ 0#64`)! -/
theorem sfIndStage0_stateNew_sem0_compiled {Γext : Env} {Ψ : RoState → CodeSpecEnv} {ro : RoState}
    {den : LkHeapDen} {lkenv : LkEnv}
    {rt pool envPtr decl' nnested opsPtr : BitVec 64}
    {lps : List LkName} {np : Nat} {tys : List LkInductiveType}
    {H : LkHeapMap} {OpsEnv : Mem 64 → Prop} {kept : List (BitVec 64 × BitVec 64)}
    {m : Mem 64} {Q : Post ty1}
    (hCore : (LkLiveHeapExtCore rt H ⋆ OpsEnv) m)
    (hOwn : SfScratchOwned (sfScratchOwn rt) kept m)
    (hPostMk : (¬ ∃ R, (MultiHeapInv rt [] AllocMap.empty ⋆ R) m) →
      ∀ (st lpsP npRaw pfx : BitVec 64) (_isU _saf : BitVec 32) (m2 : Mem 64),
      st ≠ 0#64 → pfx ≠ 0#64 →
      (∃ R, (sfIndStateNewPinMem st rt pool envPtr opsPtr lpsP (lkUnbox npRaw) ⋆ R) m2) →
      ∃ (itPtrs : List (BitVec 64)) (Pextra : Mem 64 → Prop)
        (regs : List RegionEntry) (live : AllocMap),
        itPtrs.length = tys.length ∧ itPtrs.length * 8 < 2 ^ 64 ∧ (lkUnbox npRaw).toNat = np ∧
        (let Pbase : Mem 64 → Prop :=
          sfIndStateNewPinMem st rt pool envPtr opsPtr lpsP (lkUnbox npRaw) ⋆
          cell64 (st + 144#64) 0#64 ⋆ cell64 (st + 272#64) 0#64 ⋆ cell64 (st + 280#64) 0#64 ⋆ Pextra
         (MultiHeapInv rt regs live ⋆ region (st + 32#64) 16 ⋆
           lkIndObjVecMem (st + 168#64) 0#64 0#64 0#64 ⋆ Pbase) m2 ∧
         (∀ K, (MultiHeapInv rt regs live ⋆ region (st + 32#64) 16 ⋆
             lkIndObjVecMem (st + 168#64) 0#64 0#64 0#64 ⋆ Pbase) m2 →
           lkNgenInitSpec (st + 32#64, pfx, ()) m2 K (fun _ _ _ _ => False) →
           lkNgenInitSpec (st + 32#64, pfx, ()) m2
             (fun r m3 => K r m3 ∧
               (MultiHeapInv rt regs live ⋆ lkNameGenMem (st + 32#64) pfx 0#64 ⋆
                 lkIndObjVecMem (st + 168#64) 0#64 0#64 0#64 ⋆ Pbase) m3)
             (fun _ _ _ _ => False)) ∧
         (∀ m3 K,
           (MultiHeapInv rt regs live ⋆ lkNameGenMem (st + 32#64) pfx 0#64 ⋆
             lkIndObjVecMem (st + 168#64) 0#64 0#64 0#64 ⋆ Pbase) m3 →
           lkDecCoreSpec (rt, pfx, ()) m3 K (fun _ _ _ _ => False) →
           lkDecCoreSpec (rt, pfx, ()) m3
             (fun r m4 => K r m4 ∧ ∃ regs4 live4,
               (MultiHeapInv rt regs4 live4 ⋆ lkNameGenMem (st + 32#64) pfx 0#64 ⋆
                 lkIndObjVecMem (st + 168#64) 0#64 0#64 0#64 ⋆ Pbase) m4)
             (fun _ _ _ _ => False)) ∧
         (∀ m4 ts0, (∃ R, (Pextra ⋆ R) m4) → (∃ R, (cell64 (decl' + 24#64) ts0 ⋆ R) m4) →
           LkIndTypeListAt m4 ts0 itPtrs) ∧
         (∀ ts xs m0 m1, (∃ R, (Pextra ⋆ R) m0) → (∃ R, (Pextra ⋆ R) m1) →
           LkIndTypeListAt m0 ts xs → LkIndTypeListAt m1 ts xs) ∧
         (∀ hd data sz cap acc rg lv m0 Kinc,
           (let Pcore : Mem 64 → Prop :=
             sfIndStateNewPinMem st rt pool envPtr opsPtr lpsP (lkUnbox npRaw) ⋆
             lkNameGenMem (st + 32#64) pfx 0#64 ⋆ cell64 (st + 144#64) 0#64 ⋆
             cell64 (st + 272#64) 0#64 ⋆ cell64 (st + 280#64) 0#64 ⋆ Pextra
            (lkIndObjVecBufMem rt (st + 168#64) data sz cap acc rg lv ⋆ Pcore) m0 →
            lkIncSpec (hd, ()) m0 Kinc (fun _ _ _ _ => False) →
            lkIncSpec (hd, ()) m0 (fun r m1 => Kinc r m1 ∧
              (lkIndObjVecBufMem rt (st + 168#64) data sz cap acc rg lv ⋆ Pcore) m1)
              (fun _ _ _ _ => False))) ∧
         (∀ m', (∃ R, (Pextra ⋆ R) m') → den.denEnv m' envPtr lkenv ∧ den.denLps m' lpsP lps)))
    (hSpec : lkIndStateNewSpec (lkIndPreK 13 Γext Ψ ro)
      (rt, pool, envPtr, decl', nnested, opsPtr, ()) m Q (fun _ _ _ _ => False)) :
    lkIndStateNewSpec (lkIndPreK 13 Γext Ψ ro)
      (rt, pool, envPtr, decl', nnested, opsPtr, ()) m
      (fun (self, ()) m' => Q (self, ()) m' ∧
        (self ≠ 0#64 → SfIndEarlySt0 den lkenv rt pool envPtr opsPtr self lps np tys m'))
      (fun _ _ _ _ => False) :=
  sfIndStage0_stateNew_compiled
    (Post0 := fun self m' => SfIndEarlySt0 den lkenv rt pool envPtr opsPtr self lps np tys m')
    (PostOut := fun self m' => SfIndEarlySt0 den lkenv rt pool envPtr opsPtr self lps np tys m')
    hCore hOwn
    (fun hNe st lpsP npRaw pfx isU saf m2 hst hpfx hpin hMid => by
      obtain ⟨itPtrs, Pextra, regs, live, hTys, hFit, hNp, hMem2, hNg,
        hDec, hDt, hLP, hInc, hDen⟩ :=
        hPostMk hNe st lpsP npRaw pfx isU saf m2 hst hpfx hpin
      exact sfIndStage0_midTail_compiled hst hpfx hTys hFit hNp hMem2 hNg hDec hDt hLP hInc hDen
        hMid)
    (fun _ _ _ _ _ hp0 => hp0) hSpec

end

/-! ## 4. Direct `#assert_std3` on 100% of Public Declarations -/

#assert_std3 lkU64Array_eq_array64_early
#assert_std3 lkU64Array_snoc_early
#assert_std3 lkIndStateNewZeroLoop_arrays_compiled
#assert_std3 lkIndStateNewTail_sem0_compiled
#assert_std3 lkIndObjVecPushOwnedSpec_buf_pres
#assert_std3 lkIndStateNewTypesLoop_sem0_compiled
#assert_std3 sfIndStage0_midTail_compiled
#assert_std3 sfIndStage0_stateNew_sem0_compiled

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivIndLoopsSemEarlyStage0
