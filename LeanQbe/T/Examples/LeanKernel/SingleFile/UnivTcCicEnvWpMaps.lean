/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpBase
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpBridges
public import LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgExprHelpers
public import LeanQbe.T.Examples.LeanKernel.TypeChecker.Spec
import LeanQbe.T.Examples.LeanKernel.Runtime.ProofsLeanObj
import LeanQbe.T.Examples.LeanKernel.Runtime.ProofsLeanObj2
import LeanQbe.T.Examples.LeanKernel.Runtime.ProofsContainers
import LeanQbe.T.Std.Alloc.Growable.Proofs.MultiHeapLib
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.Std.Index64
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalc.Std.Loop
import LeanQbe.T.Logic.FrameCalc.Std.Join
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.Bytes
import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# Concrete `UnivHeapDen`-Backed Live Map/PSet & Engine Callee WPs (`UnivTcCicEnvWpMaps`)

Architecture-free (`0` ISA imports, `XPost := False`, `<= std3`, `0` `sorry`, `0` `maxHeartbeats`,
direct `#assert_std3` on 100% of public declarations) real compiled FrameCalc WP layer for
`SingleFile/UnivTcCicEnvWp`:

1. **Zero-Mock Compiled Map/PSet WPs over `Core.ProofsCoreAlgExprEq2.lkExprEqvSpec`**:
   - `lk_expr_map_find`, `lk_expr_map_insert`, `lk_expr_pset_contains_ordered`,
     `lk_expr_pset_contains`, `lk_expr_pset_insert` directly over `LkMapHeapWf` (`LkHeapTcWf` +
     `LkNoNonMissingSyntaxMData`) and real compiled `lkExprEqvSpec` (ZERO mocks!).
2. **Parametric Live-`SDec` Compiled Callee WPs**:
   - `lk_apply_rev_args`, `lk_tc_unfold_definition_core`, `lk_tc_unfold_definition`,
     `lk_tc_is_nat_succ`, and `lk_lit_type`.
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.canonAddr true

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpMaps

open Std.ExtHashMap LeanQbe.T LeanQbe.T.FC LeanQbe.T.FC.Index64 LeanQbe.T.Rep LeanQbe.T.Native
open LeanQbe.T.Std.Alloc.Spec LeanQbe.T.Std.Alloc.Spec.Slab
open LeanQbe.T.Std.Alloc.Growable.Spec.MultiHeap LeanQbe.T.Std.Alloc.Growable.Proofs.MultiHeap
open LeanQbe.T.Examples.LeanKernel.Runtime.LeanObj
open LeanQbe.T.Examples.LeanKernel.Runtime.Spec
open LeanQbe.T.Examples.LeanKernel.Runtime.ProofsLeanObj
open LeanQbe.T.Examples.LeanKernel.Runtime.ProofsLeanObj2
open LeanQbe.T.Examples.LeanKernel.Runtime.ProofsContainers
open LeanQbe.T.Examples.LeanKernel.Runtime.ProofsMpzBridge
open LeanQbe.T.Examples.LeanKernel.Runtime.ProofsMpzBridge2
open LeanQbe.T.Examples.LeanKernel.Core.Expr
open LeanQbe.T.Examples.LeanKernel.Core.ExprMap
open LeanQbe.T.Examples.LeanKernel.Core.Spec
open LeanQbe.T.Examples.LeanKernel.Core.ProofsData
open LeanQbe.T.Examples.LeanKernel.Core.ProofsTwoZone
open LeanQbe.T.Examples.LeanKernel.Core.ProofsNameLevelCtors
open LeanQbe.T.Examples.LeanKernel.Core.ProofsExpr
open LeanQbe.T.Examples.LeanKernel.Core.ProofsExprCtors
open LeanQbe.T.Examples.LeanKernel.Core.ProofsReplaceUpdaters
open LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgReplace
open LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgCommon
open LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgExprEq2Base
open LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgExprEq2
open LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgExprHelpers
open LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgExprMap
open LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgExprMap2
open LeanQbe.T.Examples.LeanKernel.Env.Spec
open LeanQbe.T.Examples.LeanKernel.Env.WhnfLit
open LeanQbe.T.Examples.LeanKernel.Env.ProofsDecl
open LeanQbe.T.Examples.LeanKernel.Env.ProofsUpstreamBase
open LeanQbe.T.Examples.LeanKernel.Env.ProofsEnv
open LeanQbe.T.Examples.LeanKernel.Spec
open LeanQbe.T.Examples.LeanKernel.TypeChecker.LocalCtx
open LeanQbe.T.Examples.LeanKernel.TypeChecker.LocalCtxProofs
open LeanQbe.T.Examples.LeanKernel.TypeChecker.State
open LeanQbe.T.Examples.LeanKernel.TypeChecker.Spec
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineProofs
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpState
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpState2
open LeanQbe.T.Examples.LeanKernel.TypeChecker.LiveAccelWp
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpFullCic
open LeanQbe.T.Examples.LeanKernel.SingleFile.Kernel
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivHeapDen
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicRuntimeWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicRuntimeWpCore
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpZoneEx
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpBridges
open scoped LeanQbe.T.FC

-- Strict architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "SingleFile.UnivTcCicEnvWpMaps leaked arch imports: {arch.toList}"

/-! ## 0. Private Arithmetic, Byte, Monotonicity, & Separation Helpers -/

private theorem bv64_add1_toNat {a : BitVec 64} (h : a.toNat + 1 < 2 ^ 64) :
    (a + 1#64).toNat = a.toNat + 1 := by
  rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl, Nat.mod_eq_of_lt h]

private theorem bv64_mul24_eq (idx : BitVec 64) (h : idx.toNat < 2 ^ 59) :
    BitVec.ofNat 64 (idx.toNat * 24) = idx * 24#64 := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_mul, BitVec.toNat_ofNat, show (24#64 : BitVec 64).toNat = 24 from rfl,
    Nat.mod_eq_of_lt (by omega)]

private theorem bv64_and_sub1_lt (x cap : BitVec 64) (hcap : cap ≠ 0#64) :
    (x &&& (cap - 1#64)).toNat < cap.toNat := by
  have hpos : 0 < cap.toNat := Nat.pos_of_ne_zero fun h0 => hcap (BitVec.eq_of_toNat_eq h0)
  have hsub : (cap - 1#64).toNat = cap.toNat - 1 := by
    rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; change 1 ≤ cap.toNat; omega),
      show (1#64 : BitVec 64).toNat = 1 from rfl]
  rw [BitVec.toNat_and, hsub]; exact Nat.lt_of_le_of_lt Nat.and_le_right (by omega)

private theorem sep_eq_unpack {P F : Mem 64 → Prop} {mR m : Mem 64}
    (h1 : P mR) (h2 : (F ⋆ Eq mR) m) : (F ⋆ P) m := by
  have h2' : (Eq mR ⋆ F) m := by fperm h2
  have h3 : (P ⋆ F) m := sep_mono (fun _ h => by subst h; exact h1) h2'
  fperm h3

private theorem cell64_eq_of_mem {p v1 v2 : BitVec 64} {F1 F2 : Mem 64 → Prop} {m : Mem 64}
    (h1 : (cell64 p v1 ⋆ F1) m) (h2 : (cell64 p v2 ⋆ F2) m) : v1 = v2 :=
  Option.some.inj ((loadVal_cell64 h1).symm.trans (loadVal_cell64 h2))

private theorem allocMap_live_new {live : AllocMap} {entries ne : BitVec 64}
    {oldCap newCap : Nat} (hnone : live ne = none)
    (hold : entries ≠ 0#64 → live entries = some oldCap) :
    (if entries = 0#64 then AllocMap.insert live ne newCap
     else (AllocMap.insert live ne newCap).erase entries) ne = some newCap := by
  by_cases he0 : entries = 0#64
  · rw [ite_eq_left he0]; simp [AllocMap.insert]
  · rw [ite_eq_right he0]
    have hne : ne ≠ entries := fun h => by
      subst h; have := hold he0; rw [hnone] at this; cases this
    simp [AllocMap.erase, AllocMap.insert, hne]

private theorem wp_pset_ternary {Γ : Env} {t : Ty} {rs : List Ty} {Q : Post rs} {X : XPost}
    {m : Mem 64} {body : Tup Val [t] → Expr Val Cont rs}
    {entry : Tup Cont [[t]] → Expr Val Cont rs} (v : Val t)
    (hBody : wp Γ Q X (body (v, ())) m)
    (hEntry : ∀ J : Cont [t], (∀ x m', m' = m ∧ x = v → J (x, ()) m') →
      wp Γ Q X (entry (J, ())) m) :
    wp Γ Q X (.group (sig := [[t]]) (fun _ => .cons body .nil) entry) m :=
  wp_join_state1 (t := t) (α := Val t) (fun x => x) (fun x m' => m' = m ∧ x = v)
    (fun _ _ _ ⟨rfl, rfl⟩ => hBody) hEntry

private theorem bytes_u8_cons (p : BitVec 64) (b : UInt8) (rest : List UInt8)
    (h : rest.length + 1 ≤ 2 ^ 64) :
    bytes p (b :: rest) = (cell (t := i8) p b.toBitVec ⋆ bytes (p + 1#64) rest) := by
  have hc : cell (t := i8) p b.toBitVec = bytes p [b] := by
    rw [TypeChecker.EngineWpState.cell_i8_eq_bytes]; simp
  rw [show b :: rest = [b] ++ rest from rfl,
    bytes_append_split p [b] rest 1 rfl (by simpa using h), ← hc]

private theorem region3_to_cells8 {p : BitVec 64} {F : Mem 64 → Prop} {m : Mem 64}
    (hm : (region p 3 ⋆ F) m) :
    ∃ v0 v1 v2 : BitVec 8, (cell (t := i8) p v0 ⋆ cell (t := i8) (p + 1#64) v1 ⋆
      cell (t := i8) (p + 2#64) v2 ⋆ F) m := by
  obtain ⟨v0, h0⟩ := region_step_byte 2 (by decide) (by decide) rfl hm
  obtain ⟨v1, h1⟩ := region_step_byte 1 (by decide) (by decide)
    (bv_add_assoc_eq p 1#64 1#64 2#64 rfl) h0
  obtain ⟨v2, h2⟩ := sep_ex_l.mp (sep_mono (fun _ hx => region_to_cell_bits (b := 1) hx) h1)
  exact ⟨v0, v1, v2, by fperm h2⟩

private theorem lkStrEqU64LeSpec_mono' : SpecMono lkStrEqU64LeSpec := by
  rintro ⟨s, len, w0, w1, ⟨⟩⟩ m Q1 Q2 _ _ h himp; dsimp only [lkStrEqU64LeSpec] at h ⊢
  refine lkCps_mono lkStringSizeSpec_mono h fun (sz, ()) m1 h1 => ?_; dsimp only at h1 ⊢
  by_cases hne : sz ≠ len + 1#64
  · rw [ite_eq_left hne] at h1 ⊢; exact himp _ _ h1
  · rw [ite_eq_right hne] at h1 ⊢
    suffices ∀ i rem m0, lkStrEqU64LeLoop s len w0 w1 i rem Q1 m0 →
        lkStrEqU64LeLoop s len w0 w1 i rem Q2 m0 from this 0 len.toNat m1 h1
    intro i rem; induction rem generalizing i with
    | zero => intro _ h0; exact himp _ _ h0
    | succ _ ih =>
      intro _ hr; exact lkCps_mono lkStringByteAtSpec_mono hr fun (b, ()) m2 h2 => by
        dsimp only at h2 ⊢; by_cases hb : b ≠ lkU64LeWant (BitVec.ofNat 64 i) w0 w1
        · rw [ite_eq_left hb] at h2 ⊢; exact himp _ _ h2
        · rw [ite_eq_right hb] at h2 ⊢; exact ih (i + 1) m2 h2

private theorem lkNameIsStr1Spec_mono' : SpecMono lkNameIsStr1Spec := by
  rintro ⟨nm, len, w0, ⟨⟩⟩ m Q1 Q2 _ _ h himp; dsimp only [lkNameIsStr1Spec] at h ⊢
  by_cases hsc : (nm &&& 1#64) ≠ 0#64
  · rw [ite_eq_left hsc] at h ⊢; exact himp _ _ h
  · rw [ite_eq_right hsc] at h ⊢
    refine lkCps_mono lkObjTagSpec_mono h fun (t, ()) _ h1 => ?_; dsimp only at h1 ⊢
    by_cases ht : t ≠ 1#32
    · rw [ite_eq_left ht] at h1 ⊢; exact himp _ _ h1
    · rw [ite_eq_right ht] at h1 ⊢
      refine lkCps_mono lkCtorGetSpec_mono h1 fun (pre, ()) _ h2 => ?_; dsimp only at h2 ⊢
      by_cases hp : (pre &&& 1#64) = 0#64
      · rw [ite_eq_left hp] at h2 ⊢; exact himp _ _ h2
      · rw [ite_eq_right hp] at h2 ⊢
        exact lkCps_mono lkCtorGetSpec_mono h2 fun _ _ h3 =>
          lkCps_mono lkStrEqU64LeSpec_mono' h3 himp

private theorem lkNameIsNatOpSpec_mono' : SpecMono lkNameIsNatOpSpec := by
  have hChainM : ∀ {s tbl m Q1 Q2}, (∀ r m', Q1 r m' → Q2 r m') →
      lkStrMatchChain s tbl Q1 m → lkStrMatchChain s tbl Q2 m := by
    intro s tbl; induction tbl with
    | nil => intro _ _ _ imp h; exact imp _ _ h
    | cons _ _ ih =>
      intro _ _ _ imp h; exact lkCps_mono lkStrEqU64LeSpec_mono' h fun (r, ()) _ h1 => by
        dsimp only at h1 ⊢; by_cases hr : r ≠ 0#32
        · rw [ite_eq_left hr] at h1 ⊢; exact imp _ _ h1
        · rw [ite_eq_right hr] at h1 ⊢; exact ih imp h1
  rintro ⟨nm, ⟨⟩⟩ m Q1 Q2 _ _ h himp; dsimp only [lkNameIsNatOpSpec] at h ⊢
  by_cases hsc : (nm &&& 1#64) ≠ 0#64
  · rw [ite_eq_left hsc] at h ⊢; exact himp _ _ h
  · rw [ite_eq_right hsc] at h ⊢
    refine lkCps_mono lkObjTagSpec_mono h fun (t, ()) _ h1 => ?_; dsimp only at h1 ⊢
    by_cases ht : t ≠ 1#32
    · rw [ite_eq_left ht] at h1 ⊢; exact himp _ _ h1
    · rw [ite_eq_right ht] at h1 ⊢
      refine lkCps_mono lkCtorGetSpec_mono h1 fun _ _ h2 =>
        lkCps_mono lkNameIsStr1Spec_mono' h2 fun (isN, ()) _ h3 => ?_; dsimp only at h3 ⊢
      by_cases hn : isN = 0#32
      · rw [ite_eq_left hn] at h3 ⊢; exact himp _ _ h3
      · rw [ite_eq_right hn] at h3 ⊢
        exact lkCps_mono lkCtorGetSpec_mono h3 fun _ _ h4 => hChainM himp h4

/-! ## 1. Tracked-Heap Compiled Live FrameCalc WPs (`ExprMap`/`PSet` + Live-`SDec` Callees) -/

public section

/-- Disjointness of a raw `c0_mheap_malloc` buffer address `b` from all `H` objects & MPZ limbs. -/
@[expose] def LkBufDisjH (H : LkHeapMap) (b : BitVec 64) : Prop :=
  b ≠ 0#64 → H b = none ∧ ∀ p o, H p = some o → ∀ lcap, o.pay.mpzBuf? ≠ some (b, lcap)

/-- Tracked-heap well-formedness for `ExprMap` / `PSet` compiled WPs, carrying `LkHeapTcWf M H`
and `LkNoNonMissingSyntaxMData (LiveNatIn H) mR` so every `lk_expr_eqv` call discharges directly
against REAL compiled `Core.ProofsCoreAlgExprEq2.lkExprEqvSpec` (zero mocks!). -/
@[expose] def LkMapHeapWf (M : Nat) (live : AllocMap) (H : LkHeapMap)
    (addrs : List (BitVec 64)) (mR : Mem 64) : Prop :=
  addrs.Nodup ∧ (∀ p, (∃ o, H p = some o) ↔ p ∈ addrs) ∧
  LkHeapTcWf M H ∧ LkNoNonMissingSyntaxMData (LiveNatIn H) mR ∧
  ∀ p o, H p = some o →
    p ≠ 0#64 ∧ isTaggedScalar p = false ∧ p.toNat % 16 = 0 ∧ o.hdr.rc ≠ 0#32 ∧
    live p = some o.cap ∧ o.pay.Wf o.hdr o.cap ∧ LkObjCsSzWf o ∧
    (∀ mpD lcap, o.pay.mpzBuf? = some (mpD, lcap) →
      mpD ≠ 0#64 ∧ mpD ≠ p ∧ live mpD = some lcap)

private theorem lkMapHeapWf_lkHeapWf {M live H addrs mR}
    (h : LkMapHeapWf M live H addrs mR) : LkHeapWf H :=
  fun p o ho => ⟨(h.2.2.2.2 p o ho).1, (h.2.2.2.2 p o ho).2.1⟩

private theorem lkMapHeapWf_to_liveHeapInv {M rt regs live rm H addrs mR F m}
    (hwf : LkMapHeapWf M live H addrs mR)
    (hm : (MultiHeapInv rt regs live ⋆ lkRtMetaMem rt rm ⋆ lkHeapObjsMem H addrs ⋆ F) m) :
    LkLiveHeapInv rt H m :=
  lkLiveHeapInv_of_core (sep_mono (fun _ hc =>
    ⟨regs, live, rm, addrs, hwf.1, hwf.2.1, hwf.2.2.2.2, hc⟩)
    (by fperm hm : ((MultiHeapInv rt regs live ⋆ lkRtMetaMem rt rm ⋆ lkHeapObjsMem H addrs) ⋆ F) m))

private theorem lkMapHeapWf_insert_buf {M live H addrs mR}
    (hwf : LkMapHeapWf M live H addrs mR) {b : BitVec 64} {c : Nat} (hnone : live b = none) :
    LkMapHeapWf M (live.insert b c) H addrs mR := by
  refine ⟨hwf.1, hwf.2.1, hwf.2.2.1, hwf.2.2.2.1, fun p o ho => ?_⟩
  have w := hwf.2.2.2.2 p o ho
  have hpb : p ≠ b := fun heq => by subst heq; rw [hnone] at w; cases w.2.2.2.2.1
  refine ⟨w.1, w.2.1, w.2.2.1, w.2.2.2.1, by simp [AllocMap.insert, hpb, w.2.2.2.2.1],
    w.2.2.2.2.2.1, w.2.2.2.2.2.2.1, fun md lc hmp => ?_⟩
  have wm := w.2.2.2.2.2.2.2 md lc hmp
  have hmdb : md ≠ b := fun heq => by subst heq; rw [hnone] at wm; cases wm.2.2
  exact ⟨wm.1, wm.2.1, by simp [AllocMap.insert, hmdb, wm.2.2]⟩

private theorem lkMapHeapWf_erase_buf {M live H addrs mR}
    (hwf : LkMapHeapWf M live H addrs mR) {b : BitVec 64} (hb : LkBufDisjH H b) :
    LkMapHeapWf M (live.erase b) H addrs mR := by
  refine ⟨hwf.1, hwf.2.1, hwf.2.2.1, hwf.2.2.2.1, fun p o ho => ?_⟩
  have w := hwf.2.2.2.2 p o ho
  by_cases hb0 : b = 0#64
  · subst hb0
    exact ⟨w.1, w.2.1, w.2.2.1, w.2.2.2.1, by simp [AllocMap.erase, w.1, w.2.2.2.2.1],
      w.2.2.2.2.2.1, w.2.2.2.2.2.2.1, fun md lc hmp =>
        let wm := w.2.2.2.2.2.2.2 md lc hmp
        ⟨wm.1, wm.2.1, by simp [AllocMap.erase, wm.1, wm.2.2]⟩⟩
  · obtain ⟨hHb, hMp⟩ := hb hb0
    have hpb : p ≠ b := fun heq => by rw [heq, hHb] at ho; cases ho
    refine ⟨w.1, w.2.1, w.2.2.1, w.2.2.2.1, by simp [AllocMap.erase, hpb, w.2.2.2.2.1],
      w.2.2.2.2.2.1, w.2.2.2.2.2.2.1, fun md lc hmp => ?_⟩
    have wm := w.2.2.2.2.2.2.2 md lc hmp
    have hmdb : md ≠ b := fun heq => by subst heq; exact hMp p o ho lc hmp
    exact ⟨wm.1, wm.2.1, by simp [AllocMap.erase, hmdb, wm.2.2]⟩

private theorem lkMapHeapWf_to_exprEqv {M : Nat} {rt pool a b : BitVec 64} {ea eb : LkExpr}
    {regs : List RegionEntry} {live : AllocMap} {H : LkHeapMap} {addrs : List (BitVec 64)}
    {R : Mem 64 → Prop} {mR m1 : Mem 64} {Q : Post [i32]} {X : XPost}
    (hwf : LkMapHeapWf M live H addrs mR)
    (hm1 : (MultiHeapInv rt regs live ⋆ Eq mR) m1)
    (hmR : (lkHeapObjsMem H addrs ⋆ R) mR)
    (ha : LiveExprIn H a ea) (hb : LiveExprIn H b eb)
    (hQ : ∀ res regs' m', SameRegionsGeom regs regs' → (MultiHeapInv rt regs' live ⋆ Eq mR) m' →
      (res = (if ea.eqv eb then 1#32 else 0#32) ∨ res = 2#32) → Q (res, ()) m') :
    lkExprEqvSpec (rt, pool, a, b, ()) m1 Q X := by
  have hwfH := lkMapHeapWf_lkHeapWf hwf
  have hwfO : ∀ p o, H p = some o → o.pay.Wf o.hdr o.cap :=
    fun p o ho => (hwf.2.2.2.2 p o ho).2.2.2.2.2.1
  have hNC := lkHeapObjsMem_to_natPairCompat hwf.1 hwf.2.1 hwfH hwfO hwf.2.2.1.1 hmR
  exact ⟨LiveNatIn H, fun _ _ => False, ea, eb, regs, live, mR, hm1, hNC,
    lkIntPairCompat_false mR, lkLevelMemDet_of_nat_det hNC.2,
    lkExprMemDet_of_no_nonmissing_syntax hNC.2 hwf.2.2.2.1,
    lkHeapObjsMem_to_exprMemAt hwf.2.1 hwfO hmR ha (hwf.2.2.1.2.2 a ea ha).2,
    lkHeapObjsMem_to_exprMemAt hwf.2.1 hwfO hmR hb (hwf.2.2.1.2.2 b eb hb).2, hQ⟩

/-- Relational tracked-heap WP spec for `lk_expr_map_find(rt, pool, m, key)`. -/
@[expose] def lkExprMapFindLiveSpec : Spec [i64, i64, i64, i64] [i64] :=
  fun (rt, _pool, p, key, ()) m Q _ =>
    ∃ (M : Nat) (H : LkHeapMap) (keyOf : BitVec 64 → LkExpr) (kExpr : LkExpr)
      (regs : List RegionEntry) (live : AllocMap) (rm : LkRtMeta) (addrs : List (BitVec 64))
      (entries cap len : BitVec 64) (es : List LkExprMapEntryVal) (allocCap : Nat)
      (R : Mem 64 → Prop) (mR : Mem 64),
      LkMapHeapWf M live H addrs mR ∧ (MultiHeapInv rt regs live ⋆ Eq mR) m ∧
      (lkRtMetaMem rt rm ⋆ lkHeapObjsMem H addrs ⋆
       lkExprMapHdrMem p entries cap len ⋆ lkExprMapBufFoot entries cap es allocCap ⋆ R) mR ∧
      LiveExprIn H key kExpr ∧
      (cap ≠ 0#64 → entries ≠ 0#64 → es.length = cap.toNat ∧ cap.toNat < 2 ^ 59 ∧
        ∀ e ∈ es, e.state ≠ 0#32 → e.keyHash = lkDataHash kExpr.data →
          LiveExprIn H e.key (keyOf e.key)) ∧
      ∀ (ret : BitVec 64) (regs' : List RegionEntry) (m' : Mem 64),
        SameRegionsGeom regs regs' → (MultiHeapInv rt regs' live ⋆ Eq mR) m' →
        (ret = 0#64 ∨ ret = 2#64 ∨
          ∃ ent ∈ es, ent.state ≠ 0#32 ∧ ent.keyHash = lkDataHash kExpr.data ∧
            (keyOf ent.key).eqv kExpr = true ∧ ent.val = ret) → Q (ret, ()) m'

theorem lk_expr_map_find_live_wp (Γ : Env)
    (hExprHash : Γ.Has "lk_expr_hash" lkExprHashSpec)
    (hHashU64 : Γ.Has "lk_hash_u64" Runtime.ProofsContainers.lkHashU64Spec)
    (hEqv : Γ.Has "lk_expr_eqv" lkExprEqvExtSpec) :
    ∀ xs m Q X, lkExprMapFindLiveSpec xs m Q X → Func.wp Γ lk_expr_map_find.body xs m Q X := by
  rintro ⟨rt, pool, p, key, ⟨⟩⟩ m0 Q X
    ⟨M, H, keyOf, kExpr, regs, live, rm, addrs, entries, cap, len, es, allocCap, R, mR,
      hwf, hm0, hmR, hKeyLive, hSlots, hQ⟩
  dsimp only [Func.wp, lk_expr_map_find, lk_expr_map_find_body]
  have hmUnp : (MultiHeapInv rt regs live ⋆ lkRtMetaMem rt rm ⋆ lkHeapObjsMem H addrs ⋆
      lkExprMapHdrMem p entries cap len ⋆ lkExprMapBufFoot entries cap es allocCap ⋆ R) m0 := by
    have h := sep_eq_unpack hmR hm0; fperm h
  have hmHdr : (cell64 p entries ⋆ cell64 (p + 8#64) cap ⋆ cell64 (p + 16#64) len ⋆
      (lkExprMapBufFoot entries cap es allocCap ⋆ R ⋆ MultiHeapInv rt regs live ⋆
       lkRtMetaMem rt rm ⋆ lkHeapObjsMem H addrs)) m0 := by
    unfold lkExprMapHdrMem at hmUnp; fperm hmUnp
  by_cases hcap0 : cap = 0#64
  · subst hcap0; sym => fsteps; tactic =>
      exact hQ 0#64 regs m0 (SameRegionsGeom.refl regs) hm0 (Or.inl rfl)
  by_cases hent0 : entries = 0#64
  · subst hent0; sym => fsteps; tactic =>
      exact hQ 0#64 regs m0 (SameRegionsGeom.refl regs) hm0 (Or.inl rfl)
  obtain ⟨hesLen, hcapLt, hSlotKeys⟩ := hSlots hcap0 hent0
  let kh := lkDataHash kExpr.data
  have hInv0 : LkLiveHeapInv rt H m0 :=
    lkMapHeapWf_to_liveHeapInv hwf (by fperm hmUnp)
  sym => fsteps_nogrp; ftactic =>
  apply wp_call_of_spec; refine hExprHash _ _ _ _ ?_; dsimp only [vals, Arg.val]
  refine liveExprIn_to_exprHash hInv0 hKeyLive ?_
  sym => fsteps_nogrp; ftactic =>
  apply wp_call_of_spec; refine hHashU64 _ _ _ _ ?_
  dsimp only [Runtime.ProofsContainers.lkHashU64Spec, vals, Arg.val]
  clear hmHdr hmUnp hInv0; sym => fsteps_nogrp; ftactic =>
  refine wp_while_record_mem (ts := [i64, i64]) (α := BitVec 64 × BitVec 64 × List RegionEntry)
    (fun s => (s.1, s.2.1, ())) (fun s => cap.toNat - s.2.1.toNat)
    (fun s m1 => s.2.1.toNat ≤ cap.toNat ∧ s.1.toNat < cap.toNat ∧
      SameRegionsGeom regs s.2.2 ∧ (MultiHeapInv rt s.2.2 live ⋆ Eq mR) m1)
    (fun _ hL => hL (Runtime.ProofsContainers.lkHashU64 (kh.setWidth 64) &&& (cap - 1#64),
      0#64, regs) m0
      ⟨Nat.zero_le _, bv64_and_sub1_lt _ _ hcap0, SameRegionsGeom.refl regs, hm0⟩) ?_
  rintro L ⟨idx, step, regsC⟩ m1 ⟨hsle, hilt, hgeomC, hm1⟩ ih
  dsimp only [Blocks.get] at hsle hilt hgeomC hm1 ⊢
  by_cases hslt : step.toNat < cap.toNat
  · have hult : step.ult cap = true := by simp [BitVec.ult, hslt]
    have hidxB : idx.toNat < es.length := by omega
    have hstep1 := bv64_add1_toNat (a := step) (by omega)
    let ent := es[idx.toNat]'hidxB
    have hm1Buf : (lkExprMapEntriesMem entries es ⋆
        (lkExprMapHdrMem p entries cap len ⋆
         region (entries + BitVec.ofNat 64 (cap.toNat * 24)) (allocCap - cap.toNat * 24) ⋆
         R ⋆ MultiHeapInv rt regsC live ⋆ lkRtMetaMem rt rm ⋆ lkHeapObjsMem H addrs)) m1 := by
      have h1 := sep_eq_unpack hmR hm1
      unfold lkExprMapBufFoot at h1; rw [ite_eq_right hent0] at h1; fperm h1
    obtain ⟨R', hslot, _⟩ := lkExprMapEntriesMem_focus_frame (m := m1) hidxB hm1Buf
    rw [bv64_mul24_eq idx (by omega)] at hslot; unfold LkExprMapEntryVal.atPtr at hslot
    by_cases hst0 : ent.state = 0#32
    · clear ih hm1Buf; sym => fsteps; tactic => exact hQ 0#64 regsC m1 hgeomC hm1 (Or.inl rfl)
    · have hnext : ∀ (regsN : List RegionEntry) (mN : Mem 64), SameRegionsGeom regs regsN →
          (MultiHeapInv rt regsN live ⋆ Eq mR) mN →
          L (((idx + 1#64) &&& (cap - 1#64)), step + 1#64, ()) mN := fun regsN mN hgN hmN =>
        ih (((idx + 1#64) &&& (cap - 1#64)), step + 1#64, regsN) mN (by dsimp only; omega)
          ⟨by dsimp only; omega, bv64_and_sub1_lt _ _ hcap0, hgN, hmN⟩
      clear ih hm1Buf; sym => fsteps_nogrp; ftactic =>
      refine wp_join_group
        (fun _ mN => ∃ regsN, SameRegionsGeom regs regsN ∧ (MultiHeapInv rt regsN live ⋆ Eq mR) mN)
        (fun _ _ mN ⟨regsN, hgN, hmN⟩ => by
          dsimp only [Blocks.get]; have hS := hnext regsN mN hgN hmN
          sym => fsteps; tactic => exact hS)
        (fun JN hJN => ?_)
      by_cases hkh : ent.keyHash = kh
      · have hEntLive := hSlotKeys ent (List.getElem_mem hidxB) hst0 hkh
        by_cases hkeq : ent.key = key
        · have heqvT : (keyOf ent.key).eqv kExpr = true := by
            have hkEq : keyOf ent.key = kExpr :=
              liveExprIn_func (lkMapHeapWf_lkHeapWf hwf) (hkeq ▸ hEntLive) hKeyLive
            rw [hkEq]; exact lkExpr_eqWith_refl false kExpr
          sym => fsteps; tactic =>
            exact hQ ent.val regsC m1 hgeomC hm1
              (Or.inr (Or.inr ⟨ent, List.getElem_mem hidxB, hst0, hkh, heqvT, rfl⟩))
        · sym => fsteps_nogrp; ftactic =>
          apply wp_call_of_spec; refine hEqv _ _ _ _ (Or.inl ?_); dsimp only [vals, Arg.val]
          refine lkMapHeapWf_to_exprEqv hwf hm1 (by fperm hmR) hEntLive hKeyLive
            fun res regs2 m2 hgeom2 hm2 hres => ?_
          have hgeom02 := SameRegionsGeom.trans hgeomC hgeom2
          rcases hres with rfl | rfl
          · by_cases heqv : (keyOf ent.key).eqv kExpr = true
            · rw [ite_eq_left heqv]
              have hm2Buf : (lkExprMapEntriesMem entries es ⋆
                  (lkExprMapHdrMem p entries cap len ⋆
                   region (entries + BitVec.ofNat 64 (cap.toNat * 24)) (allocCap - cap.toNat * 24) ⋆
                   R ⋆ MultiHeapInv rt regs2 live ⋆ lkRtMetaMem rt rm ⋆
                   lkHeapObjsMem H addrs)) m2 := by
                have h1 := sep_eq_unpack hmR hm2
                unfold lkExprMapBufFoot at h1; rw [ite_eq_right hent0] at h1; fperm h1
              obtain ⟨R2, hslot2, _⟩ := lkExprMapEntriesMem_focus_frame (m := m2) hidxB hm2Buf
              rw [bv64_mul24_eq idx (by omega)] at hslot2; unfold LkExprMapEntryVal.atPtr at hslot2
              clear hslot hm2Buf; sym => fsteps; tactic =>
                exact hQ ent.val regs2 m2 hgeom02 hm2
                  (Or.inr (Or.inr ⟨ent, List.getElem_mem hidxB, hst0, hkh, heqv, rfl⟩))
            · rw [ite_eq_right heqv]; sym => fsteps; tactic => exact ⟨regs2, hgeom02, hm2⟩
          · sym => fsteps; tactic => exact hQ 2#64 regs2 m2 hgeom02 hm2 (Or.inr (Or.inl rfl))
      · sym => fsteps; tactic => exact ⟨regsC, hgeomC, hm1⟩
  · have hult : step.ult cap = false := by simp [BitVec.ult, hslt]
    clear ih; sym => fsteps; tactic => exact hQ 0#64 regsC m1 hgeomC hm1 (Or.inl rfl)

/-- Relational post-rehash contract for `lk_expr_map_insert`, keeping immutable heap objects
`mObjs` (`LkMapHeapWf M live H addrs mObjs`) separated from the mutable cache buffer frame so
`LkNoNonMissingSyntaxMData (LiveNatIn H) mObjs` is preserved unchanged across rehashes! -/
@[expose] def lkExprMapInsertAfterLiveSpec (SDec : Spec [i64, i64] [i32])
    (rt _pool p key val : BitVec 64) (m : Mem 64) (Q : Post [i32]) : Prop :=
  ∃ (M : Nat) (H : LkHeapMap) (keyOf : BitVec 64 → LkExpr) (kExpr : LkExpr)
    (regs : List RegionEntry) (live : AllocMap) (rm : LkRtMeta) (addrs : List (BitVec 64))
    (entries cap len : BitVec 64) (es : List LkExprMapEntryVal) (allocCap : Nat)
    (R : Mem 64 → Prop) (mObjs mR : Mem 64),
    LkMapHeapWf M live H addrs mObjs ∧ cap ≠ 0#64 ∧ entries ≠ 0#64 ∧ es.length = cap.toNat ∧
    cap.toNat < 2 ^ 59 ∧ (MultiHeapInv rt regs live ⋆ Eq mR) m ∧
    lkHeapObjsMem H addrs mObjs ∧
    (Eq mObjs ⋆ lkRtMetaMem rt rm ⋆
     lkExprMapHdrMem p entries cap len ⋆ lkExprMapBufFoot entries cap es allocCap ⋆ R) mR ∧
    LiveExprIn H key kExpr ∧
    (∀ e ∈ es, e.state ≠ 0#32 → e.keyHash = lkDataHash kExpr.data →
      LiveExprIn H e.key (keyOf e.key)) ∧
    (∀ regs' m', SameRegionsGeom regs regs' → (MultiHeapInv rt regs' live ⋆ Eq mR) m' →
      Q (2#32, ()) m') ∧
    (∀ (dst : Nat) (hdst : dst < es.length) regs' m2,
      (es[dst]'hdst).state = 0#32 → SameRegionsGeom regs regs' →
      (MultiHeapInv rt regs' live ⋆ Eq mR) m2 →
      lkCps lkIncSpec (key, ()) (fun () m3 =>
        ∃ R3 : Mem 64 → Prop,
          (lkExprMapHdrMem p entries cap len ⋆ lkExprMapBufFoot entries cap es allocCap ⋆ R3) m3 ∧
          lkCps lkIncSpec (val, ()) (fun () m4 =>
            ∃ R4 : Mem 64 → Prop,
              (lkExprMapHdrMem p entries cap len ⋆
               lkExprMapBufFoot entries cap es allocCap ⋆ R4) m4 ∧
              ∀ m5, (lkExprMapHdrMem p entries cap (len + 1#64) ⋆
                lkExprMapBufFoot entries cap
                  (es.set dst ⟨key, val, lkDataHash kExpr.data, 1#32⟩) allocCap ⋆ R4) m5 →
                Q (1#32, ()) m5) m3) m2) ∧
    (∀ (dst : Nat) (hdst : dst < es.length) regs' m2,
      (es[dst]'hdst).state ≠ 0#32 → (es[dst]'hdst).keyHash = lkDataHash kExpr.data →
      (keyOf (es[dst]'hdst).key).eqv kExpr = true → SameRegionsGeom regs regs' →
      (MultiHeapInv rt regs' live ⋆ Eq mR) m2 →
      lkCps lkIncSpec (val, ()) (fun () m3 =>
        ∃ R3 : Mem 64 → Prop,
          (lkExprMapHdrMem p entries cap len ⋆ lkExprMapBufFoot entries cap es allocCap ⋆ R3) m3 ∧
          ∀ m4, (lkExprMapHdrMem p entries cap len ⋆
            lkExprMapBufFoot entries cap
              (es.set dst { es[dst]'hdst with val := val }) allocCap ⋆ R3) m4 →
            lkCps SDec (rt, (es[dst]'hdst).val, ()) (fun _ m5 => Q (0#32, ()) m5) m4) m2)

/-- Relational tracked-heap WP spec for `lk_expr_map_insert(rt, pool, m, key, val)`. -/
@[expose] def lkExprMapInsertLiveSpec (SDec : Spec [i64, i64] [i32]) :
    Spec [i64, i64, i64, i64, i64] [i32] :=
  fun (rt, pool, p, key, val, ()) m Q _ =>
    ∃ (entries cap len : BitVec 64) (R0 : Mem 64 → Prop),
      (lkExprMapHdrMem p entries cap len ⋆ R0) m ∧
      if cap = 0#64 then
        lkCps lkExprMapRehashSpec (rt, p, 16#64, ()) (fun (ok, ()) m1 =>
          if ok = 0#64 then Q (2#32, ()) m1
          else lkExprMapInsertAfterLiveSpec SDec rt pool p key val m1 Q) m
      else if cap.ult ((len + 1#64) * 2#64) = true then
        lkCps lkExprMapRehashSpec (rt, p, cap <<< (1#64 : BitVec 64), ()) (fun (ok, ()) m1 =>
          if ok = 0#64 then Q (2#32, ()) m1
          else lkExprMapInsertAfterLiveSpec SDec rt pool p key val m1 Q) m
      else lkExprMapInsertAfterLiveSpec SDec rt pool p key val m Q

theorem lk_expr_map_insert_live_wp (Γ : Env)
    (SDec : Spec [i64, i64] [i32]) (hDecM : SpecMono SDec)
    (hRehash : Γ.Has "lk_expr_map_rehash" lkExprMapRehashSpec)
    (hExprHash : Γ.Has "lk_expr_hash" lkExprHashSpec)
    (hHashU64 : Γ.Has "lk_hash_u64" Runtime.ProofsContainers.lkHashU64Spec)
    (hEqv : Γ.Has "lk_expr_eqv" lkExprEqvExtSpec)
    (hInc : Γ.Has "lk_inc" lkIncSpec) (hDec : Γ.Has "lk_dec" SDec) :
    ∀ xs m Q X, lkExprMapInsertLiveSpec SDec xs m Q X →
      Func.wp Γ lk_expr_map_insert.body xs m Q X := by
  rintro ⟨rt, pool, p, key, val, ⟨⟩⟩ m0 Q X ⟨entries0, cap0, len0, R0, hm0, hbr0⟩
  dsimp only [Func.wp, lk_expr_map_insert, lk_expr_map_insert_body]
  have hm0Hdr : (cell64 p entries0 ⋆ cell64 (p + 8#64) cap0 ⋆ cell64 (p + 16#64) len0 ⋆ R0) m0 := by
    unfold lkExprMapHdrMem at hm0; fperm hm0
  sym => fsteps_nogrp; ftactic =>
  refine wp_join_state1 (t := i64) (α := BitVec 64) (fun c => c)
    (fun capJ m1 => (∃ Rcap : Mem 64 → Prop, (cell64 (p + 8#64) capJ ⋆ Rcap) m1) ∧
      lkExprMapInsertAfterLiveSpec SDec rt pool p key val m1 Q)
    (fun _ capJ m1 ⟨⟨Rcap, hcapCell⟩, hAfter⟩ => ?_) (fun Jmain hJmain => ?_)
  · rcases hAfter with ⟨M, H, keyOf, kExpr, regs, live, rm, addrs, entries, cap, len, es, allocCap,
      R, mObjs, mR, hwf, hcap0, hent0, hesLen, hcapLt, hm1, hmObjs, hmR, hKeyLive, hSlotKeys, hOom,
      hInsEmpty, hInsUpd⟩
    have hmRFull : (lkRtMetaMem rt rm ⋆ lkHeapObjsMem H addrs ⋆
        lkExprMapHdrMem p entries cap len ⋆ lkExprMapBufFoot entries cap es allocCap ⋆ R) mR := by
      have h := sep_mono (P' := lkHeapObjsMem H addrs) (fun _ hx => by subst hx; exact hmObjs)
        (by fperm hmR : (Eq mObjs ⋆ _) mR)
      fperm h
    have hmUnp : (MultiHeapInv rt regs live ⋆ lkRtMetaMem rt rm ⋆ lkHeapObjsMem H addrs ⋆
        lkExprMapHdrMem p entries cap len ⋆ lkExprMapBufFoot entries cap es allocCap ⋆ R) m1 := by
      have h := sep_eq_unpack hmRFull hm1; fperm h
    have hm1Hdr : (cell64 p entries ⋆ cell64 (p + 8#64) cap ⋆ cell64 (p + 16#64) len ⋆
        (lkExprMapBufFoot entries cap es allocCap ⋆ R ⋆ MultiHeapInv rt regs live ⋆
         lkRtMetaMem rt rm ⋆ lkHeapObjsMem H addrs)) m1 := by
      unfold lkExprMapHdrMem at hmUnp; fperm hmUnp
    have hcapEq : capJ = cap := cell64_eq_of_mem hcapCell (by fperm hm1Hdr); subst capJ
    let kh := lkDataHash kExpr.data
    have hInv1 : LkLiveHeapInv rt H m1 :=
      lkMapHeapWf_to_liveHeapInv hwf (by fperm hmUnp)
    clear hm0 hm0Hdr hbr0 hcapCell hmUnp; sym => fsteps_nogrp; ftactic =>
    apply wp_call_of_spec; refine hExprHash _ _ _ _ ?_; dsimp only [vals, Arg.val]
    refine liveExprIn_to_exprHash hInv1 hKeyLive ?_; sym => fsteps_nogrp; ftactic =>
    apply wp_call_of_spec; refine hHashU64 _ _ _ _ ?_
    dsimp only [Runtime.ProofsContainers.lkHashU64Spec, vals, Arg.val]
    clear hm1Hdr hInv1; sym => fsteps_nogrp; ftactic =>
    refine wp_while_record_mem (ts := [i64, i64]) (α := BitVec 64 × BitVec 64 × List RegionEntry)
      (fun s => (s.1, s.2.1, ())) (fun s => cap.toNat - s.2.1.toNat)
      (fun s m2 => s.2.1.toNat ≤ cap.toNat ∧ s.1.toNat < cap.toNat ∧
        SameRegionsGeom regs s.2.2 ∧ (MultiHeapInv rt s.2.2 live ⋆ Eq mR) m2)
      (fun _ hL => hL (Runtime.ProofsContainers.lkHashU64 (kh.setWidth 64) &&& (cap - 1#64),
        0#64, regs) m1
        ⟨Nat.zero_le _, bv64_and_sub1_lt _ _ hcap0, SameRegionsGeom.refl regs, hm1⟩) ?_
    rintro L ⟨idx, step, regsC⟩ m2 ⟨hsle, hilt, hgeomC, hm2⟩ ih
    dsimp only [Blocks.get] at hsle hilt hgeomC hm2 ⊢
    by_cases hslt : step.toNat < cap.toNat
    · have hult : step.ult cap = true := by simp [BitVec.ult, hslt]
      have hidxB : idx.toNat < es.length := by omega
      have hstep1 := bv64_add1_toNat (a := step) (by omega)
      let ent := es[idx.toNat]'hidxB
      let tailR := region (entries + BitVec.ofNat 64 (cap.toNat * 24)) (allocCap - cap.toNat * 24)
      have hm2Buf : (lkExprMapEntriesMem entries es ⋆
          (lkExprMapHdrMem p entries cap len ⋆ tailR ⋆ R ⋆ MultiHeapInv rt regsC live ⋆
           lkRtMetaMem rt rm ⋆ lkHeapObjsMem H addrs)) m2 := by
        have h1 := sep_eq_unpack hmRFull hm2
        unfold lkExprMapBufFoot at h1; rw [ite_eq_right hent0] at h1; dsimp only [tailR]; fperm h1
      obtain ⟨R', hslot, _⟩ := lkExprMapEntriesMem_focus_frame (m := m2) hidxB hm2Buf
      rw [bv64_mul24_eq idx (by omega)] at hslot; unfold LkExprMapEntryVal.atPtr at hslot
      by_cases hst0 : ent.state = 0#32
      · clear ih hm2Buf
        sym => fsteps_nogrp; ftactic =>
        clear hslot
        refine wp_call_m hInc lkIncSpec_mono (hInsEmpty idx.toNat hidxB regsC m2 hst0 hgeomC hm2)
          fun () m3 ⟨R3, hm3, hIncVal⟩ => ?_
        refine wp_call_m hInc lkIncSpec_mono hIncVal fun () m4 ⟨R4, hm4, hFin⟩ => ?_
        have hm4Buf : (lkExprMapEntriesMem entries es ⋆
            (cell64 p entries ⋆ cell64 (p + 8#64) cap ⋆ cell64 (p + 16#64) len ⋆
             tailR ⋆ R4)) m4 := by
          unfold lkExprMapHdrMem lkExprMapBufFoot at hm4
          rw [ite_eq_right hent0] at hm4; dsimp only [tailR]; fperm hm4
        obtain ⟨R4', hslot4, hClose4⟩ := lkExprMapEntriesMem_focus_frame (m := m4) hidxB hm4Buf
        rw [bv64_mul24_eq idx (by omega)] at hslot4 hClose4
        unfold LkExprMapEntryVal.atPtr at hslot4
        clear hm4 hm4Buf hm3; sym => fsteps; tactic =>
          rename_i hm5
          have hm5' := hClose4 (cell64 p entries ⋆ cell64 (p + 8#64) cap ⋆
            cell64 (p + 16#64) (len + 1#64) ⋆ tailR ⋆ R4) ⟨key, val, kh, 1#32⟩ _
            (by unfold LkExprMapEntryVal.atPtr; fperm hm5)
          apply hFin; unfold lkExprMapHdrMem lkExprMapBufFoot; rw [ite_eq_right hent0]
          dsimp only [tailR] at hm5'; fperm hm5'
      · have hnext : ∀ (regsN : List RegionEntry) (mN : Mem 64), SameRegionsGeom regs regsN →
            (MultiHeapInv rt regsN live ⋆ Eq mR) mN →
            L (((idx + 1#64) &&& (cap - 1#64)), step + 1#64, ()) mN := fun regsN mN hgN hmN =>
          ih (((idx + 1#64) &&& (cap - 1#64)), step + 1#64, regsN) mN (by dsimp only; omega)
            ⟨by dsimp only; omega, bv64_and_sub1_lt _ _ hcap0, hgN, hmN⟩
        clear ih hm2Buf; sym => fsteps_nogrp; ftactic =>
        refine wp_join_group
          (fun _ mN => ∃ regsN, SameRegionsGeom regs regsN ∧
            (MultiHeapInv rt regsN live ⋆ Eq mR) mN)
          (fun _ _ mN ⟨regsN, hgN, hmN⟩ => by
            dsimp only [Blocks.get]; have hS := hnext regsN mN hgN hmN
            sym => fsteps; tactic => exact hS)
          (fun JN hJN => ?_)
        by_cases hkh : ent.keyHash = kh
        · have hEntLive := hSlotKeys ent (List.getElem_mem hidxB) hst0 hkh
          sym => fsteps_nogrp; ftactic =>
          refine wp_join_state1 (t := i32) (α := BitVec 32 × List RegionEntry) (fun s => s.1)
            (fun s mM => SameRegionsGeom regs s.2 ∧ (MultiHeapInv rt s.2 live ⋆ Eq mR) mM ∧
              (s.1 ≠ 0#32 → (keyOf ent.key).eqv kExpr = true))
            (fun _ ⟨matched, regsM⟩ mM ⟨hgeomM, hmM, hmatch⟩ => ?_) (fun Jm hJm => ?_)
          · by_cases hm0' : matched = 0#32
            · subst hm0'; sym => fsteps; tactic => exact ⟨regsM, hgeomM, hmM⟩
            · clear hslot; sym => fsteps_nogrp; ftactic =>
              refine wp_call_m hInc lkIncSpec_mono
                (hInsUpd idx.toNat hidxB regsM mM hst0 hkh (hmatch hm0') hgeomM hmM)
                fun () m3 ⟨R3, hm3, hDecCont⟩ => ?_
              have hm3Buf : (lkExprMapEntriesMem entries es ⋆
                  (lkExprMapHdrMem p entries cap len ⋆ tailR ⋆ R3)) m3 := by
                unfold lkExprMapBufFoot at hm3
                rw [ite_eq_right hent0] at hm3; dsimp only [tailR]; fperm hm3
              obtain ⟨R3', hslot3, hClose3⟩ :=
                lkExprMapEntriesMem_focus_frame (m := m3) hidxB hm3Buf
              rw [bv64_mul24_eq idx (by omega)] at hslot3 hClose3
              unfold LkExprMapEntryVal.atPtr at hslot3; clear hm3 hm3Buf
              sym => fsteps_nogrp; ftactic =>
              rename_i m4 hm4
              have hm4' := hClose3 (lkExprMapHdrMem p entries cap len ⋆ tailR ⋆ R3)
                { ent with val := val } m4 (by unfold LkExprMapEntryVal.atPtr; fperm hm4)
              have hm4Fin : (lkExprMapHdrMem p entries cap len ⋆
                  lkExprMapBufFoot entries cap (es.set idx.toNat { ent with val := val })
                    allocCap ⋆ R3) m4 := by
                unfold lkExprMapBufFoot; rw [ite_eq_right hent0]
                dsimp only [tailR] at hm4'; fperm hm4'
              exact wp_call_m hDec hDecM (hDecCont m4 hm4Fin) fun _ _ hQ5 => by
                sym => fsteps; tactic => exact hQ5
          · by_cases hkeq : ent.key = key
            · have heqvT : (keyOf ent.key).eqv kExpr = true := by
                have hkEq : keyOf ent.key = kExpr :=
                  liveExprIn_func (lkMapHeapWf_lkHeapWf hwf) (hkeq ▸ hEntLive) hKeyLive
                rw [hkEq]; exact lkExpr_eqWith_refl false kExpr
              sym => fsteps; tactic => exact hJm (1#32, regsC) m2 ⟨hgeomC, hm2, fun _ => heqvT⟩
            · sym => fsteps_nogrp; ftactic =>
              apply wp_call_of_spec; refine hEqv _ _ _ _ (Or.inr ?_); dsimp only [vals, Arg.val]
              obtain ⟨mO, mTail, huRT, hdRT, hmOEq, _⟩ := sep_iff.mp (by fperm hmR :
                (Eq mObjs ⋆ (lkRtMetaMem rt rm ⋆ lkExprMapHdrMem p entries cap len ⋆
                  lkExprMapBufFoot entries cap es allocCap ⋆ R)) mR)
              subst hmOEq
              have hm2Split : (MultiHeapInv rt regsC live ⋆ Eq mObjs ⋆ Eq mTail) m2 := by
                have h := sep_mono_r (Q' := Eq mObjs ⋆ Eq mTail)
                  (fun _ hx => by subst hx; exact sep_iff.mpr ⟨mObjs, mTail, huRT, hdRT, rfl, rfl⟩)
                  hm2
                fperm h
              have hwfH := lkMapHeapWf_lkHeapWf hwf
              have hwfO : ∀ q o, H q = some o → o.pay.Wf o.hdr o.cap :=
                fun q o hq => (hwf.2.2.2.2 q o hq).2.2.2.2.2.1
              have hObjsEmp : (lkHeapObjsMem H addrs ⋆ emp) mObjs := by rw [sep_emp]; exact hmObjs
              have hNC := lkHeapObjsMem_to_natPairCompat hwf.1 hwf.2.1 hwfH hwfO hwf.2.2.1.1
                hObjsEmp
              refine ⟨LiveNatIn H, fun _ _ => False, keyOf ent.key, kExpr, regsC, live, mObjs,
                Eq mTail, hm2Split, hNC, lkIntPairCompat_false mObjs,
                lkLevelMemDet_of_nat_det hNC.2,
                lkExprMemDet_of_no_nonmissing_syntax hNC.2 hwf.2.2.2.1,
                lkHeapObjsMem_to_exprMemAt hwf.2.1 hwfO hObjsEmp hEntLive
                  (hwf.2.2.1.2.2 _ _ hEntLive).2,
                lkHeapObjsMem_to_exprMemAt hwf.2.1 hwfO hObjsEmp hKeyLive
                  (hwf.2.2.1.2.2 _ _ hKeyLive).2,
                fun res regs2 m3 hgeom2 hm3' hres => ?_⟩
              have hm3 : (MultiHeapInv rt regs2 live ⋆ Eq mR) m3 := by
                have h := sep_mono_r (Q' := Eq mR) (fun _ hx => by
                  obtain ⟨a, b, hua, _, ha, hb⟩ := sep_iff.mp hx
                  subst ha; subst hb; exact huRT.symm.trans hua) (by fperm hm3' :
                    (MultiHeapInv rt regs2 live ⋆ (Eq mObjs ⋆ Eq mTail)) m3)
                exact h
              have hgeom02 := SameRegionsGeom.trans hgeomC hgeom2
              rcases hres with rfl | rfl
              · have hne2 : (if (keyOf ent.key).eqv kExpr then 1#32 else 0#32) ≠ 2#32 := by
                  cases (keyOf ent.key).eqv kExpr <;> decide
                sym => fsteps; tactic =>
                  refine hJm (_, regs2) m3 ⟨hgeom02, hm3, fun hne => ?_⟩
                  cases hq : (keyOf ent.key).eqv kExpr
                  · rw [hq] at hne; exact absurd rfl hne
                  · rfl
              · sym => fsteps; tactic => exact hOom regs2 m3 hgeom02 hm3
        · sym => fsteps; tactic => exact ⟨regsC, hgeomC, hm2⟩
    · have hult : step.ult cap = false := by simp [BitVec.ult, hslt]
      clear ih; sym => fsteps; tactic => exact hOom regsC m2 hgeomC hm2
  · have hMkJ : ∀ m1, lkExprMapInsertAfterLiveSpec SDec rt pool p key val m1 Q →
        ∃ cap1, (∃ Rcap, (cell64 (p + 8#64) cap1 ⋆ Rcap) m1) ∧
          lkExprMapInsertAfterLiveSpec SDec rt pool p key val m1 Q := fun m1 hA => by
      rcases hA with ⟨M, H, keyOf, kExpr, regs, live, rm, addrs, entries, cap, len, es, allocCap,
        R, mObjs, mR, hwf, hcap0, hent0, hesLen, hcapLt, hm1, hmObjs, hmR, hKeyLive, hSlotKeys,
        hOom, hE, hU⟩
      have h1 := sep_eq_unpack hmR hm1; unfold lkExprMapHdrMem at h1
      exact ⟨cap, ⟨_, by fperm h1⟩, ⟨M, H, keyOf, kExpr, regs, live, rm, addrs, entries, cap, len,
        es, allocCap, R, mObjs, mR, hwf, hcap0, hent0, hesLen, hcapLt, hm1, hmObjs, hmR, hKeyLive,
        hSlotKeys, hOom, hE, hU⟩⟩
    by_cases hc0 : cap0 = 0#64
    · rw [ite_eq_left hc0] at hbr0; subst hc0; clear hm0Hdr hm0
      sym => fsteps_nogrp; ftactic =>
      apply wp_call_of_spec; apply hRehash; dsimp only [vals, Arg.val]
      refine lkExprMapRehashSpec_mono hbr0 (fun (ok, ()) m1 h1 => ?_); dsimp only at h1
      by_cases hok0 : ok = 0#64
      · rw [ite_eq_left hok0] at h1; subst hok0; sym => fsteps
      · rw [ite_eq_right hok0] at h1
        obtain ⟨cap1, ⟨Rcap, hcell⟩, hA⟩ := hMkJ m1 h1
        sym => fsteps; tactic => exact ⟨⟨Rcap, hcell⟩, hA⟩
    · rw [ite_eq_right hc0] at hbr0; sym => fsteps_nogrp; ftactic =>
      refine wp_join_state1 (t := i64) (α := BitVec 64) (fun c => c)
        (fun capJ m1 => (∃ Rcap : Mem 64 → Prop, (cell64 (p + 8#64) capJ ⋆ Rcap) m1) ∧
          lkExprMapInsertAfterLiveSpec SDec rt pool p key val m1 Q)
        (fun _ capJ m1 h => hJmain capJ m1 h) (fun Jsub hJsub => ?_)
      by_cases hgrow : cap0.ult ((len0 + 1#64) * 2#64) = true
      · rw [ite_eq_left hgrow] at hbr0
        sym => fsteps_nogrp; ftactic =>
        clear hm0Hdr hm0
        apply wp_call_of_spec; apply hRehash; dsimp only [vals, Arg.val]
        refine lkExprMapRehashSpec_mono hbr0 (fun (ok, ()) m1 h1 => ?_); dsimp only at h1
        by_cases hok0 : ok = 0#64
        · rw [ite_eq_left hok0] at h1; subst hok0; sym => fsteps
        · rw [ite_eq_right hok0] at h1
          obtain ⟨cap1, ⟨Rcap, hcell⟩, hA⟩ := hMkJ m1 h1
          sym => fsteps; tactic => exact ⟨⟨Rcap, hcell⟩, hA⟩
      · have hgrowF : cap0.ult ((len0 + 1#64) * 2#64) = false := Bool.eq_false_iff.mpr hgrow
        rw [ite_eq_right hgrow] at hbr0
        sym => fsteps; tactic =>
          exact ⟨⟨cell64 p entries0 ⋆ cell64 (p + 16#64) len0 ⋆ R0, by fperm hm0Hdr⟩, hbr0⟩

/-- Relational tracked-heap WP spec for `lk_expr_pset_contains_ordered(rt, pool, s, a, b)`. -/
@[expose] def lkExprPsetContainsOrderedLiveSpec : Spec [i64, i64, i64, i64, i64] [i32] :=
  fun (rt, _pool, s, a, b, ()) m Q _ =>
    ∃ (M : Nat) (H : LkHeapMap) (exprOf : BitVec 64 → LkExpr) (ea eb : LkExpr)
      (regs : List RegionEntry) (live : AllocMap) (rm : LkRtMeta) (addrs : List (BitVec 64))
      (entries cap len : BitVec 64) (es : List LkExprPairEntryVal) (allocCap : Nat)
      (R : Mem 64 → Prop) (mR : Mem 64),
      LkMapHeapWf M live H addrs mR ∧ (MultiHeapInv rt regs live ⋆ Eq mR) m ∧
      (lkRtMetaMem rt rm ⋆ lkHeapObjsMem H addrs ⋆
       lkExprPsetHdrMem s entries cap len ⋆ lkExprPsetBufFoot entries cap es allocCap ⋆ R) mR ∧
      LiveExprIn H a ea ∧ LiveExprIn H b eb ∧
      (cap ≠ 0#64 → entries ≠ 0#64 → es.length = cap.toNat ∧ cap.toNat < 2 ^ 58 ∧
        ∀ e ∈ es, e.state ≠ 0#64 → e.ha = lkDataHash ea.data → e.hb = lkDataHash eb.data →
          LiveExprIn H e.a (exprOf e.a) ∧ LiveExprIn H e.b (exprOf e.b)) ∧
      ∀ (res : BitVec 32) (regs' : List RegionEntry) (m' : Mem 64),
        SameRegionsGeom regs regs' → (MultiHeapInv rt regs' live ⋆ Eq mR) m' →
        (res = 0#32 ∨ res = 2#32 ∨
          (res = 1#32 ∧ ∃ ent ∈ es, ent.state ≠ 0#64 ∧
            (exprOf ent.a).eqv ea = true ∧ (exprOf ent.b).eqv eb = true)) → Q (res, ()) m'

theorem lk_expr_pset_contains_ordered_live_wp (Γ : Env)
    (hExprHash : Γ.Has "lk_expr_hash" lkExprHashSpec)
    (hPair : Γ.Has "lk_hash_pair" lkHashPairSpec)
    (hEqv : Γ.Has "lk_expr_eqv" lkExprEqvExtSpec) :
    ∀ xs m Q X, lkExprPsetContainsOrderedLiveSpec xs m Q X →
      Func.wp Γ lk_expr_pset_contains_ordered.body xs m Q X := by
  rintro ⟨rt, pool, s, a, b, ⟨⟩⟩ m0 Q X
    ⟨M, H, exprOf, ea, eb, regs, live, rm, addrs, entries, cap, len, es, allocCap, R, mR,
      hwf, hm0, hmR, haLive, hbLive, hSlots, hQ⟩
  dsimp only [Func.wp, lk_expr_pset_contains_ordered, lk_expr_pset_contains_ordered_body]
  have hmUnp : (MultiHeapInv rt regs live ⋆ lkRtMetaMem rt rm ⋆ lkHeapObjsMem H addrs ⋆
      lkExprPsetHdrMem s entries cap len ⋆ lkExprPsetBufFoot entries cap es allocCap ⋆ R) m0 := by
    have h := sep_eq_unpack hmR hm0; fperm h
  have hmHdr : (cell64 s entries ⋆ cell64 (s + 8#64) cap ⋆ cell64 (s + 16#64) len ⋆
      (lkExprPsetBufFoot entries cap es allocCap ⋆ R ⋆ MultiHeapInv rt regs live ⋆
       lkRtMetaMem rt rm ⋆ lkHeapObjsMem H addrs)) m0 := by
    unfold lkExprPsetHdrMem at hmUnp; fperm hmUnp
  by_cases hcap0 : cap = 0#64
  · subst hcap0; sym => fsteps; tactic =>
      exact hQ 0#32 regs m0 (SameRegionsGeom.refl regs) hm0 (Or.inl rfl)
  by_cases hent0 : entries = 0#64
  · subst hent0; sym => fsteps; tactic =>
      exact hQ 0#32 regs m0 (SameRegionsGeom.refl regs) hm0 (Or.inl rfl)
  obtain ⟨hesLen, hcapLt, hSlotPairs⟩ := hSlots hcap0 hent0
  let ha := lkDataHash ea.data; let hb := lkDataHash eb.data
  have hInv0 : LkLiveHeapInv rt H m0 :=
    lkMapHeapWf_to_liveHeapInv hwf (by fperm hmUnp)
  sym => fsteps_nogrp; ftactic =>
  apply wp_call_of_spec; refine hExprHash _ _ _ _ ?_; dsimp only [vals, Arg.val]
  refine liveExprIn_to_exprHash hInv0 haLive ?_
  apply wp_call_of_spec; refine hExprHash _ _ _ _ ?_; dsimp only [vals, Arg.val]
  refine liveExprIn_to_exprHash hInv0 hbLive ?_; sym => fsteps_nogrp; ftactic =>
  apply wp_call_of_spec; refine hPair _ _ _ _ ?_; dsimp only [lkHashPairSpec, vals, Arg.val]
  clear hmHdr hmUnp hInv0; sym => fsteps_nogrp; ftactic =>
  refine wp_while_record_mem (ts := [i64, i64]) (α := BitVec 64 × BitVec 64 × List RegionEntry)
    (fun st => (st.1, st.2.1, ())) (fun st => cap.toNat - st.2.1.toNat)
    (fun st m1 => st.2.1.toNat ≤ cap.toNat ∧ st.1.toNat < cap.toNat ∧
      SameRegionsGeom regs st.2.2 ∧ (MultiHeapInv rt st.2.2 live ⋆ Eq mR) m1)
    (fun _ hL => hL (lkHashPair (ha.setWidth 64) (hb.setWidth 64) &&& (cap - 1#64), 0#64, regs) m0
      ⟨Nat.zero_le _, bv64_and_sub1_lt _ _ hcap0, SameRegionsGeom.refl regs, hm0⟩) ?_
  rintro L ⟨idx, step, regsC⟩ m1 ⟨hsle, hilt, hgeomC, hm1⟩ ih
  dsimp only [Blocks.get] at hsle hilt hgeomC hm1 ⊢
  by_cases hslt : step.toNat < cap.toNat
  · have hult : step.ult cap = true := by simp [BitVec.ult, hslt]
    have hidxB : idx.toNat < es.length := by omega
    have hstep1 := bv64_add1_toNat (a := step) (by omega)
    let ent := es[idx.toNat]'hidxB
    let tailR := region (entries + BitVec.ofNat 64 (cap.toNat * 32)) (allocCap - cap.toNat * 32)
    have hm1Buf : (lkExprPsetEntriesMem entries es ⋆
        (lkExprPsetHdrMem s entries cap len ⋆ tailR ⋆ R ⋆ MultiHeapInv rt regsC live ⋆
         lkRtMetaMem rt rm ⋆ lkHeapObjsMem H addrs)) m1 := by
      have h1 := sep_eq_unpack hmR hm1
      unfold lkExprPsetBufFoot at h1; rw [ite_eq_right hent0] at h1; dsimp only [tailR]; fperm h1
    obtain ⟨R', hslot, _⟩ := lkExprPsetEntriesMem_focus_frame (m := m1) hidxB hm1Buf
    rw [Core.ProofsCoreAlgExprMap.bv64_mul32_eq idx (by omega)] at hslot
    unfold LkExprPairEntryVal.atPtr at hslot
    by_cases hst0 : ent.state = 0#64
    · clear ih hm1Buf; sym => fsteps; tactic => exact hQ 0#32 regsC m1 hgeomC hm1 (Or.inl rfl)
    · have hnext : ∀ (regsN : List RegionEntry) (mN : Mem 64), SameRegionsGeom regs regsN →
          (MultiHeapInv rt regsN live ⋆ Eq mR) mN →
          L (((idx + 1#64) &&& (cap - 1#64)), step + 1#64, ()) mN := fun regsN mN hgN hmN =>
        ih (((idx + 1#64) &&& (cap - 1#64)), step + 1#64, regsN) mN (by dsimp only; omega)
          ⟨by dsimp only; omega, bv64_and_sub1_lt _ _ hcap0, hgN, hmN⟩
      clear ih hm1Buf; sym => fsteps_nogrp; ftactic =>
      refine wp_join_group
        (fun _ mN => ∃ regsN, SameRegionsGeom regs regsN ∧ (MultiHeapInv rt regsN live ⋆ Eq mR) mN)
        (fun _ _ mN ⟨regsN, hgN, hmN⟩ => by
          dsimp only [Blocks.get]; have hS := hnext regsN mN hgN hmN
          sym => fsteps; tactic => exact hS)
        (fun JN hJN => ?_)
      by_cases hha : ent.ha = ha
      · by_cases hhb : ent.hb = hb
        · obtain ⟨hEntA, hEntB⟩ := hSlotPairs ent (List.getElem_mem hidxB) hst0 hha hhb
          sym => fsteps_nogrp; ftactic =>
          refine wp_join_state1 (t := i32) (α := BitVec 32 × List RegionEntry) (fun p => p.1)
            (fun p mA => SameRegionsGeom regs p.2 ∧ (MultiHeapInv rt p.2 live ⋆ Eq mR) mA ∧
              (p.1 = 0#32 ∨ p.1 = 2#32 ∨ (p.1 = 1#32 ∧ (exprOf ent.a).eqv ea = true)))
            (fun _ ⟨eqA, regsA⟩ mA ⟨hgeomA, hmA, heqA⟩ => ?_) (fun Ja hJa => ?_)
          · rcases heqA with rfl | rfl | ⟨rfl, haEqv⟩
            · sym => fsteps; tactic => exact ⟨regsA, hgeomA, hmA⟩
            · sym => fsteps; tactic => exact hQ 2#32 regsA mA hgeomA hmA (Or.inr (Or.inl rfl))
            · have hmABuf : (lkExprPsetEntriesMem entries es ⋆
                  (lkExprPsetHdrMem s entries cap len ⋆ tailR ⋆ R ⋆ MultiHeapInv rt regsA live ⋆
                   lkRtMetaMem rt rm ⋆ lkHeapObjsMem H addrs)) mA := by
                have h1 := sep_eq_unpack hmR hmA
                unfold lkExprPsetBufFoot at h1; rw [ite_eq_right hent0] at h1
                dsimp only [tailR]; fperm h1
              obtain ⟨RA', hslotA, _⟩ := lkExprPsetEntriesMem_focus_frame (m := mA) hidxB hmABuf
              rw [Core.ProofsCoreAlgExprMap.bv64_mul32_eq idx (by omega)] at hslotA
              unfold LkExprPairEntryVal.atPtr at hslotA
              clear hslot hmABuf; sym => fsteps_nogrp; ftactic =>
              refine wp_join_group
                (fun _ mN => ∃ regsN, SameRegionsGeom regs regsN ∧
                  (MultiHeapInv rt regsN live ⋆ Eq mR) mN)
                (fun _ _ mN hN => hJN () mN hN) (fun JN2 hJN2 => ?_)
              sym => fsteps_nogrp; ftactic =>
              refine wp_join_state1 (t := i32) (α := BitVec 32 × List RegionEntry) (fun p => p.1)
                (fun p mB => SameRegionsGeom regs p.2 ∧ (MultiHeapInv rt p.2 live ⋆ Eq mR) mB ∧
                  (p.1 = 0#32 ∨ p.1 = 2#32 ∨ (p.1 = 1#32 ∧ (exprOf ent.b).eqv eb = true)))
                (fun _ ⟨eqB, regsB⟩ mB ⟨hgeomB, hmB, heqB⟩ => ?_) (fun Jb hJb => ?_)
              · rcases heqB with rfl | rfl | ⟨rfl, hbEqv⟩
                · sym => fsteps; tactic => exact ⟨regsB, hgeomB, hmB⟩
                · sym => fsteps; tactic => exact hQ 2#32 regsB mB hgeomB hmB (Or.inr (Or.inl rfl))
                · sym => fsteps; tactic =>
                    exact hQ 1#32 regsB mB hgeomB hmB
                      (Or.inr (Or.inr ⟨rfl, ent, List.getElem_mem hidxB, hst0, haEqv, hbEqv⟩))
              · by_cases hbeq : ent.b = b
                · have hbT : (exprOf ent.b).eqv eb = true := by
                    have hbEq : exprOf ent.b = eb :=
                      liveExprIn_func (lkMapHeapWf_lkHeapWf hwf) (hbeq ▸ hEntB) hbLive
                    rw [hbEq]; exact lkExpr_eqWith_refl false eb
                  sym => fsteps; tactic =>
                    exact hJb (1#32, regsA) mA ⟨hgeomA, hmA, Or.inr (Or.inr ⟨rfl, hbT⟩)⟩
                · sym => fsteps_nogrp; ftactic =>
                  apply wp_call_of_spec; refine hEqv _ _ _ _ (Or.inl ?_); dsimp only [vals, Arg.val]
                  refine lkMapHeapWf_to_exprEqv hwf hmA (by fperm hmR) hEntB hbLive
                    fun res regsB mB hgeomB hmB hres => ?_
                  refine hJb (res, regsB) mB ⟨SameRegionsGeom.trans hgeomA hgeomB, hmB, ?_⟩
                  rcases hres with rfl | rfl
                  · cases hqb : (exprOf ent.b).eqv eb
                    · exact Or.inl rfl
                    · exact Or.inr (Or.inr ⟨rfl, rfl⟩)
                  · exact Or.inr (Or.inl rfl)
          · by_cases haeq : ent.a = a
            · have haT : (exprOf ent.a).eqv ea = true := by
                have haEq : exprOf ent.a = ea :=
                  liveExprIn_func (lkMapHeapWf_lkHeapWf hwf) (haeq ▸ hEntA) haLive
                rw [haEq]; exact lkExpr_eqWith_refl false ea
              sym => fsteps; tactic =>
                exact hJa (1#32, regsC) m1 ⟨hgeomC, hm1, Or.inr (Or.inr ⟨rfl, haT⟩)⟩
            · sym => fsteps_nogrp; ftactic =>
              apply wp_call_of_spec; refine hEqv _ _ _ _ (Or.inl ?_); dsimp only [vals, Arg.val]
              refine lkMapHeapWf_to_exprEqv hwf hm1 (by fperm hmR) hEntA haLive
                fun res regsA mA hgeomA hmA hres => ?_
              refine hJa (res, regsA) mA ⟨SameRegionsGeom.trans hgeomC hgeomA, hmA, ?_⟩
              rcases hres with rfl | rfl
              · cases hqa : (exprOf ent.a).eqv ea
                · exact Or.inl rfl
                · exact Or.inr (Or.inr ⟨rfl, rfl⟩)
              · exact Or.inr (Or.inl rfl)
        · sym => fsteps; tactic => exact ⟨regsC, hgeomC, hm1⟩
      · sym => fsteps; tactic => exact ⟨regsC, hgeomC, hm1⟩
  · have hult : step.ult cap = false := by simp [BitVec.ult, hslt]
    clear ih; sym => fsteps; tactic => exact hQ 0#32 regsC m1 hgeomC hm1 (Or.inl rfl)

/-- Relational symmetric tracked-heap WP spec for `lk_expr_pset_contains(rt, pool, s, t, u)`. -/
@[expose] def lkExprPsetContainsLiveSpec : Spec [i64, i64, i64, i64, i64] [i32] :=
  fun (rt, _pool, s, t, u, ()) m Q _ =>
    ∃ (M : Nat) (H : LkHeapMap) (exprOf : BitVec 64 → LkExpr) (et eu : LkExpr)
      (regs : List RegionEntry) (live : AllocMap) (rm : LkRtMeta) (addrs : List (BitVec 64))
      (entries cap len : BitVec 64) (es : List LkExprPairEntryVal) (allocCap : Nat)
      (R : Mem 64 → Prop) (mR : Mem 64),
      LkMapHeapWf M live H addrs mR ∧ (MultiHeapInv rt regs live ⋆ Eq mR) m ∧
      (lkRtMetaMem rt rm ⋆ lkHeapObjsMem H addrs ⋆
       lkExprPsetHdrMem s entries cap len ⋆ lkExprPsetBufFoot entries cap es allocCap ⋆ R) mR ∧
      LiveExprIn H t et ∧ LiveExprIn H u eu ∧
      (cap ≠ 0#64 → entries ≠ 0#64 → es.length = cap.toNat ∧ cap.toNat < 2 ^ 58 ∧
        let ht := lkDataHash et.data; let hu := lkDataHash eu.data
        ∀ e ∈ es, e.state ≠ 0#64 → e.ha = (if ht.ult hu then ht else hu) →
          e.hb = (if ht.ult hu then hu else ht) →
          LiveExprIn H e.a (exprOf e.a) ∧ LiveExprIn H e.b (exprOf e.b)) ∧
      ∀ (res : BitVec 32) (regs' : List RegionEntry) (m' : Mem 64),
        SameRegionsGeom regs regs' → (MultiHeapInv rt regs' live ⋆ Eq mR) m' →
        (res = 0#32 ∨ res = 2#32 ∨
          (res = 1#32 ∧ ∃ ent ∈ es, ent.state ≠ 0#64 ∧
            (((exprOf ent.a).eqv et = true ∧ (exprOf ent.b).eqv eu = true) ∨
             ((exprOf ent.a).eqv eu = true ∧ (exprOf ent.b).eqv et = true)))) → Q (res, ()) m'

theorem lk_expr_pset_contains_live_wp (Γ : Env)
    (hExprHash : Γ.Has "lk_expr_hash" lkExprHashSpec)
    (hOrd : Γ.Has "lk_expr_pset_contains_ordered" lkExprPsetContainsOrderedLiveSpec) :
    ∀ xs m Q X, lkExprPsetContainsLiveSpec xs m Q X →
      Func.wp Γ lk_expr_pset_contains.body xs m Q X := by
  rintro ⟨rt, pool, s, t, u, ⟨⟩⟩ m0 Q X
    ⟨M, H, exprOf, et, eu, regs, live, rm, addrs, entries, cap, len, es, allocCap, R, mR,
      hwf, hm0, hmR, htLive, huLive, hSlots, hQ⟩
  dsimp only [Func.wp, lk_expr_pset_contains, lk_expr_pset_contains_body]
  have hInv0 : LkLiveHeapInv rt H m0 := by
    have h := sep_eq_unpack hmR hm0
    exact lkMapHeapWf_to_liveHeapInv hwf (by fperm h)
  apply wp_call_of_spec; refine hExprHash _ _ _ _ ?_; dsimp only [vals, Arg.val]
  refine liveExprIn_to_exprHash hInv0 htLive ?_
  apply wp_call_of_spec; refine hExprHash _ _ _ _ ?_; dsimp only [vals, Arg.val]
  refine liveExprIn_to_exprHash hInv0 huLive ?_
  by_cases hlt : (lkDataHash et.data).ult (lkDataHash eu.data) = true
  · sym => fsteps_nogrp; ftactic =>
    apply wp_call_of_spec; refine hOrd _ _ _ _ ?_
    dsimp only [vals, Arg.val, lkExprPsetContainsOrderedLiveSpec]
    refine ⟨M, H, exprOf, et, eu, regs, live, rm, addrs, entries, cap, len, es, allocCap, R, mR,
      hwf, hm0, hmR, htLive, huLive, fun hc he =>
        let ⟨h1, h2, h3⟩ := hSlots hc he
        ⟨h1, h2, fun e hm hs ha hb => h3 e hm hs (by simpa [hlt] using ha)
          (by simpa [hlt] using hb)⟩,
      fun res regs' m' hg hm' hr => hQ res regs' m' hg hm' (by
        rcases hr with rfl | rfl | ⟨rfl, ent, hm, hs, h1, h2⟩
        · exact Or.inl rfl
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr ⟨rfl, ent, hm, hs, Or.inl ⟨h1, h2⟩⟩))⟩
  · have hltF : (lkDataHash et.data).ult (lkDataHash eu.data) = false := Bool.eq_false_iff.mpr hlt
    by_cases hgt : (lkDataHash eu.data).ult (lkDataHash et.data) = true
    · sym => fsteps_nogrp; ftactic =>
      apply wp_call_of_spec; refine hOrd _ _ _ _ ?_
      dsimp only [vals, Arg.val, lkExprPsetContainsOrderedLiveSpec]
      refine ⟨M, H, exprOf, eu, et, regs, live, rm, addrs, entries, cap, len, es, allocCap, R, mR,
        hwf, hm0, hmR, huLive, htLive, fun hc he =>
          let ⟨h1, h2, h3⟩ := hSlots hc he
          ⟨h1, h2, fun e hm hs ha hb => h3 e hm hs (by simpa [hltF] using ha)
            (by simpa [hltF] using hb)⟩,
        fun res regs' m' hg hm' hr => hQ res regs' m' hg hm' (by
          rcases hr with rfl | rfl | ⟨rfl, ent, hm, hs, h1, h2⟩
          · exact Or.inl rfl
          · exact Or.inr (Or.inl rfl)
          · exact Or.inr (Or.inr ⟨rfl, ent, hm, hs, Or.inr ⟨h1, h2⟩⟩))⟩
    · have hgtF : (lkDataHash eu.data).ult (lkDataHash et.data) = false := Bool.eq_false_iff.mpr hgt
      have hheq : lkDataHash et.data = lkDataHash eu.data := by
        apply BitVec.eq_of_toNat_eq
        simp only [BitVec.ult, decide_eq_false_iff_not] at hltF hgtF; omega
      sym => fsteps_nogrp; ftactic =>
      apply wp_call_of_spec; refine hOrd _ _ _ _ ?_
      dsimp only [vals, Arg.val, lkExprPsetContainsOrderedLiveSpec]
      refine ⟨M, H, exprOf, et, eu, regs, live, rm, addrs, entries, cap, len, es, allocCap, R, mR,
        hwf, hm0, hmR, htLive, huLive, fun hc he =>
          let ⟨h1, h2, h3⟩ := hSlots hc he
          ⟨h1, h2, fun e hm hs ha hb => h3 e hm hs (by simpa [hltF, hheq] using ha)
            (by simpa [hltF, hheq] using hb)⟩,
        fun r1 regs1 m1 hg1 hm1 hr1 => ?_⟩
      rcases hr1 with rfl | rfl | ⟨rfl, ent, hm, hs, h1, h2⟩
      · sym => fsteps_nogrp; ftactic =>
        apply wp_call_of_spec; refine hOrd _ _ _ _ ?_
        dsimp only [vals, Arg.val, lkExprPsetContainsOrderedLiveSpec]
        refine ⟨M, H, exprOf, eu, et, regs1, live, rm, addrs, entries, cap, len, es, allocCap,
          R, mR, hwf, hm1, hmR, huLive, htLive, fun hc he =>
            let ⟨h1', h2', h3'⟩ := hSlots hc he
            ⟨h1', h2', fun e hm hs ha hb => h3' e hm hs (by simpa [hltF, hheq] using ha)
              (by simpa [hltF, hheq] using hb)⟩,
          fun r2 regs2 m2 hg2 hm2 hr2 => hQ r2 regs2 m2 (SameRegionsGeom.trans hg1 hg2) hm2 (by
            rcases hr2 with rfl | rfl | ⟨rfl, ent, hm, hs, h1, h2⟩
            · exact Or.inl rfl
            · exact Or.inr (Or.inl rfl)
            · exact Or.inr (Or.inr ⟨rfl, ent, hm, hs, Or.inr ⟨h1, h2⟩⟩))⟩
      · sym => fsteps; tactic => exact hQ 2#32 regs1 m1 hg1 hm1 (Or.inr (Or.inl rfl))
      · sym => fsteps; tactic =>
          exact hQ 1#32 regs1 m1 hg1 hm1 (Or.inr (Or.inr ⟨rfl, ent, hm, hs, Or.inl ⟨h1, h2⟩⟩))

/-- Relational tracked-heap WP spec for `lk_expr_pset_insert(rt, pool, s, t, u)`. -/
@[expose] def lkExprPsetInsertLiveSpec : Spec [i64, i64, i64, i64, i64] [i32] :=
  fun (rt, _pool, s, t, u, ()) m Q _ =>
    ∃ (M : Nat) (H : LkHeapMap) (exprOf : BitVec 64 → LkExpr) (et eu : LkExpr)
      (regs : List RegionEntry) (live : AllocMap) (rm : LkRtMeta) (addrs : List (BitVec 64))
      (entries cap len : BitVec 64) (es : List LkExprPairEntryVal) (allocCap : Nat)
      (R : Mem 64 → Prop) (mObj mR : Mem 64),
      LkMapHeapWf M live H addrs mR ∧ (entries = 0#64 ↔ cap = 0#64) ∧
      (entries ≠ 0#64 → es.length = cap.toNat ∧ cap.toNat < 2 ^ 58 ∧
        lkExprPsetCountUsed es ≤ len.toNat ∧ cap.toNat * 32 ≤ allocCap ∧ allocCap ≤ 2 ^ 64 ∧
        live entries = some allocCap ∧ LkBufDisjH H entries) ∧
      (MultiHeapInv rt regs live ⋆ Eq mR) m ∧
      (lkExprPsetHdrMem s entries cap len ⋆
       lkExprPsetBufFoot entries cap es allocCap ⋆ Eq mObj) mR ∧
      (lkRtMetaMem rt rm ⋆ lkHeapObjsMem H addrs ⋆ R) mObj ∧
      LiveExprIn H t et ∧ LiveExprIn H u eu ∧
      (cap ≠ 0#64 → entries ≠ 0#64 →
        let ht := lkDataHash et.data; let hu := lkDataHash eu.data
        ∀ e ∈ es, e.state ≠ 0#64 → e.ha = (if ht.ult hu then ht else hu) →
          e.hb = (if ht.ult hu then hu else ht) →
          LiveExprIn H e.a (exprOf e.a) ∧ LiveExprIn H e.b (exprOf e.b)) ∧
      (∀ r regs' m', (r = 0#32 ∨ r = 2#32) → SameRegionsGeom regs regs' →
        (MultiHeapInv rt regs' live ⋆ lkExprPsetHdrMem s entries cap len ⋆
         lkExprPsetBufFoot entries cap es allocCap ⋆ Eq mObj) m' → Q (r, ()) m') ∧
      (∀ regs1 live1 entries1 cap1 es1 allocCap1 m1,
        lkExprPsetInsStateOk rt s regs live entries cap len es mObj
          regs1 live1 entries1 cap1 es1 allocCap1 m1 →
        Q (2#32, ()) m1 ∧
        let (a, b, ha, hb) := lkExprPsetCanonPair t u (lkDataHash et.data) (lkDataHash eu.data)
        ∀ (dst : Nat) (hdst : dst < es1.length), (es1[dst]'hdst).state = 0#64 →
          lkCps lkIncSpec (a, ()) (fun () m2 =>
            ∃ R2 : Mem 64 → Prop,
              (MultiHeapInv rt regs1 live1 ⋆ lkExprPsetHdrMem s entries1 cap1 len ⋆
               lkExprPsetBufFoot entries1 cap1 es1 allocCap1 ⋆ R2) m2 ∧
              lkCps lkIncSpec (b, ()) (fun () m3 =>
                ∃ R3 : Mem 64 → Prop,
                  (MultiHeapInv rt regs1 live1 ⋆ lkExprPsetHdrMem s entries1 cap1 len ⋆
                   lkExprPsetBufFoot entries1 cap1 es1 allocCap1 ⋆ R3) m3 ∧
                  ∀ m4, (MultiHeapInv rt regs1 live1 ⋆
                    lkExprPsetHdrMem s entries1 cap1 (len + 1#64) ⋆
                    lkExprPsetBufFoot entries1 cap1
                      (es1.set dst ⟨a, b, ha, hb, 1#64⟩) allocCap1 ⋆ R3) m4 →
                    Q (1#32, ()) m4) m2) m1)

theorem lk_expr_pset_insert_live_wp (Γ : Env)
    (hCont : Γ.Has "lk_expr_pset_contains" lkExprPsetContainsLiveSpec)
    (hRehash : Γ.Has "lk_expr_pset_rehash" lkExprPsetRehashSpec)
    (hExprHash : Γ.Has "lk_expr_hash" lkExprHashSpec)
    (hPair : Γ.Has "lk_hash_pair" lkHashPairSpec)
    (hInc : Γ.Has "lk_inc" lkIncSpec) :
    ∀ xs m Q X, lkExprPsetInsertLiveSpec xs m Q X →
      Func.wp Γ lk_expr_pset_insert.body xs m Q X := by
  rintro ⟨rt, pool, s, t, u, ⟨⟩⟩ m0 Q X
    ⟨M, H, exprOf, et, eu, regs, live, rm, addrs, entries, cap, len, es, allocCap, R, mObj, mR,
      hwf, hec, hes, hm0, hmR, hmObj, htLive, huLive, hSlots, hDoneNoMut, hInsPost⟩
  dsimp only [Func.wp, lk_expr_pset_insert, lk_expr_pset_insert_body]
  have hmRFull : (lkRtMetaMem rt rm ⋆ lkHeapObjsMem H addrs ⋆
      lkExprPsetHdrMem s entries cap len ⋆ lkExprPsetBufFoot entries cap es allocCap ⋆ R) mR := by
    have h := sep_eq_unpack hmObj (by fperm hmR :
      ((lkExprPsetHdrMem s entries cap len ⋆
        lkExprPsetBufFoot entries cap es allocCap) ⋆ Eq mObj) mR)
    fperm h
  apply wp_call_of_spec; refine hCont _ _ _ _ ?_
  dsimp only [vals, Arg.val, lkExprPsetContainsLiveSpec]
  refine ⟨M, H, exprOf, et, eu, regs, live, rm, addrs, entries, cap, len, es, allocCap, R, mR,
    hwf, hm0, hmRFull, htLive, huLive, fun hc he => ⟨(hes he).1, (hes he).2.1, hSlots hc he⟩,
    fun pres regs1 m1 hgeom1 hm1 hpres => ?_⟩
  rcases hpres with rfl | rfl | ⟨rfl, _⟩
  · have hm1Unp : (MultiHeapInv rt regs1 live ⋆ lkExprPsetHdrMem s entries cap len ⋆
        lkExprPsetBufFoot entries cap es allocCap ⋆ Eq mObj) m1 := by
      have h := sep_eq_unpack hmR hm1; fperm h
    have hm1Hdr : (cell64 s entries ⋆ cell64 (s + 8#64) cap ⋆ cell64 (s + 16#64) len ⋆
        (MultiHeapInv rt regs1 live ⋆ lkExprPsetBufFoot entries cap es allocCap ⋆ Eq mObj)) m1 := by
      unfold lkExprPsetHdrMem at hm1Unp; fperm hm1Unp
    sym => fsteps_nogrp; ftactic =>
    let JoinS := BitVec 64 × List RegionEntry × AllocMap × BitVec 64 × List LkExprPairEntryVal × Nat
    refine wp_join_state1 (t := i64) (α := JoinS) (fun st => st.1)
      (fun st m2 => lkExprPsetInsStateOk rt s regs live entries cap len es mObj
        st.2.1 st.2.2.1 st.2.2.2.1 st.1 st.2.2.2.2.1 st.2.2.2.2.2 m2)
      (fun _ ⟨cap1, regs2, live2, entries1, es1, allocCap1⟩ m2 hSt => ?_) (fun Jmain hJmain => ?_)
    · dsimp only at hSt
      rcases hSt with ⟨hgeom2, he1, hc1, hes1, hcapLt1, hle1, hfit1, hlive1, hcnt1, hmem1,
        hnoReh, hReh, hm2⟩
      obtain ⟨hFullQ, hInsSlot⟩ := hInsPost regs2 live2 entries1 cap1 es1 allocCap1 m2
        ⟨hgeom2, he1, hc1, hes1, hcapLt1, hle1, hfit1, hlive1, hcnt1, hmem1, hnoReh, hReh, hm2⟩
      have hwf2 : LkMapHeapWf M live2 H addrs mR := by
        by_cases hrg : cap = 0#64 ∨ cap.ult ((len + 1#64) * 2#64) = true
        · obtain ⟨hnone1, _, _, hliveEq⟩ := hReh hrg; rw [hliveEq]
          by_cases he0' : entries = 0#64
          · rw [ite_eq_left he0']; exact lkMapHeapWf_insert_buf hwf hnone1
          · rw [ite_eq_right he0']
            exact lkMapHeapWf_erase_buf (lkMapHeapWf_insert_buf hwf hnone1) (hes he0').2.2.2.2.2.2
        · obtain ⟨hlEq, _, _, _⟩ := hnoReh (fun h => hrg (Or.inl h))
            (Bool.eq_false_iff.mpr fun h => hrg (Or.inr h)); rwa [hlEq]
      have hInv2 : LkLiveHeapInv rt H m2 := by
        have h := sep_eq_unpack hmObj (by fperm hm2 :
          ((MultiHeapInv rt regs2 live2 ⋆ lkExprPsetHdrMem s entries1 cap1 len ⋆
            lkExprPsetBufFoot entries1 cap1 es1 allocCap1) ⋆ Eq mObj) m2)
        exact lkMapHeapWf_to_liveHeapInv hwf2 (by fperm h)
      clear hm0 hm1 hm1Unp hm1Hdr hmR hmRFull
      apply wp_call_of_spec; refine hExprHash _ _ _ _ ?_; dsimp only [vals, Arg.val]
      refine liveExprIn_to_exprHash hInv2 htLive ?_
      apply wp_call_of_spec; refine hExprHash _ _ _ _ ?_; dsimp only [vals, Arg.val]
      refine liveExprIn_to_exprHash hInv2 huLive ?_; clear hInv2
      let pCanon := lkExprPsetCanonPair t u (lkDataHash et.data) (lkDataHash eu.data)
      let a := pCanon.1; let b := pCanon.2.1; let ha := pCanon.2.2.1; let hb := pCanon.2.2.2
      have hleC : (lkDataHash et.data).ule (lkDataHash eu.data) = true ∨
          (lkDataHash et.data).ule (lkDataHash eu.data) = false := by
        cases (lkDataHash et.data).ule (lkDataHash eu.data) <;> simp
      refine wp_pset_ternary a ?_ (fun J hJ => by
        rcases hleC with hle | hle <;>
          (sym => fsteps; tactic => exact ⟨rfl, by simp [a, pCanon, lkExprPsetCanonPair, hle]⟩))
      refine wp_pset_ternary b ?_ (fun J hJ => by
        rcases hleC with hle | hle <;>
          (sym => fsteps; tactic => exact ⟨rfl, by simp [b, pCanon, lkExprPsetCanonPair, hle]⟩))
      refine wp_pset_ternary ha ?_ (fun J hJ => by
        rcases hleC with hle | hle <;>
          (sym => fsteps; tactic => exact ⟨rfl, by simp [ha, pCanon, lkExprPsetCanonPair, hle]⟩))
      refine wp_pset_ternary hb ?_ (fun J hJ => by
        rcases hleC with hle | hle <;>
          (sym => fsteps; tactic => exact ⟨rfl, by simp [hb, pCanon, lkExprPsetCanonPair, hle]⟩))
      have hm2Hdr : (cell64 s entries1 ⋆ cell64 (s + 8#64) cap1 ⋆ cell64 (s + 16#64) len ⋆
          (MultiHeapInv rt regs2 live2 ⋆ lkExprPsetBufFoot entries1 cap1 es1 allocCap1 ⋆
           Eq mObj)) m2 := by unfold lkExprPsetHdrMem at hm2; fperm hm2
      sym => fsteps_nogrp; ftactic =>
      apply wp_call_of_spec; refine hPair _ _ _ _ ?_; dsimp only [lkHashPairSpec, vals, Arg.val]
      sym => fsteps_nogrp; ftactic =>
      refine wp_while_record_pure (ts := [i64, i64]) (α := BitVec 64 × BitVec 64)
        (fun st => (st.1, st.2, ())) (fun st => cap1.toNat - st.2.toNat)
        (fun st => st.2.toNat ≤ cap1.toNat ∧ st.1.toNat < cap1.toNat)
        (fun _ hL => hL (lkHashPair (ha.setWidth 64) (hb.setWidth 64) &&& (cap1 - 1#64), 0#64)
          ⟨Nat.zero_le _, bv64_and_sub1_lt _ _ hc1⟩)
        fun L ⟨idx, step⟩ ⟨hsle, hilt⟩ ih => ?_
      dsimp only [Blocks.get] at hsle hilt ⊢
      by_cases hslt : step.toNat < cap1.toNat
      · have hult : step.ult cap1 = true := by simp [BitVec.ult, hslt]
        have hidxB : idx.toNat < es1.length := by omega
        have hstep1 := bv64_add1_toNat (a := step) (by omega)
        let ent := es1[idx.toNat]'hidxB
        let tail1 := region (entries1 + BitVec.ofNat 64 (cap1.toNat * 32))
          (allocCap1 - cap1.toNat * 32)
        have hm2Buf : (lkExprPsetEntriesMem entries1 es1 ⋆
            (lkExprPsetHdrMem s entries1 cap1 len ⋆ tail1 ⋆ MultiHeapInv rt regs2 live2 ⋆
             Eq mObj)) m2 := by
          unfold lkExprPsetBufFoot at hm2; rw [ite_eq_right he1] at hm2
          dsimp only [tail1]; fperm hm2
        obtain ⟨R', hslot, _⟩ := lkExprPsetEntriesMem_focus_frame (m := m2) hidxB hm2Buf
        rw [Core.ProofsCoreAlgExprMap.bv64_mul32_eq idx (by omega)] at hslot
        unfold LkExprPairEntryVal.atPtr at hslot
        by_cases hst0 : ent.state = 0#64
        · clear ih hm2Buf hm2Hdr
          sym => fsteps_nogrp; ftactic =>
          clear hslot
          refine wp_call_m hInc lkIncSpec_mono (hInsSlot idx.toNat hidxB hst0)
            fun () m3 ⟨R2, hm3, hIncB⟩ => ?_
          refine wp_call_m hInc lkIncSpec_mono hIncB fun () m4 ⟨R3, hm4, hFin⟩ => ?_
          have hm4Buf : (lkExprPsetEntriesMem entries1 es1 ⋆
              (cell64 s entries1 ⋆ cell64 (s + 8#64) cap1 ⋆ cell64 (s + 16#64) len ⋆
               tail1 ⋆ MultiHeapInv rt regs2 live2 ⋆ R3)) m4 := by
            unfold lkExprPsetHdrMem lkExprPsetBufFoot at hm4
            rw [ite_eq_right he1] at hm4; dsimp only [tail1]; fperm hm4
          obtain ⟨R4', hslot4, hClose4⟩ := lkExprPsetEntriesMem_focus_frame (m := m4) hidxB hm4Buf
          rw [Core.ProofsCoreAlgExprMap.bv64_mul32_eq idx (by omega)] at hslot4 hClose4
          unfold LkExprPairEntryVal.atPtr at hslot4; clear hm4 hm4Buf hm3
          sym => fsteps; tactic =>
            rename_i hm5
            have hm5' := hClose4 (cell64 s entries1 ⋆ cell64 (s + 8#64) cap1 ⋆
              cell64 (s + 16#64) (len + 1#64) ⋆ tail1 ⋆ MultiHeapInv rt regs2 live2 ⋆ R3)
              ⟨a, b, ha, hb, 1#64⟩ _ (by unfold LkExprPairEntryVal.atPtr; fperm hm5)
            apply hFin
            change (MultiHeapInv rt regs2 live2 ⋆
              (cell64 s entries1 ⋆ cell64 (s + 8#64) cap1 ⋆ cell64 (s + 16#64) (len + 1#64)) ⋆
              (if entries1 = 0#64 then emp else lkExprPsetEntriesMem entries1
                (es1.set idx.toNat ⟨a, b, ha, hb, 1#64⟩) ⋆ tail1) ⋆ R3) _
            rw [ite_eq_right he1]; fperm hm5'
        · have hnext := ih (((idx + 1#64) &&& (cap1 - 1#64)), step + 1#64) (by dsimp only; omega)
            ⟨by dsimp only; omega, bv64_and_sub1_lt _ _ hc1⟩
          clear ih hm2Buf hm2Hdr; sym => fsteps
      · have hult : step.ult cap1 = false := by simp [BitVec.ult, hslt]
        clear ih; sym => fsteps; tactic => exact hFullQ
    · by_cases hc0 : cap = 0#64
      · have he0 : entries = 0#64 := hec.mpr hc0; subst hc0; subst he0
        sym => fsteps_nogrp; ftactic =>
        clear hm1Hdr
        apply wp_call_of_spec; refine hRehash _ _ _ _ ?_
        dsimp only [vals, Arg.val, lkExprPsetRehashSpec]
        refine ⟨regs1, live, 0#64, 0#64, len, es, allocCap, Eq mObj, fun h => absurd rfl h,
          hm1Unp, fun ok m2 hok => ?_⟩
        rcases hok with ⟨rfl, _, hm2⟩ |
          ⟨rfl, hc1, _, hleMax, hlenLt, regs2, ne, newEs, newAllocCap,
            hgeom2, hne0, _, hliveNone, hle1, hfit1, hesLen1, hcnt1, hst1, hmem1, hm2⟩
        · sym => fsteps; tactic => exact hDoneNoMut 2#32 regs1 m2 (Or.inr rfl) hgeom1 hm2
        · have hm2Cap : (cell64 (s + 8#64) 16#64 ⋆
              (cell64 s ne ⋆ cell64 (s + 16#64) len ⋆ MultiHeapInv rt regs2
                (AllocMap.insert live ne newAllocCap) ⋆
                lkExprPsetBufFoot ne 16#64 newEs newAllocCap ⋆ Eq mObj)) m2 := by
            unfold lkExprPsetHdrMem at hm2; simp only [↓reduceIte] at hm2; fperm hm2
          sym => fsteps; tactic =>
            exact hJmain (16#64, regs2, AllocMap.insert live ne newAllocCap, ne, newEs,
              newAllocCap) m2
              ⟨SameRegionsGeom.trans hgeom1 hgeom2, hne0, hc1, hesLen1, by dsimp only; decide,
                hle1, hfit1, by simp [AllocMap.insert], hcnt1, hmem1, fun h => absurd rfl h,
                fun _ => ⟨hliveNone, hlenLt, hst1, by simp⟩, by simpa using hm2⟩
      · have he0 : entries ≠ 0#64 := fun h => hc0 (hec.mp h)
        sym => fsteps_nogrp; ftactic =>
        refine wp_join_state1 (t := i64) (α := JoinS) (fun st => st.1)
          (fun st m2 => lkExprPsetInsStateOk rt s regs live entries cap len es mObj
            st.2.1 st.2.2.1 st.2.2.2.1 st.1 st.2.2.2.2.1 st.2.2.2.2.2 m2)
          (fun _ st m2 h => hJmain st m2 h) (fun Jsub hJsub => ?_)
        by_cases hgrow : cap.ult ((len + 1#64) * 2#64) = true
        · sym => fsteps_nogrp; ftactic =>
          clear hm1Hdr
          apply wp_call_of_spec; refine hRehash _ _ _ _ ?_
          dsimp only [vals, Arg.val, lkExprPsetRehashSpec]
          refine ⟨regs1, live, entries, cap, len, es, allocCap, Eq mObj,
            fun h => let x := hes h; ⟨x.1, x.2.1, x.2.2.1, x.2.2.2.1, x.2.2.2.2.1, x.2.2.2.2.2.1⟩,
            hm1Unp, fun ok m2 hok => ?_⟩
          rcases hok with ⟨rfl, _, hm2⟩ |
            ⟨rfl, hc1, _, hleMax, hlenLt, regs2, ne, newEs, newAllocCap,
              hgeom2, hne0, _, hliveNone, hle1, hfit1, hesLen1, hcnt1, hst1, hmem1, hm2⟩
          · sym => fsteps; tactic => exact hDoneNoMut 2#32 regs1 m2 (Or.inr rfl) hgeom1 hm2
          · have hm2Cap : (cell64 (s + 8#64) (cap <<< 1#64) ⋆
                (cell64 s ne ⋆ cell64 (s + 16#64) len ⋆ MultiHeapInv rt regs2
                  ((AllocMap.insert live ne newAllocCap).erase entries) ⋆
                  lkExprPsetBufFoot ne (cap <<< 1#64) newEs newAllocCap ⋆ Eq mObj)) m2 := by
              unfold lkExprPsetHdrMem at hm2; rw [ite_eq_right he0] at hm2; fperm hm2
            have hliveNew := allocMap_live_new (newCap := newAllocCap) hliveNone
              (fun h => (hes h).2.2.2.2.2.1); rw [ite_eq_right he0] at hliveNew
            sym => fsteps; tactic =>
              exact hJsub (cap <<< 1#64, regs2,
                (AllocMap.insert live ne newAllocCap).erase entries, ne, newEs, newAllocCap) m2
                ⟨SameRegionsGeom.trans hgeom1 hgeom2, hne0, hc1, hesLen1,
                  by change (cap <<< 1).toNat < 2 ^ 58; omega, hle1, hfit1, hliveNew, hcnt1, hmem1,
                  fun _ hno => absurd hgrow (by rw [hno]; decide),
                  fun _ => ⟨hliveNone, hlenLt, hst1, by rw [ite_eq_right he0]⟩,
                  by rw [ite_eq_right he0] at hm2; exact hm2⟩
        · have hgrowF : cap.ult ((len + 1#64) * 2#64) = false := Bool.eq_false_iff.mpr hgrow
          obtain ⟨hesLen, hcapLt, _, hcapLe, hfit, hliveOld, _⟩ := hes he0
          sym => fsteps; tactic =>
            exact hJsub (cap, regs1, live, entries, es, allocCap) m1
              ⟨hgeom1, he0, hc0, hesLen, hcapLt, hcapLe, hfit, hliveOld, by rw [ite_eq_right he0],
                fun _ _ _ _ => ⟨fun h => ⟨he0, h⟩, fun h => h.2⟩,
                fun _ _ => ⟨rfl, rfl, rfl, rfl⟩,
                fun h => h.elim (fun h0 => absurd h0 hc0) (fun hg => absurd hg hgrow), hm1Unp⟩
  · sym => fsteps_nogrp; ftactic =>
    refine wp_pset_ternary 2#32
      (by sym => fsteps; tactic =>
        have h := sep_eq_unpack hmR hm1
        exact hDoneNoMut 2#32 regs1 m1 (Or.inr rfl) hgeom1 (by fperm h))
      (fun J hJ => by sym => fsteps; tactic => exact ⟨rfl, rfl⟩)
  · sym => fsteps_nogrp; ftactic =>
    refine wp_pset_ternary 0#32
      (by sym => fsteps; tactic =>
        have h := sep_eq_unpack hmR hm1
        exact hDoneNoMut 0#32 regs1 m1 (Or.inl rfl) hgeom1 (by fperm h))
      (fun J hJ => by sym => fsteps; tactic => exact ⟨rfl, rfl⟩)

/-! ### 1B. Live-`SDec` Compiled WPs (`apply_rev_args`, `unfold_core`, `is_nat_succ`, `lit_type`) -/

@[expose] def lkApplyRevArgsLiveLoop (SApp : Spec [i64, i64, i64] [i64])
    (rt revArgs : BitVec 64) : Nat → BitVec 64 → Post [i64] → Mem 64 → Prop
  | 0, cur, Q, m => Q (cur, ()) m
  | rem + 1, cur, Q, m =>
    ∃ (arg : BitVec 64) (R : Mem 64 → Prop),
      (cell64 (revArgs + BitVec.ofNat 64 (rem * 8)) arg ⋆ R) m ∧
      lkCps lkIncSpec (arg, ()) (fun () =>
      lkCps SApp (rt, cur, arg, ()) (fun (nxt, ()) m2 =>
        if nxt = 0#64 then Q (0#64, ()) m2
        else lkApplyRevArgsLiveLoop SApp rt revArgs rem nxt Q m2)) m

@[expose] def lkApplyRevArgsLiveSpec (SApp : Spec [i64, i64, i64] [i64]) :
    Spec [i64, i64, i64, i64] [i64] :=
  fun (rt, fnOwned, revArgs, k, ()) m Q _ =>
    k.toNat < 2 ^ 61 ∧ lkApplyRevArgsLiveLoop SApp rt revArgs k.toNat fnOwned Q m

theorem lkApplyRevArgsLiveSpec_mono {SApp : Spec [i64, i64, i64] [i64]} (hAppM : SpecMono SApp) :
    SpecMono (lkApplyRevArgsLiveSpec SApp) := by
  rintro ⟨rt, fnOwned, ra, k, ⟨⟩⟩ m Q1 Q2 _ _ ⟨hk, hlp⟩ himp; refine ⟨hk, ?_⟩
  suffices ∀ (rem : Nat) (cur : BitVec 64) (m0 : Mem 64),
      lkApplyRevArgsLiveLoop SApp rt ra rem cur Q1 m0 →
      lkApplyRevArgsLiveLoop SApp rt ra rem cur Q2 m0 from this k.toNat fnOwned m hlp
  intro rem; induction rem with
  | zero => intro cur m0 h0; exact himp _ _ h0
  | succ r ih =>
    intro cur m0 ⟨arg, R, hmA, hInc⟩
    refine ⟨arg, R, hmA, lkCps_mono lkIncSpec_mono hInc fun () _ hApp =>
      lkCps_mono hAppM hApp fun (nxt, ()) m2 hbr => ?_⟩
    dsimp only at hbr ⊢
    by_cases h0 : nxt = 0#64
    · rw [ite_eq_left h0] at hbr ⊢; exact himp _ _ hbr
    · rw [ite_eq_right h0] at hbr ⊢; exact ih nxt m2 hbr

theorem lk_apply_rev_args_live_wp (Γ : Env)
    (SApp : Spec [i64, i64, i64] [i64]) (hAppM : SpecMono SApp)
    (hInc : Γ.Has "lk_inc" lkIncSpec) (hApp : Γ.Has "lk_expr_mk_app" SApp) :
    ∀ xs m Q X, lkApplyRevArgsLiveSpec SApp xs m Q X →
      Func.wp Γ lk_apply_rev_args.body xs m Q X := by
  dsimp [lk_apply_rev_args]; rintro ⟨rt, fnOwned, revArgs, k, ⟨⟩⟩ m Q X ⟨hkLt, hLoop⟩
  unfold Func.wp lk_apply_rev_args_body
  sym => fsteps_nogrp; ftactic =>
    refine wp_while_record (ts := [i64, i64]) (α := BitVec 64 × BitVec 64)
      (fun s => (s.1, s.2, ())) (fun s => s.2.toNat) (fun s => s.2.toNat ≤ k.toNat)
      (fun s m1 => lkApplyRevArgsLiveLoop SApp rt revArgs s.2.toNat s.1 Q m1) emp
      (fun _L hL => hL (fnOwned, k) m (Nat.le_refl _) (by rw [sep_emp]; exact hLoop))
      fun _L ⟨cur, i⟩ m1 hile hInv ih => ?_
    rw [sep_emp] at hInv; dsimp only [Blocks.get] at hile hInv ⊢
    by_cases hpos : 0 < i.toNat
    · have hult : (0#64 : BitVec 64).ult i = true := by simp [BitVec.ult, hpos]
      have him1 : (i - 1#64).toNat = i.toNat - 1 := by
        rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; change 1 ≤ _; omega),
          show (1#64 : BitVec 64).toNat = 1 from rfl]
      rw [show i.toNat = (i.toNat - 1) + 1 by omega] at hInv; unfold lkApplyRevArgsLiveLoop at hInv
      rcases hInv with ⟨arg, R, hmA, hIncPre⟩
      rw [← show (i - 1#64) * 8#64 = BitVec.ofNat 64 ((i.toNat - 1) * 8) by
        rw [bv64_mul_eq (i - 1#64) 8 (by decide) (by omega), him1]] at hmA
      sym => fsteps; ftactic =>
        refine wp_call_m hInc lkIncSpec_mono hIncPre fun () _ hAppPre => ?_
        refine wp_call_m hApp hAppM hAppPre fun (nxt, ()) m3 hbr => ?_; dsimp only at hbr
        by_cases h0 : nxt = 0#64
        · rw [ite_eq_left h0] at hbr; subst h0; clear ih; sym => fsteps
        · rw [ite_eq_right h0] at hbr
          have hgo := ih (nxt, i - 1#64) m3 (by dsimp only; rw [him1]; omega)
            (by dsimp only; rw [him1]; omega) (by rw [sep_emp, him1]; exact hbr)
          clear ih; sym => fsteps
    · have hult : (0#64 : BitVec 64).ult i = false := by simp [BitVec.ult, hpos]
      rw [show i.toNat = 0 by omega] at hInv; unfold lkApplyRevArgsLiveLoop at hInv
      clear ih; sym => fsteps

@[expose] def lkTcUnfoldCoreLiveSpec
    (SDelta : Spec [i64, i64] [i64]) (SMapFind : Spec [i64, i64, i64, i64] [i64])
    (SInstLp : Spec [i64, i64, i64, i64, i64] [i64])
    (SMapIns : Spec [i64, i64, i64, i64, i64] [i32])
    (SDec : Spec [i64, i64] [i32]) : Spec [i64, i64] [i64] :=
  fun (tc, e, ()) m Q _ =>
    lkCps lkObjTagSpec (e, ()) (fun (t, ()) m1 =>
      if t ≠ 4#32 then Q (0#64, ()) m1
      else lkCps SDelta (tc, e, ()) (fun (ci, ()) m2 =>
        if ci = 0#64 then Q (0#64, ()) m2
        else ∃ (st rt pool : BitVec 64) (R : Mem 64 → Prop),
          (cell64 tc st ⋆ cell64 st rt ⋆ cell64 (st + 8#64) pool ⋆ R) m2 ∧
          lkCps lkCtorGetSpec (e, 1#32, ()) (fun (us, ()) m3 =>
            if (us &&& 1#64) = 0#64 then
              lkCps lkTcSyncEnvSpec (tc, ()) (fun () =>
              lkCps SMapFind (rt, pool, st + 136#64, e, ()) (fun (hit, ()) m4 =>
                if hit = 2#64 then
                  lkCps lkTcSetErrSpec (tc, 15#32, 0#64, 0#64, 0#64, ())
                    (fun () m5 => Q (0#64, ()) m5) m4
                else if hit ≠ 0#64 then lkCps lkIncSpec (hit, ()) (fun () m5 => Q (hit, ()) m5) m4
                else
                  lkCps lkCinfoValueOrNullSpec (ci, 0#32, ()) (fun (val, ()) =>
                  lkCps (lkCinfoCValFieldSpec 1) (ci, ()) (fun (lps, ()) =>
                  lkCps SInstLp (rt, pool, val, lps, us, ()) (fun (res, ()) m7 =>
                    if res = 0#64 then
                      lkCps lkTcSetErrSpec (tc, 15#32, 0#64, 0#64, 0#64, ())
                        (fun () m8 => Q (0#64, ()) m8) m7
                    else lkCps SMapIns (rt, pool, st + 136#64, e, res, ()) (fun (ins, ()) m8 =>
                      if ins = 2#32 then
                        lkCps SDec (rt, res, ()) (fun _ =>
                        lkCps lkTcSetErrSpec (tc, 15#32, 0#64, 0#64, 0#64, ())
                          (fun () m10 => Q (0#64, ()) m10)) m8
                      else Q (res, ()) m8) m7))) m4)) m3
            else lkCps lkCinfoValueOrNullSpec (ci, 0#32, ()) (fun (val, ()) =>
              lkCps lkIncSpec (val, ()) (fun () m5 => Q (val, ()) m5)) m3) m2) m1) m

theorem lk_tc_unfold_definition_core_live_wp (Γ : Env)
    (SDelta : Spec [i64, i64] [i64]) (hDeltaM : SpecMono SDelta)
    (SMapFind : Spec [i64, i64, i64, i64] [i64]) (hMapFindM : SpecMono SMapFind)
    (SInstLp : Spec [i64, i64, i64, i64, i64] [i64]) (hInstLpM : SpecMono SInstLp)
    (SMapIns : Spec [i64, i64, i64, i64, i64] [i32]) (hMapInsM : SpecMono SMapIns)
    (SDec : Spec [i64, i64] [i32]) (hDecM : SpecMono SDec)
    (hTag : Γ.Has "lk_obj_tag" lkObjTagSpec) (hDelta : Γ.Has "lk_tc_is_delta" SDelta)
    (hGet : Γ.Has "lk_ctor_get" lkCtorGetSpec) (hSync : Γ.Has "lk_tc_sync_env" lkTcSyncEnvSpec)
    (hMapFind : Γ.Has "lk_expr_map_find" SMapFind) (hSetErr : Γ.Has "lk_tc_set_err" lkTcSetErrSpec)
    (hInc : Γ.Has "lk_inc" lkIncSpec) (hVal : Γ.Has "lk_cinfo_value_or_null" lkCinfoValueOrNullSpec)
    (hLps : Γ.Has "lk_cinfo_lparams" (lkCinfoCValFieldSpec 1))
    (hInstLp : Γ.Has "lk_expr_instantiate_lparams" SInstLp)
    (hMapIns : Γ.Has "lk_expr_map_insert" SMapIns) (hDec : Γ.Has "lk_dec" SDec) :
    ∀ xs m Q X, lkTcUnfoldCoreLiveSpec SDelta SMapFind SInstLp SMapIns SDec xs m Q X →
      Func.wp Γ lk_tc_unfold_definition_core.body xs m Q X := by
  dsimp [lk_tc_unfold_definition_core]; rintro ⟨tc, e, ⟨⟩⟩ m Q X hspec
  unfold Func.wp lk_tc_unfold_definition_core_body; dsimp only [lkTcUnfoldCoreLiveSpec] at hspec
  refine wp_call_m hTag lkObjTagSpec_mono hspec fun (t, ()) _ h1 => ?_; dsimp only at h1
  by_cases ht : t ≠ 4#32
  · rw [ite_eq_left ht] at h1; sym => fsteps
  · rw [ite_eq_right ht] at h1; have ht4 : t = 4#32 := Decidable.of_not_not ht; subst ht4
    sym => fsteps_nogrp; ftactic =>
      refine wp_call_m hDelta hDeltaM h1 fun (ci, ()) _ h2 => ?_; dsimp only at h2
      by_cases hci : ci = 0#64
      · rw [ite_eq_left hci] at h2; subst hci; sym => fsteps
      · rw [ite_eq_right hci] at h2; rcases h2 with ⟨st, rt, pool, R, hm, h3⟩
        sym => fsteps_nogrp; ftactic =>
          refine wp_call_m hGet lkCtorGetSpec_mono h3 fun (us, ()) _ h4 => ?_; dsimp only at h4
          by_cases hsc : (us &&& 1#64) = 0#64
          · rw [ite_eq_left hsc] at h4; clear hm R; sym => fsteps; ftactic =>
              refine wp_call_m hSync lkTcSyncEnvSpec_mono h4 fun () _ h4' => ?_
              sym => fsteps; ftactic =>
                refine wp_call_m hMapFind hMapFindM h4' fun (hit, ()) _ h5 => ?_; dsimp only at h5
                by_cases h2h : hit = 2#64
                · rw [ite_eq_left h2h] at h5; subst h2h; sym => fsteps_nogrp; ftactic =>
                    exact wp_call_m hSetErr lkTcSetErrSpec_mono h5 fun () _ h => by sym => fsteps
                · rw [ite_eq_right h2h] at h5
                  by_cases hne0 : hit ≠ 0#64
                  · rw [ite_eq_left hne0] at h5; sym => fsteps_nogrp; ftactic =>
                      exact wp_call_m hInc lkIncSpec_mono h5 fun () _ h => by sym => fsteps
                  · rw [ite_eq_right hne0] at h5
                    have hh0 : hit = 0#64 := Decidable.of_not_not hne0; subst hh0
                    sym => fsteps_nogrp; ftactic =>
                      refine wp_call_m hVal lkCinfoValueOrNullSpec_mono h5 fun (val, ()) _ h6 => ?_
                      refine wp_call_m hLps (lkCinfoCValFieldSpec_mono 1) h6 fun (lps, ()) _ h7 =>
                        ?_
                      refine wp_call_m hInstLp hInstLpM h7 fun (res, ()) _ h8 => ?_
                      dsimp only at h8
                      by_cases hr0 : res = 0#64
                      · rw [ite_eq_left hr0] at h8; subst hr0; sym => fsteps_nogrp; ftactic =>
                          exact wp_call_m hSetErr lkTcSetErrSpec_mono h8 fun () _ h => by
                            sym => fsteps
                      · rw [ite_eq_right hr0] at h8; sym => fsteps_nogrp; ftactic =>
                          refine wp_call_m hMapIns hMapInsM h8 fun (ins, ()) _ h9 => ?_
                          dsimp only at h9
                          by_cases hi2 : ins = 2#32
                          · rw [ite_eq_left hi2] at h9; subst hi2; sym => fsteps_nogrp; ftactic =>
                              refine wp_call_m hDec hDecM h9 fun _ _ h10 => ?_
                              exact wp_call_m hSetErr lkTcSetErrSpec_mono h10 fun () _ h => by
                                sym => fsteps
                          · rw [ite_eq_right hi2] at h9; sym => fsteps
          · rw [ite_eq_right hsc] at h4; sym => fsteps; ftactic =>
              refine wp_call_m hVal lkCinfoValueOrNullSpec_mono h4 fun (val, ()) _ h5 => ?_
              exact wp_call_m hInc lkIncSpec_mono h5 fun () _ h => by sym => fsteps

/-- Parametric live-`SDec`/`SRevApp` WP spec for `lk_tc_unfold_definition(tc, e)`
(`TypeChecker/State.lean:1290`), matching `lk_sf_tc_unfold_definition` without Mode-V hooks. -/
@[expose] def lkTcUnfoldDefinitionLiveSpec
    (SUnfoldCore : Spec [i64, i64] [i64]) (SDec : Spec [i64, i64] [i32])
    (SRevApp : Spec [i64, i64, i64, i64] [i64]) : Spec [i64, i64] [i64] :=
  fun (tc, e, ()) m Q _ =>
    lkCps lkObjTagSpec (e, ()) (fun (t, ()) m1 =>
      if t = 5#32 then
        lkCps lkExprGetAppFnSpec (e, ()) (fun (f0, ()) =>
        lkCps SUnfoldCore (tc, f0, ()) (fun (f, ()) m2 =>
          if f = 0#64 then Q (0#64, ()) m2
          else ∃ st rt R0, (cell64 tc st ⋆ cell64 st rt ⋆ R0) m2 ∧
            lkCps lkExprGetAppNumArgsSpec (e, ()) (fun (n, ()) m3 =>
              let cont (data sz ret : BitVec 64) (m4 : Mem 64) : Prop :=
                if ret = 0#64 then
                  lkCps lkTcSetErrSpec (tc, 15#32, 0#64, 0#64, 0#64, ()) (fun () =>
                  lkCps lkTcU64VecFreeSpec (rt, data, ()) (fun () =>
                  lkCps SDec (rt, f, ()) (fun _ m7 => Q (0#64, ()) m7))) m4
                else
                  lkCps SRevApp (rt, f, data, sz, ()) (fun (out, ()) m5 =>
                    if out = 0#64 then
                      lkCps lkTcSetErrSpec (tc, 15#32, 0#64, 0#64, 0#64, ()) (fun () =>
                      lkCps lkTcU64VecFreeSpec (rt, data, ()) (fun () =>
                      lkCps SDec (rt, 1#64, ()) (fun _ m8 => Q (0#64, ()) m8))) m5
                    else
                      lkCps lkTcU64VecFreeSpec (rt, data, ()) (fun () =>
                      lkCps SDec (rt, 1#64, ()) (fun _ m7 => Q (out, ()) m7)) m5) m4
              if n = 0#64 then cont 0#64 0#64 e m3
              else lkCps lkTcU64VecAllocSpec (rt, 0#64, n, ()) (fun (raw, ()) m4 =>
                if raw = 0#64 then cont 0#64 0#64 0#64 m4
                else lkCps lkTcU64VecFillRevSpec (e, raw, n, ()) (fun (hd, ()) m5 =>
                  cont raw n hd m5) m4) m3) m2)) m1
      else lkCps SUnfoldCore (tc, e, ()) Q m1) m

theorem lk_tc_unfold_definition_live_wp (Γ : Env)
    (SUnfoldCore : Spec [i64, i64] [i64]) (hUCoreM : SpecMono SUnfoldCore)
    (SDec : Spec [i64, i64] [i32]) (hDecM : SpecMono SDec)
    (SRevApp : Spec [i64, i64, i64, i64] [i64]) (hRevAppM : SpecMono SRevApp)
    (hTag : Γ.Has "lk_obj_tag" lkObjTagSpec)
    (hFn : Γ.Has "lk_expr_get_app_fn" lkExprGetAppFnSpec)
    (hUCore : Γ.Has "lk_tc_unfold_definition_core" SUnfoldCore)
    (hNargs : Γ.Has "lk_expr_get_app_num_args" lkExprGetAppNumArgsSpec)
    (hVAlloc : Γ.Has "lk_tc_u64_vec_alloc" lkTcU64VecAllocSpec)
    (hVFill : Γ.Has "lk_tc_u64_vec_fill_rev" lkTcU64VecFillRevSpec)
    (hSetErr : Γ.Has "lk_tc_set_err" lkTcSetErrSpec)
    (hVFree : Γ.Has "lk_tc_u64_vec_free" lkTcU64VecFreeSpec)
    (hDec : Γ.Has "lk_dec" SDec)
    (hRevApp : Γ.Has "lk_apply_rev_args" SRevApp) :
    ∀ xs m Q X, lkTcUnfoldDefinitionLiveSpec SUnfoldCore SDec SRevApp xs m Q X →
      Func.wp Γ lk_tc_unfold_definition.body xs m Q X := by
  dsimp [lk_tc_unfold_definition]; rintro ⟨tc, e, ⟨⟩⟩ m Q X hspec
  unfold Func.wp lk_tc_unfold_definition_body
  dsimp only [lkTcUnfoldDefinitionLiveSpec] at hspec
  refine wp_call_m hTag lkObjTagSpec_mono hspec fun (t, ()) _ h1 => ?_; dsimp only at h1
  by_cases h5 : t = 5#32
  · rw [ite_eq_left h5] at h1; subst h5
    sym => fsteps_nogrp; ftactic =>
      refine wp_call_m hFn lkExprGetAppFnSpec_mono h1 fun (f0, ()) _ h2 => ?_
      refine wp_call_m hUCore hUCoreM h2 fun (f, ()) _ h3 => ?_; dsimp only at h3
      by_cases hf0 : f = 0#64
      · rw [ite_eq_left hf0] at h3; subst hf0; sym => fsteps
      · rw [ite_eq_right hf0] at h3
        rcases h3 with ⟨st, rt, R0, hm2, h3⟩
        sym => fsteps_nogrp; ftactic =>
          rintro ⟨_Jc, ⟨⟩⟩ ⟨hJc, _⟩; dsimp only [Blocks.get] at hJc
          have hCont : ∀ data sz cap ret m4,
              (if ret = 0#64 then
                lkCps lkTcSetErrSpec (tc, 15#32, 0#64, 0#64, 0#64, ()) (fun () =>
                lkCps lkTcU64VecFreeSpec (rt, data, ()) (fun () =>
                lkCps (as := [i64, i64]) (bs := [i32]) SDec (rt, f, ())
                  (fun _ m7 => Q (0#64, ()) m7))) m4
              else
                lkCps (as := [i64, i64, i64, i64]) (bs := [i64]) SRevApp (rt, f, data, sz, ())
                  (fun (out, ()) m5 =>
                    if out = 0#64 then
                      lkCps lkTcSetErrSpec (tc, 15#32, 0#64, 0#64, 0#64, ()) (fun () =>
                      lkCps lkTcU64VecFreeSpec (rt, data, ()) (fun () =>
                      lkCps (as := [i64, i64]) (bs := [i32]) SDec (rt, 1#64, ())
                        (fun _ m8 => Q (0#64, ()) m8))) m5
                    else
                      lkCps lkTcU64VecFreeSpec (rt, data, ()) (fun () =>
                      lkCps (as := [i64, i64]) (bs := [i32]) SDec (rt, 1#64, ())
                        (fun _ m7 => Q (out, ()) m7)) m5) m4) →
              _Jc (rt, data, sz, cap, ret, ()) m4 := by
            intro data sz cap ret m4 hC; apply hJc
            by_cases hr0 : ret = 0#64
            · rw [ite_eq_left hr0] at hC; subst hr0
              sym => fsteps_nogrp; ftactic =>
                refine wp_call_m hSetErr lkTcSetErrSpec_mono hC fun () _ h => ?_
                refine wp_call_m hVFree lkTcU64VecFreeSpec_mono h fun () _ h => ?_
                exact wp_call_m hDec hDecM h fun _ _ h => by sym => fsteps
            · rw [ite_eq_right hr0] at hC
              sym => fsteps_nogrp; ftactic =>
                refine wp_call_m hRevApp hRevAppM hC fun (out, ()) _ h => ?_; dsimp only at h
                by_cases ho0 : out = 0#64
                · rw [ite_eq_left ho0] at h; subst ho0
                  sym => fsteps_nogrp; ftactic =>
                    refine wp_call_m hSetErr lkTcSetErrSpec_mono h fun () _ h => ?_
                    refine wp_call_m hVFree lkTcU64VecFreeSpec_mono h fun () _ h => ?_
                    exact wp_call_m hDec hDecM h fun _ _ h => h
                · rw [ite_eq_right ho0] at h
                  sym => fsteps_nogrp; ftactic =>
                    refine wp_call_m hVFree lkTcU64VecFreeSpec_mono h fun () _ h => ?_
                    exact wp_call_m hDec hDecM h fun _ _ h => h
          clear hJc
          refine wp_call_m hNargs lkExprGetAppNumArgsSpec_mono h3 fun (n, ()) m3 h4 => ?_
          dsimp only at h4
          by_cases hn0 : n = 0#64
          · rw [ite_eq_left hn0] at h4; subst hn0
            have hg := hCont 0#64 0#64 0#64 e m3 h4; clear hCont; sym => fsteps
          · rw [ite_eq_right hn0] at h4
            have hgt0 : (0#64 : BitVec 64).ult n = true := by
              unfold BitVec.ult; simp only [BitVec.toNat_ofNat, Nat.zero_mod, decide_eq_true_eq]
              cases h : n.toNat with
              | zero => exact absurd (BitVec.eq_of_toNat_eq (by simpa using h)) hn0
              | succ _ => exact Nat.succ_pos _
            sym => fsteps_nogrp; ftactic =>
              rintro ⟨_Jf, ⟨⟩⟩ ⟨hJf, _⟩; dsimp only [Blocks.get] at hJf
              sym => fsteps; ftactic =>
                refine wp_call_m hVAlloc lkTcU64VecAllocSpec_mono h4 fun (raw, ()) m4 h5 => ?_
                dsimp only at h5
                by_cases hraw0 : raw = 0#64
                · rw [ite_eq_left hraw0] at h5; subst hraw0
                  have hg := hCont 0#64 0#64 0#64 0#64 m4 h5; clear hCont hJf; sym => fsteps
                · rw [ite_eq_right hraw0] at h5
                  have hg : _Jf (raw, n, ()) m4 := by
                    apply hJf
                    refine wp_call_m hVFill lkTcU64VecFillRevSpec_mono h5 fun (hd, ()) m5 h6 => ?_
                    exact hCont raw n n hd m5 h6
                  clear hCont hJf; sym => fsteps
  · rw [ite_eq_right h5] at h1
    sym => fsteps_nogrp; ftactic =>
      exact wp_call_m hUCore hUCoreM h1 fun _ _ h => h

@[expose] def lkTcIsNatSuccLiveSpec (SNatSub : Spec [i64, i64, i64, i64] [i64])
    (SLitNat SMkLit : Spec [i64, i64] [i64]) : Spec [i64, i64] [i64] :=
  fun (tc, e, ()) m Q _ =>
    ∃ (st rt pool : BitVec 64) (R : Mem 64 → Prop),
      (cell64 tc st ⋆ cell64 st rt ⋆ cell64 (st + 8#64) pool ⋆ R) m ∧
      lkCps lkObjTagSpec (e, ()) (fun (t, ()) m1 =>
        if t = 9#32 then
          lkCps lkCtorGetSpec (e, 0#32, ()) (fun (lit, ()) =>
            lkCps lkObjTagSpec (lit, ()) (fun (lt, ()) m3 =>
              if lt = 0#32 then
                lkCps lkCtorGetSpec (lit, 0#32, ()) (fun (val, ()) m4 =>
                  if val = 1#64 then Q (0#64, ()) m4
                  else lkCps SNatSub (rt, pool, val, 3#64, ()) (fun (pred, ()) m5 =>
                    if pred = 0#64 then
                      lkCps lkTcSetErrSpec (tc, 15#32, 0#64, 0#64, 0#64, ())
                        (fun () m6 => Q (0#64, ()) m6) m5
                    else lkCps SLitNat (rt, pred, ()) (fun (plit, ()) m6 =>
                      if plit = 0#64 then
                        lkCps lkTcSetErrSpec (tc, 15#32, 0#64, 0#64, 0#64, ())
                          (fun () m7 => Q (0#64, ()) m7) m6
                      else lkCps SMkLit (rt, plit, ()) (fun (pe, ()) m7 =>
                        if pe = 0#64 then
                          lkCps lkTcSetErrSpec (tc, 15#32, 0#64, 0#64, 0#64, ())
                            (fun () m8 => Q (0#64, ()) m8) m7
                        else Q (pe, ()) m7) m6) m5) m4) m3
              else Q (0#64, ()) m3)) m1
        else if t = 5#32 then
          lkCps lkCtorGetSpec (e, 0#32, ()) (fun (fn, ()) =>
            lkCps lkObjTagSpec (fn, ()) (fun (ft, ()) m3 =>
              if ft = 4#32 then
                lkCps lkCtorGetSpec (fn, 0#32, ()) (fun (nm, ()) =>
                  lkCps lkNameIsNatOpSpec (nm, ()) (fun (op, ()) m5 =>
                    if op = 1#32 then
                      lkCps lkCtorGetSpec (fn, 1#32, ()) (fun (us, ()) m6 =>
                        if (us &&& 1#64) ≠ 0#64 then
                          lkCps lkCtorGetSpec (e, 1#32, ()) (fun (arg, ()) =>
                            lkCps lkIncSpec (arg, ()) (fun () m8 => Q (arg, ()) m8)) m6
                        else Q (0#64, ()) m6) m5
                    else Q (0#64, ()) m5)) m3
              else Q (0#64, ()) m3)) m1
        else Q (0#64, ()) m1) m

theorem lk_tc_is_nat_succ_live_wp (Γ : Env)
    (SNatSub : Spec [i64, i64, i64, i64] [i64]) (hNatSubM : SpecMono SNatSub)
    (SLitNat : Spec [i64, i64] [i64]) (hLitNatM : SpecMono SLitNat)
    (SMkLit : Spec [i64, i64] [i64]) (hMkLitM : SpecMono SMkLit)
    (hTag : Γ.Has "lk_obj_tag" lkObjTagSpec) (hGet : Γ.Has "lk_ctor_get" lkCtorGetSpec)
    (hNatSub : Γ.Has "lk_nat_sub" SNatSub) (hSetErr : Γ.Has "lk_tc_set_err" lkTcSetErrSpec)
    (hLitNat : Γ.Has "lk_lit_mk_nat" SLitNat) (hMkLit : Γ.Has "lk_expr_mk_lit" SMkLit)
    (hNatOp : Γ.Has "lk_name_is_nat_op" lkNameIsNatOpSpec) (hInc : Γ.Has "lk_inc" lkIncSpec) :
    ∀ xs m Q X, lkTcIsNatSuccLiveSpec SNatSub SLitNat SMkLit xs m Q X →
      Func.wp Γ lk_tc_is_nat_succ.body xs m Q X := by
  dsimp [lk_tc_is_nat_succ]; rintro ⟨tc, e, ⟨⟩⟩ m Q X ⟨st, rt, pool, R, hm, hspec⟩
  unfold Func.wp lk_tc_is_nat_succ_body
  sym => fsteps_nogrp; ftactic =>
    refine wp_call_m hTag lkObjTagSpec_mono hspec fun (t, ()) _ h1 => ?_; dsimp only at h1
    by_cases h9 : t = 9#32
    · rw [ite_eq_left h9] at h1; subst h9; sym => fsteps_nogrp; ftactic =>
        refine wp_call_m hGet lkCtorGetSpec_mono h1 fun (lit, ()) _ h2 => ?_
        rintro ⟨_J0, ⟨⟩⟩ ⟨hJ0, _⟩; dsimp only [Blocks.get] at hJ0
        refine wp_call_m hTag lkObjTagSpec_mono h2 fun (lt, ()) _ h3 => ?_; dsimp only at h3
        by_cases hl0 : lt = 0#32
        · rw [ite_eq_left hl0] at h3; subst hl0; sym => fsteps_nogrp; ftactic =>
            refine wp_call_m hGet lkCtorGetSpec_mono h3 fun (val, ()) _ h4 => ?_; dsimp only at h4
            by_cases hv1 : val = 1#64
            · rw [ite_eq_left hv1] at h4; subst hv1
              have hgo := hJ0 () _ h4; clear hJ0; sym => fsteps
            · rw [ite_eq_right hv1] at h4; sym => fsteps_nogrp; ftactic =>
                refine wp_call_m hNatSub hNatSubM h4 fun (pred, ()) _ h5 => ?_; dsimp only at h5
                by_cases hp0 : pred = 0#64
                · rw [ite_eq_left hp0] at h5; subst hp0; clear hJ0; sym => fsteps_nogrp; ftactic =>
                    exact wp_call_m hSetErr lkTcSetErrSpec_mono h5 fun () _ h => by sym => fsteps
                · rw [ite_eq_right hp0] at h5; sym => fsteps_nogrp; ftactic =>
                    refine wp_call_m hLitNat hLitNatM h5 fun (plit, ()) _ h6 => ?_; dsimp only at h6
                    by_cases hpl0 : plit = 0#64
                    · rw [ite_eq_left hpl0] at h6; subst hpl0; clear hJ0
                      sym => fsteps_nogrp; ftactic =>
                        exact wp_call_m hSetErr lkTcSetErrSpec_mono h6 fun () _ h => by
                          sym => fsteps
                    · rw [ite_eq_right hpl0] at h6; sym => fsteps_nogrp; ftactic =>
                        refine wp_call_m hMkLit hMkLitM h6 fun (pe, ()) _ h7 => ?_
                        dsimp only at h7; clear hJ0
                        by_cases hpe0 : pe = 0#64
                        · rw [ite_eq_left hpe0] at h7; subst hpe0; sym => fsteps; ftactic =>
                            exact wp_call_m hSetErr lkTcSetErrSpec_mono h7 fun () _ h => by
                              sym => fsteps
                        · rw [ite_eq_right hpe0] at h7; sym => fsteps
        · rw [ite_eq_right hl0] at h3; have hgo := hJ0 () _ h3; clear hJ0; sym => fsteps
    · rw [ite_eq_right h9] at h1
      by_cases h5 : t = 5#32
      · rw [ite_eq_left h5] at h1; subst h5; sym => fsteps; ftactic =>
          refine wp_call_m hGet lkCtorGetSpec_mono h1 fun (fn, ()) _ h2 => ?_
          refine wp_call_m hTag lkObjTagSpec_mono h2 fun (ft, ()) _ h3 => ?_; dsimp only at h3
          by_cases hf4 : ft = 4#32
          · rw [ite_eq_left hf4] at h3; subst hf4; sym => fsteps; ftactic =>
              refine wp_call_m hGet lkCtorGetSpec_mono h3 fun (nm, ()) _ h4 => ?_
              refine wp_call_m hNatOp lkNameIsNatOpSpec_mono' h4 fun (op, ()) _ h5' => ?_
              dsimp only at h5'
              by_cases hop : op = 1#32
              · rw [ite_eq_left hop] at h5'; subst hop; sym => fsteps; ftactic =>
                  refine wp_call_m hGet lkCtorGetSpec_mono h5' fun (us, ()) _ h6 => ?_
                  dsimp only at h6
                  by_cases hsc : (us &&& 1#64) ≠ 0#64
                  · rw [ite_eq_left hsc] at h6; sym => fsteps; ftactic =>
                      refine wp_call_m hGet lkCtorGetSpec_mono h6 fun (arg, ()) _ h7 => ?_
                      exact wp_call_m hInc lkIncSpec_mono h7 fun () _ h => by sym => fsteps
                  · rw [ite_eq_right hsc] at h6
                    have hsc0 : (us &&& 1#64) = 0#64 := Decidable.of_not_not hsc; sym => fsteps
              · rw [ite_eq_right hop] at h5'; sym => fsteps
          · rw [ite_eq_right hf4] at h3; sym => fsteps
      · rw [ite_eq_right h5] at h1; sym => fsteps

@[expose] def lkLitTypeLiveSpec (SMkStr SMkConst : Spec [i64, i64, i64] [i64]) :
    Spec [i64, i64] [i64] :=
  fun (rt, lit, ()) m Q _ =>
    lkCps lkObjTagSpec (lit, ()) (fun (tag, ()) m0 =>
      let bs := lkLitTypeBytes tag; let total := 32 + (bs.length + 1)
      ∃ (regs : List RegionEntry) (live : AllocMap) (rm : LkRtMeta) (R : Mem 64 → Prop),
        (MultiHeapInv rt regs live ⋆ lkRtMetaMem rt rm ⋆ R) m0 ∧
        (∀ m1, MultiMayOom regs total →
          (MultiHeapInv rt regs live ⋆ lkRtMetaMem rt rm ⋆ R) m1 → Q (0#64, ()) m1) ∧
        (∀ (s : BitVec 64) (regs1 : List RegionEntry) (capS : Nat) (m2 : Mem 64),
          SameRegionsGeom regs regs1 → s ≠ 0#64 → s.toNat % 16 = 0 → isTaggedScalar s = false →
          total ≤ capS → capS = allocCap total → 16 ≤ capS → capS % 16 = 0 →
          s.toNat + capS < 2 ^ 64 → live s = none →
          (MultiHeapInv rt regs1 (live.insert s capS) ⋆
           lkRtMetaMem rt { rm with liveObjs := (BitVec.ofNat 64 rm.liveObjs + 1#64).toNat } ⋆
           LkHeapObj.atPtr s (lkFreshAsciiStrObj bs capS) ⋆ R) m2 →
          lkCps SMkStr (rt, 1#64, s, ()) (fun (nm, ()) m3 =>
            if nm = 0#64 then Q (0#64, ()) m3 else lkCps SMkConst (rt, nm, 1#64, ()) Q m3) m2)) m

theorem lk_lit_type_live_wp (Γ : Env)
    (SMkStr : Spec [i64, i64, i64] [i64]) (hMkStrM : SpecMono SMkStr)
    (SMkConst : Spec [i64, i64, i64] [i64]) (hMkConstM : SpecMono SMkConst)
    (hTag : Γ.Has "lk_obj_tag" lkObjTagSpec) (hAllocStr : Γ.Has "lk_alloc_string" lkAllocStringSpec)
    (hMkStr : Γ.Has "lk_name_mk_str" SMkStr) (hMkConst : Γ.Has "lk_expr_mk_const" SMkConst) :
    ∀ xs m Q X, lkLitTypeLiveSpec SMkStr SMkConst xs m Q X →
      Func.wp Γ lk_lit_type.body xs m Q X := by
  dsimp [lk_lit_type]; rintro ⟨rt, lit, ⟨⟩⟩ m Q X hspec
  unfold Func.wp lk_lit_type_body; dsimp only [lkLitTypeLiveSpec] at hspec
  refine wp_join_state1 (α := BitVec 64) (t := i64) (fun s => s)
    (fun s m2 => lkCps (as := [i64, i64, i64]) (bs := [i64]) SMkStr (rt, 1#64, s, ())
      (fun (nm, ()) m3 =>
        if nm = 0#64 then Q (0#64, ()) m3
        else lkCps (as := [i64, i64, i64]) (bs := [i64]) SMkConst (rt, nm, 1#64, ()) Q m3) m2) ?_ ?_
  · rintro _J s m2 hnm; dsimp only [Blocks.get]
    refine wp_call_m hMkStr hMkStrM hnm fun (nm, ()) m3 h3 => ?_; dsimp only at h3
    by_cases h0 : nm = 0#64
    · rw [ite_eq_left h0] at h3; subst h0; sym => fsteps
    · rw [ite_eq_right h0] at h3; sym => fsteps_nogrp; ftactic =>
        exact wp_call_m hMkConst hMkConstM h3 fun _ _ h => h
  · intro J hJ
    refine wp_call_m hTag lkObjTagSpec_mono hspec
      fun (tag, ()) m0 ⟨regs, live, rm, R, hm0, hOom, hCont⟩ => ?_
    by_cases hnat : tag = 0#32
    · subst hnat; have hbs : lkLitTypeBytes 0#32 = [78, 97, 116] := rfl; rw [hbs] at hOom hCont
      sym => fsteps_nogrp; ftactic =>
      apply wp_call_of_spec; apply hAllocStr; dsimp only [vals, Arg.val, lkAllocStringSpec]
      rw [ite_eq_right (by decide)]; refine ⟨regs, live, rm, R, hm0, fun s m1 hres => ?_⟩
      rcases hres with ⟨rfl, hoom, hm1⟩ |
        ⟨regs1, capS, hgeom, hs_ne, hs_al, hs_ns, hle, hac, h16, hcal, hfit, hnone, hm1⟩
      · have hQ0 := hOom m1 hoom hm1; sym => fsteps; tactic => exact hQ0
      · let rm1 : LkRtMeta := { rm with liveObjs := (BitVec.ofNat 64 rm.liveObjs + 1#64).toNat }
        have hm1s : (region (s + 32#64) 3 ⋆ (MultiHeapInv rt regs1 (AllocMap.insert live s capS) ⋆
            lkRtMetaMem rt rm1 ⋆ LeanObjHdr.bytesRep.atPtr s lkMkStringHdr ⋆
            cell64 (s + 8#64) 4#64 ⋆ cell64 (s + 16#64) 4#64 ⋆ cell64 (s + 24#64) 3#64 ⋆
            cell (t := i8) (s + 32#64 + 3#64) 0#8 ⋆
            region (s + 36#64) (capS - 36) ⋆ R)) m1 := by
          change (MultiHeapInv rt regs1 (AllocMap.insert live s capS) ⋆ lkRtMetaMem rt rm1 ⋆
            LeanObjHdr.bytesRep.atPtr s lkMkStringHdr ⋆ cell64 (s + 8#64) 4#64 ⋆
            cell64 (s + 16#64) 4#64 ⋆ cell64 (s + 24#64) 3#64 ⋆ region (s + 32#64) 3 ⋆
            cell (t := i8) (s + 32#64 + 3#64) 0#8 ⋆ region (s + 36#64) (capS - 36) ⋆ R) m1 at hm1
          fperm hm1
        obtain ⟨v0, v1, v2, hm1'⟩ := region3_to_cells8 hm1s
        have hadd0 : s + 32#64 + 0#64 = s + 32#64 := BitVec.add_zero _; clear hm1 hm1s
        sym => fsteps; tactic =>
          rename_i m2 hm2
          refine hCont s regs1 capS m2 hgeom hs_ne hs_al hs_ns hle hac h16 hcal hfit hnone ?_
          unfold LkHeapObj.atPtr lkFreshAsciiStrObj LkObjPayload.atPtr
          simp only [List.cons_append, List.nil_append, List.length]
          repeat (rw [bytes_u8_cons _ _ _ (by simp)])
          rw [bytes_nil, sep_emp,
            bv_add_assoc_eq (s + 32#64) 1#64 1#64 2#64 rfl,
            bv_add_assoc_eq (s + 32#64) 2#64 1#64 3#64 rfl]
          have hEq3 : (32 + (0 + 1 + 1 + 1 + 1) : Nat) = 36 := rfl
          have hEq4 : (0 + 1 + 1 + 1 + 1 : Nat) = 4 := rfl
          have hEq3' : (0 + 1 + 1 + 1 : Nat) = 3 := rfl
          rw [hEq3, hEq4, hEq3']; fperm hm2
    · have hbs : lkLitTypeBytes tag = [83, 116, 114, 105, 110, 103] := by
        unfold lkLitTypeBytes; rw [ite_eq_right hnat]
      rw [hbs] at hOom hCont; sym => fsteps_nogrp; ftactic =>
      apply wp_call_of_spec; apply hAllocStr; dsimp only [vals, Arg.val, lkAllocStringSpec]
      rw [ite_eq_right (by decide)]; refine ⟨regs, live, rm, R, hm0, fun s m1 hres => ?_⟩
      rcases hres with ⟨rfl, hoom, hm1⟩ |
        ⟨regs1, capS, hgeom, hs_ne, hs_al, hs_ns, hle, hac, h16, hcal, hfit, hnone, hm1⟩
      · have hQ0 := hOom m1 hoom hm1; sym => fsteps; tactic => exact hQ0
      · let rm1 : LkRtMeta := { rm with liveObjs := (BitVec.ofNat 64 rm.liveObjs + 1#64).toNat }
        have hm1s : (region (s + 32#64) 6 ⋆ (MultiHeapInv rt regs1 (AllocMap.insert live s capS) ⋆
            lkRtMetaMem rt rm1 ⋆ LeanObjHdr.bytesRep.atPtr s lkMkStringHdr ⋆
            cell64 (s + 8#64) 7#64 ⋆ cell64 (s + 16#64) 7#64 ⋆ cell64 (s + 24#64) 6#64 ⋆
            cell (t := i8) (s + 32#64 + 6#64) 0#8 ⋆
            region (s + 39#64) (capS - 39) ⋆ R)) m1 := by
          change (MultiHeapInv rt regs1 (AllocMap.insert live s capS) ⋆ lkRtMetaMem rt rm1 ⋆
            LeanObjHdr.bytesRep.atPtr s lkMkStringHdr ⋆ cell64 (s + 8#64) 7#64 ⋆
            cell64 (s + 16#64) 7#64 ⋆ cell64 (s + 24#64) 6#64 ⋆ region (s + 32#64) 6 ⋆
            cell (t := i8) (s + 32#64 + 6#64) 0#8 ⋆ region (s + 39#64) (capS - 39) ⋆ R) m1 at hm1
          fperm hm1
        obtain ⟨v0, v1, v2, ha⟩ := region3_to_cells8
          (region_split_r (n1 := 3) (n2 := 3) (n := 6) (by decide) (by decide) hm1s)
        obtain ⟨v3, v4, v5, hb⟩ := region3_to_cells8 (p := s + 32#64 + 3#64) (by fperm ha)
        rw [bv_add_assoc_eq (s + 32#64) 3#64 1#64 4#64 rfl,
          bv_add_assoc_eq (s + 32#64) 3#64 2#64 5#64 rfl] at hb
        have hadd0 : s + 32#64 + 0#64 = s + 32#64 := BitVec.add_zero _; clear hm1 hm1s ha
        sym => fsteps; tactic =>
          rename_i m2 hm2
          refine hCont s regs1 capS m2 hgeom hs_ne hs_al hs_ns hle hac h16 hcal hfit hnone ?_
          unfold LkHeapObj.atPtr lkFreshAsciiStrObj LkObjPayload.atPtr
          simp only [List.cons_append, List.nil_append, List.length]
          repeat (rw [bytes_u8_cons _ _ _ (by simp)])
          rw [bytes_nil, sep_emp,
            bv_add_assoc_eq (s + 32#64) 1#64 1#64 2#64 rfl,
            bv_add_assoc_eq (s + 32#64) 2#64 1#64 3#64 rfl,
            bv_add_assoc_eq (s + 32#64) 3#64 1#64 4#64 rfl,
            bv_add_assoc_eq (s + 32#64) 4#64 1#64 5#64 rfl,
            bv_add_assoc_eq (s + 32#64) 5#64 1#64 6#64 rfl]
          have hEq39 : (32 + (0 + 1 + 1 + 1 + 1 + 1 + 1 + 1) : Nat) = 39 := rfl
          have hEq7 : (0 + 1 + 1 + 1 + 1 + 1 + 1 + 1 : Nat) = 7 := rfl
          have hEq6 : (0 + 1 + 1 + 1 + 1 + 1 + 1 : Nat) = 6 := rfl
          rw [hEq39, hEq7, hEq6]; fperm hm2

end

/-! ## 2. `#assert_std3` Axiom Hygiene Guards (100% Direct Public Coverage) -/

#assert_std3 LkBufDisjH
#assert_std3 LkMapHeapWf
#assert_std3 lkExprMapFindLiveSpec
#assert_std3 lk_expr_map_find_live_wp
#assert_std3 lkExprMapInsertAfterLiveSpec
#assert_std3 lkExprMapInsertLiveSpec
#assert_std3 lk_expr_map_insert_live_wp
#assert_std3 lkExprPsetContainsOrderedLiveSpec
#assert_std3 lk_expr_pset_contains_ordered_live_wp
#assert_std3 lkExprPsetContainsLiveSpec
#assert_std3 lk_expr_pset_contains_live_wp
#assert_std3 lkExprPsetInsertLiveSpec
#assert_std3 lk_expr_pset_insert_live_wp
#assert_std3 lkApplyRevArgsLiveLoop
#assert_std3 lkApplyRevArgsLiveSpec
#assert_std3 lkApplyRevArgsLiveSpec_mono
#assert_std3 lk_apply_rev_args_live_wp
#assert_std3 lkTcUnfoldCoreLiveSpec
#assert_std3 lk_tc_unfold_definition_core_live_wp
#assert_std3 lkTcUnfoldDefinitionLiveSpec
#assert_std3 lk_tc_unfold_definition_live_wp
#assert_std3 lkTcIsNatSuccLiveSpec
#assert_std3 lk_tc_is_nat_succ_live_wp
#assert_std3 lkLitTypeLiveSpec
#assert_std3 lk_lit_type_live_wp

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpMaps
