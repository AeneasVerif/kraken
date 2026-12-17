/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpBase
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
# Concrete `UnivHeapDen`-Backed Live Map/PSet WPs & Structural Invariants (`UnivTcCicEnvWpMaps`)

Architecture-free (`0` ISA imports, `XPost := False`, `<= std3`, `0` `sorry`, `0` `maxHeartbeats`,
direct `#assert_std3` on 100% of public declarations) core live-WP and state-invariant layer for
`SingleFile/UnivTcCicEnvWp`:

1. **Tracked-Heap (`SfHeapCore` / `LkLiveHeapInvCore`) Compiled FrameCalc WPs**:
   - `lk_expr_map_find`, `lk_expr_map_insert`, `lk_expr_pset_contains_ordered`,
     `lk_expr_pset_contains`, `lk_expr_pset_insert` directly over `LkLiveHeapInvCore` +
     `LiveExprIn` (ZERO raw-memory `LkExprMemDet mR`, ZERO `LkTwoZoneInv` `↔` cache obstruction!).
   - Live-`SfDecLiveSpec` compiled WPs for `lk_apply_rev_args`, `lk_tc_unfold_definition_core`,
     `lk_tc_is_nat_succ`, and `lk_lit_type`.
2. **Pure CIC Metatheory & Unfold Soundness (`SfTcCicEnvMeta`, `lkUnfoldConst_isDefEq`,
   `lkUnfoldAppSpine_isDefEq`)**.
3. **Concrete `SfTcCicInvAt` / `SfTcCicInv` & All `11` Structural Invariants**.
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
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpBase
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

/-- Relational tracked-heap WP spec for `lk_expr_map_find(rt, pool, m, key)`. -/
@[expose] def lkExprMapFindLiveSpec : Spec [i64, i64, i64, i64] [i64] :=
  fun (rt, _pool, p, key, ()) m Q _ =>
    ∃ (H : LkHeapMap) (keyOf : BitVec 64 → LkExpr) (kExpr : LkExpr)
      (regs : List RegionEntry) (live : AllocMap) (rm : LkRtMeta) (addrs : List (BitVec 64))
      (entries cap len : BitVec 64) (es : List LkExprMapEntryVal) (allocCap : Nat)
      (R : Mem 64 → Prop) (mR : Mem 64),
      SfHeapWf live H addrs ∧ (MultiHeapInv rt regs live ⋆ Eq mR) m ∧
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
    (hEqv : Γ.Has "lk_expr_eqv" SfExprEqvSpec) :
    ∀ xs m Q X, lkExprMapFindLiveSpec xs m Q X → Func.wp Γ lk_expr_map_find.body xs m Q X := by
  rintro ⟨rt, pool, p, key, ⟨⟩⟩ m0 Q X
    ⟨H, keyOf, kExpr, regs, live, rm, addrs, entries, cap, len, es, allocCap, R, mR,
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
    sfHeapCore_to_liveHeapInv (F := lkExprMapHdrMem p entries cap len ⋆
      lkExprMapBufFoot entries cap es allocCap ⋆ R)
      (sep_mono (fun _ hc => ⟨hwf, hc⟩) (by fperm hmUnp))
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
              liveExprIn_func (sfHeapWf_lkHeapWf hwf) (hkeq ▸ hEntLive) hKeyLive
            rw [hkEq]; exact lkExpr_eqWith_refl false kExpr
          sym => fsteps; tactic =>
            exact hQ ent.val regsC m1 hgeomC hm1
              (Or.inr (Or.inr ⟨ent, List.getElem_mem hidxB, hst0, hkh, heqvT, rfl⟩))
        · sym => fsteps_nogrp; ftactic =>
          apply wp_call_of_spec; refine hEqv _ _ _ _ ?_; dsimp only [vals, Arg.val, SfExprEqvSpec]
          refine ⟨H, keyOf ent.key, kExpr, regsC, live, mR, sfHeapWf_lkHeapWf hwf, hm1,
            ⟨rm, addrs, _, by fperm hmR⟩, hEntLive, hKeyLive,
            fun res regs2 m2 hgeom2 hm2 hres => ?_⟩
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

/-- Relational post-rehash contract for `lk_expr_map_insert`. -/
@[expose] def lkExprMapInsertAfterLiveSpec (SDec : Spec [i64, i64] [i32])
    (rt _pool p key val : BitVec 64) (m : Mem 64) (Q : Post [i32]) : Prop :=
  ∃ (H : LkHeapMap) (keyOf : BitVec 64 → LkExpr) (kExpr : LkExpr)
    (regs : List RegionEntry) (live : AllocMap) (rm : LkRtMeta) (addrs : List (BitVec 64))
    (entries cap len : BitVec 64) (es : List LkExprMapEntryVal) (allocCap : Nat)
    (R : Mem 64 → Prop) (mR : Mem 64),
    SfHeapWf live H addrs ∧ cap ≠ 0#64 ∧ entries ≠ 0#64 ∧ es.length = cap.toNat ∧
    cap.toNat < 2 ^ 59 ∧ (MultiHeapInv rt regs live ⋆ Eq mR) m ∧
    (lkRtMetaMem rt rm ⋆ lkHeapObjsMem H addrs ⋆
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
    (hEqv : Γ.Has "lk_expr_eqv" SfExprEqvSpec)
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
  · rcases hAfter with ⟨H, keyOf, kExpr, regs, live, rm, addrs, entries, cap, len, es, allocCap,
      R, mR, hwf, hcap0, hent0, hesLen, hcapLt, hm1, hmR, hKeyLive, hSlotKeys, hOom, hInsEmpty,
      hInsUpd⟩
    have hmUnp : (MultiHeapInv rt regs live ⋆ lkRtMetaMem rt rm ⋆ lkHeapObjsMem H addrs ⋆
        lkExprMapHdrMem p entries cap len ⋆ lkExprMapBufFoot entries cap es allocCap ⋆ R) m1 := by
      have h := sep_eq_unpack hmR hm1; fperm h
    have hm1Hdr : (cell64 p entries ⋆ cell64 (p + 8#64) cap ⋆ cell64 (p + 16#64) len ⋆
        (lkExprMapBufFoot entries cap es allocCap ⋆ R ⋆ MultiHeapInv rt regs live ⋆
         lkRtMetaMem rt rm ⋆ lkHeapObjsMem H addrs)) m1 := by
      unfold lkExprMapHdrMem at hmUnp; fperm hmUnp
    have hcapEq : capJ = cap := cell64_eq_of_mem hcapCell (by fperm hm1Hdr); subst capJ
    let kh := lkDataHash kExpr.data
    have hInv1 : LkLiveHeapInv rt H m1 :=
      sfHeapCore_to_liveHeapInv (F := lkExprMapHdrMem p entries cap len ⋆
        lkExprMapBufFoot entries cap es allocCap ⋆ R)
        (sep_mono (fun _ hc => ⟨hwf, hc⟩) (by fperm hmUnp))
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
        have h1 := sep_eq_unpack hmR hm2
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
                  liveExprIn_func (sfHeapWf_lkHeapWf hwf) (hkeq ▸ hEntLive) hKeyLive
                rw [hkEq]; exact lkExpr_eqWith_refl false kExpr
              sym => fsteps; tactic => exact hJm (1#32, regsC) m2 ⟨hgeomC, hm2, fun _ => heqvT⟩
            · sym => fsteps_nogrp; ftactic =>
              apply wp_call_of_spec; refine hEqv _ _ _ _ ?_
              dsimp only [vals, Arg.val, SfExprEqvSpec]
              refine ⟨H, keyOf ent.key, kExpr, regsC, live, mR, sfHeapWf_lkHeapWf hwf, hm2,
                ⟨rm, addrs, _, by fperm hmR⟩, hEntLive, hKeyLive,
                fun res regs2 m3 hgeom2 hm3 hres => ?_⟩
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
      rcases hA with ⟨H, keyOf, kExpr, regs, live, rm, addrs, entries, cap, len, es, allocCap,
        R, mR, hwf, hcap0, hent0, hesLen, hcapLt, hm1, hmR, hKeyLive, hSlotKeys, hOom, hE, hU⟩
      have h1 := sep_eq_unpack hmR hm1; unfold lkExprMapHdrMem at h1
      exact ⟨cap, ⟨_, by fperm h1⟩, ⟨H, keyOf, kExpr, regs, live, rm, addrs, entries, cap, len, es,
        allocCap, R, mR, hwf, hcap0, hent0, hesLen, hcapLt, hm1, hmR, hKeyLive, hSlotKeys, hOom,
        hE, hU⟩⟩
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
    ∃ (H : LkHeapMap) (exprOf : BitVec 64 → LkExpr) (ea eb : LkExpr)
      (regs : List RegionEntry) (live : AllocMap) (rm : LkRtMeta) (addrs : List (BitVec 64))
      (entries cap len : BitVec 64) (es : List LkExprPairEntryVal) (allocCap : Nat)
      (R : Mem 64 → Prop) (mR : Mem 64),
      SfHeapWf live H addrs ∧ (MultiHeapInv rt regs live ⋆ Eq mR) m ∧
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
    (hEqv : Γ.Has "lk_expr_eqv" SfExprEqvSpec) :
    ∀ xs m Q X, lkExprPsetContainsOrderedLiveSpec xs m Q X →
      Func.wp Γ lk_expr_pset_contains_ordered.body xs m Q X := by
  rintro ⟨rt, pool, s, a, b, ⟨⟩⟩ m0 Q X
    ⟨H, exprOf, ea, eb, regs, live, rm, addrs, entries, cap, len, es, allocCap, R, mR,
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
    sfHeapCore_to_liveHeapInv (F := lkExprPsetHdrMem s entries cap len ⋆
      lkExprPsetBufFoot entries cap es allocCap ⋆ R)
      (sep_mono (fun _ hc => ⟨hwf, hc⟩) (by fperm hmUnp))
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
                      liveExprIn_func (sfHeapWf_lkHeapWf hwf) (hbeq ▸ hEntB) hbLive
                    rw [hbEq]; exact lkExpr_eqWith_refl false eb
                  sym => fsteps; tactic =>
                    exact hJb (1#32, regsA) mA ⟨hgeomA, hmA, Or.inr (Or.inr ⟨rfl, hbT⟩)⟩
                · sym => fsteps_nogrp; ftactic =>
                  apply wp_call_of_spec; refine hEqv _ _ _ _ ?_
                  dsimp only [vals, Arg.val, SfExprEqvSpec]
                  refine ⟨H, exprOf ent.b, eb, regsA, live, mR, sfHeapWf_lkHeapWf hwf, hmA,
                    ⟨rm, addrs, _, by fperm hmR⟩, hEntB, hbLive,
                    fun res regsB mB hgeomB hmB hres => ?_⟩
                  refine hJb (res, regsB) mB ⟨SameRegionsGeom.trans hgeomA hgeomB, hmB, ?_⟩
                  rcases hres with rfl | rfl
                  · cases hqb : (exprOf ent.b).eqv eb
                    · exact Or.inl rfl
                    · exact Or.inr (Or.inr ⟨rfl, rfl⟩)
                  · exact Or.inr (Or.inl rfl)
          · by_cases haeq : ent.a = a
            · have haT : (exprOf ent.a).eqv ea = true := by
                have haEq : exprOf ent.a = ea :=
                  liveExprIn_func (sfHeapWf_lkHeapWf hwf) (haeq ▸ hEntA) haLive
                rw [haEq]; exact lkExpr_eqWith_refl false ea
              sym => fsteps; tactic =>
                exact hJa (1#32, regsC) m1 ⟨hgeomC, hm1, Or.inr (Or.inr ⟨rfl, haT⟩)⟩
            · sym => fsteps_nogrp; ftactic =>
              apply wp_call_of_spec; refine hEqv _ _ _ _ ?_
              dsimp only [vals, Arg.val, SfExprEqvSpec]
              refine ⟨H, exprOf ent.a, ea, regsC, live, mR, sfHeapWf_lkHeapWf hwf, hm1,
                ⟨rm, addrs, _, by fperm hmR⟩, hEntA, haLive,
                fun res regsA mA hgeomA hmA hres => ?_⟩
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
    ∃ (H : LkHeapMap) (exprOf : BitVec 64 → LkExpr) (et eu : LkExpr)
      (regs : List RegionEntry) (live : AllocMap) (rm : LkRtMeta) (addrs : List (BitVec 64))
      (entries cap len : BitVec 64) (es : List LkExprPairEntryVal) (allocCap : Nat)
      (R : Mem 64 → Prop) (mR : Mem 64),
      SfHeapWf live H addrs ∧ (MultiHeapInv rt regs live ⋆ Eq mR) m ∧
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
    ⟨H, exprOf, et, eu, regs, live, rm, addrs, entries, cap, len, es, allocCap, R, mR,
      hwf, hm0, hmR, htLive, huLive, hSlots, hQ⟩
  dsimp only [Func.wp, lk_expr_pset_contains, lk_expr_pset_contains_body]
  have hInv0 : LkLiveHeapInv rt H m0 := by
    have h := sep_eq_unpack hmR hm0
    exact sfHeapCore_to_liveHeapInv (F := lkExprPsetHdrMem s entries cap len ⋆
      lkExprPsetBufFoot entries cap es allocCap ⋆ R) (sep_mono (fun _ hc => ⟨hwf, hc⟩) (by fperm h))
  apply wp_call_of_spec; refine hExprHash _ _ _ _ ?_; dsimp only [vals, Arg.val]
  refine liveExprIn_to_exprHash hInv0 htLive ?_
  apply wp_call_of_spec; refine hExprHash _ _ _ _ ?_; dsimp only [vals, Arg.val]
  refine liveExprIn_to_exprHash hInv0 huLive ?_
  by_cases hlt : (lkDataHash et.data).ult (lkDataHash eu.data) = true
  · sym => fsteps_nogrp; ftactic =>
    apply wp_call_of_spec; refine hOrd _ _ _ _ ?_
    dsimp only [vals, Arg.val, lkExprPsetContainsOrderedLiveSpec]
    refine ⟨H, exprOf, et, eu, regs, live, rm, addrs, entries, cap, len, es, allocCap, R, mR,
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
      refine ⟨H, exprOf, eu, et, regs, live, rm, addrs, entries, cap, len, es, allocCap, R, mR,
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
      refine ⟨H, exprOf, et, eu, regs, live, rm, addrs, entries, cap, len, es, allocCap, R, mR,
        hwf, hm0, hmR, htLive, huLive, fun hc he =>
          let ⟨h1, h2, h3⟩ := hSlots hc he
          ⟨h1, h2, fun e hm hs ha hb => h3 e hm hs (by simpa [hltF, hheq] using ha)
            (by simpa [hltF, hheq] using hb)⟩,
        fun r1 regs1 m1 hg1 hm1 hr1 => ?_⟩
      rcases hr1 with rfl | rfl | ⟨rfl, ent, hm, hs, h1, h2⟩
      · sym => fsteps_nogrp; ftactic =>
        apply wp_call_of_spec; refine hOrd _ _ _ _ ?_
        dsimp only [vals, Arg.val, lkExprPsetContainsOrderedLiveSpec]
        refine ⟨H, exprOf, eu, et, regs1, live, rm, addrs, entries, cap, len, es, allocCap, R, mR,
          hwf, hm1, hmR, huLive, htLive, fun hc he =>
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
    ∃ (H : LkHeapMap) (exprOf : BitVec 64 → LkExpr) (et eu : LkExpr)
      (regs : List RegionEntry) (live : AllocMap) (rm : LkRtMeta) (addrs : List (BitVec 64))
      (entries cap len : BitVec 64) (es : List LkExprPairEntryVal) (allocCap : Nat)
      (R : Mem 64 → Prop) (mObj mR : Mem 64),
      SfHeapWf live H addrs ∧ (entries = 0#64 ↔ cap = 0#64) ∧
      (entries ≠ 0#64 → es.length = cap.toNat ∧ cap.toNat < 2 ^ 58 ∧
        lkExprPsetCountUsed es ≤ len.toNat ∧ cap.toNat * 32 ≤ allocCap ∧ allocCap ≤ 2 ^ 64 ∧
        live entries = some allocCap ∧ SfBufNotInH H entries) ∧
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
    ⟨H, exprOf, et, eu, regs, live, rm, addrs, entries, cap, len, es, allocCap, R, mObj, mR,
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
  refine ⟨H, exprOf, et, eu, regs, live, rm, addrs, entries, cap, len, es, allocCap, R, mR,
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
      have hwf2 : SfHeapWf live2 H addrs := by
        by_cases hrg : cap = 0#64 ∨ cap.ult ((len + 1#64) * 2#64) = true
        · obtain ⟨hnone1, _, _, hliveEq⟩ := hReh hrg; rw [hliveEq]
          by_cases he0' : entries = 0#64
          · rw [ite_eq_left he0']; exact sfHeapWf_insert_buf hwf hnone1
          · rw [ite_eq_right he0']
            exact sfHeapWf_erase_buf (sfHeapWf_insert_buf hwf hnone1) (hes he0').2.2.2.2.2.2
        · obtain ⟨hlEq, _, _, _⟩ := hnoReh (fun h => hrg (Or.inl h))
            (Bool.eq_false_iff.mpr fun h => hrg (Or.inr h)); rwa [hlEq]
      have hInv2 : LkLiveHeapInv rt H m2 := by
        have h := sep_eq_unpack hmObj (by fperm hm2 :
          ((MultiHeapInv rt regs2 live2 ⋆ lkExprPsetHdrMem s entries1 cap1 len ⋆
            lkExprPsetBufFoot entries1 cap1 es1 allocCap1) ⋆ Eq mObj) m2)
        exact sfHeapCore_to_liveHeapInv (F := lkExprPsetHdrMem s entries1 cap1 len ⋆
          lkExprPsetBufFoot entries1 cap1 es1 allocCap1 ⋆ R)
          (sep_mono (fun _ hc => ⟨hwf2, hc⟩) (by fperm h))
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

/-! ## 2. Pure CIC Metatheory & Unfold Soundness Bridges -/

/-- Declarative CIC metatheory and environment invariants needed to discharge all
`Env` / `State` / `HashMap` / `PSet` / `LocalCtx` / `AccelHook` / `LitType` extern contracts. -/
structure SfTcCicEnvMeta (env : SpecVEnv) (lkenv : LkEnv) : Prop where
  trEnv : TrEnv' lkenv env
  safe_defns : ∀ nm dv, lkenv.findDefn? nm = some dv → dv.safety = .safeDef
  type_uniq : ∀ {U Γ e T1 T2}, env.CtxWF U Γ →
    env.HasType U Γ e T1 → env.HasType U Γ e T2 → ∃ u, env.IsDefEq U Γ T1 T2 (.sort u)
  pi_inv : ∀ {U Γ A B u}, env.CtxWF U Γ →
    env.HasType U Γ (.forallE A B) (.sort u) → ∃ uA, env.HasType U Γ A (.sort uA)
  tr_defeq : ∀ {lps Δ e e1 e2 T}, env.CtxWF lps.length Δ.toVCtx →
    TrExprS env lkenv lps Δ e e1 → TrExprS env lkenv lps Δ e e2 →
    env.HasType lps.length Δ.toVCtx e1 T → env.IsDefEq lps.length Δ.toVCtx e1 e2 T
  app_inv : ∀ {U Γ f a T}, env.CtxWF U Γ → env.HasType U Γ (.app f a) T →
    ∃ A B, env.HasType U Γ f (.forallE A B) ∧ env.HasType U Γ a A
  pi_dom_eq : ∀ {U Γ A1 A2 B1 B2 u}, env.CtxWF U Γ →
    env.IsDefEq U Γ (.forallE A1 B1) (.forallE A2 B2) (.sort u) →
    ∃ uA, env.IsDefEq U Γ A1 A2 (.sort uA)
  nat_lit_ty : ∀ n, env.HasType 0 [] (trNatLit n) (.const vNameNat [])
  str_lit_ty : ∀ bs, env.HasType 0 [] (trStrLit bs) (.const vNameString [])
  nat_type : ∃ u, env.HasType 0 [] (.const vNameNat []) (.sort u)
  str_type : ∃ u, env.HasType 0 [] (.const vNameString []) (.sort u)
  nat_succ_ty : env.HasType 0 [] vNatSucc (.forallE (.const vNameNat []) (.const vNameNat []))
  bool_true_no_us : ∀ {U Γ us' A}, env.HasType U Γ (.const vNameBoolTrue us') A → us' = []
  instL_tr_defeq : ∀ {ps us lps us' e val' A},
    ps.Nodup → us.length = ps.length → lkLevelsToVLevels lps us = some us' →
    TrExprS env lkenv ps .empty e val' →
    env.HasType lps.length [] (val'.instL us') A →
    ∃ r', TrExprS env lkenv lps .empty (e.instantiateLParamsPure ps us) r' ∧
      env.IsDefEq lps.length [] (val'.instL us') r' A

theorem SfTcCicEnvMeta.toTcEnvMeta {env lkenv} (hm : SfTcCicEnvMeta env lkenv)
    (denE : BitVec 64 → LkExpr → Prop) : TcEnvMeta env lkenv denE :=
  TcEnvMeta.of_type_uniq hm.trEnv.env_wf.closed hm.type_uniq hm.pi_inv hm.tr_defeq

theorem SfTcCicEnvMeta.defeq_cast {env lkenv} (hm : SfTcCicEnvMeta env lkenv)
    {U Γ e1 e2 T1 T2} (hwf : env.CtxWF U Γ)
    (hd : env.IsDefEq U Γ e1 e2 T1) (ht : env.HasType U Γ e1 T2) :
    env.IsDefEq U Γ e1 e2 T2 :=
  let ⟨_, hT⟩ := hm.type_uniq hwf hd.refl_l ht; .defeq hT hd

theorem hasType_lift_closed0 {env : SpecVEnv} (hcl : env.Closed) {U : Nat} {Γ : List VExpr}
    {e T : VExpr} (hT : env.HasType 0 [] e T) (hClT : T.ClosedN 0) :
    env.HasType U Γ e T := by
  have hm := hT.mono_u (Nat.zero_le U)
  have hclE : e.ClosedN 0 := (specVEnv_isDefEq_closedN hcl hm).1
  have hw := VEnv.IsDefEq.weakenN (Δ := Γ) hcl hm
  simp only [List.append_nil, VExpr.liftN_closed hclE, VExpr.liftN_closed hClT] at hw; exact hw

theorem lkUnfoldConst_isDefEq {env : SpecVEnv} {lkenv : LkEnv} (hm : SfTcCicEnvMeta env lkenv)
    {lps : List LkName} {Δ : VLCtx} {nm : LkName} {us : List LkLevel} {dv : LkDefinitionVal}
    {e' A : VExpr} (hwfC : env.CtxWF lps.length Δ.toVCtx)
    (hfind : lkenv.find? nm = some (.defnInfo dv))
    (hlen : us.length = dv.toConstantVal.levelParams.length)
    (htr : TrExprS env lkenv lps Δ (.const nm us) e')
    (heT : env.HasType lps.length Δ.toVCtx e' A) :
    ∃ r', TrExprS env lkenv lps Δ
        (dv.value.instantiateLParamsPure dv.toConstantVal.levelParams us) r' ∧
      env.IsDefEq lps.length Δ.toVCtx e' r' A := by
  cases htr with
  | const hus =>
    rename_i us'
    have ⟨hlen', hwfUs⟩ := lkLevelsToVLevels_wf hus
    have hfd : lkenv.findDefn? nm = some dv := by unfold LkEnv.findDefn?; rw [hfind]
    have hsafe := hm.safe_defns nm dv hfd
    obtain ⟨_, _, hcv⟩ := hm.trEnv.consts_tr nm (.defnInfo dv) hfind
    obtain ⟨vc, val', hvc, hvalTr, hdelta⟩ :=
      tc_whnf_delta_defn_sound (U := lps.length) (Γ := []) hm.trEnv hfd hsafe
        (hlen'.trans hlen) hwfUs
    obtain ⟨r', hrTr0, hinstEq⟩ := hm.instL_tr_defeq hcv.1 hlen hus hvalTr hdelta.refl_r
    have hcomb0 := VEnv.IsDefEq.trans hdelta hinstEq
    have hcl := hm.trEnv.env_wf.closed
    have hclR : r'.ClosedN 0 := (specVEnv_isDefEq_closedN hcl hcomb0).2
    have hclT : (vc.type.instL us').ClosedN 0 := VExpr.closedN_instL (hcl.1 _ _ hvc).2
    have hcomb := VEnv.IsDefEq.weakenN (Δ := Δ.toVCtx) hcl hcomb0
    simp only [List.append_nil, VExpr.liftN, VExpr.liftN_closed hclR,
      VExpr.liftN_closed hclT] at hcomb
    exact ⟨r', trExprS_weaken_empty hcl hrTr0 Δ, hm.defeq_cast hwfC hcomb heT⟩

theorem lkUnfoldAppSpine_isDefEq {env : SpecVEnv} {lkenv : LkEnv} (hm : SfTcCicEnvMeta env lkenv)
    {lps : List LkName} {Δ : VLCtx} {fn0 fn1 : LkExpr} (hwfC : env.CtxWF lps.length Δ.toVCtx)
    (hHead : ∀ fn0' B, TrExprS env lkenv lps Δ fn0 fn0' → env.HasType lps.length Δ.toVCtx fn0' B →
      ∃ fn1', TrExprS env lkenv lps Δ fn1 fn1' ∧ env.IsDefEq lps.length Δ.toVCtx fn0' fn1' B) :
    ∀ (revArgs : List LkExpr) {e' A : VExpr},
      TrExprS env lkenv lps Δ (lkMkAppSpine fn0 revArgs.reverse) e' →
      env.HasType lps.length Δ.toVCtx e' A →
      ∃ r', TrExprS env lkenv lps Δ (lkMkAppSpine fn1 revArgs.reverse) r' ∧
        env.IsDefEq lps.length Δ.toVCtx e' r' A := by
  intro revArgs
  induction revArgs with
  | nil => intro e' A htr heT; exact hHead e' A htr heT
  | cons a rest ih =>
    intro e' A htr heT
    have hsp : ∀ g, lkMkAppSpine g (a :: rest).reverse = .app (lkMkAppSpine g rest.reverse) a :=
      fun g => by simp [lkMkAppSpine, List.reverse_cons, List.foldl_append]
    rw [hsp fn0] at htr; rw [hsp fn1]
    cases htr with
    | app hf ha =>
      rename_i f' a'
      obtain ⟨Dom, Cod, hfT, haT⟩ := hm.app_inv hwfC heT
      obtain ⟨f1', hf1Tr, hfeq⟩ := ih hf hfT
      exact ⟨.app f1' a', .app hf1Tr ha, hm.defeq_cast hwfC (.appDF hfeq haT) heT⟩

/-! ## 3. Concrete `UnivHeapDen`-Backed `SfTcCicInv` & All `11` Structural Invariants -/

/-- Immutable configuration pointers and scalar settings of a `SingleFile` `LkTypeChecker`. -/
structure SfTcConfig where
  tc : BitVec 64
  st : BitVec 64
  rt : BitVec 64
  pool : BitVec 64
  envP : BitVec 64
  envVer : BitVec 64
  hooks : BitVec 64
  defSafety : BitVec 32
  natMax : BitVec 64

/-- Live state of one `LkExprMap` hash table (`24`-byte header + optional slab buffer). -/
structure SfMapState where
  entries : BitVec 64
  cap : BitVec 64
  len : BitVec 64
  es : List LkExprMapEntryVal
  allocCap : Nat

@[expose] def SfMapState.Wf (live : AllocMap) (H : LkHeapMap) (ms : SfMapState) : Prop :=
  ms.len.toNat ≤ ms.cap.toNat ∧ (ms.entries = 0#64 ↔ ms.cap = 0#64) ∧
  (ms.entries ≠ 0#64 →
    ms.es.length = ms.cap.toNat ∧ ms.cap.toNat < 2 ^ 59 ∧
    lkExprMapCountUsed ms.es ≤ ms.len.toNat ∧ ms.cap.toNat * 24 ≤ ms.allocCap ∧
    ms.allocCap ≤ 2 ^ 64 ∧ live ms.entries = some ms.allocCap ∧ SfBufNotInH H ms.entries)

@[expose] def SfMapState.mem (p : BitVec 64) (ms : SfMapState) : Mem 64 → Prop :=
  lkExprMapHdrMem p ms.entries ms.cap ms.len ⋆
  lkExprMapBufFoot ms.entries ms.cap ms.es ms.allocCap

/-- Live state of one `LkExprPairSet` hash table (`24`-byte header + optional slab buffer). -/
structure SfPsetState where
  entries : BitVec 64
  cap : BitVec 64
  len : BitVec 64
  es : List LkExprPairEntryVal
  allocCap : Nat

@[expose] def SfPsetState.Wf (live : AllocMap) (H : LkHeapMap) (ps : SfPsetState) : Prop :=
  ps.len.toNat ≤ ps.cap.toNat ∧ (ps.entries = 0#64 ↔ ps.cap = 0#64) ∧
  (ps.entries ≠ 0#64 →
    ps.es.length = ps.cap.toNat ∧ ps.cap.toNat < 2 ^ 58 ∧
    lkExprPsetCountUsed ps.es ≤ ps.len.toNat ∧ ps.cap.toNat * 32 ≤ ps.allocCap ∧
    ps.allocCap ≤ 2 ^ 64 ∧ live ps.entries = some ps.allocCap ∧ SfBufNotInH H ps.entries)

@[expose] def SfPsetState.mem (p : BitVec 64) (ps : SfPsetState) : Mem 64 → Prop :=
  lkExprPsetHdrMem p ps.entries ps.cap ps.len ⋆
  lkExprPsetBufFoot ps.entries ps.cap ps.es ps.allocCap

/-- Semantic entry invariant for `infer_cache` (`st+40`, `io=false`) and `infer_only_cache`
(`st+64`, `io=true`), universal over all `(lps, Δ)` so `lctx` and `lparams` changes preserve it. -/
@[expose] def SfInferEntryOk (env : SpecVEnv) (lkenv : LkEnv) (H : LkHeapMap)
    (io : Bool) (k v : BitVec 64) : Prop :=
  ∃ kE vE, LiveExprIn H k kE ∧ LiveExprIn H v vE ∧
    ∀ lps Δ, env.CtxWF lps.length Δ.toVCtx → TcInferPre env lkenv lps Δ io kE →
      TcInferPost env lkenv lps (LiveExprIn H) Δ kE v

/-- Semantic entry invariant for `whnf_cache` (`st+88`), `whnf_core_cache` (`st+112`), and
`unfold_cache` (`st+136`), universal over all `(lps, Δ)`. -/
@[expose] def SfWhnfEntryOk (env : SpecVEnv) (lkenv : LkEnv) (H : LkHeapMap)
    (k v : BitVec 64) : Prop :=
  ∃ kE vE, LiveExprIn H k kE ∧ LiveExprIn H v vE ∧
    ∀ lps Δ e' A, env.CtxWF lps.length Δ.toVCtx → TrExprS env lkenv lps Δ kE e' →
      env.HasType lps.length Δ.toVCtx e' A →
      ∃ r', TrExprS env lkenv lps Δ vE r' ∧ env.IsDefEq lps.length Δ.toVCtx e' r' A

/-- Symmetric semantic entry invariant for `def_eq_cache` (`st+160`), universal over `(lps, Δ)`. -/
@[expose] def SfDefEqEntryOk (env : SpecVEnv) (lkenv : LkEnv) (H : LkHeapMap)
    (a b : BitVec 64) : Prop :=
  ∃ aE bE, LiveExprIn H a aE ∧ LiveExprIn H b bE ∧
    ∀ lps Δ a' b' A, env.CtxWF lps.length Δ.toVCtx →
      ((TrExprS env lkenv lps Δ aE a' ∧ TrExprS env lkenv lps Δ bE b') ∨
       (TrExprS env lkenv lps Δ aE b' ∧ TrExprS env lkenv lps Δ bE a')) →
      env.HasType lps.length Δ.toVCtx a' A → env.IsDefEq lps.length Δ.toVCtx a' b' A

/-- Memory-safety entry invariant for `failure_cache` (`st+184`). -/
@[expose] def SfFailEntryOk (H : LkHeapMap) (a b : BitVec 64) : Prop :=
  (∃ aE, LiveExprIn H a aE) ∧ (∃ bE, LiveExprIn H b bE)

@[expose] def SfMapSemOk (P : BitVec 64 → BitVec 64 → Prop)
    (es : List LkExprMapEntryVal) : Prop :=
  ∀ e ∈ es, e.state ≠ 0#32 → P e.key e.val

@[expose] def SfPsetSemOk (P : BitVec 64 → BitVec 64 → Prop)
    (es : List LkExprPairEntryVal) : Prop :=
  ∀ e ∈ es, e.state ≠ 0#64 → P e.a e.b

/-- Enumerated `LkExprMap` slots in `LkTcState` (`st + 40/64/88/112/136`). -/
inductive SfCacheSlot where
  | infer | inferOnly | whnf | whnfCore | unfold

@[expose] def SfCacheSlot.addr (st : BitVec 64) : SfCacheSlot → BitVec 64
  | .infer => st + 40#64 | .inferOnly => st + 64#64 | .whnf => st + 88#64
  | .whnfCore => st + 112#64 | .unfold => st + 136#64

@[expose] def SfCacheSlot.entryOk (env : SpecVEnv) (lkenv : LkEnv) (H : LkHeapMap) :
    SfCacheSlot → BitVec 64 → BitVec 64 → Prop
  | .infer => SfInferEntryOk env lkenv H false
  | .inferOnly => SfInferEntryOk env lkenv H true
  | .whnf | .whnfCore | .unfold => SfWhnfEntryOk env lkenv H

/-- Enumerated `LkExprPairSet` slots in `LkTcState` (`st + 160/184`). -/
inductive SfPsetSlot where
  | defEq | fail

@[expose] def SfPsetSlot.addr (st : BitVec 64) : SfPsetSlot → BitVec 64
  | .defEq => st + 160#64 | .fail => st + 184#64

@[expose] def SfPsetSlot.entryOk (env : SpecVEnv) (lkenv : LkEnv) (H : LkHeapMap) :
    SfPsetSlot → BitVec 64 → BitVec 64 → Prop
  | .defEq => SfDefEqEntryOk env lkenv H
  | .fail => SfFailEntryOk H

/-- All `7` cache hash tables stored inside `LkTcState` (`st + 40..184`). -/
structure SfTcCaches where
  mInfer : SfMapState
  mInferOnly : SfMapState
  mWhnf : SfMapState
  mWhnfCore : SfMapState
  mUnfold : SfMapState
  pDefEq : SfPsetState
  pFail : SfPsetState

@[expose] def SfTcCaches.Wf (env : SpecVEnv) (lkenv : LkEnv) (live : AllocMap)
    (H : LkHeapMap) (cs : SfTcCaches) : Prop :=
  cs.mInfer.Wf live H ∧ SfMapSemOk (SfInferEntryOk env lkenv H false) cs.mInfer.es ∧
  cs.mInferOnly.Wf live H ∧ SfMapSemOk (SfInferEntryOk env lkenv H true) cs.mInferOnly.es ∧
  cs.mWhnf.Wf live H ∧ SfMapSemOk (SfWhnfEntryOk env lkenv H) cs.mWhnf.es ∧
  cs.mWhnfCore.Wf live H ∧ SfMapSemOk (SfWhnfEntryOk env lkenv H) cs.mWhnfCore.es ∧
  cs.mUnfold.Wf live H ∧ SfMapSemOk (SfWhnfEntryOk env lkenv H) cs.mUnfold.es ∧
  cs.pDefEq.Wf live H ∧ SfPsetSemOk (SfDefEqEntryOk env lkenv H) cs.pDefEq.es ∧
  cs.pFail.Wf live H ∧ SfPsetSemOk (SfFailEntryOk H) cs.pFail.es

@[expose] def SfTcCaches.mem (st : BitVec 64) (cs : SfTcCaches) : Mem 64 → Prop :=
  cs.mInfer.mem (st + 40#64) ⋆ cs.mInferOnly.mem (st + 64#64) ⋆
  cs.mWhnf.mem (st + 88#64) ⋆ cs.mWhnfCore.mem (st + 112#64) ⋆
  cs.mUnfold.mem (st + 136#64) ⋆ cs.pDefEq.mem (st + 160#64) ⋆ cs.pFail.mem (st + 184#64)

@[expose] def SfTcCaches.roots (cs : SfTcCaches) (p : BitVec 64) : Prop :=
  (∃ e ∈ cs.mInfer.es, e.state ≠ 0#32 ∧ (p = e.key ∨ p = e.val)) ∨
  (∃ e ∈ cs.mInferOnly.es, e.state ≠ 0#32 ∧ (p = e.key ∨ p = e.val)) ∨
  (∃ e ∈ cs.mWhnf.es, e.state ≠ 0#32 ∧ (p = e.key ∨ p = e.val)) ∨
  (∃ e ∈ cs.mWhnfCore.es, e.state ≠ 0#32 ∧ (p = e.key ∨ p = e.val)) ∨
  (∃ e ∈ cs.mUnfold.es, e.state ≠ 0#32 ∧ (p = e.key ∨ p = e.val)) ∨
  (∃ e ∈ cs.pDefEq.es, e.state ≠ 0#64 ∧ (p = e.a ∨ p = e.b)) ∨
  (∃ e ∈ cs.pFail.es, e.state ≠ 0#64 ∧ (p = e.a ∨ p = e.b))

@[expose] def SfTcCaches.bufLive (cs : SfTcCaches) : AllocMap :=
  let ins (m : AllocMap) (b : BitVec 64) (c : Nat) : AllocMap :=
    if b = 0#64 then m else AllocMap.insert m b c
  ins (ins (ins (ins (ins (ins (ins AllocMap.empty
    cs.mInfer.entries cs.mInfer.allocCap)
    cs.mInferOnly.entries cs.mInferOnly.allocCap)
    cs.mWhnf.entries cs.mWhnf.allocCap)
    cs.mWhnfCore.entries cs.mWhnfCore.allocCap)
    cs.mUnfold.entries cs.mUnfold.allocCap)
    cs.pDefEq.entries cs.pDefEq.allocCap)
    cs.pFail.entries cs.pFail.allocCap

/-- Mutable scalar/pointer fields inside `LkTypeChecker` (`120` B). -/
structure SfTcDyn where
  head : BitVec 64
  numIdx : BitVec 64
  er : BitVec 32
  lpP : BitVec 64
  recD : BitVec 64
  maxRecD : BitVec 64
  fl : BitVec 64
  err : BitVec 32
  pad : BitVec 32
  d1 : BitVec 64
  d2 : BitVec 64
  dn : BitVec 64

/-- `UnivHeapDen.lkEnvLiveMem` paired with its pinned version word `envVer` at `envP + 40#64`. -/
@[expose] def lkEnvLiveMemVer (H : LkHeapMap) (envP envVer : BitVec 64) (lkenv : LkEnv)
    (m : Mem 64) : Prop :=
  lkEnvLiveMem H envP lkenv m ∧ UpCell64 m (envP + 40#64) envVer

/-- Core tracked-heap `LkTypeChecker` + `LkTcState` + `LkEnv` invariant separated from an
external hooks/frame predicate `F` (so `SfHooksMem` and `SfModeVAccelSound` remain non-circular). -/
@[expose] def SfTcCoreInv (cfg : SfTcConfig) (env : SpecVEnv) (lkenv : LkEnv) (H : LkHeapMap)
    (Δ : VLCtx) (lps : List LkName) (k : Nat) (F : Mem 64 → Prop) (m : Mem 64) : Prop :=
  ∃ (regs : List RegionEntry) (live : AllocMap) (rm : LkRtMeta) (addrs : List (BitVec 64))
    (dyn : SfTcDyn) (cs : SfTcCaches),
    cs.Wf env lkenv live H ∧ dyn.fl.toNat ≤ k ∧
    VLCtx.WF env lps.length Δ.entries ∧ VLCtx.FVarsNodup Δ.entries ∧
    LiveVLCtxChainWf env lkenv lps H dyn.head Δ.entries ∧ LiveLpsIn H dyn.lpP lps ∧
    (SfHeapCore cfg.rt regs live rm H addrs ⋆
     lkTypeCheckerMem cfg.tc cfg.st dyn.head dyn.numIdx cfg.pool cfg.defSafety dyn.er dyn.lpP
       dyn.recD dyn.maxRecD dyn.fl dyn.err dyn.pad dyn.d1 dyn.d2 dyn.dn cfg.hooks cfg.natMax ⋆
     cell64 cfg.st cfg.rt ⋆ cell64 (cfg.st + 8#64) cfg.pool ⋆ cell64 (cfg.st + 16#64) cfg.envP ⋆
     region (cfg.st + 24#64) 16 ⋆ cs.mem cfg.st ⋆
     cell64 (cfg.st + 208#64) (lkTcEnvVerTag cfg.envP cfg.envVer) ⋆
     lkEnvLiveMemVer H cfg.envP cfg.envVer lkenv ⋆ F) m

/-- Live Mode-V (`hooks ≠ 0`) CIC soundness contract bridging `LiveAccelWp`'s
`lkCpp0TryReduceAccelGatedSpec Ψ` directly to `SfTcCoreInv` + `IsDefEq`! -/
@[expose] def SfModeVAccelSound (cfg : SfTcConfig) (env : SpecVEnv) (lkenv : LkEnv)
    (Ψ : CodeSpecEnv) : Prop :=
  ∀ (H : LkHeapMap) (Δ : VLCtx) (lps : List LkName) (k : Nat)
    (raw e : BitVec 64) (eE : LkExpr) (e' A : VExpr) (cb cbCtx : BitVec 64)
    (inHook wpMode : BitVec 32) (hits misses rej fuel0 : BitVec 64) (capRaw : Nat)
    (R : Mem 64 → Prop) (m2 : Mem 64) (Q : Post [i64]),
    LiveExprIn H e eE → TrExprS env lkenv lps Δ eE e' → env.HasType lps.length Δ.toVCtx e' A →
    raw ≠ 0#64 → 96 ≤ capRaw → SfBufNotInH H raw →
    SfTcCoreInv cfg env lkenv H Δ lps k
      (lkAccelHooksMem cfg.hooks cb cbCtx inHook wpMode hits misses rej ⋆
       TypeChecker.LiveAccelWp.lkWhnfCtxMem raw cfg.envP 0#64 0#64 0#64 0#64 0#64 0#64 fuel0 0#32
         0#32 1#32 1#32 cfg.envP cfg.envVer ⋆ region (raw + 96#64) (capRaw - 96) ⋆ R) m2 →
    (∀ (r : BitVec 64) (H' : LkHeapMap) (cb' cbCtx' : BitVec 64) (ih' wm' : BitVec 32)
      (hi' mi' rj' : BitVec 64) (werr uc' pi' cpi' : BitVec 32)
      (ew' wcE wcC wcL dcE dcC dcL fuelN cenv' cver' : BitVec 64) (m3 : Mem 64),
      H ⊆_heap H' → fuelN.toNat ≤ k → SfBufNotInH H' raw →
      (werr ≠ 0#32 → r = 0#64) →
      (werr = 0#32 → r ≠ 0#64 →
        ∃ r', denVOf env lkenv lps (LiveExprIn H') Δ r r' ∧
          env.IsDefEq lps.length Δ.toVCtx e' r' A) →
      (∃ (regs' : List RegionEntry) (live' : AllocMap) (rm' : LkRtMeta)
        (addrs' : List (BitVec 64)) (dyn' : SfTcDyn) (cs' : SfTcCaches),
        live' raw = some capRaw ∧ cs'.Wf env lkenv live' H' ∧
        VLCtx.WF env lps.length Δ.entries ∧ VLCtx.FVarsNodup Δ.entries ∧
        LiveVLCtxChainWf env lkenv lps H' dyn'.head Δ.entries ∧ LiveLpsIn H' dyn'.lpP lps ∧
        (SfHeapCore cfg.rt regs' live' rm' H' addrs' ⋆
         lkTypeCheckerMem cfg.tc cfg.st dyn'.head dyn'.numIdx cfg.pool cfg.defSafety dyn'.er
           dyn'.lpP dyn'.recD dyn'.maxRecD dyn'.fl dyn'.err dyn'.pad dyn'.d1 dyn'.d2 dyn'.dn
           cfg.hooks cfg.natMax ⋆
         cell64 cfg.st cfg.rt ⋆ cell64 (cfg.st + 8#64) cfg.pool ⋆
         cell64 (cfg.st + 16#64) cfg.envP ⋆ region (cfg.st + 24#64) 16 ⋆ cs'.mem cfg.st ⋆
         cell64 (cfg.st + 208#64) (lkTcEnvVerTag cfg.envP cfg.envVer) ⋆
         lkEnvLiveMemVer H' cfg.envP cfg.envVer lkenv ⋆
         lkAccelHooksMem cfg.hooks cb' cbCtx' ih' wm' hi' mi' rj' ⋆
         TypeChecker.LiveAccelWp.lkWhnfCtxMem raw ew' wcE wcC wcL dcE dcC dcL fuelN werr uc' pi'
           cpi' cenv' cver' ⋆ region (raw + 96#64) (capRaw - 96) ⋆ R) m3) → Q (r, ()) m3) →
    lkCpp0TryReduceAccelGatedSpec Ψ (cfg.rt, raw, cfg.hooks, e, 1#32, ()) m2 Q
      (fun _ _ _ _ => False)

/-- Unified hooks footprint supporting BOTH Plain (`hooks = 0#64`) AND Live Mode-V (`hooks ≠ 0`). -/
@[expose] def SfHooksMem (cfg : SfTcConfig) (env : SpecVEnv) (lkenv : LkEnv)
    (Ψ : CodeSpecEnv) (m : Mem 64) : Prop :=
  (cfg.hooks = 0#64 ∧ emp m) ∨
  (cfg.hooks ≠ 0#64 ∧ ∃ cb cbCtx inHook wpMode hits misses rej,
    lkAccelHooksMem cfg.hooks cb cbCtx inHook wpMode hits misses rej m ∧
    SfModeVAccelSound cfg env lkenv Ψ)

/-- Concrete tracked-heap `SingleFile` TypeChecker CIC invariant at explicit heap `H`. -/
@[expose] def SfTcCicInvAt (cfg : SfTcConfig) (env : SpecVEnv) (lkenv : LkEnv)
    (Ψ : CodeSpecEnv) (H : LkHeapMap) (Δ : VLCtx) (lps : List LkName) (k : Nat)
    (m : Mem 64) : Prop :=
  ∃ R : Mem 64 → Prop, SfTcCoreInv cfg env lkenv H Δ lps k (SfHooksMem cfg env lkenv Ψ ⋆ R) m

/-- Existentialized `SingleFile` TypeChecker CIC invariant (`inv : VLCtx → List LkName → Nat →
Mem 64 → Prop`, matching `TcLowerCicInv`'s exact `inv` signature). -/
@[expose] def SfTcCicInv (cfg : SfTcConfig) (env : SpecVEnv) (lkenv : LkEnv)
    (Ψ : CodeSpecEnv) (Δ : VLCtx) (lps : List LkName) (k : Nat) (m : Mem 64) : Prop :=
  ∃ H, SfTcCicInvAt cfg env lkenv Ψ H Δ lps k m

/-- Valid C0 object pointer in `H` (or null / tagged scalar, where `lk_inc` is a no-op). -/
@[expose] def LiveObjPtrOrNull (H : LkHeapMap) (p : BitVec 64) : Prop :=
  p = 0#64 ∨ isTaggedScalar p = true ∨ ∃ o, H p = some o

/-- Closed root set of a `SfTcCoreInv` state (optionally augmented with extra live roots `E`). -/
@[expose] def SfTcRootSet (lkenv : LkEnv) (H : LkHeapMap) (dyn : SfTcDyn) (cs : SfTcCaches)
    (E : BitVec 64 → Prop := fun _ => False) : BitVec 64 → Prop :=
  HeapReach H (fun p =>
    p = dyn.head ∨ p = dyn.lpP ∨ cs.roots p ∨ E p ∨
    (∃ nm, LiveNameIn H p nm ∧ lkenv.find? nm ≠ none) ∨
    (∃ ci nm, LiveCInfoIn H p ci ∧ lkenv.find? nm = some ci))

/-! ### 3A. Monotonicity Helpers (`LkHeapLeOn S H H'` & `H ⊆_heap H'`) -/

theorem liveVLCtxChainWf_mono_on {S : BitVec 64 → Prop} {env : SpecVEnv} {lkenv : LkEnv}
    {lps : List LkName} {H H' : LkHeapMap} (hm : LkHeapLeOn S H H') (hcl : HeapClosed H S) :
    ∀ {p : BitVec 64} {es : List (Option LkName × VLocalDecl)},
      S p → LiveVLCtxChainWf env lkenv lps H p es → LiveVLCtxChainWf env lkenv lps H' p es
  | _, [], _, h => h
  | p, (_, .vlam _) :: _, hSp, ⟨dp, np, idxp, fidp, unp, typ, idx, fid, un, tyE, bi,
      hc, hdc, hi, hf, hu, ht, hfv, hb, htr, hr⟩ => by
    have hdp : S dp := hcl p dp hSp (Or.inl ⟨0, [dp, np], _, hc, by simp⟩)
    have hnp : S np := hcl p np hSp (Or.inl ⟨0, [dp, np], _, hc, by simp⟩)
    have ch : ∀ q ∈ [idxp, fidp, unp, typ], S q := fun q hq =>
      hcl dp q hdp (Or.inl ⟨0, [idxp, fidp, unp, typ], _, hdc, hq⟩)
    exact ⟨dp, np, idxp, fidp, unp, typ, idx, fid, un, tyE, bi,
      lkTwoZoneCtor_monoOn hm.to_lkHeapMonoOn hSp hc,
      lkTwoZoneCtor_monoOn hm.to_lkHeapMonoOn hdp hdc,
      liveNatIn_mono_on hm (ch _ (by simp)) hi, liveNameIn_mono_on hm hcl (ch _ (by simp)) hf,
      liveNameIn_mono_on hm hcl (ch _ (by simp)) hu, liveExprIn_mono_on hm hcl (ch _ (by simp)) ht,
      hfv, hb, htr, liveVLCtxChainWf_mono_on hm hcl hnp hr⟩
  | p, (_, .vlet _ _) :: _, hSp, ⟨dp, np, idxp, fidp, unp, typ, valp, idx, fid, un, tyE, valE,
      hc, hdc, hi, hf, hu, ht, hv, hfv, hb1, hb2, htrt, htrv, hr⟩ => by
    have hdp : S dp := hcl p dp hSp (Or.inl ⟨0, [dp, np], _, hc, by simp⟩)
    have hnp : S np := hcl p np hSp (Or.inl ⟨0, [dp, np], _, hc, by simp⟩)
    have ch : ∀ q ∈ [idxp, fidp, unp, typ, valp], S q := fun q hq =>
      hcl dp q hdp (Or.inl ⟨1, [idxp, fidp, unp, typ, valp], _, hdc, hq⟩)
    exact ⟨dp, np, idxp, fidp, unp, typ, valp, idx, fid, un, tyE, valE,
      lkTwoZoneCtor_monoOn hm.to_lkHeapMonoOn hSp hc,
      lkTwoZoneCtor_monoOn hm.to_lkHeapMonoOn hdp hdc,
      liveNatIn_mono_on hm (ch _ (by simp)) hi, liveNameIn_mono_on hm hcl (ch _ (by simp)) hf,
      liveNameIn_mono_on hm hcl (ch _ (by simp)) hu, liveExprIn_mono_on hm hcl (ch _ (by simp)) ht,
      liveExprIn_mono_on hm hcl (ch _ (by simp)) hv, hfv, hb1, hb2, htrt, htrv,
      liveVLCtxChainWf_mono_on hm hcl hnp hr⟩

theorem sfInferEntryOk_mono_on {S : BitVec 64 → Prop} {env lkenv H H' io k v}
    (hm : LkHeapLeOn S H H') (hcl : HeapClosed H S) (hSk : S k) (hSv : S v)
    (h : SfInferEntryOk env lkenv H io k v) : SfInferEntryOk env lkenv H' io k v := by
  rcases h with ⟨kE, vE, hk, hv, hpost⟩
  refine ⟨kE, vE, liveExprIn_mono_on hm hcl hSk hk, liveExprIn_mono_on hm hcl hSv hv,
    fun lps Δ hwf hpre => ?_⟩
  obtain ⟨rE, e', r', u, hr, hchk, htrE, htrR, hT, hS⟩ := hpost lps Δ hwf hpre
  exact ⟨rE, e', r', u, liveExprIn_mono_on hm hcl hSv hr, hchk, htrE, htrR, hT, hS⟩

theorem sfWhnfEntryOk_mono_on {S : BitVec 64 → Prop} {env lkenv H H' k v}
    (hm : LkHeapLeOn S H H') (hcl : HeapClosed H S) (hSk : S k) (hSv : S v)
    (h : SfWhnfEntryOk env lkenv H k v) : SfWhnfEntryOk env lkenv H' k v := by
  rcases h with ⟨kE, vE, hk, hv, hpost⟩
  exact ⟨kE, vE, liveExprIn_mono_on hm hcl hSk hk, liveExprIn_mono_on hm hcl hSv hv, hpost⟩

theorem sfDefEqEntryOk_mono_on {S : BitVec 64 → Prop} {env lkenv H H' a b}
    (hm : LkHeapLeOn S H H') (hcl : HeapClosed H S) (hSa : S a) (hSb : S b)
    (h : SfDefEqEntryOk env lkenv H a b) : SfDefEqEntryOk env lkenv H' a b := by
  rcases h with ⟨aE, bE, ha, hb, hpost⟩
  exact ⟨aE, bE, liveExprIn_mono_on hm hcl hSa ha, liveExprIn_mono_on hm hcl hSb hb, hpost⟩

theorem sfFailEntryOk_mono_on {S : BitVec 64 → Prop} {H H' a b}
    (hm : LkHeapLeOn S H H') (hcl : HeapClosed H S) (hSa : S a) (hSb : S b)
    (h : SfFailEntryOk H a b) : SfFailEntryOk H' a b :=
  ⟨let ⟨aE, ha⟩ := h.1; ⟨aE, liveExprIn_mono_on hm hcl hSa ha⟩,
   let ⟨bE, hb⟩ := h.2; ⟨bE, liveExprIn_mono_on hm hcl hSb hb⟩⟩

theorem sfMapState_wf_buf {live live' : AllocMap} {H H' : LkHeapMap} {ms : SfMapState}
    (h : ms.Wf live H)
    (hbuf : ms.entries ≠ 0#64 → live' ms.entries = some ms.allocCap ∧ SfBufNotInH H' ms.entries) :
    ms.Wf live' H' :=
  ⟨h.1, h.2.1, fun hne => let x := h.2.2 hne; let y := hbuf hne
    ⟨x.1, x.2.1, x.2.2.1, x.2.2.2.1, x.2.2.2.2.1, y.1, y.2⟩⟩

theorem sfPsetState_wf_buf {live live' : AllocMap} {H H' : LkHeapMap} {ps : SfPsetState}
    (h : ps.Wf live H)
    (hbuf : ps.entries ≠ 0#64 → live' ps.entries = some ps.allocCap ∧ SfBufNotInH H' ps.entries) :
    ps.Wf live' H' :=
  ⟨h.1, h.2.1, fun hne => let x := h.2.2 hne; let y := hbuf hne
    ⟨x.1, x.2.1, x.2.2.1, x.2.2.2.1, x.2.2.2.2.1, y.1, y.2⟩⟩

theorem sfTcCaches_wf_mono_on {S : BitVec 64 → Prop} {env lkenv live live' H H'}
    {cs : SfTcCaches} (hm : LkHeapLeOn S H H') (hcl : HeapClosed H S)
    (hS : ∀ p, cs.roots p → S p) (hcs : cs.Wf env lkenv live H)
    (hbuf : ∀ b c, b ≠ 0#64 → live b = some c → SfBufNotInH H b →
      (b = cs.mInfer.entries ∨ b = cs.mInferOnly.entries ∨ b = cs.mWhnf.entries ∨
       b = cs.mWhnfCore.entries ∨ b = cs.mUnfold.entries ∨ b = cs.pDefEq.entries ∨
       b = cs.pFail.entries) → live' b = some c ∧ SfBufNotInH H' b) :
    cs.Wf env lkenv live' H' := by
  rcases hcs with ⟨w1, s1, w2, s2, w3, s3, w4, s4, w5, s5, w6, s6, w7, s7⟩
  refine ⟨sfMapState_wf_buf w1 (fun h =>
      let w := w1.2.2 h; hbuf _ _ h w.2.2.2.2.2.1 w.2.2.2.2.2.2 (by simp)),
    fun e he hs => sfInferEntryOk_mono_on hm hcl (hS _ (Or.inl ⟨e, he, hs, Or.inl rfl⟩))
      (hS _ (Or.inl ⟨e, he, hs, Or.inr rfl⟩)) (s1 e he hs),
    sfMapState_wf_buf w2 (fun h =>
      let w := w2.2.2 h; hbuf _ _ h w.2.2.2.2.2.1 w.2.2.2.2.2.2 (by simp)),
    fun e he hs => sfInferEntryOk_mono_on hm hcl (hS _ (Or.inr (Or.inl ⟨e, he, hs, Or.inl rfl⟩)))
      (hS _ (Or.inr (Or.inl ⟨e, he, hs, Or.inr rfl⟩))) (s2 e he hs),
    sfMapState_wf_buf w3 (fun h =>
      let w := w3.2.2 h; hbuf _ _ h w.2.2.2.2.2.1 w.2.2.2.2.2.2 (by simp)),
    fun e he hs => sfWhnfEntryOk_mono_on hm hcl
      (hS _ (Or.inr (Or.inr (Or.inl ⟨e, he, hs, Or.inl rfl⟩))))
      (hS _ (Or.inr (Or.inr (Or.inl ⟨e, he, hs, Or.inr rfl⟩)))) (s3 e he hs),
    sfMapState_wf_buf w4 (fun h =>
      let w := w4.2.2 h; hbuf _ _ h w.2.2.2.2.2.1 w.2.2.2.2.2.2 (by simp)),
    fun e he hs => sfWhnfEntryOk_mono_on hm hcl
      (hS _ (Or.inr (Or.inr (Or.inr (Or.inl ⟨e, he, hs, Or.inl rfl⟩)))))
      (hS _ (Or.inr (Or.inr (Or.inr (Or.inl ⟨e, he, hs, Or.inr rfl⟩))))) (s4 e he hs),
    sfMapState_wf_buf w5 (fun h =>
      let w := w5.2.2 h; hbuf _ _ h w.2.2.2.2.2.1 w.2.2.2.2.2.2 (by simp)),
    fun e he hs => sfWhnfEntryOk_mono_on hm hcl
      (hS _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨e, he, hs, Or.inl rfl⟩))))))
      (hS _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨e, he, hs, Or.inr rfl⟩)))))) (s5 e he hs),
    sfPsetState_wf_buf w6 (fun h =>
      let w := w6.2.2 h; hbuf _ _ h w.2.2.2.2.2.1 w.2.2.2.2.2.2 (by simp)),
    fun e he hs => sfDefEqEntryOk_mono_on hm hcl
      (hS _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨e, he, hs, Or.inl rfl⟩)))))))
      (hS _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨e, he, hs, Or.inr rfl⟩)))))))
      (s6 e he hs),
    sfPsetState_wf_buf w7 (fun h =>
      let w := w7.2.2 h; hbuf _ _ h w.2.2.2.2.2.1 w.2.2.2.2.2.2 (by simp)),
    fun e he hs => sfFailEntryOk_mono_on hm hcl
      (hS _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨e, he, hs, Or.inl rfl⟩)))))))
      (hS _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨e, he, hs, Or.inr rfl⟩)))))))
      (s7 e he hs)⟩

theorem lkEnvLiveMemVer_mono_on {S : BitVec 64 → Prop} {H H' envP envVer lkenv m}
    (hm : LkHeapLeOn S H H') (hcl : HeapClosed H S)
    (hNm : ∀ p nm, LiveNameIn H p nm → lkenv.find? nm ≠ none → S p)
    (hCi : ∀ p ci, LiveCInfoIn H p ci → (∃ nm, lkenv.find? nm = some ci) → S p)
    (h : lkEnvLiveMemVer H envP envVer lkenv m) :
    lkEnvLiveMemVer H' envP envVer lkenv m :=
  ⟨lkEnvLiveMem_mono_on hm hcl hNm hCi h.1, h.2⟩

theorem sfBufNotInH_inc {H : LkHeapMap} {o b : BitVec 64}
    (h : SfBufNotInH H b) : SfBufNotInH (H.incAtN o 1) b := by
  intro hb0; obtain ⟨hHb, hMp⟩ := h hb0; unfold LkHeapMap.incAtN
  cases ho : H o with
  | none => exact ⟨hHb, hMp⟩
  | some obj =>
    have hbo : b ≠ o := fun heq => by rw [heq, ho] at hHb; cases hHb
    refine ⟨by simp [LkHeapMap.insert, hbo, hHb], fun p o' hp lc hmp => ?_⟩
    by_cases hpo : p = o
    · subst hpo; simp only [LkHeapMap.insert, ↓reduceIte, Option.some.injEq] at hp; subst hp
      exact hMp p obj ho lc hmp
    · simp only [LkHeapMap.insert, hpo, ↓reduceIte] at hp; exact hMp p o' hp lc hmp

theorem sfTcCaches_wf_inc {env lkenv live H o} {cs : SfTcCaches}
    (hcs : cs.Wf env lkenv live H) : cs.Wf env lkenv live (H.incAtN o 1) :=
  sfTcCaches_wf_mono_on (lkHeapLe_of_incAtN H o 1) (heapClosed_true H) (fun _ _ => trivial) hcs
    fun _ _ _ hlb hnb _ => ⟨hlb, sfBufNotInH_inc hnb⟩

theorem sfTcCaches_wf_insert_fresh {env lkenv live H p obj} {cs : SfTcCaches}
    (hnone : live p = none) (hHnone : H p = none) (hnoMpz : obj.pay.mpzBuf? = none)
    (hcs : cs.Wf env lkenv live H) :
    cs.Wf env lkenv (live.insert p obj.cap) (H.insert p obj) :=
  sfTcCaches_wf_mono_on (lkHeapLe_of_alloc hHnone) (heapClosed_true H) (fun _ _ => trivial) hcs
    fun b c _ hlb hnb _ => by
      have hbp : b ≠ p := fun heq => by rw [heq, hnone] at hlb; cases hlb
      refine ⟨by simp [AllocMap.insert, hbp, hlb], fun hb0 => ?_⟩
      obtain ⟨hHb, hMp⟩ := hnb hb0
      refine ⟨by simp [LkHeapMap.insert, hbp, hHb], fun q o' hq lc hmp => ?_⟩
      by_cases hqp : q = p
      · subst hqp; simp only [LkHeapMap.insert, ↓reduceIte, Option.some.injEq] at hq; subst hq
        rw [hnoMpz] at hmp; cases hmp
      · simp only [LkHeapMap.insert, hqp, ↓reduceIte] at hq; exact hMp q o' hq lc hmp

theorem SfTcCicInvAt.to_liveHeapInv {cfg env lkenv Ψ H Δ lps k m}
    (h : SfTcCicInvAt cfg env lkenv Ψ H Δ lps k m) : LkLiveHeapInv cfg.rt H m := by
  rcases h with ⟨R, regs, live, rm, addrs, dyn, cs, _, _, _, _, _, _, hm⟩
  exact sfHeapCore_to_liveHeapInv (by fperm hm)

/-! ### 3B. All `11` Structural Invariants (`TcLowerCicInv` Fields 1–11) -/

theorem sf_inv_mono {cfg env lkenv Ψ H Δ lps k1 k2 m} (hle : k1 ≤ k2)
    (hm : SfTcCicInvAt cfg env lkenv Ψ H Δ lps k1 m) :
    SfTcCicInvAt cfg env lkenv Ψ H Δ lps k2 m := by
  rcases hm with ⟨R, regs, live, rm, addrs, dyn, cs, hcs, hfl, h1, h2, h3, h4, hmem⟩
  exact ⟨R, regs, live, rm, addrs, dyn, cs, hcs, Nat.le_trans hfl hle, h1, h2, h3, h4, hmem⟩

theorem sf_inv_ctx_wf {cfg env lkenv Ψ H Δ lps k m}
    (hm : SfTcCicInvAt cfg env lkenv Ψ H Δ lps k m) : env.CtxWF lps.length Δ.toVCtx := by
  rcases hm with ⟨_, _, _, _, _, _, _, _, _, hwf, _, _, _, _⟩
  exact vLCtx_wf_to_ctxWF hwf

theorem sf_inv_ptrs {cfg env lkenv Ψ H Δ lps k m}
    (hm : SfTcCicInvAt cfg env lkenv Ψ H Δ lps k m) :
    ∃ st R1, (cell64 cfg.tc st ⋆ R1) m ∧
    ∃ rt R2, (cell64 st rt ⋆ R2) m ∧
    ∃ pool R3, (cell64 (st + 8#64) pool ⋆ R3) m ∧
    ∃ envP R4, (cell64 (st + 16#64) envP ⋆ R4) m ∧ True := by
  rcases hm with ⟨R, regs, live, rm, addrs, dyn, cs, _, _, _, _, _, _, hmem⟩
  unfold lkTypeCheckerMem at hmem
  exact ⟨cfg.st, _, by fperm hmem, cfg.rt, _, by fperm hmem, cfg.pool, _, by fperm hmem,
    cfg.envP, _, by fperm hmem, trivial⟩

theorem sf_inv_err {cfg env lkenv Ψ H Δ lps k m}
    (hm : SfTcCicInvAt cfg env lkenv Ψ H Δ lps k m) :
    ∃ err R, (cell (t := i32) (cfg.tc + 72#64) err ⋆ R) m := by
  rcases hm with ⟨R, regs, live, rm, addrs, dyn, cs, _, _, _, _, _, _, hmem⟩
  unfold lkTypeCheckerMem lkKernelDiagMem at hmem
  exact ⟨dyn.err, _, by fperm hmem⟩

theorem sf_inv_hooks {cfg env lkenv Ψ H Δ lps k m}
    (hm : SfTcCicInvAt cfg env lkenv Ψ H Δ lps k m) :
    ∃ hooks R, (cell64 (cfg.tc + 104#64) hooks ⋆ R) m := by
  rcases hm with ⟨R, regs, live, rm, addrs, dyn, cs, _, _, _, _, _, _, hmem⟩
  unfold lkTypeCheckerMem at hmem
  exact ⟨cfg.hooks, _, by fperm hmem⟩

theorem sf_inv_eager {cfg env lkenv Ψ H Δ lps k m}
    (hm : SfTcCicInvAt cfg env lkenv Ψ H Δ lps k m) :
    ∃ er R, (cell (t := i32) (cfg.tc + 36#64) er ⋆ R) m ∧
      ∀ v m', (cell (t := i32) (cfg.tc + 36#64) v ⋆ R) m' →
        SfTcCicInvAt cfg env lkenv Ψ H Δ lps k m' := by
  rcases hm with ⟨R, regs, live, rm, addrs, dyn, cs, hcs, hfl, h1, h2, h3, h4, hmem⟩
  unfold lkTypeCheckerMem at hmem
  refine ⟨dyn.er, _, by fperm hmem, fun v m' hm' =>
    ⟨R, regs, live, rm, addrs, { dyn with er := v }, cs, hcs, hfl, h1, h2, h3, h4, ?_⟩⟩
  unfold lkTypeCheckerMem; fperm hm'

theorem sf_inv_lparams {cfg env lkenv Ψ H Δ lpsOld lpsNew lp k m}
    (hm : SfTcCicInvAt cfg env lkenv Ψ H Δ lpsOld k m) (hlp : LiveLpsIn H lp lpsNew)
    (hCompat : VLCtx.WF env lpsNew.length Δ.entries ∧
      ∀ head, LiveVLCtxChainWf env lkenv lpsOld H head Δ.entries →
        LiveVLCtxChainWf env lkenv lpsNew H head Δ.entries)
    (hBack : ∀ H2 head, H ⊆_heap H2 → LiveVLCtxChainWf env lkenv lpsNew H2 head Δ.entries →
      LiveVLCtxChainWf env lkenv lpsOld H2 head Δ.entries) :
    ∃ prevLp R, (cell64 (cfg.tc + 40#64) prevLp ⋆ R) m ∧
      (∀ m1, (cell64 (cfg.tc + 40#64) lp ⋆ R) m1 →
        SfTcCicInvAt cfg env lkenv Ψ H Δ lpsNew k m1) ∧
      (∀ H2 k' m2, H ⊆_heap H2 → SfTcCicInvAt cfg env lkenv Ψ H2 Δ lpsNew k' m2 →
        ∃ curLp R2, (cell64 (cfg.tc + 40#64) curLp ⋆ R2) m2 ∧
          ∀ m3, (cell64 (cfg.tc + 40#64) prevLp ⋆ R2) m3 →
            SfTcCicInvAt cfg env lkenv Ψ H2 Δ lpsOld k' m3) := by
  rcases hm with ⟨R, regs, live, rm, addrs, dyn, cs, hcs, hfl, hwfOld, hnd, hchOld, hlpOld, hmem⟩
  unfold lkTypeCheckerMem at hmem
  refine ⟨dyn.lpP, _, by fperm hmem, fun m1 hm1 =>
    ⟨R, regs, live, rm, addrs, { dyn with lpP := lp }, cs, hcs, hfl, hCompat.1, hnd,
      hCompat.2 dyn.head hchOld, hlp, by unfold lkTypeCheckerMem; fperm hm1⟩,
    fun H2 k' m2 hle hm2 => ?_⟩
  rcases hm2 with ⟨R2, regs2, live2, rm2, addrs2, dyn2, cs2, hcs2, hfl2, _, hnd2, hch2, _, hmem2⟩
  unfold lkTypeCheckerMem at hmem2
  exact ⟨dyn2.lpP, _, by fperm hmem2, fun m3 hm3 =>
    ⟨R2, regs2, live2, rm2, addrs2, { dyn2 with lpP := dyn.lpP }, cs2, hcs2, hfl2, hwfOld, hnd2,
      hBack H2 dyn2.head hle hch2, liveLpsIn_mono hle hlpOld,
      by unfold lkTypeCheckerMem; fperm hm3⟩⟩

theorem sf_inv_fuel {cfg env lkenv Ψ H Δ lps k m}
    (hm : SfTcCicInvAt cfg env lkenv Ψ H Δ lps k m) :
    ∃ fl R, (cell64 (cfg.tc + 64#64) fl ⋆ R) m ∧ fl.toNat ≤ k ∧
      (fl ≠ 0#64 → ∀ m', (cell64 (cfg.tc + 64#64) (fl - 1#64) ⋆ R) m' →
        SfTcCicInvAt cfg env lkenv Ψ H Δ lps (fl.toNat - 1) m') := by
  rcases hm with ⟨R, regs, live, rm, addrs, dyn, cs, hcs, hfl, h1, h2, h3, h4, hmem⟩
  unfold lkTypeCheckerMem at hmem
  refine ⟨dyn.fl, _, by fperm hmem, hfl, fun hne m' hm' => ?_⟩
  have hpos : 0 < dyn.fl.toNat := Nat.pos_of_ne_zero fun h0 => hne (BitVec.eq_of_toNat_eq h0)
  have hsub : (dyn.fl - 1#64).toNat = dyn.fl.toNat - 1 := by
    rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; change 1 ≤ _; omega),
      show (1#64 : BitVec 64).toNat = 1 from rfl]
  exact ⟨R, regs, live, rm, addrs, { dyn with fl := dyn.fl - 1#64 }, cs, hcs,
    by dsimp only; omega, h1, h2, h3, h4, by unfold lkTypeCheckerMem; fperm hm'⟩

theorem sf_inv_rec {cfg env lkenv Ψ H Δ lps k m}
    (hm : SfTcCicInvAt cfg env lkenv Ψ H Δ lps k m) :
    ∃ rd maxRd fl R,
      (cell64 (cfg.tc + 48#64) rd ⋆ cell64 (cfg.tc + 56#64) maxRd ⋆
       cell64 (cfg.tc + 64#64) fl ⋆ R) m ∧ fl.toNat ≤ k ∧
      (rd.ult maxRd = true → fl ≠ 0#64 →
        ∀ m1, (cell64 (cfg.tc + 48#64) (rd + 1#64) ⋆ cell64 (cfg.tc + 56#64) maxRd ⋆
               cell64 (cfg.tc + 64#64) (fl - 1#64) ⋆ R) m1 →
          SfTcCicInvAt cfg env lkenv Ψ H Δ lps (fl.toNat - 1) m1) := by
  rcases hm with ⟨R, regs, live, rm, addrs, dyn, cs, hcs, hfl, h1, h2, h3, h4, hmem⟩
  unfold lkTypeCheckerMem at hmem
  refine ⟨dyn.recD, dyn.maxRecD, dyn.fl, _, by fperm hmem, hfl, fun _ hne m1 hm1 => ?_⟩
  have hpos : 0 < dyn.fl.toNat := Nat.pos_of_ne_zero fun h0 => hne (BitVec.eq_of_toNat_eq h0)
  have hsub : (dyn.fl - 1#64).toNat = dyn.fl.toNat - 1 := by
    rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; change 1 ≤ _; omega),
      show (1#64 : BitVec 64).toNat = 1 from rfl]
  exact ⟨R, regs, live, rm, addrs, { dyn with recD := dyn.recD + 1#64, fl := dyn.fl - 1#64 }, cs,
    hcs, by dsimp only; omega, h1, h2, h3, h4, by unfold lkTypeCheckerMem; fperm hm1⟩

theorem sf_inv_rec_exit {cfg env lkenv Ψ H Δ lps k m}
    (hm : SfTcCicInvAt cfg env lkenv Ψ H Δ lps k m) :
    ∃ rd R, (cell64 (cfg.tc + 48#64) rd ⋆ R) m ∧
      ∀ m', (cell64 (cfg.tc + 48#64) (rd - 1#64) ⋆ R) m' →
        SfTcCicInvAt cfg env lkenv Ψ H Δ lps k m' := by
  rcases hm with ⟨R, regs, live, rm, addrs, dyn, cs, hcs, hfl, h1, h2, h3, h4, hmem⟩
  unfold lkTypeCheckerMem at hmem
  exact ⟨dyn.recD, _, by fperm hmem, fun m' hm' =>
    ⟨R, regs, live, rm, addrs, { dyn with recD := dyn.recD - 1#64 }, cs, hcs, hfl, h1, h2, h3, h4,
      by unfold lkTypeCheckerMem; fperm hm'⟩⟩

theorem sf_inv_lctx_save {cfg env lkenv Ψ H Δ lps k m}
    (hm : SfTcCicInvAt cfg env lkenv Ψ H Δ lps k m) :
    ∃ sh sn R, (cell64 (cfg.tc + 8#64) sh ⋆ cell64 (cfg.tc + 16#64) sn ⋆ R) m ∧
      ∀ H' Δ' k' m', H ⊆_heap H' → SfTcCicInvAt cfg env lkenv Ψ H' Δ' lps k' m' →
        ∃ cur oldN R', (cell64 (cfg.tc + 8#64) cur ⋆ cell64 (cfg.tc + 16#64) oldN ⋆ R') m' ∧
          ∀ m'', (cell64 (cfg.tc + 8#64) sh ⋆ cell64 (cfg.tc + 16#64) sn ⋆ R') m'' →
            SfTcCicInvAt cfg env lkenv Ψ H' Δ lps k' m'' := by
  rcases hm with ⟨R, regs, live, rm, addrs, dyn, cs, _, _, hwf, hnd, hch, _, hmem⟩
  unfold lkTypeCheckerMem lkLocalCtxMem at hmem
  rw [show cfg.tc + 8#64 + 8#64 = cfg.tc + 16#64 by rw [BitVec.add_assoc]; rfl] at hmem
  refine ⟨dyn.head, dyn.numIdx, _, by fperm hmem, fun H' Δ' k' m' hle hm' => ?_⟩
  rcases hm' with ⟨R', regs', live', rm', addrs', dyn', cs', hcs', hfl', _, _, _, hlp', hmem'⟩
  unfold lkTypeCheckerMem lkLocalCtxMem at hmem'
  rw [show cfg.tc + 8#64 + 8#64 = cfg.tc + 16#64 by rw [BitVec.add_assoc]; rfl] at hmem'
  refine ⟨dyn'.head, dyn'.numIdx, _, by fperm hmem', fun m'' hm'' =>
    ⟨R', regs', live', rm', addrs', { dyn' with head := dyn.head, numIdx := dyn.numIdx }, cs',
      hcs', hfl', hwf, hnd, liveVLCtxChainWf_mono_on hle (heapClosed_true H) trivial hch, hlp',
      ?_⟩⟩
  unfold lkTypeCheckerMem lkLocalCtxMem
  rw [show cfg.tc + 8#64 + 8#64 = cfg.tc + 16#64 by rw [BitVec.add_assoc]; rfl]; fperm hm''

end

/-! ## 4.  Axiom Hygiene Guards (100% Direct Public Coverage) -/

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
#assert_std3 lkTcIsNatSuccLiveSpec
#assert_std3 lk_tc_is_nat_succ_live_wp
#assert_std3 lkLitTypeLiveSpec
#assert_std3 lk_lit_type_live_wp
#assert_std3 SfTcCicEnvMeta
#assert_std3 SfTcCicEnvMeta.toTcEnvMeta
#assert_std3 SfTcCicEnvMeta.defeq_cast
#assert_std3 hasType_lift_closed0
#assert_std3 lkUnfoldConst_isDefEq
#assert_std3 lkUnfoldAppSpine_isDefEq
#assert_std3 SfTcConfig
#assert_std3 SfMapState
#assert_std3 SfMapState.Wf
#assert_std3 SfMapState.mem
#assert_std3 SfPsetState
#assert_std3 SfPsetState.Wf
#assert_std3 SfPsetState.mem
#assert_std3 SfInferEntryOk
#assert_std3 SfWhnfEntryOk
#assert_std3 SfDefEqEntryOk
#assert_std3 SfFailEntryOk
#assert_std3 SfMapSemOk
#assert_std3 SfPsetSemOk
#assert_std3 SfCacheSlot
#assert_std3 SfCacheSlot.addr
#assert_std3 SfCacheSlot.entryOk
#assert_std3 SfPsetSlot
#assert_std3 SfPsetSlot.addr
#assert_std3 SfPsetSlot.entryOk
#assert_std3 SfTcCaches
#assert_std3 SfTcCaches.Wf
#assert_std3 SfTcCaches.mem
#assert_std3 SfTcCaches.roots
#assert_std3 SfTcCaches.bufLive
#assert_std3 SfTcDyn
#assert_std3 lkEnvLiveMemVer
#assert_std3 SfTcCoreInv
#assert_std3 SfModeVAccelSound
#assert_std3 SfHooksMem
#assert_std3 SfTcCicInvAt
#assert_std3 SfTcCicInv
#assert_std3 LiveObjPtrOrNull
#assert_std3 SfTcRootSet
#assert_std3 liveVLCtxChainWf_mono_on
#assert_std3 sfInferEntryOk_mono_on
#assert_std3 sfWhnfEntryOk_mono_on
#assert_std3 sfDefEqEntryOk_mono_on
#assert_std3 sfFailEntryOk_mono_on
#assert_std3 sfMapState_wf_buf
#assert_std3 sfPsetState_wf_buf
#assert_std3 sfTcCaches_wf_mono_on
#assert_std3 lkEnvLiveMemVer_mono_on
#assert_std3 sfBufNotInH_inc
#assert_std3 sfTcCaches_wf_inc
#assert_std3 sfTcCaches_wf_insert_fresh
#assert_std3 SfTcCicInvAt.to_liveHeapInv
#assert_std3 sf_inv_mono
#assert_std3 sf_inv_ctx_wf
#assert_std3 sf_inv_ptrs
#assert_std3 sf_inv_err
#assert_std3 sf_inv_hooks
#assert_std3 sf_inv_eager
#assert_std3 sf_inv_lparams
#assert_std3 sf_inv_fuel
#assert_std3 sf_inv_rec
#assert_std3 sf_inv_rec_exit
#assert_std3 sf_inv_lctx_save

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpMaps
