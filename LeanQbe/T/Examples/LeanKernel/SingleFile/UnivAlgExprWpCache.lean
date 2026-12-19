/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAlgExprWpCtors
public import LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgCommon
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.Bytes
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
# Wave-E3 Exact-RC Pointer-Sharing Updaters & `LkReplaceCache` (`SingleFile/UnivAlgExprWpCache`)

Architecture-free (`0` ISA imports, `0` `@[extern]`, `0` `unsafe`, `0` `maxHeartbeats`, `<= std3`,
`#assert_std3` on 100% of public declarations, `0` `sorry`) exact-RC discharge of:
1. All `6` `Core/Replace` updaters (`lk_expr_update_{app,lam,forall,let,mdata,proj}`) over
   `lkDecExtCoreSpec` + `LkAlgRcState`.
2. Exact-`lkRepSlotRc` `LkReplaceCache` mutators (`lk_rep_cache_{destroy,grow,insert}`) directly
   over `LkTwoZoneExtInv` + `LkAlgRcState`, plus `LkRepCacheBuf` exact-RC wrappers.
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAlgExprWpCache

open Std.ExtHashMap LeanQbe.T LeanQbe.T.FC LeanQbe.T.FC.Index64 LeanQbe.T.Rep LeanQbe.T.Native
open LeanQbe.T.Std.Alloc.Spec LeanQbe.T.Std.Alloc.Spec.Slab
open LeanQbe.T.Std.Alloc.Growable.Spec.MultiHeap
open Runtime.LeanObj Runtime.Spec Runtime.ProofsLeanObj Runtime.ProofsLeanObjDec
open Runtime.ProofsTwoZoneExt Core.Expr Core.Replace Core.Spec Core.ProofsData Core.ProofsTwoZone
open Core.ProofsNameLevelCtors Core.ProofsExpr Core.ProofsExprCtors Core.ProofsReplaceUpdaters
open Core.ProofsCoreAlgReplace Core.ProofsCoreAlgLevel Core.ProofsCoreAlgCommon
open TypeChecker.Spec TypeChecker.EngineWpFullCic
open UnivHeapDen UnivTcCicRuntimeWpBase UnivTcCicRuntimeWpCore UnivTcCicEnvWpBase
open UnivTcCicEnvWpZoneEx UnivTcCicEnvWpCtors UnivTcWhnfDeepWpBase UnivTcWhnfDeepWpInstBase
open UnivTcCicUnifiedWpBase UnivAlgExprWpBase UnivAlgExprWpCtors
open scoped LeanQbe.T.FC

-- Strict architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "SingleFile.UnivAlgExprWpCache leaked arch imports: {arch.toList}"

/-! ## 0. Private Helpers: `lkRepSlotRc`, Cache Entry Memory, & Linear-Probe Bounds -/

private theorem jnz_t {b : Bool} {P Q : Prop} (hb : b = true) (hp : P) :
    (b = true → P) ∧ (b = false → Q) := ⟨fun _ => hp, fun h => (by rw [hb] at h; cases h)⟩
private theorem jnz_f {b : Bool} {P Q : Prop} (hb : b = false) (hq : Q) :
    (b = true → P) ∧ (b = false → Q) := ⟨fun h => (by rw [hb] at h; cases h), fun _ => hq⟩
private theorem off0_i (p : BitVec 64) :
    p + 8#64 + ((0 : BitVec 32).setWidth 64 <<< 3) = p + 8#64 := by
  change p + 8#64 + 0#64 = p + 8#64; rw [BitVec.add_zero]
private theorem off1_i (p : BitVec 64) :
    p + 8#64 + ((1 : BitVec 32).setWidth 64 <<< 3) = p + 16#64 := by rw [BitVec.add_assoc]; rfl
private theorem off2_i (p : BitVec 64) :
    p + 8#64 + ((2 : BitVec 32).setWidth 64 <<< 3) = p + 24#64 := by rw [BitVec.add_assoc]; rfl
private theorem off3_i (p : BitVec 64) :
    p + 8#64 + ((3 : BitVec 32).setWidth 64 <<< 3) = p + 32#64 := by rw [BitVec.add_assoc]; rfl
private theorem liveNameIn_liveObjAt_i {H : LkHeapMap} {p : BitVec 64} {nm : LkName}
    (hnm : LiveNameIn H p nm) : LkLiveObjAtH H p := by
  cases nm with
  | anonymous =>
    dsimp only [LiveNameIn, LkName.Realizes] at hnm; subst hnm; exact Or.inr (Or.inl (by decide))
  | str _ _ | num _ _ =>
    rcases hnm with ⟨_, _, ⟨_, _, ⟨o, ho, _⟩ | ⟨_, hp, _⟩⟩, _⟩
    · exact Or.inr (Or.inr ⟨o, ho⟩)
    · cases hp
private theorem lkExprBinderInfoSpec_mono_i {e : BitVec 64} {m : Mem 64} {Q1 Q2 : Post [i32]}
    {X1 X2 : XPost} (h : lkExprBinderInfoSpec (e, ()) m Q1 X1) (himp : ∀ r m', Q1 r m' → Q2 r m') :
    lkExprBinderInfoSpec (e, ()) m Q2 X2 := by
  rcases h with ⟨hns, hdr, R, hbr⟩; refine ⟨hns, hdr, R, ?_⟩
  by_cases hbi : hdr.tag = 6#8 ∨ hdr.tag = 7#8
  · rw [ite_eq_left hbi] at hbr ⊢; rcases hbr with ⟨bi, hm, hQ⟩; exact ⟨bi, hm, himp _ _ hQ⟩
  · rw [ite_eq_right hbi] at hbr ⊢; exact ⟨hbr.1, himp _ _ hbr.2⟩
private theorem lkExprLetNondepSpec_mono_i {e : BitVec 64} {m : Mem 64} {Q1 Q2 : Post [i32]}
    {X1 X2 : XPost} (h : lkExprLetNondepSpec (e, ()) m Q1 X1) (himp : ∀ r m', Q1 r m' → Q2 r m') :
    lkExprLetNondepSpec (e, ()) m Q2 X2 := by
  rcases h with ⟨hns, hdr, R, hbr⟩; refine ⟨hns, hdr, R, ?_⟩
  by_cases h8 : hdr.tag = 8#8
  · rw [ite_eq_left h8] at hbr ⊢; rcases hbr with ⟨nd, hm, hQ⟩; exact ⟨nd, hm, himp _ _ hQ⟩
  · rw [ite_eq_right h8] at hbr ⊢; exact ⟨hbr.1, himp _ _ hbr.2⟩

public section

/-- Exact RC contribution of an `LkReplaceCache` slot array (`+1` per live entry's `val`). -/
@[expose] def lkRepSlotRc : List LkRepEntryVal → BitVec 64 → Nat
  | [], _ => 0
  | e :: es, q => (if e.key = 0#64 then 0 else rcUnit e.val q) + lkRepSlotRc es q

end

private theorem lkRepSlotRc_append (a b : List LkRepEntryVal) (q : BitVec 64) :
    lkRepSlotRc (a ++ b) q = lkRepSlotRc a q + lkRepSlotRc b q := by
  induction a with
  | nil => simp [lkRepSlotRc]
  | cons _ _ ih => simp only [List.cons_append, lkRepSlotRc, ih]; omega
private theorem lkRepSlotRc_replicate_zero (n : Nat) (q : BitVec 64) :
    lkRepSlotRc (List.replicate n ⟨0#64, 0#32, 0#32, 1#64⟩) q = 0 := by
  induction n with | zero => rfl | succ _ ih => simp [List.replicate_succ, lkRepSlotRc, ih]
private theorem lkRepSlotRc_set_zero :
    ∀ {xs : List LkRepEntryVal} {idx : Nat} {ent : LkRepEntryVal}
      (hlt : idx < xs.length) (_ : xs[idx].key = 0#64) (q : BitVec 64),
      lkRepSlotRc (xs.set idx ent) q =
        lkRepSlotRc xs q + if ent.key = 0#64 then 0 else rcUnit ent.val q
  | [], _, _, hlt, _, _ => absurd hlt (Nat.not_lt_zero _)
  | _ :: _, 0, _, _, h0, _ => by
    simp only [List.getElem_cons_zero] at h0
    simp only [List.set_cons_zero, lkRepSlotRc, h0, ↓reduceIte, Nat.zero_add]; omega
  | _ :: _, idx + 1, _, hlt, h0, q => by
    simp only [List.getElem_cons_succ] at h0
    simp only [List.set_cons_succ, lkRepSlotRc,
      lkRepSlotRc_set_zero (Nat.lt_of_succ_lt_succ hlt) h0 q]; omega
private theorem cell_to_reg8_i {p v : BitVec 64} {F : Mem 64 → Prop} {m : Mem 64}
    (h : (cell64 p v ⋆ F) m) : (region p 8 ⋆ F) m :=
  sep_mono (P := cell64 p v)
    (fun _ hc => ⟨Int.toBytes 8 v.toInt, Int.toBytes_length 8 v.toInt, hc.symm⟩) h
private theorem cell_to_reg4_i {p : BitVec 64} {v : BitVec 32} {F : Mem 64 → Prop} {m : Mem 64}
    (h : (cell (t := i32) p v ⋆ F) m) : (region p 4 ⋆ F) m :=
  sep_mono (P := cell (t := i32) p v)
    (fun _ hc => ⟨Int.toBytes 4 v.toInt, Int.toBytes_length 4 v.toInt, hc.symm⟩) h

private theorem craw_reg408_i {craw a b c : BitVec 64} {P : Mem 64 → Prop} {m : Mem 64}
    (h1 : (region craw 384 ⋆ cell64 (craw + 384#64) a ⋆ cell64 (craw + 392#64) b ⋆
      cell64 (craw + 400#64) c ⋆ P) m) : (region craw 408 ⋆ P) m := by
  have a1 := cell_to_reg8_i (by fperm h1 : (cell64 (craw + 384#64) a ⋆ _) m)
  have a2 := cell_to_reg8_i (by fperm a1 : (cell64 (craw + 392#64) b ⋆ _) m)
  have a3 := cell_to_reg8_i (by fperm a2 : (cell64 (craw + 400#64) c ⋆ _) m)
  rw [region_split_at (p := craw) (a := 384) (b := 408) (by decide) (by decide),
    show (408 - 384 : Nat) = 24 from rfl,
    region_split_at (p := craw + 384#64) (a := 8) (b := 24) (by decide) (by decide),
    show craw + 384#64 + BitVec.ofNat 64 8 = craw + 392#64 by rw [BitVec.add_assoc]; rfl,
    show (24 - 8 : Nat) = 16 from rfl,
    region_split_at (p := craw + 392#64) (a := 8) (b := 16) (by decide) (by decide),
    show craw + 392#64 + BitVec.ofNat 64 8 = craw + 400#64 by rw [BitVec.add_assoc]; rfl,
    show (16 - 8 : Nat) = 8 from rfl]
  fperm a3

private theorem reg24_split_i (p : BitVec 64) :
    region p 24 =
      (region p 8 ⋆ region (p + 8#64) 4 ⋆ region (p + 12#64) 4 ⋆ region (p + 16#64) 8) := by
  rw [region_split_at (p := p) (a := 8) (b := 24) (by decide) (by decide),
    show (24 - 8 : Nat) = 16 from rfl,
    region_split_at (p := p + 8#64) (a := 4) (b := 16) (by decide) (by decide),
    show p + 8#64 + BitVec.ofNat 64 4 = p + 12#64 by rw [BitVec.add_assoc]; rfl,
    show (16 - 4 : Nat) = 12 from rfl,
    region_split_at (p := p + 12#64) (a := 4) (b := 12) (by decide) (by decide),
    show p + 12#64 + BitVec.ofNat 64 4 = p + 16#64 by rw [BitVec.add_assoc]; rfl,
    show (12 - 4 : Nat) = 8 from rfl]; ac_rfl

private theorem lkRepEntry_to_reg24_i {p : BitVec 64} {e : LkRepEntryVal} {F : Mem 64 → Prop}
    {m : Mem 64} (hm : (e.atPtr p ⋆ F) m) : (region p 24 ⋆ F) m := by
  unfold LkRepEntryVal.atPtr at hm
  have a1 := cell_to_reg8_i (by fperm hm : (cell64 p e.key ⋆ _) m)
  have a2 := cell_to_reg4_i (by fperm a1 : (cell (t := i32) (p + 8#64) e.offset ⋆ _) m)
  have a3 := cell_to_reg4_i (by fperm a2 : (cell (t := i32) (p + 12#64) e.pad ⋆ _) m)
  have a4 := cell_to_reg8_i (by fperm a3 : (cell64 (p + 16#64) e.val ⋆ _) m)
  rw [reg24_split_i]; fperm a4

private theorem lkRepEntriesMem_to_reg_i :
    ∀ {p : BitVec 64} {xs : List LkRepEntryVal} {F : Mem 64 → Prop} {m : Mem 64},
      xs.length * 24 < 2 ^ 64 → (lkRepEntriesMem p xs ⋆ F) m → (region p (xs.length * 24) ⋆ F) m
  | _, [], _, _, _, hm => by simpa [lkRepEntriesMem, region_zero] using hm
  | p, _ :: xs, F, m, hlt, hm => by
    simp only [lkRepEntriesMem, List.length_cons] at hm hlt ⊢
    have h1 := lkRepEntry_to_reg24_i (by fperm hm :
      (_ ⋆ (lkRepEntriesMem (p + 24#64) xs ⋆ F)) m)
    have h2 := lkRepEntriesMem_to_reg_i (p := p + 24#64) (xs := xs) (F := region p 24 ⋆ F)
      (by omega) (by fperm h1)
    rw [region_split_at (p := p) (a := 24) (b := (xs.length + 1) * 24) (by omega) (by omega),
      show (xs.length + 1) * 24 - 24 = xs.length * 24 by omega]
    fperm h2

private theorem reg24_to_entry_i {p : BitVec 64} {F : Mem 64 → Prop} {m : Mem 64}
    (hm : (region p 24 ⋆ F) m) : ∃ e : LkRepEntryVal, (e.atPtr p ⋆ F) m := by
  rw [reg24_split_i] at hm
  obtain ⟨k, hm1⟩ := sep_ex_l.mp (sep_mono (fun _ hx => region_to_cell_bits (b := 8) hx)
    (by fperm hm : (region p 8 ⋆ _) m))
  change (cell64 p k ⋆ _) m at hm1
  obtain ⟨o, hm2⟩ := sep_ex_l.mp (sep_mono (fun _ hx => region_to_cell_bits (b := 4) hx)
    (by fperm hm1 : (region (p + 8#64) 4 ⋆ _) m))
  obtain ⟨pd, hm3⟩ := sep_ex_l.mp (sep_mono (fun _ hx => region_to_cell_bits (b := 4) hx)
    (by fperm hm2 : (region (p + 12#64) 4 ⋆ _) m))
  obtain ⟨v, hm4⟩ := sep_ex_l.mp (sep_mono (fun _ hx => region_to_cell_bits (b := 8) hx)
    (by fperm hm3 : (region (p + 16#64) 8 ⋆ _) m))
  change (cell64 (p + 16#64) v ⋆ _) m at hm4
  exact ⟨⟨k, o, pd, v⟩, by unfold LkRepEntryVal.atPtr; fperm hm4⟩

private theorem lkRepEntriesMem_append_i (p : BitVec 64) (xs ys : List LkRepEntryVal) :
    lkRepEntriesMem p (xs ++ ys) =
      (lkRepEntriesMem p xs ⋆ lkRepEntriesMem (p + BitVec.ofNat 64 (xs.length * 24)) ys) := by
  induction xs generalizing p with
  | nil =>
    simp only [List.nil_append, lkRepEntriesMem, List.length_nil, Nat.zero_mul]
    rw [BitVec.add_zero, sep_comm, sep_emp]
  | cons x xs ih =>
    simp only [List.cons_append, lkRepEntriesMem, List.length_cons]
    rw [ih (p + 24#64), BitVec.add_assoc,
      show (24#64 : BitVec 64) + BitVec.ofNat 64 (xs.length * 24) =
        BitVec.ofNat 64 ((xs.length + 1) * 24) by
          apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add, BitVec.toNat_ofNat]; omega]
    ac_rfl

private theorem list_set_take_drop_i {α : Type} :
    ∀ (xs : List α) (i : Nat) (v : α), i < xs.length →
      xs.set i v = xs.take i ++ v :: xs.drop (i + 1)
  | [], _, _, h => absurd h (Nat.not_lt_zero _)
  | _ :: _, 0, _, _ => rfl
  | x :: xs, i + 1, v, h => by
    simpa using congrArg (x :: ·) (list_set_take_drop_i xs i v (Nat.lt_of_succ_lt_succ h))
private theorem list_mem_set_i {α : Type} {xs : List α} {idx : Nat} {v x : α}
    (hx : x ∈ xs.set idx v) : x ∈ xs ∨ x = v := by
  induction xs generalizing idx with
  | nil => simp at hx
  | cons a as ih =>
    cases idx with
    | zero =>
      simp only [List.set_cons_zero, List.mem_cons] at hx
      exact hx.elim Or.inr (fun h => Or.inl (List.mem_cons_of_mem a h))
    | succ k =>
      simp only [List.set_cons_succ, List.mem_cons] at hx
      exact hx.elim (fun h => Or.inl (h ▸ List.mem_cons_self))
        fun h => (ih h).elim (fun h1 => Or.inl (List.mem_cons_of_mem a h1)) Or.inr
private instance : Inhabited LkRepEntryVal := ⟨⟨0#64, 0#32, 0#32, 1#64⟩⟩
private theorem count_used_lt_ex0_i :
    ∀ (xs : List LkRepEntryVal), (xs.filter (fun e => e.key != 0#64)).length < xs.length →
      ∃ k < xs.length, xs[k]!.key = 0#64
  | [], h => by simp at h
  | x :: xs, h => by
    by_cases hx : x.key = 0#64
    · exact ⟨0, Nat.zero_lt_succ _, by simpa using hx⟩
    · simp only [List.filter_cons, show (x.key != 0#64) = true by simp [hx], ↓reduceIte,
        List.length_cons] at h
      obtain ⟨k, hlt, hk⟩ := count_used_lt_ex0_i xs (by omega)
      exact ⟨k + 1, Nat.succ_lt_succ hlt, by simpa [hlt] using hk⟩
private theorem count_used_set0_i {xs : List LkRepEntryVal} {idx : Nat} {ent : LkRepEntryVal}
    (hlt : idx < xs.length) (h0 : xs[idx].key = 0#64) :
    ((xs.set idx ent).filter (fun e => e.key != 0#64)).length ≤
      (xs.filter (fun e => e.key != 0#64)).length + 1 := by
  induction xs generalizing idx with
  | nil => simp at hlt
  | cons x xs ih =>
    cases idx with
    | zero =>
      simp only [List.getElem_cons_zero] at h0
      simp only [List.set_cons_zero, List.filter_cons, show (x.key != 0#64) = false by simp [h0],
        Bool.false_eq_true, ↓reduceIte]; by_cases he : (ent.key != 0#64) = true <;> simp [he]
    | succ k =>
      simp only [List.getElem_cons_succ] at h0
      simp only [List.set_cons_succ, List.filter_cons]
      have hrec := ih (Nat.lt_of_succ_lt_succ hlt) h0
      by_cases hx : (x.key != 0#64) = true <;> simp [hx] <;> omega
private def dist0_i (xs : List LkRepEntryVal) (mask idx : Nat) : Nat → Nat
  | 0 => 0
  | fuel + 1 => if xs[idx]!.key = 0#64 then 0 else 1 + dist0_i xs mask ((idx + 1) &&& mask) fuel
private theorem pow2_and_i {n x : Nat} (hpow : ∃ k, n = 2 ^ k) : x &&& (n - 1) = x % n := by
  rcases hpow with ⟨k, rfl⟩; exact Nat.and_two_pow_sub_one_eq_mod x k

private theorem dist0_step_i {xs : List LkRepEntryVal} {cap idx : Nat}
    (hpow : ∃ k, cap = 2 ^ k) (hpos : 0 < cap)
    (hex : ∃ j < cap, xs[j]!.key = 0#64) (hidx : idx < cap) (hne : xs[idx]!.key ≠ 0#64) :
    dist0_i xs (cap - 1) ((idx + 1) &&& (cap - 1)) cap < dist0_i xs (cap - 1) idx cap := by
  have hmod : ∀ y, y &&& (cap - 1) = y % cap := fun _ => pow2_and_i hpow
  obtain ⟨j, hjlt, hj0⟩ := hex
  have hbd : ∀ (f s : Nat), (∃ d < f, xs[(s + d) % cap]!.key = 0#64) →
      dist0_i xs (cap - 1) (s % cap) f < f := by
    intro f; induction f with
    | zero => intro _ ⟨_, hd, _⟩; omega
    | succ f' ih =>
      intro s ⟨d, hd, hzd⟩; unfold dist0_i; cases d with
      | zero => simp only [Nat.add_zero] at hzd; rw [ite_eq_left hzd]; omega
      | succ d' =>
        by_cases h0 : xs[s % cap]!.key = 0#64
        · rw [ite_eq_left h0]; omega
        · rw [ite_eq_right h0, show (s % cap + 1) &&& (cap - 1) = (s + 1) % cap by
            rw [hmod, Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]]
          have := ih (s + 1) ⟨d', by omega, by rwa [show s + 1 + d' = s + (d' + 1) by omega]⟩
          omega
  have hlt_cap : dist0_i xs (cap - 1) idx cap < cap := by
    have hd : ∃ d < cap, xs[(idx + d) % cap]!.key = 0#64 := by
      by_cases hij : idx ≤ j
      · exact ⟨j - idx, by omega, by
          rw [show idx + (j - idx) = j by omega, Nat.mod_eq_of_lt hjlt]; exact hj0⟩
      · exact ⟨cap + j - idx, by omega, by
          rw [show idx + (cap + j - idx) = j + cap by omega, Nat.add_mod_right,
            Nat.mod_eq_of_lt hjlt]; exact hj0⟩
    have := hbd cap idx hd; rwa [Nat.mod_eq_of_lt hidx] at this
  have hEq : ∀ (f a : Nat), dist0_i xs (cap - 1) a f < f →
      dist0_i xs (cap - 1) a (f + 1) = dist0_i xs (cap - 1) a f := by
    intro f; induction f with
    | zero => intro _ h; omega
    | succ f' ih =>
      intro a h; conv => lhs; unfold dist0_i
      conv => rhs; unfold dist0_i
      unfold dist0_i at h; by_cases h0 : xs[a]!.key = 0#64
      · simp only [h0, ↓reduceIte]
      · rw [ite_eq_right h0] at h ⊢; have hrec := ih ((a + 1) &&& (cap - 1)) (by omega)
        simp only [hrec, h0, ↓reduceIte]
  have h1 : dist0_i xs (cap - 1) idx cap =
      1 + dist0_i xs (cap - 1) ((idx + 1) &&& (cap - 1)) (cap - 1) := by
    cases hcap : cap with | zero => omega | succ _ =>
      conv => lhs; unfold dist0_i
      rw [ite_eq_right hne, Nat.add_sub_cancel]
  have h3 : dist0_i xs (cap - 1) ((idx + 1) &&& (cap - 1)) cap =
      dist0_i xs (cap - 1) ((idx + 1) &&& (cap - 1)) (cap - 1) := by
    have hcs : (cap - 1) + 1 = cap := by omega
    conv => lhs; rw [← hcs]
    exact hEq (cap - 1) ((idx + 1) &&& (cap - 1)) (by omega)
  omega

public section

/-! ## 1. Exact-`lkDecExtCoreSpec` Pointer-Sharing Updaters (`6` fns + `LkAlgRcState` Wrappers) -/

@[expose] def lkExprUpdateAppExtSpec : Spec [i64, i64, i64, i64] [i64] :=
  fun (rt, orig, nfn, narg, ()) m Q X =>
    ∃ (ofn oarg : BitVec 64) (F : Mem 64 → Prop),
      (cell64 (orig + 8#64) ofn ⋆ cell64 (orig + 16#64) oarg ⋆ F) m ∧
      if nfn = ofn ∧ narg = oarg then
        lkDecExtCoreSpec (rt, nfn, ()) m (fun _ m1 =>
          lkDecExtCoreSpec (rt, narg, ()) m1 (fun _ m2 =>
            lkIncSpec (orig, ()) m2 (fun _ m3 => Q (orig, ()) m3) (fun _ _ _ _ => False))
            (fun _ _ _ _ => False)) (fun _ _ _ _ => False)
      else lkExprMkAppExtSpec (rt, nfn, narg, ()) m Q X

@[expose] def lkExprUpdateBinderExtSpec (tag : Nat) (seed : BitVec 32) :
    Spec [i64, i64, i64, i64] [i64] :=
  fun (rt, orig, nty, nbody, ()) m Q X =>
    ∃ (nm oty obody : BitVec 64) (F : Mem 64 → Prop),
      (cell64 (orig + 8#64) nm ⋆ cell64 (orig + 16#64) oty ⋆ cell64 (orig + 24#64) obody ⋆ F) m ∧
      if nty = oty ∧ nbody = obody then
        lkDecExtCoreSpec (rt, nty, ()) m (fun _ m1 =>
          lkDecExtCoreSpec (rt, nbody, ()) m1 (fun _ m2 =>
            lkIncSpec (orig, ()) m2 (fun _ m3 => Q (orig, ()) m3) (fun _ _ _ _ => False))
            (fun _ _ _ _ => False)) (fun _ _ _ _ => False)
      else
        lkIncSpec (nm, ()) m (fun _ m1 =>
          lkExprBinderInfoSpec (orig, ()) m1 (fun (bi, ()) m2 =>
            lkExprMkBinderExtSpec tag seed (rt, nm, nty, nbody, bi, ()) m2 Q X)
            (fun _ _ _ _ => False)) (fun _ _ _ _ => False)

@[expose] def lkExprUpdateLetExtSpec : Spec [i64, i64, i64, i64, i64] [i64] :=
  fun (rt, orig, nty, nval, nbody, ()) m Q X =>
    ∃ (nm oty oval obody : BitVec 64) (F : Mem 64 → Prop),
      (cell64 (orig + 8#64) nm ⋆ cell64 (orig + 16#64) oty ⋆
       cell64 (orig + 24#64) oval ⋆ cell64 (orig + 32#64) obody ⋆ F) m ∧
      if nty = oty ∧ nval = oval ∧ nbody = obody then
        lkDecExtCoreSpec (rt, nty, ()) m (fun _ m1 =>
          lkDecExtCoreSpec (rt, nval, ()) m1 (fun _ m2 =>
            lkDecExtCoreSpec (rt, nbody, ()) m2 (fun _ m3 =>
              lkIncSpec (orig, ()) m3 (fun _ m4 => Q (orig, ()) m4) (fun _ _ _ _ => False))
              (fun _ _ _ _ => False)) (fun _ _ _ _ => False)) (fun _ _ _ _ => False)
      else
        lkIncSpec (nm, ()) m (fun _ m1 =>
          lkExprLetNondepSpec (orig, ()) m1 (fun (nd, ()) m2 =>
            lkExprMkLetExtSpec (rt, nm, nty, nval, nbody, nd, ()) m2 Q X)
            (fun _ _ _ _ => False)) (fun _ _ _ _ => False)

@[expose] def lkExprUpdateMDataExtSpec : Spec [i64, i64, i64] [i64] :=
  fun (rt, orig, ne, ()) m Q X =>
    ∃ (md oe : BitVec 64) (F : Mem 64 → Prop),
      (cell64 (orig + 8#64) md ⋆ cell64 (orig + 16#64) oe ⋆ F) m ∧
      if ne = oe then
        lkDecExtCoreSpec (rt, ne, ()) m (fun _ m1 =>
          lkIncSpec (orig, ()) m1 (fun _ m2 => Q (orig, ()) m2) (fun _ _ _ _ => False))
          (fun _ _ _ _ => False)
      else
        lkIncSpec (md, ()) m (fun _ m1 => lkExprMkMDataExtSpec (rt, md, ne, ()) m1 Q X)
          (fun _ _ _ _ => False)

@[expose] def lkExprUpdateProjExtSpec : Spec [i64, i64, i64] [i64] :=
  fun (rt, orig, ne, ()) m Q X =>
    ∃ (sn ix oe : BitVec 64) (F : Mem 64 → Prop),
      (cell64 (orig + 8#64) sn ⋆ cell64 (orig + 16#64) ix ⋆ cell64 (orig + 24#64) oe ⋆ F) m ∧
      if ne = oe then
        lkDecExtCoreSpec (rt, ne, ()) m (fun _ m1 =>
          lkIncSpec (orig, ()) m1 (fun _ m2 => Q (orig, ()) m2) (fun _ _ _ _ => False))
          (fun _ _ _ _ => False)
      else
        lkIncSpec (sn, ()) m (fun _ m1 =>
          lkIncSpec (ix, ()) m1 (fun _ m2 => lkExprMkProjExtSpec (rt, sn, ix, ne, ()) m2 Q X)
            (fun _ _ _ _ => False)) (fun _ _ _ _ => False)

theorem lk_expr_update_app_ext_wp (Γ : Env) (hInc : Γ.Has "lk_inc" lkIncSpec)
    (hDec : Γ.Has "lk_dec" lkDecExtCoreSpec) (hGet : Γ.Has "lk_ctor_get" lkCtorGetSpec)
    (hMkApp : Γ.Has "lk_expr_mk_app" lkExprMkAppExtSpec) :
    ∀ xs m Q X, lkExprUpdateAppExtSpec xs m Q X → Func.wp Γ lk_expr_update_app.body xs m Q X := by
  dsimp [lk_expr_update_app]; rintro ⟨rt, orig, nfn, narg, ⟨⟩⟩ m Q X ⟨ofn, oarg, F, hm, hbr⟩
  unfold Func.wp lk_expr_update_app_body
  refine wp_join_state0 (α := Unit) (fun _ m1 => m = m1 ∧ ¬(nfn = ofn ∧ narg = oarg))
    (fun _ _ _ ⟨rfl, hne⟩ => by
      dsimp only; rw [ite_eq_right hne] at hbr
      apply wp_call_of_spec; apply hMkApp; exact hbr) fun J hJ => ?_
  apply wp_call_of_spec; apply hGet; dsimp only [vals, Arg.val, lkCtorGetSpec]
  refine ⟨ofn, cell64 (orig + 16#64) oarg ⋆ F, by rw [off0_i]; fperm hm, ?_⟩
  apply FC.Head.head_wp_cmp_eq rfl rfl; by_cases hf : nfn = ofn
  · refine jnz_t (beq_iff_eq.mpr hf) ?_
    apply wp_call_of_spec; apply hGet; dsimp only [vals, Arg.val, lkCtorGetSpec]
    refine ⟨oarg, cell64 (orig + 8#64) ofn ⋆ F, by rw [off1_i]; fperm hm, ?_⟩
    apply FC.Head.head_wp_cmp_eq rfl rfl; by_cases ha : narg = oarg
    · refine jnz_t (beq_iff_eq.mpr ha) ?_; rw [ite_eq_left ⟨hf, ha⟩] at hbr
      apply wp_call_of_spec; apply hDec
      refine lkDecExtCoreSpec_mono hbr fun _ m1 h1 => ?_
      apply wp_call_of_spec; apply hDec
      refine lkDecExtCoreSpec_mono h1 fun _ m2 h2 => ?_
      apply wp_call_of_spec; apply hInc; exact lkIncSpec_mono h2 fun _ _ h3 => h3
    · exact jnz_f (beq_false_of_ne ha) (hJ () m ⟨rfl, fun h => ha h.2⟩)
  · exact jnz_f (beq_false_of_ne hf) (hJ () m ⟨rfl, fun h => hf h.1⟩)

private theorem lk_expr_update_binder_core_wp {Γ : Env} {tag : Nat} {seed : BitVec 32}
    {mkNm : String} (hInc : Γ.Has "lk_inc" lkIncSpec) (hDec : Γ.Has "lk_dec" lkDecExtCoreSpec)
    (hGet : Γ.Has "lk_ctor_get" lkCtorGetSpec)
    (hBI : Γ.Has "lk_expr_binder_info" lkExprBinderInfoSpec)
    (hMk : Γ.Has mkNm (lkExprMkBinderExtSpec tag seed))
    {rt orig nty nbody : BitVec 64} {m : Mem 64} {Q : Post [i64]} {X : XPost}
    (h : lkExprUpdateBinderExtSpec tag seed (rt, orig, nty, nbody, ()) m Q X) :
    wp Γ Q X (.group (sig := [[]]) (fun _ => .cons (fun _ =>
      .call "lk_ctor_get" (as := [i64, i32]) (bs := [i64]) (.var orig, .imm 0, ()) fun p =>
      .call "lk_inc" (as := [i64]) (bs := []) (.var p.fst, ()) fun _ =>
      .call "lk_expr_binder_info" (as := [i64]) (bs := [i32]) (.var orig, ()) fun bi =>
      .call mkNm (as := [i64, i64, i64, i64, i32]) (bs := [i64])
        (.var rt, .var p.fst, .var nty, .var nbody, .var bi.fst, ()) fun r => .ret (.var r.fst, ()))
      .nil) fun J =>
      .call "lk_ctor_get" (as := [i64, i32]) (bs := [i64]) (.var orig, .imm 1, ()) fun p1 =>
      .let_ (Op.mk (.cmp .eq i64 .bool (by decide)) (.var nty, .var p1.fst, ())) fun c1 =>
      .jnz (.var c1.fst)
        (.call "lk_ctor_get" (as := [i64, i32]) (bs := [i64]) (.var orig, .imm 2, ()) fun p2 =>
         .let_ (Op.mk (.cmp .eq i64 .bool (by decide)) (.var nbody, .var p2.fst, ())) fun c2 =>
         .jnz (.var c2.fst)
           (.call "lk_dec" (as := [i64, i64]) (bs := [i32]) (.var rt, .var nty, ()) fun _ =>
            .call "lk_dec" (as := [i64, i64]) (bs := [i32]) (.var rt, .var nbody, ()) fun _ =>
            .call "lk_inc" (as := [i64]) (bs := []) (.var orig, ()) fun _ => .ret (.var orig, ()))
           (.jump J.fst ())) (.jump J.fst ())) m := by
  rcases h with ⟨nm, oty, obody, F, hm, hbr⟩
  refine wp_join_state0 (α := Unit) (fun _ m1 => m = m1 ∧ ¬(nty = oty ∧ nbody = obody))
    (fun _ _ _ ⟨rfl, hne⟩ => by
      rw [ite_eq_right hne] at hbr
      apply wp_call_of_spec; apply hGet; dsimp only [vals, Arg.val, lkCtorGetSpec]
      refine ⟨nm, cell64 (orig + 16#64) oty ⋆ cell64 (orig + 24#64) obody ⋆ F,
        by rw [off0_i]; fperm hm, ?_⟩
      apply wp_call_of_spec; apply hInc
      refine lkIncSpec_mono hbr fun _ m1 h1 => ?_
      apply wp_call_of_spec; apply hBI
      refine lkExprBinderInfoSpec_mono_i h1 fun (bi, ()) m2 h2 => ?_
      apply wp_call_of_spec; apply hMk; exact h2) fun J hJ => ?_
  apply wp_call_of_spec; apply hGet; dsimp only [vals, Arg.val, lkCtorGetSpec]
  refine ⟨oty, cell64 (orig + 8#64) nm ⋆ cell64 (orig + 24#64) obody ⋆ F,
    by rw [off1_i]; fperm hm, ?_⟩
  apply FC.Head.head_wp_cmp_eq rfl rfl; by_cases ht : nty = oty
  · refine jnz_t (beq_iff_eq.mpr ht) ?_
    apply wp_call_of_spec; apply hGet; dsimp only [vals, Arg.val, lkCtorGetSpec]
    refine ⟨obody, cell64 (orig + 8#64) nm ⋆ cell64 (orig + 16#64) oty ⋆ F,
      by rw [off2_i]; fperm hm, ?_⟩
    apply FC.Head.head_wp_cmp_eq rfl rfl; by_cases hb : nbody = obody
    · refine jnz_t (beq_iff_eq.mpr hb) ?_; rw [ite_eq_left ⟨ht, hb⟩] at hbr
      apply wp_call_of_spec; apply hDec
      refine lkDecExtCoreSpec_mono hbr fun _ m1 h1 => ?_
      apply wp_call_of_spec; apply hDec
      refine lkDecExtCoreSpec_mono h1 fun _ m2 h2 => ?_
      apply wp_call_of_spec; apply hInc; exact lkIncSpec_mono h2 fun _ _ h3 => h3
    · exact jnz_f (beq_false_of_ne hb) (hJ () m ⟨rfl, fun h => hb h.2⟩)
  · exact jnz_f (beq_false_of_ne ht) (hJ () m ⟨rfl, fun h => ht h.1⟩)

theorem lk_expr_update_lam_ext_wp (Γ : Env) (hInc : Γ.Has "lk_inc" lkIncSpec)
    (hDec : Γ.Has "lk_dec" lkDecExtCoreSpec) (hGet : Γ.Has "lk_ctor_get" lkCtorGetSpec)
    (hBI : Γ.Has "lk_expr_binder_info" lkExprBinderInfoSpec)
    (hMk : Γ.Has "lk_expr_mk_lam" (lkExprMkBinderExtSpec 6 29#32)) :
    ∀ xs m Q X, lkExprUpdateBinderExtSpec 6 29#32 xs m Q X →
      Func.wp Γ lk_expr_update_lam.body xs m Q X :=
  fun _ _ _ _ h => lk_expr_update_binder_core_wp hInc hDec hGet hBI hMk h
theorem lk_expr_update_forall_ext_wp (Γ : Env) (hInc : Γ.Has "lk_inc" lkIncSpec)
    (hDec : Γ.Has "lk_dec" lkDecExtCoreSpec) (hGet : Γ.Has "lk_ctor_get" lkCtorGetSpec)
    (hBI : Γ.Has "lk_expr_binder_info" lkExprBinderInfoSpec)
    (hMk : Γ.Has "lk_expr_mk_forall" (lkExprMkBinderExtSpec 7 31#32)) :
    ∀ xs m Q X, lkExprUpdateBinderExtSpec 7 31#32 xs m Q X →
      Func.wp Γ lk_expr_update_forall.body xs m Q X :=
  fun _ _ _ _ h => lk_expr_update_binder_core_wp hInc hDec hGet hBI hMk h

theorem lk_expr_update_let_ext_wp (Γ : Env) (hInc : Γ.Has "lk_inc" lkIncSpec)
    (hDec : Γ.Has "lk_dec" lkDecExtCoreSpec) (hGet : Γ.Has "lk_ctor_get" lkCtorGetSpec)
    (hND : Γ.Has "lk_expr_let_nondep" lkExprLetNondepSpec)
    (hMk : Γ.Has "lk_expr_mk_let" lkExprMkLetExtSpec) :
    ∀ xs m Q X, lkExprUpdateLetExtSpec xs m Q X → Func.wp Γ lk_expr_update_let.body xs m Q X := by
  dsimp [lk_expr_update_let]; rintro ⟨rt, orig, nty, nval, nbody, ⟨⟩⟩ m Q X
    ⟨nm, oty, oval, obody, F, hm, hbr⟩
  unfold Func.wp lk_expr_update_let_body
  refine wp_join_state0 (α := Unit)
    (fun _ m1 => m = m1 ∧ ¬(nty = oty ∧ nval = oval ∧ nbody = obody))
    (fun _ _ _ ⟨rfl, hne⟩ => by
      dsimp only; rw [ite_eq_right hne] at hbr
      apply wp_call_of_spec; apply hGet; dsimp only [vals, Arg.val, lkCtorGetSpec]
      refine ⟨nm, cell64 (orig + 16#64) oty ⋆ cell64 (orig + 24#64) oval ⋆
        cell64 (orig + 32#64) obody ⋆ F, by rw [off0_i]; fperm hm, ?_⟩
      apply wp_call_of_spec; apply hInc
      refine lkIncSpec_mono hbr fun _ m1 h1 => ?_
      apply wp_call_of_spec; apply hND
      refine lkExprLetNondepSpec_mono_i h1 fun (nd, ()) m2 h2 => ?_
      apply wp_call_of_spec; apply hMk; exact h2) fun J hJ => ?_
  apply wp_call_of_spec; apply hGet; dsimp only [vals, Arg.val, lkCtorGetSpec]
  refine ⟨oty, cell64 (orig + 8#64) nm ⋆ cell64 (orig + 24#64) oval ⋆
    cell64 (orig + 32#64) obody ⋆ F, by rw [off1_i]; fperm hm, ?_⟩
  apply FC.Head.head_wp_cmp_eq rfl rfl; by_cases ht : nty = oty
  · refine jnz_t (beq_iff_eq.mpr ht) ?_
    apply wp_call_of_spec; apply hGet; dsimp only [vals, Arg.val, lkCtorGetSpec]
    refine ⟨oval, cell64 (orig + 8#64) nm ⋆ cell64 (orig + 16#64) oty ⋆
      cell64 (orig + 32#64) obody ⋆ F, by rw [off2_i]; fperm hm, ?_⟩
    apply FC.Head.head_wp_cmp_eq rfl rfl; by_cases hv : nval = oval
    · refine jnz_t (beq_iff_eq.mpr hv) ?_
      apply wp_call_of_spec; apply hGet; dsimp only [vals, Arg.val, lkCtorGetSpec]
      refine ⟨obody, cell64 (orig + 8#64) nm ⋆ cell64 (orig + 16#64) oty ⋆
        cell64 (orig + 24#64) oval ⋆ F, by rw [off3_i]; fperm hm, ?_⟩
      apply FC.Head.head_wp_cmp_eq rfl rfl; by_cases hb : nbody = obody
      · refine jnz_t (beq_iff_eq.mpr hb) ?_; rw [ite_eq_left ⟨ht, hv, hb⟩] at hbr
        apply wp_call_of_spec; apply hDec
        refine lkDecExtCoreSpec_mono hbr fun _ m1 h1 => ?_
        apply wp_call_of_spec; apply hDec
        refine lkDecExtCoreSpec_mono h1 fun _ m2 h2 => ?_
        apply wp_call_of_spec; apply hDec
        refine lkDecExtCoreSpec_mono h2 fun _ m3 h3 => ?_
        apply wp_call_of_spec; apply hInc; exact lkIncSpec_mono h3 fun _ _ h4 => h4
      · exact jnz_f (beq_false_of_ne hb) (hJ () m ⟨rfl, fun h => hb h.2.2⟩)
    · exact jnz_f (beq_false_of_ne hv) (hJ () m ⟨rfl, fun h => hv h.2.1⟩)
  · exact jnz_f (beq_false_of_ne ht) (hJ () m ⟨rfl, fun h => ht h.1⟩)

theorem lk_expr_update_mdata_ext_wp (Γ : Env) (hInc : Γ.Has "lk_inc" lkIncSpec)
    (hDec : Γ.Has "lk_dec" lkDecExtCoreSpec) (hGet : Γ.Has "lk_ctor_get" lkCtorGetSpec)
    (hMk : Γ.Has "lk_expr_mk_mdata" lkExprMkMDataExtSpec) :
    ∀ xs m Q X, lkExprUpdateMDataExtSpec xs m Q X →
      Func.wp Γ lk_expr_update_mdata.body xs m Q X := by
  dsimp [lk_expr_update_mdata]; rintro ⟨rt, orig, ne, ⟨⟩⟩ m Q X ⟨md, oe, F, hm, hbr⟩
  unfold Func.wp lk_expr_update_mdata_body
  apply wp_call_of_spec; apply hGet; dsimp only [vals, Arg.val, lkCtorGetSpec]
  refine ⟨oe, cell64 (orig + 8#64) md ⋆ F, by rw [off1_i]; fperm hm, ?_⟩
  by_cases he : ne = oe
  · rw [ite_eq_left he] at hbr; sym => fsteps_nogrp; ftactic =>
      apply wp_call_of_spec; apply hDec
      refine lkDecExtCoreSpec_mono hbr fun _ m1 h1 => ?_
      apply wp_call_of_spec; apply hInc
      refine lkIncSpec_mono h1 fun _ _ h2 => ?_; sym => fsteps
  · rw [ite_eq_right he] at hbr; sym => fsteps_nogrp; ftactic =>
      apply wp_call_of_spec; apply hGet; dsimp only [vals, Arg.val, lkCtorGetSpec]
      refine ⟨md, cell64 (orig + 16#64) oe ⋆ F, by rw [off0_i]; fperm hm, ?_⟩
      apply wp_call_of_spec; apply hInc
      refine lkIncSpec_mono hbr fun _ m1 h1 => ?_
      apply wp_call_of_spec; apply hMk; exact h1

theorem lk_expr_update_proj_ext_wp (Γ : Env) (hInc : Γ.Has "lk_inc" lkIncSpec)
    (hDec : Γ.Has "lk_dec" lkDecExtCoreSpec) (hGet : Γ.Has "lk_ctor_get" lkCtorGetSpec)
    (hMk : Γ.Has "lk_expr_mk_proj" lkExprMkProjExtSpec) :
    ∀ xs m Q X, lkExprUpdateProjExtSpec xs m Q X → Func.wp Γ lk_expr_update_proj.body xs m Q X := by
  dsimp [lk_expr_update_proj]; rintro ⟨rt, orig, ne, ⟨⟩⟩ m Q X ⟨sn, ix, oe, F, hm, hbr⟩
  unfold Func.wp lk_expr_update_proj_body
  apply wp_call_of_spec; apply hGet; dsimp only [vals, Arg.val, lkCtorGetSpec]
  refine ⟨oe, cell64 (orig + 8#64) sn ⋆ cell64 (orig + 16#64) ix ⋆ F,
    by rw [off2_i]; fperm hm, ?_⟩
  by_cases he : ne = oe
  · rw [ite_eq_left he] at hbr; sym => fsteps_nogrp; ftactic =>
      apply wp_call_of_spec; apply hDec
      refine lkDecExtCoreSpec_mono hbr fun _ m1 h1 => ?_
      apply wp_call_of_spec; apply hInc
      refine lkIncSpec_mono h1 fun _ _ h2 => ?_; sym => fsteps
  · rw [ite_eq_right he] at hbr; sym => fsteps_nogrp; ftactic =>
      apply wp_call_of_spec; apply hGet; dsimp only [vals, Arg.val, lkCtorGetSpec]
      refine ⟨sn, cell64 (orig + 16#64) ix ⋆ cell64 (orig + 24#64) oe ⋆ F,
        by rw [off0_i]; fperm hm, ?_⟩
      apply wp_call_of_spec; apply hGet; dsimp only [vals, Arg.val, lkCtorGetSpec]
      refine ⟨ix, cell64 (orig + 8#64) sn ⋆ cell64 (orig + 24#64) oe ⋆ F,
        by rw [off1_i]; fperm hm, ?_⟩
      apply wp_call_of_spec; apply hInc
      refine lkIncSpec_mono hbr fun _ m1 h1 => ?_
      apply wp_call_of_spec; apply hInc
      refine lkIncSpec_mono h1 fun _ m2 h2 => ?_
      apply wp_call_of_spec; apply hMk; exact h2

end

/-! ### Exact-RC `LkAlgRcState` Wrappers for the 6 Updaters -/

private theorem entry_step24_i (i : BitVec 64) :
    BitVec.ofNat 64 (i.toNat * 24) + 24#64 = BitVec.ofNat 64 ((i.toNat + 1) * 24) := by
  apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add, BitVec.toNat_ofNat]; omega

private theorem lkLiveHeapInv_ctor_arr_i {rt p : BitVec 64} {tag : Nat} {objs : List (BitVec 64)}
    {sc : List UInt8} {H : LkHeapMap} {m : Mem 64} (hinv : LkLiveHeapInv rt H m)
    (hc : LkTwoZoneCtor H LkPersistMap.empty p tag objs sc) :
    ∃ (hdr : LeanObjHdr) (F : Mem 64 → Prop), hdr.tag.toNat = tag ∧ isTaggedScalar p = false ∧
      (LeanObjHdr.bytesRep.atPtr p hdr ⋆ array64 (p + 8#64) objs ⋆ F) m := by
  rcases hc with ⟨_, hns, ⟨o, ho, ht, _, hpay⟩ | ⟨_, hp, _⟩⟩
  · obtain ⟨F, hm⟩ := lkLiveHeapInv_obj_sep hinv ho
    dsimp only [LkHeapObj.atPtr] at hm; rw [hpay] at hm; dsimp only [LkObjPayload.atPtr] at hm
    exact ⟨o.hdr, _, ht, hns, by fperm hm⟩
  · cases hp

private theorem lkLiveHeapInv_ctor_cells2 {rt p c0 c1 : BitVec 64} {tag : Nat} {sc : List UInt8}
    {H : LkHeapMap} {m : Mem 64} (hinv : LkLiveHeapInv rt H m)
    (hc : LkTwoZoneCtor H LkPersistMap.empty p tag [c0, c1] sc) :
    ∃ (hdr : LeanObjHdr) (F : Mem 64 → Prop), hdr.tag.toNat = tag ∧ isTaggedScalar p = false ∧
      (LeanObjHdr.bytesRep.atPtr p hdr ⋆ cell64 (p + 8#64) c0 ⋆ cell64 (p + 16#64) c1 ⋆ F) m := by
  obtain ⟨hdr, F, ht, hns, hm⟩ := lkLiveHeapInv_ctor_arr_i hinv hc
  simp only [array64, sep_emp, BitVec.add_assoc,
    show (8#64 : BitVec 64) + 8 = 16#64 by decide] at hm
  exact ⟨hdr, F, ht, hns, by fperm hm⟩

private theorem lkLiveHeapInv_ctor_cells3 {rt p c0 c1 c2 : BitVec 64} {tag : Nat} {sc : List UInt8}
    {H : LkHeapMap} {m : Mem 64} (hinv : LkLiveHeapInv rt H m)
    (hc : LkTwoZoneCtor H LkPersistMap.empty p tag [c0, c1, c2] sc) :
    ∃ (hdr : LeanObjHdr) (F : Mem 64 → Prop), hdr.tag.toNat = tag ∧ isTaggedScalar p = false ∧
      (LeanObjHdr.bytesRep.atPtr p hdr ⋆ cell64 (p + 8#64) c0 ⋆ cell64 (p + 16#64) c1 ⋆
       cell64 (p + 24#64) c2 ⋆ F) m := by
  obtain ⟨hdr, F, ht, hns, hm⟩ := lkLiveHeapInv_ctor_arr_i hinv hc
  simp only [array64, sep_emp, BitVec.add_assoc, show (8#64 : BitVec 64) + 8 = 16#64 by decide,
    show (16#64 : BitVec 64) + 8 = 24#64 by decide] at hm
  exact ⟨hdr, F, ht, hns, by fperm hm⟩

private theorem lkLiveHeapInv_ctor_cells4 {rt p c0 c1 c2 c3 : BitVec 64} {tag : Nat}
    {sc : List UInt8} {H : LkHeapMap} {m : Mem 64} (hinv : LkLiveHeapInv rt H m)
    (hc : LkTwoZoneCtor H LkPersistMap.empty p tag [c0, c1, c2, c3] sc) :
    ∃ (hdr : LeanObjHdr) (F : Mem 64 → Prop), hdr.tag.toNat = tag ∧ isTaggedScalar p = false ∧
      (LeanObjHdr.bytesRep.atPtr p hdr ⋆ cell64 (p + 8#64) c0 ⋆ cell64 (p + 16#64) c1 ⋆
       cell64 (p + 24#64) c2 ⋆ cell64 (p + 32#64) c3 ⋆ F) m := by
  obtain ⟨hdr, F, ht, hns, hm⟩ := lkLiveHeapInv_ctor_arr_i hinv hc
  simp only [array64, sep_emp, BitVec.add_assoc, show (8#64 : BitVec 64) + 8 = 16#64 by decide,
    show (16#64 : BitVec 64) + 8 = 24#64 by decide,
    show (24#64 : BitVec 64) + 8 = 32#64 by decide] at hm
  exact ⟨hdr, F, ht, hns, by fperm hm⟩

private theorem lkLiveHeapInv_sc8_i {p : BitVec 64} {dw : BitVec 64} {b : BitVec 8}
    {o : LkHeapObj} {objs : List (BitVec 64)} {F : Mem 64 → Prop} {m : Mem 64}
    (h1 : p + BitVec.ofNat 64 (8 + 8 * objs.length) + BitVec.ofNat 64 i64.bytes =
      p + BitVec.ofNat 64 (16 + 8 * objs.length))
    (hm : (LeanObjHdr.bytesRep.atPtr p o.hdr ⋆
      (array64 (p + 8#64) objs ⋆
       bytes (p + BitVec.ofNat 64 (8 + 8 * objs.length))
         (scalarToBytes i64 dw ++ [b.toNat.toUInt8]) ⋆
       region (p + BitVec.ofNat 64 (17 + 8 * objs.length))
         (o.cap - (17 + 8 * objs.length))) ⋆ F) m) :
    ∃ R : Mem 64 → Prop, (LeanObjHdr.bytesRep.atPtr p o.hdr ⋆
      cell (t := i8) (p + BitVec.ofNat 64 (16 + 8 * objs.length)) b ⋆ R) m := by
  have hl := scalarToBytes_length i64 dw
  have happ := eq_append_At (p + BitVec.ofNat 64 (8 + 8 * objs.length)) (scalarToBytes i64 dw)
    [b.toNat.toUInt8] (by rw [hl, List.length_singleton]; decide)
  have hsc8 : bytes (p + BitVec.ofNat 64 (16 + 8 * objs.length)) [b.toNat.toUInt8] =
      cell (t := i8) (p + BitVec.ofNat 64 (16 + 8 * objs.length)) b := by
    funext m1; have hb := b.isLt
    have hx : Int.toBytes 1 b.toInt = [b.toNat.toUInt8] := by
      change [UInt8.ofNat (b.toInt % 256).toNat] = [UInt8.ofNat b.toNat]
      congr 2; rw [BitVec.toInt_eq_toNat_cond]; split <;> omega
    change bytes _ _ m1 = Eq ((Int.toBytes 1 b.toInt).At _) m1; rw [hx]; rfl
  rw [show bytes (p + BitVec.ofNat 64 (8 + 8 * objs.length))
      (scalarToBytes i64 dw ++ [b.toNat.toUInt8]) =
    (bytes (p + BitVec.ofNat 64 (8 + 8 * objs.length)) (scalarToBytes i64 dw) ⋆
     bytes (p + BitVec.ofNat 64 (8 + 8 * objs.length) +
       BitVec.ofNat 64 (scalarToBytes i64 dw).length) [b.toNat.toUInt8]) from happ,
    hl, h1, hsc8] at hm
  exact ⟨_, by fperm hm⟩

private theorem lkLiveHeapInv_binder_info {rt p : BitVec 64} {nm : LkName} {ty bd : LkExpr}
    {bi : LkBinderInfo} {isFor : Bool} {H : LkHeapMap} {m : Mem 64}
    (hinv : LkLiveHeapInv rt H m)
    (he : LiveExprIn H p (if isFor then .forallE nm ty bd bi else .lam nm ty bd bi)) :
    lkExprBinderInfoSpec (p, ()) m (fun (r, ()) m' => r = bi.toU8.setWidth 32 ∧ m' = m)
      (fun _ _ _ _ => False) := by
  have h1 : ∃ np tp bp, LkTwoZoneCtor H LkPersistMap.empty p (if isFor then 7 else 6) [np, tp, bp]
      (scalarToBytes i64 (if isFor then LkExpr.forallE nm ty bd bi else LkExpr.lam nm ty bd bi).data
        ++ [bi.toU8.toNat.toUInt8]) := by
    cases isFor <;> (rcases he with ⟨np, tp, bp, hc, _⟩; exact ⟨np, tp, bp, hc⟩)
  obtain ⟨np, tp, bp, _, hns, ⟨o, ho, ht, _, hpay⟩ | ⟨_, hp, _⟩⟩ := h1
  · obtain ⟨F, hm⟩ := lkLiveHeapInv_obj_sep hinv ho
    dsimp only [LkHeapObj.atPtr] at hm; rw [hpay] at hm
    have htag67 : o.hdr.tag = 6#8 ∨ o.hdr.tag = 7#8 := by
      cases isFor
      · exact Or.inl (BitVec.eq_of_toNat_eq (by simpa using ht))
      · exact Or.inr (BitVec.eq_of_toNat_eq (by simpa using ht))
    simp only [LkObjPayload.atPtr, List.length_cons, List.length_nil, List.length_append] at hm
    obtain ⟨R, hm'⟩ := lkLiveHeapInv_sc8_i (p := p)
      (dw := (if isFor then LkExpr.forallE nm ty bd bi else LkExpr.lam nm ty bd bi).data)
      (b := bi.toU8) (objs := [np, tp, bp])
      (by rw [BitVec.add_assoc]; rfl)
      (by simpa [scalarToBytes_length, show i64.bytes = 8 from rfl] using hm)
    dsimp only [lkExprBinderInfoSpec]; refine ⟨hns, o.hdr, R, ?_⟩
    rw [ite_eq_left htag67]; exact ⟨bi.toU8, hm', rfl, rfl⟩
  · cases hp

private theorem lkLiveHeapInv_let_nondep {rt p : BitVec 64} {nm : LkName} {ty val bd : LkExpr}
    {nd : Bool} {H : LkHeapMap} {m : Mem 64} (hinv : LkLiveHeapInv rt H m)
    (he : LiveExprIn H p (.letE nm ty val bd nd)) :
    lkExprLetNondepSpec (p, ()) m (fun (r, ()) m' => r = (if nd then 1#32 else 0#32) ∧ m' = m)
      (fun _ _ _ _ => False) := by
  rcases he with ⟨np, tp, vp, bp, ⟨_, hns, ⟨o, ho, ht, _, hpay⟩ | ⟨_, hp, _⟩⟩, _⟩
  · obtain ⟨F, hm⟩ := lkLiveHeapInv_obj_sep hinv ho
    dsimp only [LkHeapObj.atPtr] at hm; rw [hpay] at hm
    have htag8 : o.hdr.tag = 8#8 := BitVec.eq_of_toNat_eq (by simpa using ht)
    let ndB : BitVec 8 := if nd then 1#8 else 0#8
    have hnb : ndB.toNat.toUInt8 = (if nd then (1 : UInt8) else 0) := by cases nd <;> rfl
    simp only [LkObjPayload.atPtr, List.length_cons, List.length_nil, List.length_append] at hm
    obtain ⟨R, hm'⟩ := lkLiveHeapInv_sc8_i (p := p) (dw := (LkExpr.letE nm ty val bd nd).data)
      (b := ndB) (objs := [np, tp, vp, bp])
      (by rw [BitVec.add_assoc]; rfl)
      (by rw [hnb]; simpa [scalarToBytes_length, show i64.bytes = 8 from rfl] using hm)
    dsimp only [lkExprLetNondepSpec]; refine ⟨hns, o.hdr, R, ?_⟩
    rw [ite_eq_left htag8]
    exact ⟨ndB, hm', by dsimp only [ndB]; cases nd <;> decide, rfl⟩
  · cases hp

private theorem lkAlgRc_upd_share_inc {M : Nat} {rt orig : BitVec 64} {origE : LkExpr}
    {H0 H : LkHeapMap} {R : BitVec 64 → Nat} {ext : AllocMap} {F : Mem 64 → Prop} {m : Mem 64}
    {Q : Post [i64]} (hPin : LkHeapPin H0 H) (hSt : LkAlgRcState M H R)
    (horig0 : LiveExprIn H0 orig origE)
    (hm : (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ F) m)
    (hQ : ∀ r H' m', LkHeapPin H0 H' → LkHeapLeOn (HeapReach H (rcSupp R)) H H' →
      LkAlgRcState M H' (if r = 0#64 then R else rcAdd1 R r) →
      (LkTwoZoneExtInv rt H' LkPersistMap.empty ext ⋆ F) m' →
      (r ≠ 0#64 → LiveExprIn H' r origE) → Q (r, ()) m') :
    lkIncSpec (orig, ()) m (fun _ m1 => Q (orig, ()) m1) (fun _ _ _ _ => False) :=
  let horig := liveExprIn_mono hPin.1 horig0
  lkAlgRc_inc hSt (liveExprIn_liveObjAt horig) hm fun m1 hle hSt1 hm1 =>
    hQ orig _ m1 (lkHeapPin_incAtN orig hPin) hle.to_on
      (by rw [ite_eq_right (UnivTcCicRuntimeWpBase.liveExprIn_heap_some horig).1]; exact hSt1)
      hm1 fun _ => liveExprIn_mono hle horig

private theorem lkAlgRc_upd_trans_inc {M : Nat} {H H1 H2 : LkHeapMap} {R R1 : BitVec 64 → Nat}
    (hSt : LkAlgRcState M H R1) (hge : ∀ q, R q ≤ R1 q) (hle1 : H ⊆_heap H1)
    (hle2 : LkHeapLeOn (HeapReach H1 (rcSupp R)) H1 H2) :
    LkHeapLeOn (HeapReach H (rcSupp R)) H H2 := by
  have hfpR : LiveFootprint H (HeapReach H (rcSupp R)) := liveFootprint_reach hSt.2.1 fun q hq =>
    hSt.2.2.2.2.2.2.2 q (Nat.lt_of_lt_of_le hq (hge q))
  exact hle1.to_on.trans (hle2.anti fun q hq =>
    heapReach_of_heapLeOn hfpR hle1.to_on (fun _ h => TwoZoneReach.root h) q hq)

private theorem lkAlgRc_upd_dec1_share {M : Nat} {rt orig x : BitVec 64} {origE : LkExpr}
    {H0 H : LkHeapMap} {R_pin0 R : BitVec 64 → Nat} {ext : AllocMap} {F : Mem 64 → Prop}
    {m : Mem 64} {Q : Post [i64]} (hFr : LkExtFramed ext F)
    (hPinBase : LkPinBase H0 R_pin0) (hPin : LkHeapPin H0 H) (hRge : ∀ q, R_pin0 q ≤ R q)
    (hSt : LkAlgRcState M H (rcAdd1 R x)) (horig0 : LiveExprIn H0 orig origE)
    (hm : (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ F) m)
    (hQ : ∀ r H' m', LkHeapPin H0 H' → LkHeapLeOn (HeapReach H (rcSupp R)) H H' →
      LkAlgRcState M H' (if r = 0#64 then R else rcAdd1 R r) →
      (LkTwoZoneExtInv rt H' LkPersistMap.empty ext ⋆ F) m' →
      (r ≠ 0#64 → LiveExprIn H' r origE) → Q (r, ()) m') :
    lkDecExtCoreSpec (rt, x, ()) m (fun _ m1 =>
      lkIncSpec (orig, ()) m1 (fun _ m2 => Q (orig, ()) m2) (fun _ _ _ _ => False))
      (fun _ _ _ _ => False) := by
  refine lkAlgRc_dec_pin hFr hPinBase hPin hRge hSt hm fun _ H1 m1 hPin1 hle1 hSt1 hm1 => ?_
  have hfpR : LiveFootprint H (HeapReach H (rcSupp R)) := liveFootprint_reach hSt.2.1 fun q hq =>
    hSt.2.2.2.2.2.2.2 q (by unfold rcSupp rcAdd1 at *; omega)
  refine lkAlgRc_upd_share_inc hPin1 hSt1 horig0 hm1 fun r H2 m2 hPin2 hle2 hSt2 hm2 hr =>
    hQ r H2 m2 hPin2 (hle1.trans (hle2.anti fun q hq =>
      heapReach_of_heapLeOn hfpR hle1 (fun _ h => TwoZoneReach.root h) q hq)) hSt2 hm2 hr

private theorem lkAlgRc_upd_dec2_share {M : Nat} {rt orig x y : BitVec 64} {origE : LkExpr}
    {H0 H : LkHeapMap} {R_pin0 R : BitVec 64 → Nat} {ext : AllocMap} {F : Mem 64 → Prop}
    {m : Mem 64} {Q : Post [i64]} (hFr : LkExtFramed ext F)
    (hPinBase : LkPinBase H0 R_pin0) (hPin : LkHeapPin H0 H) (hRge : ∀ q, R_pin0 q ≤ R q)
    (hSt : LkAlgRcState M H (rcAdd1 (rcAdd1 R x) y)) (horig0 : LiveExprIn H0 orig origE)
    (hm : (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ F) m)
    (hQ : ∀ r H' m', LkHeapPin H0 H' → LkHeapLeOn (HeapReach H (rcSupp R)) H H' →
      LkAlgRcState M H' (if r = 0#64 then R else rcAdd1 R r) →
      (LkTwoZoneExtInv rt H' LkPersistMap.empty ext ⋆ F) m' →
      (r ≠ 0#64 → LiveExprIn H' r origE) → Q (r, ()) m') :
    lkDecExtCoreSpec (rt, x, ()) m (fun _ m1 =>
      lkDecExtCoreSpec (rt, y, ()) m1 (fun _ m2 =>
        lkIncSpec (orig, ()) m2 (fun _ m3 => Q (orig, ()) m3) (fun _ _ _ _ => False))
        (fun _ _ _ _ => False)) (fun _ _ _ _ => False) := by
  have hSwap : rcAdd1 (rcAdd1 R x) y = rcAdd1 (rcAdd1 R y) x := by
    funext q; simp only [rcAdd1]; omega
  refine lkAlgRc_dec_pin hFr hPinBase hPin (fun q => Nat.le_trans (hRge q) (rc_le_add1 R y q))
    (hSwap ▸ hSt) hm fun _ H1 m1 hPin1 hle1 hSt1 hm1 => ?_
  have hfpR : LiveFootprint H (HeapReach H (rcSupp R)) := liveFootprint_reach hSt.2.1 fun q hq =>
    hSt.2.2.2.2.2.2.2 q (by unfold rcSupp rcAdd1 at *; omega)
  have h1 : LkHeapLeOn (HeapReach H (rcSupp R)) H H1 :=
    hle1.anti (heapReach_mono_root fun q hq => by unfold rcSupp rcAdd1 at *; omega)
  refine lkAlgRc_upd_dec1_share hFr hPinBase hPin1 hRge hSt1 horig0 hm1
    fun r H2 m2 hPin2 hle2 hSt2 hm2 hr => hQ r H2 m2 hPin2 (h1.trans (hle2.anti fun q hq =>
      heapReach_of_heapLeOn hfpR h1 (fun _ h => TwoZoneReach.root h) q hq)) hSt2 hm2 hr

public section

theorem lkAlgRc_expr_update_app {M : Nat} {rt orig nfn narg : BitVec 64}
    {ofnE oargE nfnE nargE : LkExpr} {H0 H : LkHeapMap} {R_pin0 R : BitVec 64 → Nat}
    {ext : AllocMap} {F : Mem 64 → Prop} {m : Mem 64} {Q : Post [i64]} {X : XPost}
    (hFr : LkExtFramed ext F)
    (hPinBase : LkPinBase H0 R_pin0) (hPin : LkHeapPin H0 H) (hRge : ∀ q, R_pin0 q ≤ R q)
    (hSt : LkAlgRcState M H (rcAdd1 (rcAdd1 R nfn) narg))
    (horig0 : LiveExprIn H0 orig (.app ofnE oargE))
    (hnfn : LiveExprIn H nfn nfnE) (hnarg : LiveExprIn H narg nargE)
    (hm : (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ F) m)
    (hQ : ∀ r H' m', LkHeapPin H0 H' → LkHeapLeOn (HeapReach H (rcSupp R)) H H' →
      LkAlgRcState M H' (if r = 0#64 then R else rcAdd1 R r) →
      (LkTwoZoneExtInv rt H' LkPersistMap.empty ext ⋆ F) m' →
      (r ≠ 0#64 → LiveExprIn H' r (.app nfnE nargE)) → Q (r, ()) m') :
    lkExprUpdateAppExtSpec (rt, orig, nfn, narg, ()) m Q X := by
  have horig := liveExprIn_mono hPin.1 horig0
  rcases horig with ⟨ofn, oarg, hc, hofn, hoarg⟩
  obtain ⟨_, _, _, _, hcells⟩ :=
    lkLiveHeapInv_ctor_cells2 (lkTwoZoneExt_to_liveHeapInv hm hSt.2.2.2.2.2.1) hc
  refine ⟨ofn, oarg, _, by fperm hcells, ?_⟩
  by_cases hsame : nfn = ofn ∧ narg = oarg
  · rw [ite_eq_left hsame]; rcases hsame with ⟨rfl, rfl⟩
    have heqF := liveExprIn_func hSt.1 hnfn hofn; subst heqF
    have heqA := liveExprIn_func hSt.1 hnarg hoarg; subst heqA
    exact lkAlgRc_upd_dec2_share hFr hPinBase hPin hRge hSt horig0 hm hQ
  · rw [ite_eq_right hsame]
    exact lkAlgRc_expr_mk_app hFr hPinBase hPin hRge hSt hnfn hnarg hm
      fun r H' m' hPin' hle hSt' hm' hr => hQ r H' m' hPin' hle hSt' hm' fun hr0 => (hr hr0).2

theorem lkAlgRc_expr_update_binder (isFor : Bool) {M : Nat} {rt orig nty nbody : BitVec 64}
    {nmN : LkName} {otyE obdE ntyE nbdE : LkExpr} {bi : LkBinderInfo}
    {H0 H : LkHeapMap} {R_pin0 R : BitVec 64 → Nat} {ext : AllocMap} {F : Mem 64 → Prop}
    {m : Mem 64} {Q : Post [i64]} {X : XPost}
    (hFr : LkExtFramed ext F)
    (hPinBase : LkPinBase H0 R_pin0) (hPin : LkHeapPin H0 H) (hRge : ∀ q, R_pin0 q ≤ R q)
    (hSt : LkAlgRcState M H (rcAdd1 (rcAdd1 R nty) nbody))
    (horig0 : LiveExprIn H0 orig
      (if isFor then .forallE nmN otyE obdE bi else .lam nmN otyE obdE bi))
    (hnty : LiveExprIn H nty ntyE) (hnbd : LiveExprIn H nbody nbdE)
    (hm : (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ F) m)
    (hQ : ∀ r H' m', LkHeapPin H0 H' → LkHeapLeOn (HeapReach H (rcSupp R)) H H' →
      LkAlgRcState M H' (if r = 0#64 then R else rcAdd1 R r) →
      (LkTwoZoneExtInv rt H' LkPersistMap.empty ext ⋆ F) m' →
      (r ≠ 0#64 → LiveExprIn H' r
        (if isFor then .forallE nmN ntyE nbdE bi else .lam nmN ntyE nbdE bi)) → Q (r, ()) m') :
    lkExprUpdateBinderExtSpec (if isFor then 7 else 6) (if isFor then 31#32 else 29#32)
      (rt, orig, nty, nbody, ()) m Q X := by
  have horig := liveExprIn_mono hPin.1 horig0
  have h1 : ∃ nm oty obd sc, LkTwoZoneCtor H LkPersistMap.empty orig (if isFor then 7 else 6)
      [nm, oty, obd] sc ∧ LiveNameIn H nm nmN ∧ LiveExprIn H oty otyE ∧ LiveExprIn H obd obdE := by
    cases isFor <;> (rcases horig with ⟨nm, oty, obd, hc, hnm, hoty, hobd⟩
                     exact ⟨nm, oty, obd, _, hc, hnm, hoty, hobd⟩)
  obtain ⟨nm, oty, obd, sc, hc, hnm, hoty, hobd⟩ := h1
  obtain ⟨_, _, _, _, hcells⟩ :=
    lkLiveHeapInv_ctor_cells3 (lkTwoZoneExt_to_liveHeapInv hm hSt.2.2.2.2.2.1) hc
  refine ⟨nm, oty, obd, _, by fperm hcells, ?_⟩
  by_cases hsame : nty = oty ∧ nbody = obd
  · rw [ite_eq_left hsame]; rcases hsame with ⟨rfl, rfl⟩
    have heqT := liveExprIn_func hSt.1 hnty hoty; subst heqT
    have heqB := liveExprIn_func hSt.1 hnbd hobd; subst heqB
    exact lkAlgRc_upd_dec2_share hFr hPinBase hPin hRge hSt horig0 hm hQ
  · rw [ite_eq_right hsame]
    refine lkAlgRc_inc hSt (liveNameIn_liveObjAt_i hnm) hm fun m1 hle1 hSt1 hm1 => ?_
    refine lkExprBinderInfoSpec_mono_i
      (lkLiveHeapInv_binder_info (lkTwoZoneExt_to_liveHeapInv hm1 hSt1.2.2.2.2.2.1)
        (liveExprIn_mono hle1 horig)) fun (biW, ()) m2 ⟨hbiEq, hmEq⟩ => ?_
    subst hbiEq; subst hmEq
    have hSwap : rcAdd1 (rcAdd1 (rcAdd1 R nty) nbody) nm =
        rcAdd1 (rcAdd1 (rcAdd1 R nm) nty) nbody := by funext q; simp only [rcAdd1]; omega
    exact lkAlgRc_expr_mk_binder isFor hFr hPinBase (lkHeapPin_incAtN nm hPin) hRge
      (hSwap ▸ hSt1) (liveNameIn_mono hle1 hnm)
      (liveExprIn_mono hle1 hnty) (liveExprIn_mono hle1 hnbd) hm1
      fun r H2 m3 hPin2 hle2 hSt2 hm2 hr =>
        hQ r H2 m3 hPin2
          (lkAlgRc_upd_trans_inc hSt (fun q => by simp only [rcAdd1]; omega) hle1 hle2)
          hSt2 hm2 fun hr0 => (hr hr0).2

theorem lkAlgRc_expr_update_let {M : Nat} {rt orig nty nval nbody : BitVec 64}
    {nmN : LkName} {otyE ovalE obdE ntyE nvalE nbdE : LkExpr} {nd : Bool}
    {H0 H : LkHeapMap} {R_pin0 R : BitVec 64 → Nat} {ext : AllocMap} {F : Mem 64 → Prop}
    {m : Mem 64} {Q : Post [i64]} {X : XPost}
    (hFr : LkExtFramed ext F)
    (hPinBase : LkPinBase H0 R_pin0) (hPin : LkHeapPin H0 H) (hRge : ∀ q, R_pin0 q ≤ R q)
    (hSt : LkAlgRcState M H (rcAdd1 (rcAdd1 (rcAdd1 R nty) nval) nbody))
    (horig0 : LiveExprIn H0 orig (.letE nmN otyE ovalE obdE nd))
    (hnty : LiveExprIn H nty ntyE) (hnval : LiveExprIn H nval nvalE)
    (hnbd : LiveExprIn H nbody nbdE)
    (hm : (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ F) m)
    (hQ : ∀ r H' m', LkHeapPin H0 H' → LkHeapLeOn (HeapReach H (rcSupp R)) H H' →
      LkAlgRcState M H' (if r = 0#64 then R else rcAdd1 R r) →
      (LkTwoZoneExtInv rt H' LkPersistMap.empty ext ⋆ F) m' →
      (r ≠ 0#64 → LiveExprIn H' r (.letE nmN ntyE nvalE nbdE nd)) → Q (r, ()) m') :
    lkExprUpdateLetExtSpec (rt, orig, nty, nval, nbody, ()) m Q X := by
  have horig := liveExprIn_mono hPin.1 horig0
  rcases horig with ⟨nm, oty, oval, obd, hc, hnm, hoty, hoval, hobd⟩
  have horig' : LiveExprIn H orig (.letE nmN otyE ovalE obdE nd) :=
    ⟨nm, oty, oval, obd, hc, hnm, hoty, hoval, hobd⟩
  obtain ⟨_, _, _, _, hcells⟩ :=
    lkLiveHeapInv_ctor_cells4 (lkTwoZoneExt_to_liveHeapInv hm hSt.2.2.2.2.2.1) hc
  refine ⟨nm, oty, oval, obd, _, by fperm hcells, ?_⟩
  by_cases hsame : nty = oty ∧ nval = oval ∧ nbody = obd
  · rw [ite_eq_left hsame]; rcases hsame with ⟨rfl, rfl, rfl⟩
    have heqT := liveExprIn_func hSt.1 hnty hoty; subst heqT
    have heqV := liveExprIn_func hSt.1 hnval hoval; subst heqV
    have heqB := liveExprIn_func hSt.1 hnbd hobd; subst heqB
    have hSwap : rcAdd1 (rcAdd1 (rcAdd1 R nty) nval) nbody =
        rcAdd1 (rcAdd1 (rcAdd1 R nval) nbody) nty := by funext q; simp only [rcAdd1]; omega
    refine lkAlgRc_dec_pin hFr hPinBase hPin
      (fun q => by have := hRge q; simp only [rcAdd1]; omega)
      (hSwap ▸ hSt) hm fun _ H1 m1 hPin1 hle1 hSt1 hm1 => ?_
    have hfpR : LiveFootprint H (HeapReach H (rcSupp R)) := liveFootprint_reach hSt.2.1 fun q hq =>
      hSt.2.2.2.2.2.2.2 q (by unfold rcSupp rcAdd1 at *; omega)
    have h1 : LkHeapLeOn (HeapReach H (rcSupp R)) H H1 :=
      hle1.anti (heapReach_mono_root fun q hq => by unfold rcSupp rcAdd1 at *; omega)
    exact lkAlgRc_upd_dec2_share hFr hPinBase hPin1 hRge hSt1 horig0 hm1
      fun r H2 m2 hPin2 hle2 hSt2 hm2 hr => hQ r H2 m2 hPin2 (h1.trans (hle2.anti fun q hq =>
        heapReach_of_heapLeOn hfpR h1 (fun _ h => TwoZoneReach.root h) q hq)) hSt2 hm2 hr
  · rw [ite_eq_right hsame]
    refine lkAlgRc_inc hSt (liveNameIn_liveObjAt_i hnm) hm fun m1 hle1 hSt1 hm1 => ?_
    refine lkExprLetNondepSpec_mono_i
      (lkLiveHeapInv_let_nondep (lkTwoZoneExt_to_liveHeapInv hm1 hSt1.2.2.2.2.2.1)
        (liveExprIn_mono hle1 horig')) fun (ndW, ()) m2 ⟨hndEq, hmEq⟩ => ?_
    subst hndEq; subst hmEq
    have hSwap : rcAdd1 (rcAdd1 (rcAdd1 (rcAdd1 R nty) nval) nbody) nm =
        rcAdd1 (rcAdd1 (rcAdd1 (rcAdd1 R nm) nty) nval) nbody := by
      funext q; simp only [rcAdd1]; omega
    exact lkAlgRc_expr_mk_let hFr hPinBase (lkHeapPin_incAtN nm hPin) hRge
      (hSwap ▸ hSt1) (liveNameIn_mono hle1 hnm)
      (liveExprIn_mono hle1 hnty) (liveExprIn_mono hle1 hnval) (liveExprIn_mono hle1 hnbd) hm1
      fun r H2 m3 hPin2 hle2 hSt2 hm2 hr =>
        hQ r H2 m3 hPin2
          (lkAlgRc_upd_trans_inc hSt (fun q => by simp only [rcAdd1]; omega) hle1 hle2)
          hSt2 hm2 fun hr0 => (hr hr0).2

theorem lkAlgRc_expr_update_mdata {M : Nat} {rt orig ne : BitVec 64}
    {mdV : LkMData} {oeE neE : LkExpr} {H0 H : LkHeapMap} {R_pin0 R : BitVec 64 → Nat}
    {ext : AllocMap} {F : Mem 64 → Prop} {m : Mem 64} {Q : Post [i64]} {X : XPost}
    (hFr : LkExtFramed ext F)
    (hPinBase : LkPinBase H0 R_pin0) (hPin : LkHeapPin H0 H) (hRge : ∀ q, R_pin0 q ≤ R q)
    (hSt : LkAlgRcState M H (rcAdd1 R ne))
    (horig0 : LiveExprIn H0 orig (.mdata mdV oeE))
    (hne : LiveExprIn H ne neE) (hDepth : lkMDataDepth neE + 1 ≤ M)
    (hm : (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ F) m)
    (hQ : ∀ r H' m', LkHeapPin H0 H' → LkHeapLeOn (HeapReach H (rcSupp R)) H H' →
      LkAlgRcState M H' (if r = 0#64 then R else rcAdd1 R r) →
      (LkTwoZoneExtInv rt H' LkPersistMap.empty ext ⋆ F) m' →
      (r ≠ 0#64 → LiveExprIn H' r (.mdata mdV neE)) → Q (r, ()) m') :
    lkExprUpdateMDataExtSpec (rt, orig, ne, ()) m Q X := by
  have horig := liveExprIn_mono hPin.1 horig0
  have hmdEmpty : mdV = [] := (hSt.2.2.1.2.2 orig (.mdata mdV oeE) horig).2.1
  rcases horig with ⟨md, oe, hc, hmd, hoe⟩
  obtain ⟨_, _, _, _, hcells⟩ :=
    lkLiveHeapInv_ctor_cells2 (lkTwoZoneExt_to_liveHeapInv hm hSt.2.2.2.2.2.1) hc
  refine ⟨md, oe, _, by fperm hcells, ?_⟩
  by_cases hsame : ne = oe
  · rw [ite_eq_left hsame]; subst hsame
    have heqE := liveExprIn_func hSt.1 hne hoe; subst heqE
    exact lkAlgRc_upd_dec1_share hFr hPinBase hPin hRge hSt horig0 hm hQ
  · rw [ite_eq_right hsame]
    have hmd1 : md = 1#64 := by subst hmdEmpty; exact hmd
    have hmdLive : LkLiveObjAtH H md := by rw [hmd1]; exact Or.inr (Or.inl (by decide))
    refine lkAlgRc_inc hSt hmdLive hm fun m1 hle1 hSt1 hm1 => ?_
    have hSwap : rcAdd1 (rcAdd1 R ne) md = rcAdd1 (rcAdd1 R md) ne := by
      funext q; simp only [rcAdd1]; omega
    have hmdMono : LkListRealizes (H.incAtN md 1) LkPersistMap.empty
        (LkMDataEntryRealizes (H.incAtN md 1) LkPersistMap.empty) mdV md := by
      subst hmdEmpty; exact hmd1
    exact lkAlgRc_expr_mk_mdata hFr hPinBase (lkHeapPin_incAtN md hPin) hRge
      (hSwap ▸ hSt1) hmdMono (liveExprIn_mono hle1 hne) hmdEmpty
      hDepth hm1 fun r H2 m2 hPin2 hle2 hSt2 hm2 hr =>
        hQ r H2 m2 hPin2
          (lkAlgRc_upd_trans_inc hSt (fun q => by simp only [rcAdd1]; omega) hle1 hle2)
          hSt2 hm2 fun hr0 => (hr hr0).2

theorem lkAlgRc_expr_update_proj {M : Nat} {rt orig ne : BitVec 64}
    {snN : LkName} {idxN : Nat} {oeE neE : LkExpr} {H0 H : LkHeapMap} {R_pin0 R : BitVec 64 → Nat}
    {ext : AllocMap} {F : Mem 64 → Prop} {m : Mem 64} {Q : Post [i64]} {X : XPost}
    (hFr : LkExtFramed ext F)
    (hPinBase : LkPinBase H0 R_pin0) (hPin : LkHeapPin H0 H) (hRge : ∀ q, R_pin0 q ≤ R q)
    (hSt : LkAlgRcState M H (rcAdd1 R ne))
    (horig0 : LiveExprIn H0 orig (.proj snN idxN oeE))
    (hne : LiveExprIn H ne neE) (hm : (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ F) m)
    (hQ : ∀ r H' m', LkHeapPin H0 H' → LkHeapLeOn (HeapReach H (rcSupp R)) H H' →
      LkAlgRcState M H' (if r = 0#64 then R else rcAdd1 R r) →
      (LkTwoZoneExtInv rt H' LkPersistMap.empty ext ⋆ F) m' →
      (r ≠ 0#64 → LiveExprIn H' r (.proj snN idxN neE)) → Q (r, ()) m') :
    lkExprUpdateProjExtSpec (rt, orig, ne, ()) m Q X := by
  have horig := liveExprIn_mono hPin.1 horig0
  rcases horig with ⟨sn, ix, oe, hc, hsn, hix, hoe⟩
  obtain ⟨_, _, _, _, hcells⟩ :=
    lkLiveHeapInv_ctor_cells3 (lkTwoZoneExt_to_liveHeapInv hm hSt.2.2.2.2.2.1) hc
  refine ⟨sn, ix, oe, _, by fperm hcells, ?_⟩
  by_cases hsame : ne = oe
  · rw [ite_eq_left hsame]; subst hsame
    have heqE := liveExprIn_func hSt.1 hne hoe; subst heqE
    exact lkAlgRc_upd_dec1_share hFr hPinBase hPin hRge hSt horig0 hm hQ
  · rw [ite_eq_right hsame]
    have hixLive : LkLiveObjAtH H ix := by
      rcases hix with (⟨_, rfl⟩ | ⟨_, o, _, _, _, _, _, ho, _⟩) | ⟨_, _, _, _, hp, _⟩
      · exact Or.inr (Or.inl (by
          unfold isTaggedScalar lkBox
          have h0 : ((BitVec.ofNat 64 idxN <<< (1 : Nat)) &&& 1#64) = 0#64 := by
            apply BitVec.eq_of_toNat_eq
            simp only [BitVec.toNat_and, BitVec.toNat_shiftLeft,
              show (1#64 : BitVec 64).toNat = 1 from rfl,
              show (0#64 : BitVec 64).toNat = 0 from rfl,
              Nat.and_one_is_mod, Nat.shiftLeft_eq, Nat.pow_one]; omega
          rw [BitVec.and_or_distrib_right, h0]; decide))
      · exact Or.inr (Or.inr ⟨o, ho⟩)
      · cases hp
    refine lkAlgRc_inc hSt (liveNameIn_liveObjAt_i hsn) hm fun m1 hle1 hSt1 hm1 => ?_
    refine lkAlgRc_inc hSt1 (by
      rcases hixLive with rfl | h1 | ⟨o, ho⟩
      · exact Or.inl rfl
      · exact Or.inr (Or.inl h1)
      · obtain ⟨o', ho', _⟩ := hle1 ix o trivial ho; exact Or.inr (Or.inr ⟨o', ho'⟩)) hm1
      fun m2 hle2 hSt2 hm2 => ?_
    have h12 := hle1.trans hle2
    have hSwap : rcAdd1 (rcAdd1 (rcAdd1 R ne) sn) ix = rcAdd1 (rcAdd1 (rcAdd1 R sn) ix) ne := by
      funext q; simp only [rcAdd1]; omega
    exact lkAlgRc_expr_mk_proj hFr hPinBase (lkHeapPin_incAtN ix (lkHeapPin_incAtN sn hPin)) hRge
      (hSwap ▸ hSt2) (liveNameIn_mono h12 hsn)
      (liveNatIn_mono h12 hix) (liveExprIn_mono h12 hne) hm2
      fun r H3 m3 hPin3 hle3 hSt3 hm3 hr =>
        hQ r H3 m3 hPin3
          (lkAlgRc_upd_trans_inc hSt (fun q => by simp only [rcAdd1]; omega) h12 hle3)
          hSt3 hm3 fun hr0 => (hr hr0).2

/-! ## 2. Exact-`lkRepSlotRc` `LkReplaceCache` Mutators (`destroy`, `grow`, `insert`) -/

@[expose] def lkRepDestroySlotsExtSpec (rt es : BitVec 64) (Fc : Mem 64 → Prop) :
    List LkRepEntryVal → List LkRepEntryVal → Mem 64 → (Mem 64 → Prop) → Prop
  | _, [], m, Q => Q m
  | pref, ent :: rest, m, Q =>
    if ent.key = 0#64 then lkRepDestroySlotsExtSpec rt es Fc (pref ++ [ent]) rest m Q
    else
      lkDecExtCoreSpec (rt, ent.val, ()) m (fun _ m1 =>
        ∃ F1 : Mem 64 → Prop, (lkRepEntriesMem es (pref ++ ent :: rest) ⋆ Fc ⋆ F1) m1 ∧
          ∀ m2, (lkRepEntriesMem es (pref ++ ⟨0#64, ent.offset, ent.pad, 1#64⟩ :: rest) ⋆
            Fc ⋆ F1) m2 →
            lkRepDestroySlotsExtSpec rt es Fc
              (pref ++ [⟨0#64, ent.offset, ent.pad, 1#64⟩]) rest m2 Q)
        (fun _ _ _ _ => False)

@[expose] def lkRepCacheDestroyExtSpec : Spec [i64, i64] [] :=
  fun (rt, c, ()) m Q _ =>
    ∃ (es mask len : BitVec 64) (R : Mem 64 → Prop),
      let Fc := cell64 (c + 384#64) es ⋆ cell64 (c + 392#64) mask ⋆ cell64 (c + 400#64) len
      if es = 0#64 then
        (Fc ⋆ R) m ∧ ∀ m',
          (cell64 (c + 384#64) c ⋆ cell64 (c + 392#64) 15#64 ⋆ cell64 (c + 400#64) 0#64 ⋆ R) m' →
          Q () m'
      else
        ∃ (slots : List LkRepEntryVal),
          mask.toNat + 1 = slots.length ∧ slots.length * 24 < 2 ^ 64 ∧
          (lkRepEntriesMem es slots ⋆ Fc ⋆ R) m ∧
          lkRepDestroySlotsExtSpec rt es Fc [] slots m fun m1 =>
            if es = c then
              ∃ R1 : Mem 64 → Prop, (Fc ⋆ R1) m1 ∧ ∀ m',
                (cell64 (c + 384#64) c ⋆ cell64 (c + 392#64) 15#64 ⋆
                 cell64 (c + 400#64) 0#64 ⋆ R1) m' → Q () m'
            else
              c0MheapFreeSpec (rt, es, ()) m1 (fun _ m2 =>
                ∃ R2 : Mem 64 → Prop, (Fc ⋆ R2) m2 ∧ ∀ m',
                  (cell64 (c + 384#64) c ⋆ cell64 (c + 392#64) 15#64 ⋆
                   cell64 (c + 400#64) 0#64 ⋆ R2) m' → Q () m') (fun _ _ _ _ => False)

private theorem c0MheapFreeSpec_mono_i {mh p : BitVec 64} {m : Mem 64}
    {Q1 Q2 : Post []} {X1 X2 : XPost}
    (h : c0MheapFreeSpec (mh, p, ()) m Q1 X1) (himp : ∀ r m', Q1 r m' → Q2 r m') :
    c0MheapFreeSpec (mh, p, ()) m Q2 X2 := by
  dsimp only [c0MheapFreeSpec] at h ⊢; rcases h with ⟨regs, live, F, hbr⟩
  refine ⟨regs, live, F, ?_⟩
  by_cases hp0 : p = 0#64
  · rw [ite_eq_left hp0] at hbr ⊢; exact ⟨hbr.1, fun m' hm' => himp _ _ (hbr.2 m' hm')⟩
  · rw [ite_eq_right hp0] at hbr ⊢; rcases hbr with ⟨c, hs, hm, hq⟩
    exact ⟨c, hs, hm, fun r' m' hg hm' => himp _ _ (hq r' m' hg hm')⟩

theorem lk_rep_cache_destroy_ext_wp (Γ : Env)
    (hFree : Γ.Has "c0_mheap_free" c0MheapFreeSpec) (hDec : Γ.Has "lk_dec" lkDecExtCoreSpec) :
    ∀ xs m Q X, lkRepCacheDestroyExtSpec xs m Q X →
      Func.wp Γ lk_rep_cache_destroy.body xs m Q X := by
  dsimp [lk_rep_cache_destroy]; rintro ⟨rt, c, ⟨⟩⟩ m Q X ⟨es, mask, len, R, hbr⟩
  unfold Func.wp lk_rep_cache_destroy_body; dsimp only at hbr
  let Fc := cell64 (c + 384#64) es ⋆ cell64 (c + 392#64) mask ⋆ cell64 (c + 400#64) len
  by_cases hes0 : es = 0#64
  · rw [ite_eq_left hes0] at hbr; rcases hbr with ⟨hm, hQ⟩; subst hes0
    have hm' : (cell64 (c + 384#64) 0#64 ⋆ cell64 (c + 392#64) mask ⋆
        cell64 (c + 400#64) len ⋆ R) m := by fperm hm
    clear hm; sym => fsteps; tactic => rename_i hm_end; fperm hm_end
  · rw [ite_eq_right hes0] at hbr; rcases hbr with ⟨slots, hcap, hmul_lt, hm, hloop⟩
    have hcapBv : (mask + 1#64).toNat = slots.length := by
      rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl,
        Nat.mod_eq_of_lt (by omega)]; exact hcap
    have hm_init : (lkRepEntriesMem es ((slots.take 0).map lkRepClearEntry ++ slots.drop 0) ⋆
        Fc ⋆ R) m := by dsimp only [Fc]; simpa using hm
    have hm_hdr : (cell64 (c + 384#64) es ⋆ cell64 (c + 392#64) mask ⋆
        cell64 (c + 400#64) len ⋆ (lkRepEntriesMem es slots ⋆ R)) m := by fperm hm
    clear hm; sym => fsteps_nogrp; ftactic =>
      refine wp_join_state0 (α := Unit) (fun _ m1 => ∃ R1 : Mem 64 → Prop, (Fc ⋆ R1) m1 ∧
        ∀ m', (cell64 (c + 384#64) c ⋆ cell64 (c + 392#64) 15#64 ⋆
          cell64 (c + 400#64) 0#64 ⋆ R1) m' → Q () m')
        (fun _ _ m1 ⟨R1, hm1, hQ1⟩ => by
          dsimp only [Blocks.get]; dsimp only [Fc] at hm1; clear hm_init hm_hdr
          sym => fsteps; tactic => rename_i hm_end; fperm hm_end) fun J hJ => ?_
      let Qfin : Mem 64 → Prop := fun m1 =>
        if es = c then ∃ R1 : Mem 64 → Prop, (Fc ⋆ R1) m1 ∧ ∀ m',
          (cell64 (c + 384#64) c ⋆ cell64 (c + 392#64) 15#64 ⋆
           cell64 (c + 400#64) 0#64 ⋆ R1) m' → Q () m'
        else c0MheapFreeSpec (rt, es, ()) m1 (fun _ m2 => ∃ R2 : Mem 64 → Prop, (Fc ⋆ R2) m2 ∧
          ∀ m', (cell64 (c + 384#64) c ⋆ cell64 (c + 392#64) 15#64 ⋆
            cell64 (c + 400#64) 0#64 ⋆ R2) m' → Q () m') (fun _ _ _ _ => False)
      have hloop_init : lkRepDestroySlotsExtSpec rt es Fc ((slots.take 0).map lkRepClearEntry)
          (slots.drop 0) m Qfin := by simpa [Qfin] using hloop
      clear hm_hdr; sym => fsteps_nogrp; ftactic =>
        refine wp_while_record (ts := [i64]) (α := BitVec 64)
          (fun i => (i, ())) (fun i => slots.length - i.toNat) (fun i => i.toNat ≤ slots.length)
          (fun i m1 => (∃ Fi : Mem 64 → Prop, (lkRepEntriesMem es
              ((slots.take i.toNat).map lkRepClearEntry ++ slots.drop i.toNat) ⋆ Fc ⋆ Fi) m1) ∧
            lkRepDestroySlotsExtSpec rt es Fc ((slots.take i.toNat).map lkRepClearEntry)
              (slots.drop i.toNat) m1 Qfin)
          emp (fun _L hL => hL 0#64 m (Nat.zero_le _)
            (by rw [sep_emp]; exact ⟨⟨R, hm_init⟩, hloop_init⟩))
          fun _L i m1 hi_le hm_inv ih => ?_
        rw [sep_emp] at hm_inv; rcases hm_inv with ⟨⟨Fi, hm1⟩, hds1⟩
        dsimp only [Blocks.get] at hi_le hm1 hds1 ⊢
        by_cases hilt : i.toNat < slots.length
        · have hult : i.ult (mask + 1#64) = true := by unfold BitVec.ult; rw [hcapBv]; simp [hilt]
          have hi1 : (i + 1#64).toNat = i.toNat + 1 := by
            rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl,
              Nat.mod_eq_of_lt (by omega)]
          have hmul : i * 24#64 = BitVec.ofNat 64 (i.toNat * 24) := by
            apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_mul, BitVec.toNat_ofNat]
          let pref := (slots.take i.toNat).map lkRepClearEntry
          let ent := slots[i.toNat]; let rest := slots.drop (i.toNat + 1)
          have hdrop : slots.drop i.toNat = ent :: rest := List.drop_eq_getElem_cons hilt
          have htake1 : (slots.take (i.toNat + 1)).map lkRepClearEntry =
              pref ++ [lkRepClearEntry ent] := by
            rw [List.take_succ_eq_append_getElem hilt, List.map_append, List.map_singleton]
          have hpref_len : pref.length = i.toNat := by
            simp only [pref, List.length_map, List.length_take]; omega
          rw [hdrop] at hm1 hds1
          have hm_split : (ent.atPtr (es + i * 24#64) ⋆ (lkRepEntriesMem es pref ⋆
              lkRepEntriesMem (es + BitVec.ofNat 64 ((i.toNat + 1) * 24)) rest ⋆ Fc ⋆ Fi)) m1 := by
            rw [lkRepEntriesMem_append_i, hpref_len, lkRepEntriesMem, BitVec.add_assoc,
              entry_step24_i, ← hmul] at hm1; fperm hm1
          unfold LkRepEntryVal.atPtr at hm_split
          by_cases hk0 : ent.key = 0#64
          · have hclr : lkRepClearEntry ent = ent := by simp [lkRepClearEntry, hk0]
            dsimp only [lkRepDestroySlotsExtSpec] at hds1; rw [ite_eq_left hk0] at hds1
            have hnext : _L (i + 1#64, ()) m1 := by
              apply ih (i + 1#64) m1 (by rw [hi1]; omega) (by rw [hi1]; omega)
              rw [sep_emp, hi1, htake1, hclr]; refine ⟨⟨Fi, ?_⟩, hds1⟩
              rw [show pref ++ [ent] ++ rest = pref ++ ent :: rest by simp]; exact hm1
            clear ih hm1; sym => fsteps_nogrp; ftactic =>
              refine wp_join_state0 (α := Unit) (fun _ m3 => _L (i + 1#64, ()) m3)
                (fun _ _ m3 hm3 => by dsimp only [Blocks.get]; sym => fsteps; tactic => exact hm3)
                fun J2 hJ2 => ?_
              have hJ : J2 () m1 := hJ2 () m1 hnext; sym => fsteps; tactic => exact hJ
          · have hclr : lkRepClearEntry ent = ⟨0#64, ent.offset, ent.pad, 1#64⟩ := by
              simp [lkRepClearEntry, hk0]
            dsimp only [lkRepDestroySlotsExtSpec] at hds1; rw [ite_eq_right hk0] at hds1
            clear hm1; sym => fsteps_nogrp; ftactic =>
              refine wp_join_state0 (α := Unit) (fun _ m3 => _L (i + 1#64, ()) m3)
                (fun _ _ m3 hm3 => by dsimp only [Blocks.get]; sym => fsteps; tactic => exact hm3)
                fun J2 hJ2 => ?_
              sym => fsteps_nogrp; ftactic =>
                apply wp_call_of_spec; apply hDec; dsimp only [vals, Arg.val]
                refine lkDecExtCoreSpec_mono hds1 fun _ m2 ⟨F1, hm2, hcont⟩ => ?_
                have hm2_sp : (ent.atPtr (es + i * 24#64) ⋆ (lkRepEntriesMem es pref ⋆
                    lkRepEntriesMem (es + BitVec.ofNat 64 ((i.toNat + 1) * 24)) rest ⋆
                    Fc ⋆ F1)) m2 := by
                  rw [lkRepEntriesMem_append_i, hpref_len, lkRepEntriesMem, BitVec.add_assoc,
                    entry_step24_i, ← hmul] at hm2; fperm hm2
                unfold LkRepEntryVal.atPtr at hm2_sp
                have hnext_fn : ∀ m3, (cell64 (es + i * 24#64) 0#64 ⋆
                    cell (t := i32) (es + i * 24#64 + 8#64) ent.offset ⋆
                    cell (t := i32) (es + i * 24#64 + 12#64) ent.pad ⋆
                    cell64 (es + i * 24#64 + 16#64) 1#64 ⋆
                    (lkRepEntriesMem es pref ⋆
                     lkRepEntriesMem (es + BitVec.ofNat 64 ((i.toNat + 1) * 24)) rest ⋆
                     Fc ⋆ F1)) m3 → _L (i + 1#64, ()) m3 := fun m3 hm3 => by
                  have hm3' : (lkRepEntriesMem es
                      (pref ++ ⟨0#64, ent.offset, ent.pad, 1#64⟩ :: rest) ⋆ Fc ⋆ F1) m3 := by
                    rw [lkRepEntriesMem_append_i, hpref_len, lkRepEntriesMem, BitVec.add_assoc,
                      entry_step24_i, ← hmul]; unfold LkRepEntryVal.atPtr; fperm hm3
                  have hds3 := hcont m3 hm3'
                  apply ih (i + 1#64) m3 (by rw [hi1]; omega) (by rw [hi1]; omega)
                  rw [sep_emp, hi1, htake1, hclr]; refine ⟨⟨F1, ?_⟩, hds3⟩
                  rw [show pref ++ [⟨0#64, ent.offset, ent.pad, 1#64⟩] ++ rest =
                    pref ++ ⟨0#64, ent.offset, ent.pad, 1#64⟩ :: rest by simp]; exact hm3'
                clear ih hcont hm2 hm_split
                sym => fsteps; tactic => rename_i hm3; exact hJ2 () _ (hnext_fn _ (by fperm hm3))
        · have hult : i.ult (mask + 1#64) = false := by unfold BitVec.ult; rw [hcapBv]; simp [hilt]
          rw [show i.toNat = slots.length by omega, List.drop_length] at hds1
          dsimp only [lkRepDestroySlotsExtSpec, Qfin] at hds1; clear ih hm1
          sym => fsteps_nogrp; ftactic =>
            refine wp_join_state0 (α := Unit) (fun _ m2 => ∃ R1 : Mem 64 → Prop, (Fc ⋆ R1) m2 ∧
              ∀ m', (cell64 (c + 384#64) c ⋆ cell64 (c + 392#64) 15#64 ⋆
                cell64 (c + 400#64) 0#64 ⋆ R1) m' → Q () m')
              (fun _ _ m2 hm2 => hJ () m2 hm2) fun J2 hJ2 => ?_
            by_cases hesc : es = c
            · rw [ite_eq_left hesc] at hds1; have hJ1 := hJ2 () m1 hds1; subst hesc
              sym => fsteps; tactic => exact hJ1
            · rw [ite_eq_right hesc] at hds1; sym => fsteps_nogrp; ftactic =>
                apply wp_call_of_spec; apply hFree; dsimp only [vals, Arg.val]
                exact c0MheapFreeSpec_mono_i hds1 fun _ m2 hm2 => hJ2 () m2 hm2

/-- Exact-`lkRepSlotRc` WP contract for `lk_rep_cache_grow` directly over `LkTwoZoneExtInv`! -/
@[expose] def lkRepCacheGrowRcSpec : Spec [i64, i64] [i64] :=
  fun (rt, c, ()) m Q _ =>
    ∃ (H : LkHeapMap) (ext : AllocMap) (cb : LkRepCacheBuf c) (F : Mem 64 → Prop),
      cb.mask.toNat + 1 = cb.slots.length ∧ (∃ k, cb.slots.length = 2 ^ k) ∧
      16 ≤ cb.slots.length ∧ cb.slots.length ≤ 0x04000000 ∧ cb.es ≠ 0#64 ∧ ext c ≠ none ∧
      (cb.es = c → cb.slots.length = 16) ∧
      (cb.es ≠ c → cb.slots.length * 24 ≤ cb.spilledCap ∧ cb.spilledCap < 2 ^ 64 ∧
        ext cb.es = some cb.spilledCap ∧
        LkExtFramed (ext.erase cb.es)
          (region c 384 ⋆ cell64 (c + 384#64) cb.es ⋆ cell64 (c + 392#64) cb.mask ⋆
           cell64 (c + 400#64) cb.len ⋆ F)) ∧
      (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ cb.mem ⋆ F) m ∧
      ∀ (gr : BitVec 64) (ext' : AllocMap) (cb' : LkRepCacheBuf c) (m' : Mem 64),
        (gr = 0#64 → ext' = ext ∧ cb' = cb) →
        (gr ≠ 0#64 → gr = 1#64 ∧ cb'.es ≠ 0#64 ∧ cb'.es ≠ c ∧ ext cb'.es = none ∧
          cb'.mask.toNat + 1 = cb'.slots.length ∧ (∃ k, cb'.slots.length = 2 ^ k) ∧
          cb'.slots.length = cb.slots.length * 2 ∧ cb'.slots.length ≤ 0x04000000 ∧
          cb'.len = cb.len ∧ cb'.slots.length * 24 ≤ cb'.spilledCap ∧ cb'.spilledCap < 2 ^ 64 ∧
          ext' = (if cb.es = c then ext else ext.erase cb.es).insert cb'.es cb'.spilledCap ∧
          (∀ ent ∈ cb'.slots, ent.key ≠ 0#64 →
            ∃ e' ∈ cb.slots, e'.key = ent.key ∧ e'.offset = ent.offset ∧ e'.val = ent.val) ∧
          (∀ q, lkRepSlotRc cb'.slots q = lkRepSlotRc cb.slots q)) →
        (LkTwoZoneExtInv rt H LkPersistMap.empty ext' ⋆ cb'.mem ⋆ F) m' → Q (gr, ()) m'

theorem lkRepCacheGrowRcSpec_mono {xs m} {Q1 Q2 : Post [i64]} {X1 X2 : XPost}
    (h : lkRepCacheGrowRcSpec xs m Q1 X1) (himp : ∀ r m', Q1 r m' → Q2 r m') :
    lkRepCacheGrowRcSpec xs m Q2 X2 := by
  rcases xs with ⟨rt, c, ⟨⟩⟩
  rcases h with ⟨H, ext, cb, F, h1, h2, h3, h4, h5, h6, h7, h8, hm, hQ⟩
  exact ⟨H, ext, cb, F, h1, h2, h3, h4, h5, h6, h7, h8, hm,
    fun gr ext' cb' m' h0 h1' hm' => himp _ _ (hQ gr ext' cb' m' h0 h1' hm')⟩

private theorem lkRepSlotRc_empty_zero_i : ∀ (n : Nat),
    (List.replicate n (⟨0#64, 0#32, 0#32, 1#64⟩ : LkRepEntryVal)).filter
      (fun e => e.key != 0#64) = []
  | 0 => rfl
  | k + 1 => by simp [List.replicate_succ, lkRepSlotRc_empty_zero_i k]

theorem lk_rep_cache_grow_rc_wp (Γ : Env)
    (hMalloc : Γ.Has "c0_mheap_malloc" c0MheapMallocSpec)
    (hFree : Γ.Has "c0_mheap_free" c0MheapFreeSpec)
    (hHash : Γ.Has "lk_rep_hash" lkRepHashSpec) :
    ∀ xs m Q X, lkRepCacheGrowRcSpec xs m Q X → Func.wp Γ lk_rep_cache_grow.body xs m Q X := by
  dsimp [lk_rep_cache_grow]; rintro ⟨rt, c, ⟨⟩⟩ m Q X
    ⟨H, ext, cb, F, hcap, hpow, hge16, hle_max, hes0, hcExt, hInl, hSpill, hm0, hQ0⟩
  unfold Func.wp lk_rep_cache_grow_body
  let oe := cb.es; let mask := cb.mask; let oeSlots := cb.slots
  have holdBv : (mask + 1).toNat = oeSlots.length := by
    dsimp only [mask, oeSlots]
    rw [BitVec.toNat_add, show (1 : BitVec 64).toNat = 1 from rfl, Nat.mod_eq_of_lt (by omega)]
    exact hcap
  have hnewBv : ((mask + 1) <<< (1 : BitVec 64)).toNat = oeSlots.length * 2 := by
    change ((mask + 1) <<< (1 : Nat)).toNat = _
    dsimp only [mask, oeSlots] at holdBv ⊢
    rw [BitVec.toNat_shiftLeft, holdBv, Nat.shiftLeft_eq, Nat.pow_one,
      Nat.mod_eq_of_lt (by omega)]
  have hlt_grow : ((mask + 1) <<< (1 : BitVec 64)).ule (mask + 1) = false := by
    unfold BitVec.ule; rw [hnewBv, holdBv]; dsimp only [oeSlots]; simp; omega
  have hlt_grow_lt : (mask + 1).toNat < ((mask + 1) <<< (1 : BitVec 64)).toNat := by
    dsimp only [mask, oeSlots] at holdBv hnewBv ⊢; rw [hnewBv, holdBv]; omega
  let R0 : Mem 64 → Prop :=
    if cb.es = c then cell64 (c + 400#64) cb.len ⋆ F
    else region c 384 ⋆ cell64 (c + 400#64) cb.len ⋆
      region (cb.es + BitVec.ofNat 64 (cb.slots.length * 24))
        (cb.spilledCap - cb.slots.length * 24) ⋆ F
  have hcbSplit : ∀ {P : Mem 64 → Prop} {m1}, (P ⋆ cb.mem ⋆ F) m1 ↔
      (cell64 (c + 384#64) oe ⋆ cell64 (c + 392#64) mask ⋆ lkRepEntriesMem oe oeSlots ⋆
        P ⋆ R0) m1 := fun {P m1} => by
    unfold LkRepCacheBuf.mem; dsimp only [R0, oe, mask, oeSlots]
    by_cases hoec : cb.es = c
    · rw [ite_eq_left hoec, ite_eq_left hoec, hoec]
      exact ⟨fun h => by fperm h, fun h => by fperm h⟩
    · rw [ite_eq_right hoec, ite_eq_right hoec]
      exact ⟨fun h => by fperm h, fun h => by fperm h⟩
  have hm := hcbSplit.mp hm0
  by_cases hbig : 0x04000000 < oeSlots.length * 2
  · have hgt : (67108864 : BitVec 64).ult ((mask + 1) <<< (1 : BitVec 64)) = true := by
      unfold BitVec.ult; rw [hnewBv]; simp [hbig]
    have hgt_nat : (67108864 : BitVec 64).toNat < ((mask + 1) <<< (1 : BitVec 64)).toNat := by
      rw [hnewBv]; exact hbig
    have hret := hQ0 0#64 ext cb m (fun _ => ⟨rfl, rfl⟩) (fun h => absurd rfl h) hm0
    sym => fsteps; tactic => exact hret
  · have hgt : (67108864 : BitVec 64).ult ((mask + 1) <<< (1 : BitVec 64)) = false := by
      unfold BitVec.ult; rw [hnewBv]; simp [hbig]
    have hgt_nat : ¬((67108864 : BitVec 64).toNat < ((mask + 1) <<< (1 : BitVec 64)).toNat) := by
      rw [hnewBv]; exact hbig
    have hbytes : (((mask + 1) <<< (1 : BitVec 64)) * 24).toNat = oeSlots.length * 2 * 24 := by
      rw [BitVec.toNat_mul, hnewBv, show (24 : BitVec 64).toNat = 24 from rfl,
        Nat.mod_eq_of_lt (by omega)]
    let newCap := oeSlots.length * 2; let newCapBv : BitVec 64 := (mask + 1) <<< (1 : BitVec 64)
    have hpow2 : ∃ k, newCap = 2 ^ k := by
      rcases hpow with ⟨k, hk⟩; exact ⟨k + 1, by dsimp [newCap]; rw [hk, Nat.pow_succ]⟩
    sym => fsteps_nogrp; ftactic =>
      apply wp_call_of_spec; apply hMalloc; dsimp only [vals, Arg.val]
      refine lkTwoZoneExt_malloc_buf (F := cb.mem ⋆ F) (by fperm hm0) fun ne m1 hres => ?_
      rcases hres with ⟨rfl, hm1⟩ |
        ⟨ncap, hne0, _, hnc_le, _, h16, _, hfit_nc, hExtNone, _, hm1⟩
      · have hret := hQ0 0#64 ext cb m1 (fun _ => ⟨rfl, rfl⟩) (fun h => absurd rfl h)
          (by fperm hm1)
        sym => fsteps; tactic => exact hret
      · have hnc_le' : newCap * 24 ≤ ncap := by dsimp [newCap]; rwa [← hbytes]
        have hnc_lt64 : ncap < 2 ^ 64 := by omega
        have hneC : ne ≠ c := fun h => by subst h; exact hcExt hExtNone
        rw [region_split_at (p := ne) (a := newCap * 24) (b := ncap) hnc_le' (by omega)] at hm1
        let extIns : AllocMap := AllocMap.insert ext ne ncap
        let FOuter : Mem 64 → Prop :=
          region (ne + BitVec.ofNat 64 (newCap * 24)) (ncap - newCap * 24) ⋆
          LkTwoZoneExtInv rt H LkPersistMap.empty extIns ⋆
          cell64 (c + 384#64) oe ⋆ cell64 (c + 392#64) mask ⋆ lkRepEntriesMem oe oeSlots ⋆ R0
        let emptyEnt : LkRepEntryVal := ⟨0#64, 0#32, 0#32, 1#64⟩
        have hm1_sp := hcbSplit.mp (by fperm hm1 :
          ((LkTwoZoneExtInv rt H LkPersistMap.empty extIns ⋆
            region ne (newCap * 24) ⋆
            region (ne + BitVec.ofNat 64 (newCap * 24)) (ncap - newCap * 24)) ⋆ cb.mem ⋆ F) m1)
        have hm1_init : ((lkRepEntriesMem ne [] ⋆
            region (ne + BitVec.ofNat 64 (0 * 24)) ((newCap - 0) * 24)) ⋆ FOuter) m1 := by
          simp only [lkRepEntriesMem, Nat.zero_mul, Nat.sub_zero]
          rw [sep_comm emp, sep_emp, BitVec.add_zero]; dsimp only [FOuter]; fperm hm1_sp
        clear hm1 hm1_sp hm hm0
        sym => fsteps_nogrp; ftactic =>
          refine wp_while_record (ts := [i64]) (α := BitVec 64) (fun i => (i, ()))
            (fun i => newCap - i.toNat) (fun i => i.toNat ≤ newCap)
            (fun i => lkRepEntriesMem ne (List.replicate i.toNat emptyEnt) ⋆
              region (ne + BitVec.ofNat 64 (i.toNat * 24)) ((newCap - i.toNat) * 24))
            FOuter (fun _L hL => hL 0#64 m1 (Nat.zero_le _) hm1_init)
            fun _L i m2 hi_le hm2 ih => ?_
          simp only [Blocks.get] at hi_le hm2 ⊢
          by_cases hilt : i.toNat < newCap
          · have hult : i.ult newCapBv = true := by
              simp only [BitVec.ult, newCapBv, hnewBv, decide_eq_true_eq]; exact hilt
            have hi1 : (i + 1#64).toNat = i.toNat + 1 := by
              rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl,
                Nat.mod_eq_of_lt (by omega)]
            have hmul : i * 24#64 = BitVec.ofNat 64 (i.toNat * 24) := by
              apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_mul, BitVec.toNat_ofNat]
            rw [region_split_at (p := ne + BitVec.ofNat 64 (i.toNat * 24)) (a := 24)
              (b := (newCap - i.toNat) * 24) (by omega) (by omega), BitVec.add_assoc,
              show BitVec.ofNat 64 (i.toNat * 24) + BitVec.ofNat 64 24 =
                BitVec.ofNat 64 ((i.toNat + 1) * 24) by
                  apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add, BitVec.toNat_ofNat]; omega,
              show (newCap - i.toNat) * 24 - 24 = (newCap - (i.toNat + 1)) * 24 by omega] at hm2
            obtain ⟨e0, hm_ent⟩ := reg24_to_entry_i (by fperm hm2 :
              (region (ne + BitVec.ofNat 64 (i.toNat * 24)) 24 ⋆ _) m2)
            unfold LkRepEntryVal.atPtr at hm_ent; rw [← hmul] at hm_ent; clear hm2
            have hih_next : ∀ m3, (lkRepEntriesMem ne (List.replicate (i + 1#64).toNat emptyEnt) ⋆
                region (ne + BitVec.ofNat 64 ((i + 1#64).toNat * 24))
                  ((newCap - (i + 1#64).toNat) * 24) ⋆ FOuter) m3 → _L (i + 1#64, ()) m3 :=
              fun m3 hm3 => ih (i + 1#64) m3 (by rw [hi1]; omega) (by rw [hi1]; omega) hm3
            clear ih; sym => fsteps; tactic =>
              rename_i hm_post
              rw [hi1, List.replicate_succ', lkRepEntriesMem_append_i, List.length_replicate,
                lkRepEntriesMem, lkRepEntriesMem, sep_emp, ← hmul]
              unfold LkRepEntryVal.atPtr emptyEnt; dsimp only; fperm hm_post
          · have hult : i.ult newCapBv = false := by
              simp only [BitVec.ult, newCapBv, hnewBv, decide_eq_false_iff_not]; exact hilt
            rw [show i.toNat = newCap by omega] at hm2
            simp only [Nat.sub_self, Nat.zero_mul, region_zero, sep_emp] at hm2; clear ih
            have hnmask : (newCapBv - 1#64).toNat = newCap - 1 := by
              have h1le : (1#64 : BitVec 64) ≤ newCapBv := by
                rw [BitVec.le_def]; dsimp only [newCapBv]; rw [hnewBv]
                change 1 ≤ oeSlots.length * 2; dsimp only [oeSlots]; omega
              rw [BitVec.toNat_sub_of_le h1le, show (1#64 : BitVec 64).toNat = 1 from rfl]
              dsimp only [newCapBv]; rw [hnewBv]
            have hinit_used : ((List.replicate newCap emptyEnt).filter
                (fun e => e.key != 0#64)).length ≤ 0 := by
              rw [lkRepSlotRc_empty_zero_i]; exact Nat.le_refl 0
            have hinit_sub : ∀ ent ∈ List.replicate newCap emptyEnt, ent.key ≠ 0#64 →
                ∃ e' ∈ oeSlots, e'.key = ent.key ∧ e'.offset = ent.offset ∧ e'.val = ent.val := by
              intro ent hmem hk; rw [List.mem_replicate] at hmem; rw [hmem.2] at hk
              exact absurd rfl hk
            have hinit_rc : ∀ q, lkRepSlotRc (List.replicate newCap emptyEnt) q =
                lkRepSlotRc (oeSlots.take 0) q := fun q => lkRepSlotRc_replicate_zero newCap q
            clear hm1_init
            have hm2_load : (cell64 (c + 384#64) oe ⋆
                (lkRepEntriesMem ne (List.replicate newCap emptyEnt) ⋆
                 region (ne + BitVec.ofNat 64 (newCap * 24)) (ncap - newCap * 24) ⋆
                 LkTwoZoneExtInv rt H LkPersistMap.empty extIns ⋆
                 cell64 (c + 392#64) mask ⋆ lkRepEntriesMem oe oeSlots ⋆ R0)) m2 := by
              dsimp only [FOuter] at hm2; fperm hm2
            have hm2_keep := hm2; clear hm2
            sym => fsteps_nogrp; ftactic =>
              clear hm2_load
              refine wp_while_record (ts := [i64]) (α := BitVec 64 × List LkRepEntryVal)
                (fun st => (st.1, ())) (fun st => oeSlots.length - st.1.toNat)
                (fun st => st.1.toNat ≤ oeSlots.length ∧ st.2.length = newCap ∧
                  (st.2.filter (fun e => e.key != 0#64)).length ≤ st.1.toNat ∧
                  (∀ ent ∈ st.2, ent.key ≠ 0#64 →
                    ∃ e' ∈ oeSlots, e'.key = ent.key ∧ e'.offset = ent.offset ∧
                      e'.val = ent.val) ∧
                  (∀ q, lkRepSlotRc st.2 q = lkRepSlotRc (oeSlots.take st.1.toNat) q))
                (fun st => lkRepEntriesMem ne st.2) FOuter
                (fun _L hL => hL (0#64, List.replicate newCap emptyEnt) m2
                  ⟨Nat.zero_le _, List.length_replicate, hinit_used, hinit_sub, hinit_rc⟩ hm2_keep)
                fun _L ⟨j, neSlots⟩ m3 ⟨hj_le, hlen_ne, hused, hsub, hrc_ne⟩ hm3 ih2 => ?_
              dsimp only [Blocks.get] at hj_le hlen_ne hused hsub hrc_ne hm3 ⊢; clear hm2_keep
              by_cases hjlt : j.toNat < oeSlots.length
              · have hult2 : j.ult (mask + 1) = true := by
                  simp only [BitVec.ult, holdBv, decide_eq_true_eq]; exact hjlt
                have hj1 : (j + 1#64).toNat = j.toNat + 1 := by
                  rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl,
                    Nat.mod_eq_of_lt (by omega)]
                have hmulj : j * 24#64 = BitVec.ofNat 64 (j.toNat * 24) := by
                  apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_mul, BitVec.toNat_ofNat]
                let curEnt := oeSlots[j.toNat]
                have htakeJ1 : oeSlots.take (j.toNat + 1) = oeSlots.take j.toNat ++ [curEnt] :=
                  List.take_succ_eq_append_getElem hjlt
                have hoe_sp : (curEnt.atPtr (oe + j * 24#64) ⋆
                    (lkRepEntriesMem oe (oeSlots.take j.toNat) ⋆
                     lkRepEntriesMem (oe + BitVec.ofNat 64 ((j.toNat + 1) * 24))
                       (oeSlots.drop (j.toNat + 1)) ⋆ lkRepEntriesMem ne neSlots ⋆
                     region (ne + BitVec.ofNat 64 (newCap * 24)) (ncap - newCap * 24) ⋆
                     LkTwoZoneExtInv rt H LkPersistMap.empty extIns ⋆
                     cell64 (c + 384#64) oe ⋆ cell64 (c + 392#64) mask ⋆ R0)) m3 := by
                  dsimp only [FOuter] at hm3
                  rw [lkRepEntriesMem_split_at oe oeSlots j.toNat hjlt, ← hmulj] at hm3
                  fperm hm3
                unfold LkRepEntryVal.atPtr at hoe_sp
                by_cases hck0 : curEnt.key = 0#64
                · have hrc' : ∀ q, lkRepSlotRc neSlots q =
                      lkRepSlotRc (oeSlots.take (j + 1#64).toNat) q := fun q => by
                    rw [hj1, htakeJ1, lkRepSlotRc_append, lkRepSlotRc, lkRepSlotRc,
                      ite_eq_left hck0]
                    have := hrc_ne q; omega
                  have hnext := ih2 (j + 1#64, neSlots) m3 (by dsimp only; rw [hj1]; omega)
                    ⟨by dsimp only; rw [hj1]; omega, hlen_ne, by dsimp only; rw [hj1]; omega,
                      hsub, hrc'⟩ hm3
                  clear ih2 hm3; sym => fsteps_nogrp; ftactic =>
                    refine wp_join_state0 (α := Unit) (fun _ m5 => _L (j + 1#64, ()) m5)
                      (fun _ _ m5 hm5 => by
                        dsimp only [Blocks.get]; sym => fsteps; tactic => exact hm5)
                      fun J2 hJ2 => ?_
                    have hJ := hJ2 () m3 hnext; sym => fsteps; tactic => exact hJ
                · have hex0 : ∃ q < newCap, neSlots[q]!.key = 0#64 := by
                    obtain ⟨q, hqlt, hq0⟩ := count_used_lt_ex0_i neSlots (by omega)
                    exact ⟨q, hlen_ne ▸ hqlt, hq0⟩
                  have hm3_keep := hm3; clear hm3
                  sym => fsteps_nogrp; ftactic =>
                    refine wp_join_state0 (α := Unit) (fun _ m5 => _L (j + 1#64, ()) m5)
                      (fun _ _ m5 hm5 => by
                        dsimp only [Blocks.get]; sym => fsteps; tactic => exact hm5)
                      fun J2 hJ2 => ?_
                    sym => fsteps_nogrp; ftactic =>
                      apply wp_call_of_spec; apply hHash; dsimp only [vals, Arg.val, lkRepHashSpec]
                      clear hoe_sp; sym => fsteps_nogrp; ftactic =>
                        let startIdx := lkRepHash curEnt.key curEnt.offset &&& (newCapBv - 1#64)
                        have hstart_lt : startIdx.toNat < newCap := by
                          dsimp only [startIdx]
                          rw [BitVec.toNat_and, hnmask, pow2_and_i hpow2]
                          exact Nat.mod_lt _ (by omega)
                        refine wp_while_record (ts := [i64]) (α := BitVec 64)
                          (fun idx => (idx, ()))
                          (fun idx => dist0_i neSlots (newCap - 1) idx.toNat newCap)
                          (fun idx => idx.toNat < newCap) (fun _ => Eq m3) emp
                          (fun _L2 hL2 => hL2 startIdx m3 hstart_lt (by rw [sep_emp]))
                          fun _L2 idx m4 hidx_lt hm4 ih3 => ?_
                        rw [sep_emp] at hm4; subst hm4; dsimp only [Blocks.get] at hidx_lt ⊢
                        have hmul_idx : idx * 24#64 = BitVec.ofNat 64 (idx.toNat * 24) := by
                          apply BitVec.eq_of_toNat_eq
                          simp only [BitVec.toNat_mul, BitVec.toNat_ofNat]
                        have hidx_len : idx.toNat < neSlots.length := by omega
                        let FNeRest := lkRepEntriesMem ne (neSlots.take idx.toNat) ⋆
                          lkRepEntriesMem (ne + BitVec.ofNat 64 ((idx.toNat + 1) * 24))
                            (neSlots.drop (idx.toNat + 1)) ⋆ FOuter
                        have hne_sp : (neSlots[idx.toNat].atPtr (ne + idx * 24#64) ⋆
                            FNeRest) m3 := by
                          have ht := hm3_keep
                          rw [lkRepEntriesMem_split_at ne neSlots idx.toNat hidx_len, ← hmul_idx]
                            at ht
                          dsimp only [FNeRest]; fperm ht
                        unfold LkRepEntryVal.atPtr at hne_sp; clear hm3_keep
                        by_cases hsl0 : neSlots[idx.toNat].key = 0#64
                        · let newEnt : LkRepEntryVal :=
                            ⟨curEnt.key, curEnt.offset, 0#32, curEnt.val⟩
                          let neSlots' := neSlots.set idx.toNat newEnt
                          have hrc' : ∀ q, lkRepSlotRc neSlots' q =
                              lkRepSlotRc (oeSlots.take (j + 1#64).toNat) q := fun q => by
                            dsimp only [neSlots']
                            rw [lkRepSlotRc_set_zero hidx_len hsl0 q, hj1, htakeJ1,
                              lkRepSlotRc_append, lkRepSlotRc, lkRepSlotRc, hrc_ne q]
                            dsimp only [newEnt]; omega
                          have hnext_fn : ∀ m5, (cell64 (ne + idx * 24#64) curEnt.key ⋆
                              cell (t := i32) (ne + idx * 24#64 + 8#64) curEnt.offset ⋆
                              cell (t := i32) (ne + idx * 24#64 + 12#64) 0#32 ⋆
                              cell64 (ne + idx * 24#64 + 16#64) curEnt.val ⋆ FNeRest) m5 →
                              _L (j + 1#64, ()) m5 := fun m5 hm5 => by
                            have hm5' : (lkRepEntriesMem ne neSlots' ⋆ FOuter) m5 := by
                              have hsetEq : neSlots' = neSlots.take idx.toNat ++
                                  newEnt :: neSlots.drop (idx.toNat + 1) :=
                                list_set_take_drop_i _ _ _ hidx_len
                              rw [hsetEq, lkRepEntriesMem_append_i,
                                List.length_take_of_le (by omega), lkRepEntriesMem,
                                BitVec.add_assoc, entry_step24_i, ← hmul_idx]
                              unfold LkRepEntryVal.atPtr newEnt; dsimp only [FNeRest] at hm5
                              fperm hm5
                            exact ih2 (j + 1#64, neSlots') m5 (by dsimp only; rw [hj1]; omega)
                              ⟨by dsimp only; rw [hj1]; omega, by simp [neSlots', hlen_ne],
                                by have := count_used_set0_i (ent := newEnt) hidx_len hsl0
                                   dsimp only [neSlots']; rw [hj1]; omega,
                                fun ent hmE hk => (list_mem_set_i hmE).elim
                                  (fun h0 => hsub ent h0 hk)
                                  (fun he => he ▸ ⟨curEnt, List.getElem_mem hjlt, rfl, rfl, rfl⟩),
                                hrc'⟩ hm5'
                          clear ih3 ih2; sym => fsteps; tactic =>
                            rename_i hm5; exact hJ2 () _ (hnext_fn _ (by fperm hm5))
                        · have hnxt_tn : ((idx + 1#64) &&& (newCapBv - 1#64)).toNat =
                              (idx.toNat + 1) &&& (newCap - 1) := by
                            rw [BitVec.toNat_and, BitVec.toNat_add,
                              show (1#64 : BitVec 64).toNat = 1 from rfl,
                              Nat.mod_eq_of_lt (by omega), hnmask]
                          have hnxt_lt : ((idx + 1#64) &&& (newCapBv - 1#64)).toNat < newCap := by
                            rw [hnxt_tn, pow2_and_i hpow2]; exact Nat.mod_lt _ (by omega)
                          have hdec : dist0_i neSlots (newCap - 1)
                              ((idx + 1#64) &&& (newCapBv - 1#64)).toNat newCap <
                              dist0_i neSlots (newCap - 1) idx.toNat newCap := by
                            rw [hnxt_tn]
                            exact dist0_step_i hpow2 (by omega) hex0 hidx_lt
                              (by simpa [hidx_len] using hsl0)
                          have hih3 := ih3 ((idx + 1#64) &&& (newCapBv - 1#64)) m3 hdec hnxt_lt
                            (by rw [sep_emp])
                          clear ih3 ih2; sym => fsteps
              · have hult2 : j.ult (mask + 1) = false := by
                  simp only [BitVec.ult, holdBv, decide_eq_false_iff_not]; exact hjlt
                have hjEq : j.toNat = oeSlots.length := by omega
                rw [hjEq, List.take_length] at hrc_ne; clear ih2
                let cb' : LkRepCacheBuf c := ⟨ne, newCapBv - 1#64, cb.len, neSlots, ncap⟩
                let ext' : AllocMap :=
                  AllocMap.insert (if oe = c then ext else AllocMap.erase ext oe) ne ncap
                have hcb'Ok : (1#64 : BitVec 64) ≠ 0#64 → (1#64 : BitVec 64) = 1#64 ∧
                    cb'.es ≠ 0#64 ∧ cb'.es ≠ c ∧ ext cb'.es = none ∧
                    cb'.mask.toNat + 1 = cb'.slots.length ∧ (∃ k, cb'.slots.length = 2 ^ k) ∧
                    cb'.slots.length = cb.slots.length * 2 ∧ cb'.slots.length ≤ 0x04000000 ∧
                    cb'.len = cb.len ∧ cb'.slots.length * 24 ≤ cb'.spilledCap ∧
                    cb'.spilledCap < 2 ^ 64 ∧
                    ext' = AllocMap.insert
                      (if cb.es = c then ext else AllocMap.erase ext cb.es) cb'.es cb'.spilledCap ∧
                    (∀ ent ∈ cb'.slots, ent.key ≠ 0#64 →
                      ∃ e' ∈ cb.slots, e'.key = ent.key ∧ e'.offset = ent.offset ∧
                        e'.val = ent.val) ∧
                    (∀ q, lkRepSlotRc cb'.slots q = lkRepSlotRc cb.slots q) := fun _ =>
                  ⟨rfl, hne0, hneC, hExtNone,
                    by dsimp only [cb']; rw [hnmask, hlen_ne]; dsimp only [newCap]; omega,
                    by simpa [cb', hlen_ne] using hpow2, hlen_ne,
                    by dsimp only [cb', newCap] at hlen_ne ⊢; omega, rfl,
                    by dsimp only [cb']; rw [hlen_ne]; exact hnc_le', hnc_lt64, rfl, hsub, hrc_ne⟩
                sym => fsteps_nogrp; ftactic =>
                  refine wp_join_state0 (α := Unit) (fun _ m4 =>
                    ∃ Ffin : Mem 64 → Prop, (cell64 (c + 384#64) oe ⋆ cell64 (c + 392#64) mask ⋆
                      Ffin) m4 ∧ ∀ m5, (cell64 (c + 384#64) ne ⋆
                      cell64 (c + 392#64) (newCapBv - 1#64) ⋆ Ffin) m5 → Q (1#64, ()) m5)
                    (fun _ _ m4 ⟨Ffin, hm4, hQ4⟩ => by
                      clear hm3; sym => fsteps; tactic =>
                        rename_i hm_end; exact hQ4 _ (by fperm hm_end))
                    fun J2 hJ2 => ?_
                  by_cases hoec : oe = c
                  · have hregC : (region c 384 ⋆ (cell64 (c + 384#64) oe ⋆
                        cell64 (c + 392#64) mask ⋆ lkRepEntriesMem ne neSlots ⋆
                        region (ne + BitVec.ofNat 64 (newCap * 24)) (ncap - newCap * 24) ⋆
                        LkTwoZoneExtInv rt H LkPersistMap.empty extIns ⋆
                        cell64 (c + 400#64) cb.len ⋆ F)) m3 := by
                      have h16 := hInl hoec
                      have h0 := lkRepEntriesMem_to_reg_i (p := oe) (xs := oeSlots) (m := m3)
                        (F := cell64 (c + 384#64) oe ⋆ cell64 (c + 392#64) mask ⋆
                          lkRepEntriesMem ne neSlots ⋆
                          region (ne + BitVec.ofNat 64 (newCap * 24)) (ncap - newCap * 24) ⋆
                          LkTwoZoneExtInv rt H LkPersistMap.empty extIns ⋆
                          cell64 (c + 400#64) cb.len ⋆ F) (by omega)
                        (by dsimp only [FOuter, R0] at hm3; rw [ite_eq_left hoec] at hm3; fperm hm3)
                      rw [show region oe (oeSlots.length * 24) = region c 384 by rw [hoec, h16]]
                        at h0
                      exact h0
                    have hJ1 := hJ2 () m3 ⟨region c 384 ⋆ lkRepEntriesMem ne neSlots ⋆
                      region (ne + BitVec.ofNat 64 (newCap * 24)) (ncap - newCap * 24) ⋆
                      LkTwoZoneExtInv rt H LkPersistMap.empty extIns ⋆
                      cell64 (c + 400#64) cb.len ⋆ F, by fperm hregC, fun m5 hm5 =>
                        hQ0 1#64 ext' cb' m5 (fun h => absurd h (by decide)) hcb'Ok (by
                          dsimp only [ext', extIns, cb', LkRepCacheBuf.mem]
                          rw [ite_eq_left hoec, ite_eq_right hneC, hlen_ne]; fperm hm5)⟩
                    clear hm3; sym => fsteps; tactic => exact hJ1
                  · obtain ⟨hoeLe, hoeLt, hoeExt, hFrOld⟩ := hSpill hoec
                    have hneOe : oe ≠ ne := fun h => by
                      dsimp only [oe] at h; rw [h, hExtNone] at hoeExt; cases hoeExt
                    have hExt1Oe : extIns oe = some cb.spilledCap := by
                      dsimp only [extIns]; rw [AllocMap.insert_ne _ hneOe]; exact hoeExt
                    have hErEq : AllocMap.erase extIns oe =
                        AllocMap.insert (AllocMap.erase ext oe) ne ncap := by
                      funext q; unfold extIns AllocMap.erase AllocMap.insert
                      by_cases h1 : q = oe <;> by_cases h2 : q = ne <;>
                        simp [h1, h2, hneOe, hneOe.symm]
                    have hFrF : LkExtFramed (AllocMap.erase extIns oe)
                        (lkRepEntriesMem ne neSlots ⋆
                         region (ne + BitVec.ofNat 64 (newCap * 24)) (ncap - newCap * 24) ⋆
                         region c 384 ⋆ cell64 (c + 384#64) oe ⋆ cell64 (c + 392#64) mask ⋆
                         cell64 (c + 400#64) cb.len ⋆ F) := by
                      rw [hErEq]; intro p cap hp m1 hm1
                      by_cases hpn : p = ne
                      · rw [hpn]
                        have hr1 := lkRepEntriesMem_to_reg_i (p := ne) (xs := neSlots) (m := m1)
                          (F := region (ne + BitVec.ofNat 64 (newCap * 24)) (ncap - newCap * 24) ⋆
                            region c 384 ⋆ cell64 (c + 384#64) oe ⋆ cell64 (c + 392#64) mask ⋆
                            cell64 (c + 400#64) cb.len ⋆ F) (by rw [hlen_ne]; omega) (by fperm hm1)
                        rw [hlen_ne] at hr1
                        exact sep_mem_of_left hr1 (fun _ => region_mem_base (by omega))
                      · rw [AllocMap.insert_ne _ hpn] at hp
                        exact sep_mem_of_left (by fperm hm1 :
                          ((region c 384 ⋆ cell64 (c + 384#64) oe ⋆ cell64 (c + 392#64) mask ⋆
                            cell64 (c + 400#64) cb.len ⋆ F) ⋆ _) m1) (hFrOld p cap hp)
                    have hregOld : (LkTwoZoneExtInv rt H LkPersistMap.empty extIns ⋆
                        region oe cb.spilledCap ⋆
                        (lkRepEntriesMem ne neSlots ⋆
                         region (ne + BitVec.ofNat 64 (newCap * 24)) (ncap - newCap * 24) ⋆
                         region c 384 ⋆ cell64 (c + 384#64) oe ⋆ cell64 (c + 392#64) mask ⋆
                         cell64 (c + 400#64) cb.len ⋆ F)) m3 := by
                      have hr1 := lkRepEntriesMem_to_reg_i (p := oe) (xs := oeSlots) (m := m3)
                        (F := region (oe + BitVec.ofNat 64 (oeSlots.length * 24))
                            (cb.spilledCap - oeSlots.length * 24) ⋆
                          LkTwoZoneExtInv rt H LkPersistMap.empty extIns ⋆
                          lkRepEntriesMem ne neSlots ⋆
                          region (ne + BitVec.ofNat 64 (newCap * 24)) (ncap - newCap * 24) ⋆
                          region c 384 ⋆ cell64 (c + 384#64) oe ⋆ cell64 (c + 392#64) mask ⋆
                          cell64 (c + 400#64) cb.len ⋆ F) (by omega)
                        (by dsimp only [FOuter, R0] at hm3
                            rw [ite_eq_right hoec] at hm3; fperm hm3)
                      rw [region_split_at (p := oe) (a := oeSlots.length * 24) (b := cb.spilledCap)
                        hoeLe (by omega)]; fperm hr1
                    clear hm3; sym => fsteps_nogrp; ftactic =>
                      apply wp_call_of_spec; apply hFree; dsimp only [vals, Arg.val]
                      refine lkTwoZoneExt_free_buf hes0 (by omega) hExt1Oe hFrF hregOld
                        fun m4 hm4 => ?_
                      rw [hErEq] at hm4
                      exact hJ2 () m4 ⟨LkTwoZoneExtInv rt H LkPersistMap.empty
                        (AllocMap.insert (AllocMap.erase ext oe) ne ncap) ⋆
                        lkRepEntriesMem ne neSlots ⋆
                        region (ne + BitVec.ofNat 64 (newCap * 24)) (ncap - newCap * 24) ⋆
                        region c 384 ⋆ cell64 (c + 400#64) cb.len ⋆ F, by fperm hm4, fun m5 hm5 =>
                          hQ0 1#64 ext' cb' m5 (fun h => absurd h (by decide)) hcb'Ok (by
                            dsimp only [ext', cb', LkRepCacheBuf.mem]
                            rw [ite_eq_right hoec, ite_eq_right hneC, hlen_ne]; fperm hm5)⟩

/-- Post-growth exact-RC insertion spec for `lk_rep_cache_insert`. -/
@[expose] def lkRepInsertAfterGrowRcSpec (_rt c key : BitVec 64) (off : BitVec 32)
    (val : BitVec 64) (m : Mem 64) (Q : Post [i64]) : Prop :=
  ∃ (es mask len : BitVec 64) (slots : List LkRepEntryVal) (R : Mem 64 → Prop),
    mask.toNat + 1 = slots.length ∧ slots.length * 24 < 2 ^ 64 ∧
    (cell64 (c + 384#64) es ⋆ cell64 (c + 392#64) mask ⋆ cell64 (c + 400#64) len ⋆
     lkRepEntriesMem es slots ⋆ R) m ∧
    match lkRepProbeInsert slots mask.toNat key off
        ((lkRepHash key off &&& mask).toNat) slots.length with
    | none => Q (0#64, ()) m
    | some (idx, none) =>
      lkIncSpec (val, ()) m (fun _ m1 => ∃ R1 : Mem 64 → Prop,
        (cell64 (c + 384#64) es ⋆ cell64 (c + 392#64) mask ⋆ cell64 (c + 400#64) len ⋆
         lkRepEntriesMem es slots ⋆ R1) m1 ∧
        ∀ m2, (cell64 (c + 384#64) es ⋆ cell64 (c + 392#64) mask ⋆
          cell64 (c + 400#64) (len + 1#64) ⋆
          lkRepEntriesMem es (slots.set idx ⟨key, off, 0#32, val⟩) ⋆ R1) m2 → Q (1#64, ()) m2)
        (fun _ _ _ _ => False)
    | some (_, some _) => Q (1#64, ()) m

/-- Exact-RC WP contract for `lk_rep_cache_insert` backed by `lkRepCacheGrowRcSpec`. -/
@[expose] def lkRepCacheInsertRcSpec : Spec [i64, i64, i64, i32, i64] [i64] :=
  fun (rt, c, key, off, val, ()) m Q _ =>
    if key = 0#64 then Q (0#64, ()) m
    else
      ∃ (mask len : BitVec 64) (R0 : Mem 64 → Prop),
        (cell64 (c + 392#64) mask ⋆ cell64 (c + 400#64) len ⋆ R0) m ∧
        if (mask + 1#64).ult ((len + 1#64) * 2#64) = true then
          lkRepCacheGrowRcSpec (rt, c, ()) m (fun (gr, ()) m1 =>
            if gr = 0#64 then Q (0#64, ()) m1
            else lkRepInsertAfterGrowRcSpec rt c key off val m1 Q) (fun _ _ _ _ => False)
        else lkRepInsertAfterGrowRcSpec rt c key off val m Q

theorem lk_rep_cache_insert_rc_wp (Γ : Env) (hInc : Γ.Has "lk_inc" lkIncSpec)
    (hHash : Γ.Has "lk_rep_hash" lkRepHashSpec)
    (hGrow : Γ.Has "lk_rep_cache_grow" lkRepCacheGrowRcSpec) :
    ∀ xs m Q X, lkRepCacheInsertRcSpec xs m Q X → Func.wp Γ lk_rep_cache_insert.body xs m Q X := by
  dsimp [lk_rep_cache_insert]; rintro ⟨rt, c, key, off, val, ⟨⟩⟩ m Q X hspec
  unfold Func.wp lk_rep_cache_insert_body; dsimp only [lkRepCacheInsertRcSpec] at hspec
  by_cases hk0 : key = 0#64
  · rw [ite_eq_left hk0] at hspec; subst hk0; sym => fsteps
  · rw [ite_eq_right hk0] at hspec; rcases hspec with ⟨mask0, len0, R0, hm0, hbr0⟩
    sym => fsteps_nogrp; ftactic =>
      refine wp_join_state0 (α := Unit)
        (fun _ m1 => lkRepInsertAfterGrowRcSpec rt c key off val m1 Q)
        (fun _ _ m1 ⟨es, mask, len, slots, R, hcap, hmul_lt, hm1, hres⟩ => by
          dsimp only [Blocks.get]; clear hm0
          have hcapBv : (mask + 1#64).toNat = slots.length := by
            rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl,
              Nat.mod_eq_of_lt (by omega)]; exact hcap
          sym => fsteps_nogrp; ftactic =>
            apply wp_call_of_spec; apply hHash; dsimp only [vals, Arg.val, lkRepHashSpec]
            sym => fsteps_nogrp; ftactic =>
              let idx0 := lkRepHash key off &&& mask
              have hidx0_lt : idx0.toNat < slots.length := by
                dsimp [idx0]; have := @Nat.and_le_right (lkRepHash key off).toNat mask.toNat; omega
              refine wp_while_record (ts := [i64, i64]) (α := BitVec 64 × BitVec 64)
                (fun st => (st.1, st.2, ())) (fun st => slots.length - st.2.toNat)
                (fun st => st.1.toNat < slots.length ∧ st.2.toNat ≤ slots.length ∧
                  lkRepProbeInsert slots mask.toNat key off st.1.toNat (slots.length - st.2.toNat) =
                  lkRepProbeInsert slots mask.toNat key off idx0.toNat slots.length)
                (fun _ => Eq m1) emp
                (fun _L hL => hL (idx0, 0#64) m1 ⟨hidx0_lt, Nat.zero_le _, rfl⟩ (by rw [sep_emp]))
                fun _L ⟨idx, step⟩ m2 ⟨hidx_lt, hstep_le, hprobe_eq⟩ hm2 ih => ?_
              rw [sep_emp] at hm2; subst hm2
              dsimp only [Blocks.get] at hidx_lt hstep_le hprobe_eq ⊢
              by_cases hlt : step.toNat < slots.length
              · have hult : step.ult (mask + 1#64) = true := by
                  unfold BitVec.ult; rw [hcapBv]; simp [hlt]
                have hmul : idx * 24#64 = BitVec.ofNat 64 (idx.toNat * 24) := by
                  apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_mul, BitVec.toNat_ofNat]
                let ent := slots[idx.toNat]
                have hsp : (ent.atPtr (es + idx * 24#64) ⋆
                    (lkRepEntriesMem es (slots.take idx.toNat) ⋆
                     lkRepEntriesMem (es + BitVec.ofNat 64 ((idx.toNat + 1) * 24))
                       (slots.drop (idx.toNat + 1)) ⋆ cell64 (c + 384#64) es ⋆
                     cell64 (c + 392#64) mask ⋆ cell64 (c + 400#64) len ⋆ R)) m1 := by
                  have ht := hm1
                  rw [lkRepEntriesMem_split_at es slots idx.toNat hidx_lt, ← hmul] at ht; fperm ht
                unfold LkRepEntryVal.atPtr at hsp
                rw [show slots.length - step.toNat = (slots.length - (step.toNat + 1)) + 1 by omega]
                  at hprobe_eq
                conv at hprobe_eq => lhs; unfold lkRepProbeInsert
                rw [List.getElem?_eq_getElem hidx_lt] at hprobe_eq; dsimp only at hprobe_eq
                by_cases hek0 : ent.key = 0#64
                · rw [ite_eq_left hek0] at hprobe_eq; dsimp only [idx0] at hprobe_eq
                  rw [← hprobe_eq] at hres; clear ih hm1
                  sym => fsteps_nogrp; ftactic =>
                    apply wp_call_of_spec; apply hInc; dsimp only [vals, Arg.val]
                    refine lkIncSpec_mono hres fun _ m3 ⟨R1, hm3, hcont⟩ => ?_
                    have hsp3 : (ent.atPtr (es + idx * 24#64) ⋆
                        (lkRepEntriesMem es (slots.take idx.toNat) ⋆
                         lkRepEntriesMem (es + BitVec.ofNat 64 ((idx.toNat + 1) * 24))
                           (slots.drop (idx.toNat + 1)) ⋆ cell64 (c + 384#64) es ⋆
                         cell64 (c + 392#64) mask ⋆ cell64 (c + 400#64) len ⋆ R1)) m3 := by
                      have ht := hm3
                      rw [lkRepEntriesMem_split_at es slots idx.toNat hidx_lt, ← hmul] at ht
                      fperm ht
                    unfold LkRepEntryVal.atPtr at hsp3; clear hm3 hsp
                    sym => fsteps; tactic =>
                      rename_i hm4
                      rw [list_set_take_drop_i _ _ _ hidx_lt, lkRepEntriesMem_append_i,
                        List.length_take_of_le (by omega), lkRepEntriesMem, BitVec.add_assoc,
                        entry_step24_i, ← hmul]
                      unfold LkRepEntryVal.atPtr; dsimp only; fperm hm4
                · rw [ite_eq_right hek0] at hprobe_eq
                  by_cases hmatch : ent.key = key ∧ ent.offset = off
                  · rw [ite_eq_left hmatch] at hprobe_eq; dsimp only [idx0] at hprobe_eq
                    rw [← hprobe_eq] at hres; dsimp only at hres; rcases hmatch with ⟨hekeq, heoeq⟩
                    clear ih hm1; sym => fsteps_nogrp; ftactic =>
                      refine wp_join_state0 (α := Unit) (fun _ _ => False)
                        (fun _ _ _ hf => False.elim hf) fun _ _ => ?_; sym => fsteps
                  · rw [ite_eq_right hmatch] at hprobe_eq
                    have hstep1 : (step + 1#64).toNat = step.toNat + 1 := by
                      rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl,
                        Nat.mod_eq_of_lt (by omega)]
                    have hnidx : ((idx + 1#64) &&& mask).toNat =
                        (idx.toNat + 1) &&& mask.toNat := by
                      rw [BitVec.toNat_and, BitVec.toNat_add,
                        show (1#64 : BitVec 64).toNat = 1 from rfl, Nat.mod_eq_of_lt (by omega)]
                    have hnidx_lt : ((idx + 1#64) &&& mask).toNat < slots.length := by
                      rw [hnidx]; have := @Nat.and_le_right (idx.toNat + 1) mask.toNat; omega
                    have hih_next := ih ((idx + 1#64) &&& mask, step + 1#64) m1
                      (by dsimp only; rw [hstep1]; omega)
                      ⟨hnidx_lt, by rw [hstep1]; omega, by rw [hstep1, hnidx]; exact hprobe_eq⟩
                      (by rw [sep_emp])
                    clear ih hm1
                    by_cases hkeq : ent.key = key
                    · have hone : ent.offset ≠ off := fun ho => hmatch ⟨hkeq, ho⟩; sym => fsteps
                    · sym => fsteps
              · have hult : step.ult (mask + 1#64) = false := by
                  unfold BitVec.ult; rw [hcapBv]; simp [hlt]
                rw [show slots.length - step.toNat = 0 by omega] at hprobe_eq
                conv at hprobe_eq => lhs; unfold lkRepProbeInsert
                dsimp only [idx0] at hprobe_eq; rw [← hprobe_eq] at hres
                dsimp only at hres; clear ih; sym => fsteps)
        fun J hJ => ?_
      by_cases hneed : (mask0 + 1#64).ult ((len0 + 1#64) * 2#64) = true
      · rw [ite_eq_left hneed] at hbr0
        have hneed_nat : (mask0 + 1).toNat < ((len0 + 1) * 2).toNat := by
          unfold BitVec.ult at hneed; simpa using hneed
        sym => fsteps_nogrp; ftactic =>
          apply wp_call_of_spec; apply hGrow; dsimp only [vals, Arg.val]
          refine lkRepCacheGrowRcSpec_mono hbr0 fun (gr, ()) m1 hg1 => ?_
          by_cases hgr0 : gr = 0#64
          · rw [ite_eq_left hgr0] at hg1; subst hgr0; sym => fsteps
          · rw [ite_eq_right hgr0] at hg1; have hJ1 := hJ () m1 hg1
            sym => fsteps; tactic => exact hJ1
      · have hneedf := Bool.eq_false_iff.mpr hneed
        have hneed_nat : ¬((mask0 + 1).toNat < ((len0 + 1) * 2).toNat) := by
          unfold BitVec.ult at hneedf; simpa using hneedf
        rw [ite_eq_right hneed] at hbr0; have hJ0 := hJ () m hbr0
        sym => fsteps; tactic => exact hJ0

end

/-! ### Exact-RC `LkRepCacheBuf` Wrappers over `LkTwoZoneExtInv` + `LkAlgRcState` -/

private theorem lkRepProbeInsert_some_none_i {slots : List LkRepEntryVal} {mask : Nat}
    {key : BitVec 64} {off : BitVec 32} {idx fuel rIdx : Nat}
    (h : lkRepProbeInsert slots mask key off idx fuel = some (rIdx, none)) :
    ∃ (hlt : rIdx < slots.length), slots[rIdx].key = 0#64 := by
  induction fuel generalizing idx with
  | zero => simp [lkRepProbeInsert] at h
  | succ f ih =>
    unfold lkRepProbeInsert at h
    cases hg : slots[idx]? with
    | none => rw [hg] at h; cases h
    | some ent =>
      rw [hg] at h; dsimp only at h
      have hlt : idx < slots.length :=
        match Nat.lt_or_ge idx slots.length with
        | Or.inl h => h | Or.inr h => by rw [List.getElem?_eq_none h] at hg; cases hg
      have hget : slots[idx] = ent := by rw [List.getElem?_eq_getElem hlt] at hg; injection hg
      by_cases h0 : ent.key = 0#64
      · rw [ite_eq_left h0] at h; injection h with h1; injection h1 with h2 _
        subst h2; exact ⟨hlt, hget ▸ h0⟩
      · rw [ite_eq_right h0] at h
        by_cases hm : ent.key = key ∧ ent.offset = off
        · rw [ite_eq_left hm] at h; cases h
        · rw [ite_eq_right hm] at h; exact ih h

public section

@[expose] def lkRepCacheWfOn {craw : BitVec 64} (cb : LkRepCacheBuf craw) (ext : AllocMap)
    (H : LkHeapMap) (f : Nat → LkExpr → LkExpr) : Prop :=
  cb.Wf ext (fun e p => LiveExprIn H p e) f

theorem lkRepCacheWfOn_mono_pin {craw : BitVec 64} {cb : LkRepCacheBuf craw}
    {ext : AllocMap} {H0 H H' : LkHeapMap} {R : BitVec 64 → Nat} {f : Nat → LkExpr → LkExpr}
    (hwfH : LkHeapWf H) (hPin : LkHeapPin H0 H) (hPin' : LkHeapPin H0 H')
    (hle : LkHeapLeOn (HeapReach H (rcSupp (fun q => R q + lkRepSlotRc cb.slots q))) H H')
    (hKeys0 : ∀ ent ∈ cb.slots, ent.key ≠ 0#64 → ∃ e, LiveExprIn H0 ent.key e)
    (hwf : lkRepCacheWfOn cb ext H f) : lkRepCacheWfOn cb ext H' f := by
  have hrcGe : ∀ (xs : List LkRepEntryVal) (ent : LkRepEntryVal),
      ent ∈ xs → ent.key ≠ 0#64 → 0 < lkRepSlotRc xs ent.val := fun xs ent => by
    induction xs with
    | nil => intro h; cases h
    | cons x xs ih =>
      intro hmem hk; simp only [List.mem_cons] at hmem; unfold lkRepSlotRc
      rcases hmem with rfl | htl
      · rw [ite_eq_right hk]; unfold rcUnit; rw [ite_eq_left rfl]; omega
      · have := ih htl hk; omega
  rcases hwf with ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩
  refine ⟨h1, h2, h3, h4, h5, h6, h7, fun ent hmem hk => ?_⟩
  obtain ⟨e, heK, heV⟩ := h8 ent hmem hk
  obtain ⟨e0, heK0⟩ := hKeys0 ent hmem hk
  have heq : e = e0 := liveExprIn_func hwfH heK (liveExprIn_mono hPin.1 heK0)
  have hV' : HeapReach H (rcSupp (fun q => R q + lkRepSlotRc cb.slots q)) ent.val :=
    TwoZoneReach.root (by unfold rcSupp; dsimp only; have := hrcGe cb.slots ent hmem hk; omega)
  exact ⟨e, heq ▸ liveExprIn_mono hPin'.1 heK0,
    liveExprIn_mono_on hle (heapClosed_reach H _) hV' heV⟩

theorem lkRepCacheBuf_rc_init {craw : BitVec 64} {f : Nat → LkExpr → LkExpr}
    {H : LkHeapMap} {ext : AllocMap} {F : Mem 64 → Prop} {m : Mem 64} {Q : Post []} {X : XPost}
    (hcraw0 : craw ≠ 0#64) (hm : (region craw 408 ⋆ F) m)
    (hQ : ∀ cb0 : LkRepCacheBuf craw, cb0.es = craw →
      (∀ q, lkRepSlotRc cb0.slots q = 0) →
      (∀ ent ∈ cb0.slots, ent.key = 0#64) →
      lkRepCacheWfOn cb0 ext H f → ∀ m', (cb0.mem ⋆ F) m' → Q () m') :
    lkRepCacheInitSpec (craw, ()) m Q X := by
  dsimp only [lkRepCacheInitSpec]; refine ⟨F, hm, fun m' hm' => ?_⟩
  let cb0 : LkRepCacheBuf craw := ⟨craw, 15#64, 0#64, List.replicate 16 ⟨0#64, 0#32, 0#32, 1#64⟩, 0⟩
  have hmem : (cb0.mem ⋆ F) m' := by
    unfold LkRepCacheBuf.mem; unfold lkRepCacheInlineMem at hm'
    rcases sep_pure_l.mp hm' with ⟨_, hm''⟩; dsimp only [cb0]; rw [ite_eq_left rfl]; fperm hm''
  exact hQ cb0 rfl (lkRepSlotRc_replicate_zero 16)
    (fun ent he => by rw [List.mem_replicate] at he; rw [he.2])
    ⟨by dsimp only [cb0]; decide, ⟨4, by dsimp only [cb0]; decide⟩,
      by dsimp only [cb0]; decide, by dsimp only [cb0]; decide, hcraw0, fun _ => rfl,
      fun h => absurd rfl h,
      fun ent he hk => by rw [List.mem_replicate] at he; rw [he.2] at hk; exact absurd rfl hk⟩
    m' hmem

theorem lkRepCacheBuf_rc_lookup {craw key : BitVec 64} {off : BitVec 32}
    {H : LkHeapMap} {ext : AllocMap} {cb : LkRepCacheBuf craw} {e : LkExpr}
    {f : Nat → LkExpr → LkExpr} {F : Mem 64 → Prop} {m : Mem 64} {Q : Post [i64]} {X : XPost}
    (hwfH : LkHeapWf H) (hcb : lkRepCacheWfOn cb ext H f) (he : LiveExprIn H key e)
    (hm : (cb.mem ⋆ F) m)
    (hQ : ∀ r, (r = 0#64 ∨ (r ≠ 0#64 ∧ LiveExprIn H r (f off.toNat e))) → Q (r, ()) m) :
    lkRepCacheLookupSpec (craw, key, off, ()) m Q X := by
  have hk0 : key ≠ 0#64 := (UnivTcCicRuntimeWpBase.liveExprIn_heap_some he).1
  dsimp only [lkRepCacheLookupSpec]; rw [ite_eq_right hk0]
  have hmem : ∃ R, (cell64 (craw + 384#64) cb.es ⋆ cell64 (craw + 392#64) cb.mask ⋆
      cell64 (craw + 400#64) cb.len ⋆ lkRepEntriesMem cb.es cb.slots ⋆ R) m := by
    unfold LkRepCacheBuf.mem at hm; by_cases hc : cb.es = craw
    · rw [ite_eq_left hc] at hm
      have h1 : lkRepEntriesMem craw cb.slots = lkRepEntriesMem cb.es cb.slots :=
        congrArg (fun x => lkRepEntriesMem x cb.slots) hc.symm
      rw [h1] at hm; exact ⟨F, by fperm hm⟩
    · rw [ite_eq_right hc] at hm; exact ⟨_, by fperm hm⟩
  obtain ⟨R, hR⟩ := hmem
  refine ⟨cb.es, cb.mask, cb.len, cb.slots, R, hcb.1, by have := hcb.2.2.2.1; omega, hR, ?_⟩
  have hprobe : ∀ (idx fuel : Nat),
      let r := lkRepProbeLookup cb.slots cb.mask.toNat key off idx fuel
      r = 0#64 ∨ (r ≠ 0#64 ∧ LiveExprIn H r (f off.toNat e)) := by
    intro idx fuel; induction fuel generalizing idx with
    | zero => exact Or.inl rfl
    | succ fl ih =>
      dsimp only [lkRepProbeLookup]
      cases hg : cb.slots[idx]? with
      | none => exact Or.inl rfl
      | some ent =>
        dsimp only; by_cases h0 : ent.key = 0#64
        · rw [ite_eq_left h0]; exact Or.inl rfl
        · rw [ite_eq_right h0]; by_cases hm : ent.key = key ∧ ent.offset = off
          · rw [ite_eq_left hm]
            have hmemE : ent ∈ cb.slots := List.mem_of_getElem? hg
            obtain ⟨e', heK, heV⟩ := hcb.2.2.2.2.2.2.2 ent hmemE h0
            rw [hm.1] at heK; have heq := liveExprIn_func hwfH heK he; subst heq
            rw [hm.2] at heV
            exact Or.inr ⟨(UnivTcCicRuntimeWpBase.liveExprIn_heap_some heV).1, heV⟩
          · rw [ite_eq_right hm]; exact ih _
  exact hQ _ (hprobe _ _)

theorem lkRepCacheBuf_rc_destroy {M : Nat} {rt craw : BitVec 64}
    {H0 H : LkHeapMap} {R_pin0 R : BitVec 64 → Nat} {ext : AllocMap} {cb : LkRepCacheBuf craw}
    {f : Nat → LkExpr → LkExpr} {F : Mem 64 → Prop} {m : Mem 64} {Q : Post []} {X : XPost}
    (hFr : LkExtFramed (if cb.es = craw then ext else ext.erase cb.es)
      (region craw 408 ⋆ F))
    (hPinBase : LkPinBase H0 R_pin0) (hPin : LkHeapPin H0 H) (hRge : ∀ q, R_pin0 q ≤ R q)
    (hSt : LkAlgRcState M H (fun q => R q + lkRepSlotRc cb.slots q))
    (hcb : lkRepCacheWfOn cb ext H f)
    (hm : (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ cb.mem ⋆ F) m)
    (hQ : ∀ H' m', LkHeapPin H0 H' → LkHeapLeOn (HeapReach H (rcSupp R)) H H' →
      LkAlgRcState M H' R →
      (LkTwoZoneExtInv rt H' LkPersistMap.empty (if cb.es = craw then ext else ext.erase cb.es) ⋆
        region craw 408 ⋆ F) m' → Q () m') :
    lkRepCacheDestroyExtSpec (rt, craw, ()) m Q X := by
  let Fc := cell64 (craw + 384#64) cb.es ⋆ cell64 (craw + 392#64) cb.mask ⋆
    cell64 (craw + 400#64) cb.len
  let Rrest : Mem 64 → Prop :=
    if cb.es = craw then F
    else region craw 384 ⋆
      region (cb.es + BitVec.ofNat 64 (cb.slots.length * 24))
        (cb.spilledCap - cb.slots.length * 24) ⋆ F
  have hcbSp : ∀ {H1 : LkHeapMap} {m1}, (LkTwoZoneExtInv rt H1 LkPersistMap.empty ext ⋆
      cb.mem ⋆ F) m1 → (lkRepEntriesMem cb.es cb.slots ⋆ Fc ⋆
      (LkTwoZoneExtInv rt H1 LkPersistMap.empty ext ⋆ Rrest)) m1 := fun {H1 m1} hm1 => by
    unfold LkRepCacheBuf.mem at hm1; dsimp only [Fc, Rrest]
    by_cases hc : cb.es = craw
    · rw [ite_eq_left hc] at hm1 ⊢
      have h1 : lkRepEntriesMem craw cb.slots = lkRepEntriesMem cb.es cb.slots :=
        congrArg (fun x => lkRepEntriesMem x cb.slots) hc.symm
      rw [h1] at hm1; fperm hm1
    · rw [ite_eq_right hc] at hm1 ⊢; fperm hm1
  have hFrLoop : ∀ (xs : List LkRepEntryVal), xs.length = cb.slots.length →
      LkExtFramed ext (lkRepEntriesMem cb.es xs ⋆ Fc ⋆ Rrest) := fun xs hlen => by
    by_cases hc : cb.es = craw
    · rw [ite_eq_left hc] at hFr; dsimp only [Rrest]; rw [ite_eq_left hc]
      intro p c hp m1 hm1
      have h16 := hcb.2.2.2.2.2.1 hc
      have hreg := lkRepEntriesMem_to_reg_i (p := cb.es) (xs := xs) (by omega)
        (by fperm hm1 : (lkRepEntriesMem cb.es xs ⋆ (Fc ⋆ F)) m1)
      rw [hc, hlen, h16] at hreg
      exact hFr p c hp m1 (craw_reg408_i (by dsimp only [Fc] at hreg; fperm hreg))
    · rw [ite_eq_right hc] at hFr; dsimp only [Rrest]; rw [ite_eq_right hc]
      obtain ⟨hspLe, hspLt, hspExt⟩ := hcb.2.2.2.2.2.2.1 hc
      have hExtEq : ext = (ext.erase cb.es).insert cb.es cb.spilledCap := by
        funext q; by_cases hq : q = cb.es
        · subst hq; simp [AllocMap.insert, hspExt]
        · simp [AllocMap.insert, AllocMap.erase, hq]
      rw [hExtEq]; intro p c hp m1 hm1
      by_cases hpe : p = cb.es
      · subst hpe
        have hr1 := lkRepEntriesMem_to_reg_i (p := cb.es) (xs := xs)
          (by have := hcb.2.2.2.1; omega) (by fperm hm1 : (lkRepEntriesMem cb.es xs ⋆ _) m1)
        rw [hlen] at hr1
        have hr2 : (region cb.es cb.spilledCap ⋆ (region craw 384 ⋆ Fc ⋆ F)) m1 := by
          rw [region_split_at (p := cb.es) (a := cb.slots.length * 24) (b := cb.spilledCap)
            hspLe (by omega)]; fperm hr1
        exact sep_mem_of_left hr2 (fun _ => region_mem_base (by have := hcb.2.2.1; omega))
      · rw [AllocMap.insert_ne _ hpe] at hp
        have hr408 := craw_reg408_i (P := F ⋆ lkRepEntriesMem cb.es xs ⋆
          region (cb.es + BitVec.ofNat 64 (cb.slots.length * 24))
            (cb.spilledCap - cb.slots.length * 24)) (by dsimp only [Fc] at hm1; fperm hm1)
        exact sep_mem_of_left (by fperm hr408 : ((region craw 408 ⋆ F) ⋆ _) m1) (hFr p c hp)
  dsimp only [lkRepCacheDestroyExtSpec]
  refine ⟨cb.es, cb.mask, cb.len, LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ Rrest, ?_⟩
  rw [ite_eq_right hcb.2.2.2.2.1]
  refine ⟨cb.slots, hcb.1, by have := hcb.2.2.2.1; omega, hcbSp hm, ?_⟩
  have hfpR : LiveFootprint H (HeapReach H (rcSupp R)) := liveFootprint_reach hSt.2.1 fun q hq =>
    hSt.2.2.2.2.2.2.2 q (by unfold rcSupp at hq ⊢; dsimp only at hq ⊢; omega)
  have hloop : ∀ (pref rest : List LkRepEntryVal) (Hk : LkHeapMap) (mk : Mem 64),
      pref.length + rest.length = cb.slots.length →
      LkHeapPin H0 Hk → LkHeapLeOn (HeapReach H (rcSupp R)) H Hk →
      LkAlgRcState M Hk (fun q => R q + lkRepSlotRc rest q) →
      (lkRepEntriesMem cb.es (pref ++ rest) ⋆ Fc ⋆
        (LkTwoZoneExtInv rt Hk LkPersistMap.empty ext ⋆ Rrest)) mk →
      lkRepDestroySlotsExtSpec rt cb.es Fc pref rest mk fun m1 =>
        if cb.es = craw then ∃ R1 : Mem 64 → Prop, (Fc ⋆ R1) m1 ∧ ∀ m',
          (cell64 (craw + 384#64) craw ⋆ cell64 (craw + 392#64) 15#64 ⋆
           cell64 (craw + 400#64) 0#64 ⋆ R1) m' → Q () m'
        else c0MheapFreeSpec (rt, cb.es, ()) m1 (fun _ m2 => ∃ R2 : Mem 64 → Prop, (Fc ⋆ R2) m2 ∧
          ∀ m', (cell64 (craw + 384#64) craw ⋆ cell64 (craw + 392#64) 15#64 ⋆
            cell64 (craw + 400#64) 0#64 ⋆ R2) m' → Q () m') (fun _ _ _ _ => False) := by
    intro pref rest; induction rest generalizing pref with
    | nil =>
      intro Hk mk hlen hPink hlek hStk hmk
      have hR0 : (fun q => R q + lkRepSlotRc [] q) = R := by funext q; simp [lkRepSlotRc]
      rw [hR0] at hStk; rw [List.append_nil] at hmk
      unfold lkRepDestroySlotsExtSpec; dsimp only; by_cases hc : cb.es = craw
      · rw [ite_eq_left hc]
        have h16 := hcb.2.2.2.2.2.1 hc; dsimp only [Rrest] at hmk; rw [ite_eq_left hc] at hmk
        have hreg := lkRepEntriesMem_to_reg_i (p := cb.es) (xs := pref) (by omega)
          (by fperm hmk : (lkRepEntriesMem cb.es pref ⋆ _) mk)
        rw [hc, show pref.length = 16 by simp at hlen; omega] at hreg
        refine ⟨LkTwoZoneExtInv rt Hk LkPersistMap.empty ext ⋆ region craw 384 ⋆ F,
          by fperm hreg, fun m' hm' => ?_⟩
        exact hQ Hk m' hPink hlek hStk
          (by rw [ite_eq_left hc]; have := craw_reg408_i (by fperm hm'); fperm this)
      · rw [ite_eq_right hc]; obtain ⟨hspLe, hspLt, hspExt⟩ := hcb.2.2.2.2.2.2.1 hc
        dsimp only [Rrest] at hmk; rw [ite_eq_right hc] at hmk
        have hreg := lkRepEntriesMem_to_reg_i (p := cb.es) (xs := pref)
          (by have := hcb.2.2.2.1; simp at hlen; omega)
          (by fperm hmk : (lkRepEntriesMem cb.es pref ⋆ _) mk)
        rw [show pref.length = cb.slots.length by simp at hlen; omega] at hreg
        have hregSp : (LkTwoZoneExtInv rt Hk LkPersistMap.empty ext ⋆ region cb.es cb.spilledCap ⋆
            (Fc ⋆ region craw 384 ⋆ F)) mk := by
          rw [region_split_at (p := cb.es) (a := cb.slots.length * 24) (b := cb.spilledCap)
            hspLe (by omega)]; fperm hreg
        have hFrF : LkExtFramed (ext.erase cb.es) (Fc ⋆ region craw 384 ⋆ F) := by
          rw [ite_eq_right hc] at hFr; intro p c hp m1 hm1
          exact hFr p c hp m1 (craw_reg408_i (by dsimp only [Fc] at hm1; fperm hm1))
        refine lkTwoZoneExt_free_buf hcb.2.2.2.2.1 (by have := hcb.2.2.1; omega) hspExt hFrF
          hregSp fun m2 hm2 => ⟨LkTwoZoneExtInv rt Hk LkPersistMap.empty (ext.erase cb.es) ⋆
            region craw 384 ⋆ F, by fperm hm2, fun m' hm' =>
            hQ Hk m' hPink hlek hStk
              (by rw [ite_eq_right hc]; have := craw_reg408_i (by fperm hm'); fperm this)⟩
    | cons ent rest ih =>
      intro Hk mk hlen hPink hlek hStk hmk; unfold lkRepDestroySlotsExtSpec
      by_cases hk0 : ent.key = 0#64
      · rw [ite_eq_left hk0]
        have hEqRc : (fun q => R q + lkRepSlotRc (ent :: rest) q) =
            (fun q => R q + lkRepSlotRc rest q) := by
          funext q; simp [lkRepSlotRc, hk0]
        rw [hEqRc] at hStk
        exact ih (pref ++ [ent]) Hk mk (by simp at hlen ⊢; omega) hPink hlek hStk
          (by simpa [List.append_assoc] using hmk)
      · rw [ite_eq_right hk0]
        have hEqRc : (fun q => R q + lkRepSlotRc (ent :: rest) q) =
            rcAdd1 (fun q => R q + lkRepSlotRc rest q) ent.val := by
          funext q; simp only [lkRepSlotRc, ite_eq_right hk0, rcAdd1, rcUnit]; omega
        refine lkAlgRc_dec_pin (hFrLoop (pref ++ ent :: rest) (by simp at hlen ⊢; omega))
          hPinBase hPink (fun q => Nat.le_trans (hRge q) (Nat.le_add_right _ _))
          (hEqRc ▸ hStk) (by fperm hmk) fun _ H1 m1 hPin1 hle1 hSt1 hm1 => ?_
        have hle1' : LkHeapLeOn (HeapReach H (rcSupp R)) Hk H1 :=
          hle1.anti fun q hq => heapReach_mono_root
            (fun _ h => by unfold rcSupp at h ⊢; dsimp only at h ⊢; omega) q
            (heapReach_of_heapLeOn hfpR hlek (fun _ h => TwoZoneReach.root h) q hq)
        exact ⟨LkTwoZoneExtInv rt H1 LkPersistMap.empty ext ⋆ Rrest, by fperm hm1, fun m2 hm2 =>
          ih (pref ++ [⟨0#64, ent.offset, ent.pad, 1#64⟩]) H1 m2 (by simp at hlen ⊢; omega)
            hPin1 (hlek.trans hle1') hSt1 (by simpa [List.append_assoc] using hm2)⟩
  exact hloop [] cb.slots H m (by simp) hPin (LkHeapLeOn.refl _ H) hSt (by simpa using hcbSp hm)

theorem lkRepCacheBuf_rc_insert {M : Nat} {rt craw key val : BitVec 64} {off : BitVec 32}
    {H : LkHeapMap} {R : BitVec 64 → Nat} {ext : AllocMap} {cb : LkRepCacheBuf craw}
    {e : LkExpr} {f : Nat → LkExpr → LkExpr} {F : Mem 64 → Prop} {m : Mem 64}
    {Q : Post [i64]} {X : XPost}
    (hcExt : ext craw ≠ none)
    (hFrSpill : cb.es ≠ craw → LkExtFramed (ext.erase cb.es)
      (region craw 384 ⋆ cell64 (craw + 384#64) cb.es ⋆ cell64 (craw + 392#64) cb.mask ⋆
       cell64 (craw + 400#64) cb.len ⋆ F))
    (hSt : LkAlgRcState M H (fun q => R q + lkRepSlotRc cb.slots q))
    (hcb : lkRepCacheWfOn cb ext H f)
    (he : LiveExprIn H key e) (hv : LiveExprIn H val (f off.toNat e))
    (hm : (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ cb.mem ⋆ F) m)
    (hQ : ∀ r H' ext' (cb' : LkRepCacheBuf craw) m',
      LkHeapPin H H' →
      ((cb'.es = cb.es ∧ ext' = ext) ∨
        (cb'.es ≠ craw ∧ ext cb'.es = none ∧
         ext' = (if cb.es = craw then ext else ext.erase cb.es).insert cb'.es cb'.spilledCap)) →
      lkRepCacheWfOn cb' ext' H' f →
      (∀ ent ∈ cb'.slots, ent.key ≠ 0#64 →
        (∃ e' ∈ cb.slots, e'.key = ent.key) ∨ ent.key = key) →
      LkAlgRcState M H' (fun q => R q + lkRepSlotRc cb'.slots q) →
      (LkTwoZoneExtInv rt H' LkPersistMap.empty ext' ⋆ cb'.mem ⋆ F) m' → Q (r, ()) m') :
    lkRepCacheInsertRcSpec (rt, craw, key, off, val, ()) m Q X := by
  have hk0 : key ≠ 0#64 := (UnivTcCicRuntimeWpBase.liveExprIn_heap_some he).1
  dsimp only [lkRepCacheInsertRcSpec]; rw [ite_eq_right hk0]
  have hAfter : ∀ (ext1 : AllocMap) (cb1 : LkRepCacheBuf craw) (m1 : Mem 64),
      ((cb1.es = cb.es ∧ ext1 = ext) ∨
        (cb1.es ≠ craw ∧ ext cb1.es = none ∧
         ext1 = (if cb.es = craw then ext else ext.erase cb.es).insert cb1.es cb1.spilledCap)) →
      lkRepCacheWfOn cb1 ext1 H f →
      (∀ ent ∈ cb1.slots, ent.key ≠ 0#64 → ∃ e' ∈ cb.slots, e'.key = ent.key) →
      (∀ q, lkRepSlotRc cb1.slots q = lkRepSlotRc cb.slots q) →
      (LkTwoZoneExtInv rt H LkPersistMap.empty ext1 ⋆ cb1.mem ⋆ F) m1 →
      lkRepInsertAfterGrowRcSpec rt craw key off val m1 Q :=
    fun ext1 cb1 m1 hExt1 hcb1 hKsub hRc1 hm1 => by
    let R1 : Mem 64 → Prop :=
      if cb1.es = craw then F
      else region craw 384 ⋆
        region (cb1.es + BitVec.ofNat 64 (cb1.slots.length * 24))
          (cb1.spilledCap - cb1.slots.length * 24) ⋆ F
    have hsp1 : ∀ {H' : LkHeapMap} {slots' : List LkRepEntryVal} {len' : BitVec 64} {m'},
        slots'.length = cb1.slots.length →
        ((LkTwoZoneExtInv rt H' LkPersistMap.empty ext1 ⋆
          ({ cb1 with slots := slots', len := len' } : LkRepCacheBuf craw).mem ⋆ F) m' ↔
         (cell64 (craw + 384#64) cb1.es ⋆ cell64 (craw + 392#64) cb1.mask ⋆
          cell64 (craw + 400#64) len' ⋆ lkRepEntriesMem cb1.es slots' ⋆
          (LkTwoZoneExtInv rt H' LkPersistMap.empty ext1 ⋆ R1)) m') :=
      fun {H' slots' len' m'} hsl => by
      unfold LkRepCacheBuf.mem; dsimp only [R1]; by_cases hc : cb1.es = craw
      · rw [ite_eq_left hc, ite_eq_left hc, hc]; exact ⟨fun h => by fperm h, fun h => by fperm h⟩
      · rw [ite_eq_right hc, ite_eq_right hc, hsl]; exact ⟨fun h => by fperm h, fun h => by fperm h⟩
    have hSt1 : LkAlgRcState M H (fun q => R q + lkRepSlotRc cb1.slots q) := by
      have hEq : (fun q => R q + lkRepSlotRc cb1.slots q) =
          (fun q => R q + lkRepSlotRc cb.slots q) := by funext q; rw [hRc1 q]
      exact hEq ▸ hSt
    refine ⟨cb1.es, cb1.mask, cb1.len, cb1.slots,
      LkTwoZoneExtInv rt H LkPersistMap.empty ext1 ⋆ R1,
      hcb1.1, by have := hcb1.2.2.2.1; omega, (hsp1 rfl).mp hm1, ?_⟩
    cases hp : lkRepProbeInsert cb1.slots cb1.mask.toNat key off
        ((lkRepHash key off &&& cb1.mask).toNat) cb1.slots.length with
    | none =>
      exact hQ 0#64 H ext1 cb1 m1 (lkHeapPin_refl H) hExt1 hcb1
        (fun ent hE hk => Or.inl (hKsub ent hE hk)) hSt1 hm1
    | some p =>
      rcases p with ⟨idx, mv⟩; cases mv with
      | some _ =>
        exact hQ 1#64 H ext1 cb1 m1 (lkHeapPin_refl H) hExt1 hcb1
          (fun ent hE hk => Or.inl (hKsub ent hE hk)) hSt1 hm1
      | none =>
        obtain ⟨hidxLt, hkey0⟩ := lkRepProbeInsert_some_none_i hp
        refine lkAlgRc_inc hSt1 (liveExprIn_liveObjAt hv) (by fperm hm1) fun m2 hle2 hSt2 hm2 => ?_
        refine ⟨LkTwoZoneExtInv rt _ LkPersistMap.empty ext1 ⋆ R1,
          (hsp1 rfl).mp (by fperm hm2), fun m3 hm3 => ?_⟩
        let cb2 : LkRepCacheBuf craw :=
          { cb1 with len := cb1.len + 1#64, slots := cb1.slots.set idx ⟨key, off, 0#32, val⟩ }
        have hRc2 : rcAdd1 (fun q => R q + lkRepSlotRc cb1.slots q) val =
            (fun q => R q + lkRepSlotRc cb2.slots q) := by
          funext q; dsimp only [cb2]; rw [lkRepSlotRc_set_zero hidxLt hkey0 q, ite_eq_right hk0]
          simp only [rcAdd1, rcUnit]; omega
        have hcb2 : lkRepCacheWfOn cb2 ext1 (H.incAtN val 1) f := by
          rcases hcb1 with ⟨a1, a2, a3, a4, a5, a6, a7, a8⟩
          refine ⟨by simpa [cb2] using a1, by simpa [cb2] using a2, by simpa [cb2] using a3,
            by simpa [cb2] using a4, a5, by simpa [cb2] using a6, by simpa [cb2] using a7,
            fun ent hE hk => (list_mem_set_i hE).elim (fun h0 =>
              let ⟨e', heK, heV⟩ := a8 ent h0 hk
              ⟨e', liveExprIn_mono hle2 heK, liveExprIn_mono hle2 heV⟩)
              fun he' => he' ▸ ⟨e, liveExprIn_mono hle2 he, liveExprIn_mono hle2 hv⟩⟩
        exact hQ 1#64 _ ext1 cb2 m3 (lkHeapPin_incAtN val (lkHeapPin_refl H)) hExt1 hcb2
          (fun ent hE hk => (list_mem_set_i hE).elim
            (fun h0 => Or.inl (hKsub ent h0 hk)) (fun he => Or.inr (he ▸ rfl)))
          (hRc2 ▸ hSt2) ((hsp1 (by simp)).mpr hm3)
  have hHdr0 : ∃ R0, (cell64 (craw + 392#64) cb.mask ⋆ cell64 (craw + 400#64) cb.len ⋆ R0) m := by
    unfold LkRepCacheBuf.mem at hm; by_cases hc : cb.es = craw
    · rw [ite_eq_left hc] at hm; exact ⟨_, by fperm hm⟩
    · rw [ite_eq_right hc] at hm; exact ⟨_, by fperm hm⟩
  obtain ⟨R0, hR0⟩ := hHdr0; refine ⟨cb.mask, cb.len, R0, hR0, ?_⟩
  by_cases hneed : (cb.mask + 1#64).ult ((cb.len + 1#64) * 2#64) = true
  · rw [ite_eq_left hneed]
    refine ⟨H, ext, cb, F, hcb.1, hcb.2.1, hcb.2.2.1, hcb.2.2.2.1, hcb.2.2.2.2.1, hcExt,
      hcb.2.2.2.2.2.1, fun hne => let ⟨a, b, c⟩ := hcb.2.2.2.2.2.2.1 hne; ⟨a, b, c, hFrSpill hne⟩,
      hm, fun gr ext1 cb1 m1 hgr0 hgr1 hm1 => ?_⟩
    dsimp only; by_cases hg0 : gr = 0#64
    · rw [ite_eq_left hg0]; obtain ⟨rfl, rfl⟩ := hgr0 hg0
      exact hQ 0#64 H ext1 cb1 m1 (lkHeapPin_refl H) (Or.inl ⟨rfl, rfl⟩) hcb
        (fun ent hE _ => Or.inl ⟨ent, hE, rfl⟩) hSt hm1
    · rw [ite_eq_right hg0]
      obtain ⟨_, hes1, hneC1, hExtNone1, hm1', hpow1, hlen1, hmax1, _, hspLe1, hspLt1, hExtEq1,
        hsub1, hrc1⟩ := hgr1 hg0
      have hcb1 : lkRepCacheWfOn cb1 ext1 H f :=
        ⟨hm1', hpow1, by have := hcb.2.2.1; omega, hmax1, hes1, fun h => absurd h hneC1,
          fun _ => ⟨hspLe1, hspLt1, by rw [hExtEq1, AllocMap.insert_self]⟩,
          fun ent hE hk => let ⟨e', he'M, hkE, hoE, hvE⟩ := hsub1 ent hE hk
            let ⟨e0, h1, h2⟩ := hcb.2.2.2.2.2.2.2 e' he'M (by rw [hkE]; exact hk)
            ⟨e0, hkE ▸ h1, hoE ▸ hvE ▸ h2⟩⟩
      exact hAfter ext1 cb1 m1 (Or.inr ⟨hneC1, hExtNone1, hExtEq1⟩) hcb1
        (fun ent hE hk => let ⟨e', hm', hk', _, _⟩ := hsub1 ent hE hk; ⟨e', hm', hk'⟩) hrc1 hm1
  · rw [ite_eq_right hneed]
    exact hAfter ext cb m (Or.inl ⟨rfl, rfl⟩) hcb (fun ent hE _ => ⟨ent, hE, rfl⟩) (fun _ => rfl) hm

end

/-! ## 3. `#assert_std3` Axiom Hygiene Guards (100% Direct Public Coverage) -/

#assert_std3 lkRepSlotRc
#assert_std3 lkExprUpdateAppExtSpec
#assert_std3 lkExprUpdateBinderExtSpec
#assert_std3 lkExprUpdateLetExtSpec
#assert_std3 lkExprUpdateMDataExtSpec
#assert_std3 lkExprUpdateProjExtSpec
#assert_std3 lk_expr_update_app_ext_wp
#assert_std3 lk_expr_update_lam_ext_wp
#assert_std3 lk_expr_update_forall_ext_wp
#assert_std3 lk_expr_update_let_ext_wp
#assert_std3 lk_expr_update_mdata_ext_wp
#assert_std3 lk_expr_update_proj_ext_wp
#assert_std3 lkAlgRc_expr_update_app
#assert_std3 lkAlgRc_expr_update_binder
#assert_std3 lkAlgRc_expr_update_let
#assert_std3 lkAlgRc_expr_update_mdata
#assert_std3 lkAlgRc_expr_update_proj
#assert_std3 lkRepDestroySlotsExtSpec
#assert_std3 lkRepCacheDestroyExtSpec
#assert_std3 lk_rep_cache_destroy_ext_wp
#assert_std3 lkRepCacheGrowRcSpec
#assert_std3 lkRepCacheGrowRcSpec_mono
#assert_std3 lk_rep_cache_grow_rc_wp
#assert_std3 lkRepInsertAfterGrowRcSpec
#assert_std3 lkRepCacheInsertRcSpec
#assert_std3 lk_rep_cache_insert_rc_wp
#assert_std3 lkRepCacheWfOn
#assert_std3 lkRepCacheWfOn_mono_pin
#assert_std3 lkRepCacheBuf_rc_init
#assert_std3 lkRepCacheBuf_rc_lookup
#assert_std3 lkRepCacheBuf_rc_destroy
#assert_std3 lkRepCacheBuf_rc_insert

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAlgExprWpCache
