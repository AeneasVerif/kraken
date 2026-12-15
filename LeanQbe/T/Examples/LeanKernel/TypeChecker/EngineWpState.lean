/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Logic.CanonicalEnv
public import LeanQbe.T.Native.Portable
public import LeanQbe.T.Std.Alloc.Spec.Slab
public import LeanQbe.T.Std.Alloc.Growable.Src.MultiHeap
public import LeanQbe.T.Std.Alloc.Growable.Spec.MultiHeap
public import LeanQbe.T.Examples.LeanKernel.Runtime.LeanObj
public import LeanQbe.T.Examples.LeanKernel.Runtime.MpzBridge
public import LeanQbe.T.Examples.LeanKernel.Runtime.Spec
public import LeanQbe.T.Examples.LeanKernel.Runtime.ProofsLeanObj2
public import LeanQbe.T.Examples.LeanKernel.Core.Name
public import LeanQbe.T.Examples.LeanKernel.Core.Level
public import LeanQbe.T.Examples.LeanKernel.Core.Expr
public import LeanQbe.T.Examples.LeanKernel.Core.ExprMap
public import LeanQbe.T.Examples.LeanKernel.Core.Spec
public import LeanQbe.T.Examples.LeanKernel.Core.ProofsData
public import LeanQbe.T.Examples.LeanKernel.Core.ProofsNameLevel
public import LeanQbe.T.Examples.LeanKernel.Core.ProofsNameLevelCtors
public import LeanQbe.T.Examples.LeanKernel.Core.ProofsExpr
public import LeanQbe.T.Examples.LeanKernel.Core.ProofsExprCtors
public import LeanQbe.T.Examples.LeanKernel.Core.ProofsReplaceUpdaters
public import LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgReplace
public import LeanQbe.T.Examples.LeanKernel.Env.Decl
public import LeanQbe.T.Examples.LeanKernel.Env.UpstreamEnv
public import LeanQbe.T.Examples.LeanKernel.Env.Environment
public import LeanQbe.T.Examples.LeanKernel.Env.WhnfLit
public import LeanQbe.T.Examples.LeanKernel.Env.WhnfCore
public import LeanQbe.T.Examples.LeanKernel.Env.Spec
public import LeanQbe.T.Examples.LeanKernel.Env.ProofsDecl
public import LeanQbe.T.Examples.LeanKernel.Env.ProofsDeclExtra
public import LeanQbe.T.Examples.LeanKernel.Env.ProofsDeclCtors
public import LeanQbe.T.Examples.LeanKernel.Env.ProofsUpstreamBase
public import LeanQbe.T.Examples.LeanKernel.Env.ProofsUpstream
public import LeanQbe.T.Examples.LeanKernel.Env.ProofsEnv
public import LeanQbe.T.Examples.LeanKernel.Env.CertSegs
public import LeanQbe.T.Examples.LeanKernel.Env.Cert
public import LeanQbe.T.Examples.LeanKernel.TypeChecker.LocalCtx
public import LeanQbe.T.Examples.LeanKernel.TypeChecker.LocalCtxProofs
public import LeanQbe.T.Examples.LeanKernel.TypeChecker.State
public import LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineProofs
public import LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineCert
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.Std.Index64
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalc.Std.Loop
import LeanQbe.T.Logic.FrameCalc.Std.Join
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.Bytes
import LeanQbe.T.Native.Std3Guard
meta import Lean
meta import LeanQbe.T.Native.Std3Guard
import Kraken.Separation

/-!
# Complete Acyclic FrameCalc WP Coverage & Closed `ModuleOk` for `TypeChecker/State`

Architecture-free (`0` ISA imports, `XPost := False`, `<= std3`, `0` `sorry`, `0` `maxHeartbeats`)
FrameCalc WP proofs for **100% of all remaining 26 functions** in `TypeChecker/State.lean` (total
`35/35` zero-`callInd` functions with `EngineProofs.lean`) plus `13` lower-layer helpers
(`Core/ExprMap`, `LocalCtx.lk_ngen_init_kernel_fresh`, `Env/WhnfLit`), closing a `333`-function
acyclic `ModuleOk` certificate (`lkTcStateFullCertMod_moduleOk`, `lkTcStateFullCertUnit`).
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpState

open Std.ExtHashMap LeanQbe.T LeanQbe.T.FC LeanQbe.T.FC.Index64 LeanQbe.T.Rep LeanQbe.T.Native
open LeanQbe.T.Std.Alloc.Spec LeanQbe.T.Std.Alloc.Spec.Slab
open LeanQbe.T.Std.Alloc.Growable.Src.MultiHeap LeanQbe.T.Std.Alloc.Growable.Spec.MultiHeap
open LeanQbe.T.Examples.LeanKernel.Runtime.LeanObj LeanQbe.T.Examples.LeanKernel.Runtime.MpzBridge
open LeanQbe.T.Examples.LeanKernel.Runtime.Spec LeanQbe.T.Examples.LeanKernel.Runtime.ProofsLeanObj2
open LeanQbe.T.Examples.LeanKernel.Core.Name LeanQbe.T.Examples.LeanKernel.Core.Level
open LeanQbe.T.Examples.LeanKernel.Core.Expr LeanQbe.T.Examples.LeanKernel.Core.ExprMap
open LeanQbe.T.Examples.LeanKernel.Core.Spec LeanQbe.T.Examples.LeanKernel.Core.ProofsData
open LeanQbe.T.Examples.LeanKernel.Core.ProofsNameLevel
open LeanQbe.T.Examples.LeanKernel.Core.ProofsNameLevelCtors
open LeanQbe.T.Examples.LeanKernel.Core.ProofsExpr
open LeanQbe.T.Examples.LeanKernel.Core.ProofsExprCtors
open LeanQbe.T.Examples.LeanKernel.Core.ProofsReplaceUpdaters
open LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgReplace
open LeanQbe.T.Examples.LeanKernel.Env.Decl LeanQbe.T.Examples.LeanKernel.Env.UpstreamEnv
open LeanQbe.T.Examples.LeanKernel.Env.Environment LeanQbe.T.Examples.LeanKernel.Env.WhnfLit
open LeanQbe.T.Examples.LeanKernel.Env.WhnfCore LeanQbe.T.Examples.LeanKernel.Env.Spec
open LeanQbe.T.Examples.LeanKernel.Env.ProofsDecl LeanQbe.T.Examples.LeanKernel.Env.ProofsDeclExtra
open LeanQbe.T.Examples.LeanKernel.Env.ProofsDeclCtors
open LeanQbe.T.Examples.LeanKernel.Env.ProofsUpstreamBase
open LeanQbe.T.Examples.LeanKernel.Env.ProofsUpstream LeanQbe.T.Examples.LeanKernel.Env.ProofsEnv
open LeanQbe.T.Examples.LeanKernel.Env.CertSegs LeanQbe.T.Examples.LeanKernel.Env.Cert
open LeanQbe.T.Examples.LeanKernel.TypeChecker.LocalCtx
open LeanQbe.T.Examples.LeanKernel.TypeChecker.LocalCtxProofs
open LeanQbe.T.Examples.LeanKernel.TypeChecker.State
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineProofs
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineCert
open scoped LeanQbe.T.FC

-- Architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "TypeChecker.EngineWpState leaked arch imports: {arch.toList}"

/-! ## 0. CPS Combinators, Arithmetic, Region, & Monotonicity Helpers -/

public section

/-- Exit-insensitive specification monotonicity (`XPost := False`). -/
abbrev SpecMono {as bs : List Ty} (S : Spec as bs) : Prop :=
  ∀ xs m Q1 Q2 X1 X2, S xs m Q1 X1 → (∀ r m', Q1 r m' → Q2 r m') → S xs m Q2 X2

/-- Flat CPS sequencing helper (zero rightward drift, `XPost := False`). -/
@[expose] def lkCps {as bs : List Ty} (S : Spec as bs) (xs : Tup Val as)
    (k : Post bs) (m : Mem 64) : Prop :=
  S xs m k (fun _ _ _ _ => False)

theorem lkCps_mono {as bs : List Ty} {S : Spec as bs} (hM : SpecMono S)
    {xs : Tup Val as} {m : Mem 64} {Q1 Q2 : Post bs}
    (h : lkCps S xs Q1 m) (himp : ∀ r m', Q1 r m' → Q2 r m') : lkCps S xs Q2 m :=
  hM xs m Q1 Q2 _ _ h himp

theorem wp_call_m {Γ : Env} {as bs rs : List Ty} {hint : InlineHint} {f : Sym}
    {S : Spec as bs} (hS : Γ.Has f S) (hM : SpecMono S)
    {args : Tup (Arg Val) as} {k : Tup Val bs → Expr Val Cont rs} {m : Mem 64}
    {Q : Post rs} {X : XPost} {Q' : Post bs}
    (hpre : lkCps S (vals args) Q' m)
    (hcont : ∀ r m', Q' r m' → wp Γ Q X (k r) m') :
    wp Γ Q X (.call f (hint := hint) args k) m :=
  ⟨_, _, hS _ _ _ _ (hM _ _ _ _ _ _ hpre hcont), fun _ _ hr => hr, fun _ _ _ _ hx => hx⟩

theorem bv_add_assoc_eq (o a b c : BitVec 64) (h : a + b = c) :
    o + a + b = o + c := by rw [BitVec.add_assoc, h]

theorem bv64_mul_eq (i : BitVec 64) (k : Nat) (hk : k < 2 ^ 64) (hi : i.toNat * k < 2 ^ 64) :
    i * BitVec.ofNat 64 k = BitVec.ofNat 64 (i.toNat * k) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_mul, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hk, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt hi]

theorem bv64_shl3_eq_mul8 (i : BitVec 64) (hi : i.toNat * 8 < 2 ^ 64) :
    i <<< (3 : BitVec 64) = BitVec.ofNat 64 (i.toNat * 8) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.shiftLeft_eq', BitVec.toNat_shiftLeft, show (3 : BitVec 64).toNat = 3 from rfl,
    Nat.shiftLeft_eq, show (2 : Nat) ^ 3 = 8 from rfl, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hi]

theorem bv64_add_sub1 (a b c d : BitVec 64) (h : b + c - 1#64 = d) :
    a + b + c - 1#64 = a + d := by
  rw [← h]; simp [BitVec.sub_eq_add_neg, BitVec.add_assoc]

theorem bv64_add_off0 (p : BitVec 64) :
    p + 8#64 + ((0 : BitVec 32).setWidth 64 <<< 3) = p + 8#64 := by
  change p + 8#64 + 0#64 = p + 8#64; rw [BitVec.add_zero]

theorem bv64_add_off1 (p : BitVec 64) :
    p + 8#64 + ((1 : BitVec 32).setWidth 64 <<< 3) = p + 16#64 := by
  rw [BitVec.add_assoc]; rfl

theorem region_split_r {p : BitVec 64} {n1 n2 n : Nat}
    (hsum : n1 + n2 = n) (hle : n ≤ 2 ^ 64) {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (region p n ⋆ R) m) :
    (region p n1 ⋆ (region (p + BitVec.ofNat 64 n1) n2 ⋆ R)) m := by
  rw [(region_merge_eq (a := p) hsum hle).symm] at hm; fperm hm

theorem region_to_cell64 {p : BitVec 64} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (region p 8 ⋆ R) m) : ∃ w : BitVec 64, (cell64 p w ⋆ R) m :=
  sep_ex_l.mp (sep_mono (fun _ hx => region_to_cell_bits (b := 8) hx) hm)

theorem region_step64 {p p' : BitVec 64} (n2 : Nat) {n : Nat}
    (hsum : 8 + n2 = n) (hle : n ≤ 2 ^ 64) (hp : p + 8#64 = p')
    {R : Mem 64 → Prop} {m : Mem 64} (hm : (region p n ⋆ R) m) :
    ∃ w : BitVec 64, (region p' n2 ⋆ (cell64 p w ⋆ R)) m := by
  obtain ⟨w, hw⟩ := region_to_cell64 (region_split_r hsum hle hm)
  rw [hp] at hw; exact ⟨w, by fperm hw⟩

theorem region_step_byte {p p' : BitVec 64} (n2 : Nat) {n : Nat}
    (hsum : 1 + n2 = n) (hle : n ≤ 2 ^ 64) (hp : p + 1#64 = p')
    {R : Mem 64 → Prop} {m : Mem 64} (hm : (region p n ⋆ R) m) :
    ∃ b : BitVec 8, (region p' n2 ⋆ (cell (t := i8) p b ⋆ R)) m := by
  obtain ⟨b, hb⟩ := sep_ex_l.mp (sep_mono (fun _ hx => region_to_cell_bits (b := 1) hx)
    (region_split_r hsum hle hm))
  rw [hp] at hb; exact ⟨b, by fperm hb⟩

theorem region16_to_cells64 {p : BitVec 64} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (region p 16 ⋆ R) m) :
    ∃ w0 w1 : BitVec 64, (cell64 p w0 ⋆ cell64 (p + 8#64) w1 ⋆ R) m := by
  obtain ⟨w0, h1⟩ := region_step64 8 (by decide) (by decide) rfl hm
  obtain ⟨w1, h2⟩ := region_to_cell64 h1
  exact ⟨w0, w1, by fperm h2⟩

theorem region24_to_cells64 {p : BitVec 64} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (region p 24 ⋆ R) m) :
    ∃ w0 w1 w2 : BitVec 64,
      (cell64 p w0 ⋆ cell64 (p + 8#64) w1 ⋆ cell64 (p + 16#64) w2 ⋆ R) m := by
  obtain ⟨w0, h1⟩ := region_step64 16 (by decide) (by decide) rfl hm
  obtain ⟨w1, h2⟩ := region_step64 8 (by decide) (by decide)
    (bv_add_assoc_eq p 8#64 8#64 16#64 rfl) h1
  obtain ⟨w2, h3⟩ := region_to_cell64 h2
  exact ⟨w0, w1, w2, by fperm h3⟩

theorem cell_i8_eq_bytes (p : BitVec 64) (b : BitVec 8) :
    cell (t := i8) p b = bytes p [b.toNat.toUInt8] := by
  unfold cell bytes
  have htb : Int.toBytes 1 b.toInt = [b.toNat.toUInt8] := by revert b; decide
  change Eq ((Int.toBytes 1 b.toInt).At p) = _; rw [htb]

theorem bytes_cons_cell {p : BitVec 64} {b : BitVec 8} {bs : List UInt8}
    (hfit : 1 + bs.length ≤ 2 ^ 64) :
    (cell (t := i8) p b ⋆ bytes (p + 1#64) bs) = bytes p (b.toNat.toUInt8 :: bs) := by
  rw [cell_i8_eq_bytes]; unfold bytes
  have he := eq_append_At p [b.toNat.toUInt8] bs (by simpa using hfit)
  simpa only [List.length_singleton, List.singleton_append] using he.symm

theorem lkIncSpec_mono : SpecMono lkIncSpec := by
  rintro ⟨o, ⟨⟩⟩ m Q1 Q2 _ _ h himp; dsimp only [lkIncSpec] at h ⊢
  by_cases hs : o = 0#64 ∨ isTaggedScalar o = true
  · rw [ite_eq_left hs] at h ⊢; exact himp _ _ h
  · rw [ite_eq_right hs] at h ⊢
    rcases h with ⟨hdr, R, hm, hk⟩; exact ⟨hdr, R, hm, fun m' hm' => himp _ _ (hk m' hm')⟩

theorem lkDecCoreSpec_mono : SpecMono lkDecCoreSpec :=
  fun _ _ _ _ _ _ h himp => lkDecCoreSpec_mono_env h himp

theorem lkObjTagSpec_mono : SpecMono lkObjTagSpec :=
  fun _ _ _ _ _ _ h himp => lkCinfoKindSpec_mono h himp

theorem lkCtorGetSpec_mono : SpecMono lkCtorGetSpec := by
  rintro ⟨o, i, ⟨⟩⟩ m Q1 Q2 _ _ ⟨v, R, hm, hQ⟩ himp; exact ⟨v, R, hm, himp _ _ hQ⟩

theorem lkFieldGetSpec_mono (idx : Nat) : SpecMono (lkFieldGetSpec idx) := by
  rintro ⟨o, ⟨⟩⟩ m Q1 Q2 _ _ ⟨v, R, hm, hQ⟩ himp; exact ⟨v, R, hm, himp _ _ hQ⟩

theorem lkListHeadSpec_mono : SpecMono lkListHeadSpec :=
  lkFieldGetSpec_mono 0

theorem lkListTailSpec_mono : SpecMono lkListTailSpec :=
  lkFieldGetSpec_mono 1

theorem lkListLengthSpec_mono : SpecMono lkListLengthSpec := by
  rintro ⟨xs, ⟨⟩⟩ m Q1 Q2 _ _ ⟨n, hch, hQ⟩ himp; exact ⟨n, hch, himp _ _ hQ⟩

theorem lkStringSizeSpec_mono : SpecMono lkStringSizeSpec := by
  rintro ⟨o, ⟨⟩⟩ m Q1 Q2 _ _ ⟨sz, R, hm, hQ⟩ himp; exact ⟨sz, R, hm, himp _ _ hQ⟩

theorem lkStringByteAtSpec_mono : SpecMono lkStringByteAtSpec := by
  rintro ⟨o, i, ⟨⟩⟩ m Q1 Q2 _ _ ⟨b, R, hm, hQ⟩ himp; exact ⟨b, R, hm, himp _ _ hQ⟩

theorem lkExprGetAppFnSpec_mono : SpecMono lkExprGetAppFnSpec := by
  rintro ⟨e, ⟨⟩⟩ m Q1 Q2 _ _ ⟨hd, k, hsp, hQ⟩ himp; exact ⟨hd, k, hsp, himp _ _ hQ⟩

theorem lkExprGetAppNumArgsSpec_mono : SpecMono lkExprGetAppNumArgsSpec := by
  rintro ⟨e, ⟨⟩⟩ m Q1 Q2 _ _ ⟨hd, k, hsp, hQ⟩ himp; exact ⟨hd, k, hsp, himp _ _ hQ⟩

theorem lkExprMkAppSpec_mono : SpecMono lkExprMkAppSpec := by
  rintro ⟨rt, fn, arg, ⟨⟩⟩ m Q1 Q2 _ _ ⟨fh, ah, fd, ad, regs, live, rm, R, h1, h2, hm, hOom, hOk⟩
    himp
  refine ⟨fh, ah, fd, ad, regs, live, rm, R, h1, h2, hm, fun m1 ho hm1 =>
    lkDecCoreSpec_mono _ _ _ _ _ _ (hOom m1 ho hm1) fun _ _ h2' =>
      lkDecCoreSpec_mono _ _ _ _ _ _ h2' fun _ _ h3 => himp _ _ h3,
    fun p m' hp => himp _ _ (hOk p m' hp)⟩

theorem lkNameMkStrSpec_mono : SpecMono lkNameMkStrSpec := by
  rintro ⟨rt, pre, s, ⟨⟩⟩ m Q1 Q2 _ _ ⟨ph, sh, regs, live, rm, R, h1, h2, hm, hOom, hOk⟩ himp
  refine ⟨ph, sh, regs, live, rm, R, h1, h2, hm, fun m1 ho hm1 =>
    lkDecCoreSpec_mono _ _ _ _ _ _ (hOom m1 ho hm1) fun _ _ h2' =>
      lkDecCoreSpec_mono _ _ _ _ _ _ h2' fun _ _ h3 => himp _ _ h3,
    fun p m' hp => himp _ _ (hOk p m' hp)⟩

theorem lkExprMkConstSpec_mono : SpecMono lkExprMkConstSpec := by
  rintro ⟨rt, nm, us, ⟨⟩⟩ m Q1 Q2 _ _ ⟨nh, ds, regs, live, rm, R, h1, h2, hm, hOom, hOk⟩ himp
  refine ⟨nh, ds, regs, live, rm, R, h1, h2, hm, fun m1 ho hm1 =>
    lkDecCoreSpec_mono _ _ _ _ _ _ (hOom m1 ho hm1) fun _ _ h2' =>
      lkDecCoreSpec_mono _ _ _ _ _ _ h2' fun _ _ h3 => himp _ _ h3,
    fun p m' hp => himp _ _ (hOk p m' hp)⟩

theorem lkLitMkSpec_mono (tag : Nat) : SpecMono (lkLitMkSpec tag) := by
  rintro ⟨rt, v, ⟨⟩⟩ m Q1 Q2 _ _ ⟨regs, live, rm, R, hm, hOom, hOk⟩ himp
  refine ⟨regs, live, rm, R, hm, fun m1 ho hm1 =>
    lkDecCoreSpec_mono _ _ _ _ _ _ (hOom m1 ho hm1) fun _ _ h2 => himp _ _ h2,
    fun p m' hp => himp _ _ (hOk p m' hp)⟩

theorem lkExprMkLitSpec_mono : SpecMono lkExprMkLitSpec := by
  rintro ⟨rt, lit, ⟨⟩⟩ m Q1 Q2 _ _ ⟨lh, regs, live, rm, R, h1, hm, hOom, hOk⟩ himp
  refine ⟨lh, regs, live, rm, R, h1, hm, fun m1 ho hm1 =>
    lkDecCoreSpec_mono _ _ _ _ _ _ (hOom m1 ho hm1) fun _ _ h2 => himp _ _ h2,
    fun p m' hp => himp _ _ (hOk p m' hp)⟩

theorem c0MheapMallocSpec_mono : SpecMono c0MheapMallocSpec := by
  rintro ⟨mh, sz, ⟨⟩⟩ m Q1 Q2 _ _ ⟨regs, live, R, hm, hk⟩ himp
  exact ⟨regs, live, R, hm, fun p m' hp => himp _ _ (hk p m' hp)⟩

theorem c0MheapFreeSpec_mono : SpecMono c0MheapFreeSpec := by
  rintro ⟨mh, p, ⟨⟩⟩ m Q1 Q2 _ _ ⟨regs, live, R, hbr⟩ himp
  refine ⟨regs, live, R, ?_⟩
  by_cases hp : p = 0#64
  · rw [ite_eq_left hp] at hbr ⊢; exact ⟨hbr.1, fun m' hm' => himp _ _ (hbr.2 m' hm')⟩
  · rw [ite_eq_right hp] at hbr ⊢
    rcases hbr with ⟨cap, hl, hm, hk⟩
    exact ⟨cap, hl, hm, fun regs' m' hg hm' => himp _ _ (hk regs' m' hg hm')⟩

theorem c0MheapReallocSpec_mono : SpecMono c0MheapReallocSpec := by
  rintro ⟨mh, p, newSz, ⟨⟩⟩ m Q1 Q2 _ _ h himp; dsimp only [c0MheapReallocSpec] at h ⊢
  by_cases hp : p = 0#64
  · rw [ite_eq_left hp] at h ⊢; exact c0MheapMallocSpec_mono _ _ _ _ _ _ h himp
  · rw [ite_eq_right hp] at h ⊢
    rcases h with ⟨regs, live, R, oldCap, bs, hlp, hbl, hm, hbr⟩
    refine ⟨regs, live, R, oldCap, bs, hlp, hbl, hm, ?_⟩
    by_cases hz : newSz = 0#64
    · rw [ite_eq_left hz] at hbr ⊢
      exact fun regs' m' hg hm' => himp _ _ (hbr regs' m' hg hm')
    · rw [ite_eq_right hz] at hbr ⊢
      exact fun p' m' hp' => himp _ _ (hbr p' m' hp')

theorem lkUpEnvFindSpec_mono : SpecMono lkUpEnvFindSpec := by
  rintro ⟨g, upEnv, name, ⟨⟩⟩ m Q1 Q2 _ _ h himp; dsimp only [lkUpEnvFindSpec] at h ⊢
  by_cases hb : upEnv = 0#64 ∨ isTaggedScalar upEnv = true ∨ name = 0#64
  · rw [ite_eq_left hb] at h ⊢; exact himp _ _ h
  · rw [ite_eq_right hb] at h ⊢
    rcases h with ⟨uenv, nm, hu, hn, hd, hph, hq⟩; exact ⟨uenv, nm, hu, hn, hd, hph, himp _ _ hq⟩

theorem lkEnvFindSpec_mono : SpecMono lkEnvFindSpec := by
  rintro ⟨pool, env, name, ⟨⟩⟩ m Q1 Q2 _ _ h himp; dsimp only [lkEnvFindSpec] at h ⊢
  exact lkEnvFindRawSpec_mono (X1 := fun _ _ _ _ => False) (X2 := fun _ _ _ _ => False) h
    fun _ _ => himp _ _

theorem lkCinfoHasValueSpec_mono : SpecMono lkCinfoHasValueSpec := by
  rintro ⟨ci, ao, ⟨⟩⟩ m Q1 Q2 _ _ h himp; dsimp only [lkCinfoHasValueSpec] at h ⊢
  exact lkObjTagSpec_mono _ _ _ _ _ _ h fun _ _ hq => himp _ _ hq

theorem lkCinfoNumLParamsSpec_mono : SpecMono lkCinfoNumLParamsSpec := by
  rintro ⟨ci, ⟨⟩⟩ m Q1 Q2 _ _ ⟨vp, cv, lp, n, R1, R2, R3, h1, h2, h3, hch, hQ⟩ himp
  exact ⟨vp, cv, lp, n, R1, R2, R3, h1, h2, h3, hch, himp _ _ hQ⟩

theorem lkCinfoIsKindSpec_mono (k : BitVec 32) : SpecMono (lkCinfoIsKindSpec k) := by
  rintro ⟨ci, ⟨⟩⟩ m Q1 Q2 _ _ h himp; dsimp only [lkCinfoIsKindSpec, lkRhIsTagSpec] at h ⊢
  exact lkObjTagSpec_mono _ _ _ _ _ _ h fun _ _ hq => himp _ _ hq

theorem lkCinfoValueOrNullSpec_mono : SpecMono lkCinfoValueOrNullSpec := by
  rintro ⟨ci, ao, ⟨⟩⟩ m Q1 Q2 _ _ ⟨hns, hdr, R, hm, hbr⟩ himp
  refine ⟨hns, hdr, R, hm, ?_⟩
  by_cases hc : hdr.tag = 1#8 ∨ (ao ≠ 0#32 ∧ (hdr.tag = 2#8 ∨ hdr.tag = 3#8))
  · rw [ite_eq_left hc] at hbr ⊢
    rcases hbr with ⟨vp, val, R1, R2, h1, h2, hq⟩; exact ⟨vp, val, R1, R2, h1, h2, himp _ _ hq⟩
  · rw [ite_eq_right hc] at hbr ⊢; exact himp _ _ hbr

theorem lkCinfoCValFieldSpec_mono (idx : Nat) : SpecMono (lkCinfoCValFieldSpec idx) := by
  rintro ⟨ci, ⟨⟩⟩ m Q1 Q2 _ _ ⟨vp, cv, v, R1, R2, R3, h1, h2, h3, hq⟩ himp
  exact ⟨vp, cv, v, R1, R2, R3, h1, h2, h3, himp _ _ hq⟩

theorem lkInductValIsNonRecStructSpec_mono : SpecMono lkInductValIsNonRecStructSpec := by
  rintro ⟨v, ⟨⟩⟩ m Q1 Q2 _ _ ⟨ir, R1, h1, hbr1⟩ himp
  refine ⟨ir, R1, h1, ?_⟩
  by_cases hr : ir ≠ 0#8
  · rw [ite_eq_left hr] at hbr1 ⊢; exact himp _ _ hbr1
  · rw [ite_eq_right hr] at hbr1 ⊢
    rcases hbr1 with ⟨ni, R2, h2, hbr2⟩; refine ⟨ni, R2, h2, ?_⟩
    by_cases hni : ni ≠ 1#64
    · rw [ite_eq_left hni] at hbr2 ⊢; exact himp _ _ hbr2
    · rw [ite_eq_right hni] at hbr2 ⊢
      rcases hbr2 with ⟨ct, n, R3, h3, hch, hq⟩; exact ⟨ct, n, R3, h3, hch, himp _ _ hq⟩

theorem lkNameEqSpec_mono : SpecMono Env.ProofsUpstreamBase.lkNameEqSpec := by
  rintro ⟨pool, a, b, ⟨⟩⟩ m Q1 Q2 _ _ ⟨na, nb, ha, hb, hQ⟩ himp
  exact ⟨na, nb, ha, hb, himp _ _ hQ⟩

theorem lkNgenDestroySpec_mono : SpecMono lkNgenDestroySpec := by
  rintro ⟨rt, ng, ⟨⟩⟩ m Q1 Q2 _ _ ⟨pfx, idx, R, hm, hk⟩ himp
  exact ⟨pfx, idx, R, hm, fun m1 hm1 =>
    lkDecCoreSpec_mono _ _ _ _ _ _ (hk m1 hm1) fun _ m2 h2 => himp _ _ h2⟩

theorem lkTcSetErrSpec_mono : SpecMono lkTcSetErrSpec := by
  rintro ⟨tc, code, e1, e2, nm, ⟨⟩⟩ m Q1 Q2 _ _ ⟨ce, cp, c1, c2, cn, R, hm, hk⟩ himp
  refine ⟨ce, cp, c1, c2, cn, R, hm, ?_⟩
  by_cases hc : ce ≠ 0#32
  · rw [ite_eq_left hc] at hk ⊢; exact himp _ _ hk
  · rw [ite_eq_right hc] at hk ⊢
    intro m1 hm1; have h1 := hk m1 hm1
    have hNm : ∀ m' (h : if nm ≠ 0#64 then lkIncSpec (nm, ()) m'
        (fun () m6 => ∃ (oldN : BitVec 64) (R6 : Mem 64 → Prop),
          (cell64 (tc + 96#64) oldN ⋆ R6) m6 ∧
          ∀ m7, (cell64 (tc + 96#64) nm ⋆ R6) m7 → Q1 () m7) (fun _ _ _ _ => False)
        else Q1 () m'),
        if nm ≠ 0#64 then lkIncSpec (nm, ()) m'
          (fun () m6 => ∃ (oldN : BitVec 64) (R6 : Mem 64 → Prop),
            (cell64 (tc + 96#64) oldN ⋆ R6) m6 ∧
            ∀ m7, (cell64 (tc + 96#64) nm ⋆ R6) m7 → Q2 () m7) (fun _ _ _ _ => False)
        else Q2 () m' := by
      intro m' h; by_cases hnm : nm ≠ 0#64
      · rw [ite_eq_left hnm] at h ⊢
        exact lkIncSpec_mono _ _ _ _ _ _ h fun () m6 ⟨o, R6, hm6, hk6⟩ =>
          ⟨o, R6, hm6, fun m7 hm7 => himp _ _ (hk6 m7 hm7)⟩
      · rw [ite_eq_right hnm] at h ⊢; exact himp _ _ h
    have hE2 : ∀ m' (h : if e2 ≠ 0#64 then lkIncSpec (e2, ()) m'
        (fun () m4 => ∃ (old2 : BitVec 64) (R4 : Mem 64 → Prop),
          (cell64 (tc + 88#64) old2 ⋆ R4) m4 ∧
          ∀ m5, (cell64 (tc + 88#64) e2 ⋆ R4) m5 →
            if nm ≠ 0#64 then lkIncSpec (nm, ()) m5
              (fun () m6 => ∃ (oldN : BitVec 64) (R6 : Mem 64 → Prop),
                (cell64 (tc + 96#64) oldN ⋆ R6) m6 ∧
                ∀ m7, (cell64 (tc + 96#64) nm ⋆ R6) m7 → Q1 () m7) (fun _ _ _ _ => False)
            else Q1 () m5) (fun _ _ _ _ => False)
        else if nm ≠ 0#64 then lkIncSpec (nm, ()) m'
          (fun () m4 => ∃ (oldN : BitVec 64) (R4 : Mem 64 → Prop),
            (cell64 (tc + 96#64) oldN ⋆ R4) m4 ∧
            ∀ m5, (cell64 (tc + 96#64) nm ⋆ R4) m5 → Q1 () m5) (fun _ _ _ _ => False)
        else Q1 () m'),
        if e2 ≠ 0#64 then lkIncSpec (e2, ()) m'
          (fun () m4 => ∃ (old2 : BitVec 64) (R4 : Mem 64 → Prop),
            (cell64 (tc + 88#64) old2 ⋆ R4) m4 ∧
            ∀ m5, (cell64 (tc + 88#64) e2 ⋆ R4) m5 →
              if nm ≠ 0#64 then lkIncSpec (nm, ()) m5
                (fun () m6 => ∃ (oldN : BitVec 64) (R6 : Mem 64 → Prop),
                  (cell64 (tc + 96#64) oldN ⋆ R6) m6 ∧
                  ∀ m7, (cell64 (tc + 96#64) nm ⋆ R6) m7 → Q2 () m7) (fun _ _ _ _ => False)
              else Q2 () m5) (fun _ _ _ _ => False)
        else if nm ≠ 0#64 then lkIncSpec (nm, ()) m'
          (fun () m4 => ∃ (oldN : BitVec 64) (R4 : Mem 64 → Prop),
            (cell64 (tc + 96#64) oldN ⋆ R4) m4 ∧
            ∀ m5, (cell64 (tc + 96#64) nm ⋆ R4) m5 → Q2 () m5) (fun _ _ _ _ => False)
        else Q2 () m' := by
      intro m' h; by_cases he2 : e2 ≠ 0#64
      · rw [ite_eq_left he2] at h ⊢
        exact lkIncSpec_mono _ _ _ _ _ _ h fun () m4 ⟨o, R4, hm4, hk4⟩ =>
          ⟨o, R4, hm4, fun m5 hm5 => hNm m5 (hk4 m5 hm5)⟩
      · rw [ite_eq_right he2] at h ⊢; exact hNm m' h
    by_cases he1 : e1 ≠ 0#64
    · rw [ite_eq_left he1] at h1 ⊢
      exact lkIncSpec_mono _ _ _ _ _ _ h1 fun () m2 ⟨o, R2, hm2, hk2⟩ =>
        ⟨o, R2, hm2, fun m3 hm3 => hE2 m3 (hk2 m3 hm3)⟩
    · rw [ite_eq_right he1] at h1 ⊢; exact hE2 m1 h1

end

/-! ## 1. `Core/ExprMap` & `LocalCtx.lk_ngen_init_kernel_fresh` WP Proofs (`7` fns) -/

public section

/-- Spatial layout of `LkExprMap` (`24` B: `entries`, `cap`, `len`). -/
@[expose] def lkExprMapMem (p es cap len : BitVec 64) : Mem 64 → Prop :=
  cell64 p es ⋆ cell64 (p + 8#64) cap ⋆ cell64 (p + 16#64) len

/-- Spatial layout of `LkExprPairSet` (`24` B: `entries`, `cap`, `len`). -/
@[expose] def lkExprPsetMem (p es cap len : BitVec 64) : Mem 64 → Prop :=
  cell64 p es ⋆ cell64 (p + 8#64) cap ⋆ cell64 (p + 16#64) len

/-- Abstract model of one `24`-byte `LkExprMapEntry`. -/
structure LkExprMapSlot where
  key : BitVec 64
  val : BitVec 64
  kh  : BitVec 32
  st  : BitVec 32
  deriving DecidableEq, Repr, Inhabited

@[expose] def LkExprMapSlot.empty : LkExprMapSlot := ⟨0#64, 0#64, 0#32, 0#32⟩

@[expose] def LkExprMapSlot.atPtr (q : BitVec 64) (s : LkExprMapSlot) : Mem 64 → Prop :=
  cell64 q s.key ⋆ cell64 (q + 8#64) s.val ⋆
  cell (t := i32) (q + 16#64) s.kh ⋆ cell (t := i32) (q + 20#64) s.st

/-- Abstract model of one `32`-byte `LkExprPairEntry`. -/
structure LkExprPsetSlot where
  a  : BitVec 64
  b  : BitVec 64
  ha : BitVec 32
  hb : BitVec 32
  st : BitVec 64
  deriving DecidableEq, Repr, Inhabited

@[expose] def LkExprPsetSlot.empty : LkExprPsetSlot := ⟨0#64, 0#64, 0#32, 0#32, 0#64⟩

@[expose] def LkExprPsetSlot.atPtr (q : BitVec 64) (s : LkExprPsetSlot) : Mem 64 → Prop :=
  cell64 q s.a ⋆ cell64 (q + 8#64) s.b ⋆
  cell (t := i32) (q + 16#64) s.ha ⋆ cell (t := i32) (q + 20#64) s.hb ⋆ cell64 (q + 24#64) s.st

@[expose] def lkExprMapInitSpec : Spec [i64] [] :=
  fun (mp, ()) m Q _ =>
    ∃ R : Mem 64 → Prop, (region mp 24 ⋆ R) m ∧ ∀ m', (lkExprMapMem mp 0#64 0#64 0#64 ⋆ R) m' →
      Q () m'

@[expose] def lkExprMapClearLoop (rt es : BitVec 64) (i : Nat) :
    List LkExprMapSlot → (Mem 64 → Prop) → Mem 64 → Prop
  | [], k, m => k m
  | s :: ss, k, m =>
    let q := es + BitVec.ofNat 64 (i * 24)
    (∃ R, (s.atPtr q ⋆ R) m) ∧
    if s.st = 1#32 then
      lkCps lkDecCoreSpec (rt, s.key, ()) (fun _ m1 =>
        (∃ R1, (s.atPtr q ⋆ R1) m1) ∧
        lkCps lkDecCoreSpec (rt, s.val, ()) (fun _ m2 =>
          ∃ R2, (s.atPtr q ⋆ R2) m2 ∧
            ∀ m3, (LkExprMapSlot.empty.atPtr q ⋆ R2) m3 →
              lkExprMapClearLoop rt es (i + 1) ss k m3) m1) m
    else lkExprMapClearLoop rt es (i + 1) ss k m

@[expose] def lkExprMapClearSpec : Spec [i64, i64] [] :=
  fun (rt, mp, ()) m Q _ =>
    ∃ (es cap len : BitVec 64) (R : Mem 64 → Prop),
      (lkExprMapMem mp es cap len ⋆ R) m ∧
      if es = 0#64 then
        ∀ m1, (lkExprMapMem mp es cap 0#64 ⋆ R) m1 → Q () m1
      else
        ∃ slots : List LkExprMapSlot,
          slots.length = cap.toNat ∧ cap.toNat * 24 < 2 ^ 64 ∧
          lkExprMapClearLoop rt es 0 slots (fun m1 =>
            ∃ (oldLen : BitVec 64) (R1 : Mem 64 → Prop),
              (cell64 (mp + 16#64) oldLen ⋆ R1) m1 ∧
              ∀ m2, (cell64 (mp + 16#64) 0#64 ⋆ R1) m2 → Q () m2) m

@[expose] def lkExprMapDestroySpec : Spec [i64, i64] [] :=
  fun (rt, mp, ()) m Q _ =>
    lkCps lkExprMapClearSpec (rt, mp, ()) (fun () m1 =>
      ∃ (es cap len : BitVec 64) (R1 : Mem 64 → Prop),
        (lkExprMapMem mp es cap len ⋆ R1) m1 ∧
        if es = 0#64 then
          ∀ m2, (lkExprMapMem mp 0#64 0#64 0#64 ⋆ R1) m2 → Q () m2
        else
          lkCps c0MheapFreeSpec (rt, es, ()) (fun () m2 =>
            ∃ (e2 c2 l2 : BitVec 64) (R2 : Mem 64 → Prop),
              (lkExprMapMem mp e2 c2 l2 ⋆ R2) m2 ∧
              ∀ m3, (lkExprMapMem mp 0#64 0#64 0#64 ⋆ R2) m3 → Q () m3) m1) m

@[expose] def lkExprPsetInitSpec : Spec [i64] [] :=
  fun (sp, ()) m Q _ =>
    ∃ R : Mem 64 → Prop, (region sp 24 ⋆ R) m ∧ ∀ m', (lkExprPsetMem sp 0#64 0#64 0#64 ⋆ R) m' →
      Q () m'

@[expose] def lkExprPsetClearLoop (rt es : BitVec 64) (i : Nat) :
    List LkExprPsetSlot → (Mem 64 → Prop) → Mem 64 → Prop
  | [], k, m => k m
  | s :: ss, k, m =>
    let q := es + BitVec.ofNat 64 (i * 32)
    (∃ R, (s.atPtr q ⋆ R) m) ∧
    if s.st = 1#64 then
      lkCps lkDecCoreSpec (rt, s.a, ()) (fun _ m1 =>
        (∃ R1, (s.atPtr q ⋆ R1) m1) ∧
        lkCps lkDecCoreSpec (rt, s.b, ()) (fun _ m2 =>
          ∃ R2, (s.atPtr q ⋆ R2) m2 ∧
            ∀ m3, (LkExprPsetSlot.empty.atPtr q ⋆ R2) m3 →
              lkExprPsetClearLoop rt es (i + 1) ss k m3) m1) m
    else lkExprPsetClearLoop rt es (i + 1) ss k m

@[expose] def lkExprPsetClearSpec : Spec [i64, i64] [] :=
  fun (rt, sp, ()) m Q _ =>
    ∃ (es cap len : BitVec 64) (R : Mem 64 → Prop),
      (lkExprPsetMem sp es cap len ⋆ R) m ∧
      if es = 0#64 then
        ∀ m1, (lkExprPsetMem sp es cap 0#64 ⋆ R) m1 → Q () m1
      else
        ∃ slots : List LkExprPsetSlot,
          slots.length = cap.toNat ∧ cap.toNat * 32 < 2 ^ 64 ∧
          lkExprPsetClearLoop rt es 0 slots (fun m1 =>
            ∃ (oldLen : BitVec 64) (R1 : Mem 64 → Prop),
              (cell64 (sp + 16#64) oldLen ⋆ R1) m1 ∧
              ∀ m2, (cell64 (sp + 16#64) 0#64 ⋆ R1) m2 → Q () m2) m

@[expose] def lkExprPsetDestroySpec : Spec [i64, i64] [] :=
  fun (rt, sp, ()) m Q _ =>
    lkCps lkExprPsetClearSpec (rt, sp, ()) (fun () m1 =>
      ∃ (es cap len : BitVec 64) (R1 : Mem 64 → Prop),
        (lkExprPsetMem sp es cap len ⋆ R1) m1 ∧
        if es = 0#64 then
          ∀ m2, (lkExprPsetMem sp 0#64 0#64 0#64 ⋆ R1) m2 → Q () m2
        else
          lkCps c0MheapFreeSpec (rt, es, ()) (fun () m2 =>
            ∃ (e2 c2 l2 : BitVec 64) (R2 : Mem 64 → Prop),
              (lkExprPsetMem sp e2 c2 l2 ⋆ R2) m2 ∧
              ∀ m3, (lkExprPsetMem sp 0#64 0#64 0#64 ⋆ R2) m3 → Q () m3) m1) m

/-- Exact NUL-terminated UTF-8 bytes of `"_kernel_fresh"` (`14` bytes). -/
@[expose] def lkKernelFreshBytes : List UInt8 :=
  [0x5F, 0x6B, 0x65, 0x72, 0x6E, 0x65, 0x6C, 0x5F, 0x66, 0x72, 0x65, 0x73, 0x68, 0x00]

@[expose] def lkNgenInitKernelFreshSpec : Spec [i64, i64] [i32] :=
  fun (rt, ng, ()) m Q _ =>
    ∃ (regs : List RegionEntry) (live : AllocMap) (rm : LkRtMeta) (R : Mem 64 → Prop),
      (MultiHeapInv rt regs live ⋆ lkRtMetaMem rt rm ⋆ region ng 16 ⋆ R) m ∧
      (∀ m1, MultiMayOom regs 46 →
        (MultiHeapInv rt regs live ⋆ lkRtMetaMem rt rm ⋆ lkNameGenMem ng 1#64 0#64 ⋆ R) m1 →
        Q (0#32, ()) m1) ∧
      (∀ s m1,
        (∃ (regs1 : List RegionEntry) (cap1 : Nat),
          SameRegionsGeom regs regs1 ∧ s ≠ 0#64 ∧ s.toNat % 16 = 0 ∧
          isTaggedScalar s = false ∧ 46 ≤ cap1 ∧ cap1 = allocCap 46 ∧ live s = none ∧
          (MultiHeapInv rt regs1 (live.insert s cap1) ⋆
           lkRtMetaMem rt { rm with liveObjs := (BitVec.ofNat 64 rm.liveObjs + 1#64).toNat } ⋆
           LeanObjHdr.bytesRep.atPtr s lkStrHdr ⋆
           cell64 (s + 8#64) 14#64 ⋆ cell64 (s + 16#64) 14#64 ⋆ cell64 (s + 24#64) 13#64 ⋆
           bytes (s + 32#64) lkKernelFreshBytes ⋆
           region (s + 46#64) (cap1 - 46) ⋆ region ng 16 ⋆ R) m1) →
        lkCps lkNameMkStrSpec (rt, 1#64, s, ()) (fun (nm, ()) m2 =>
          ∃ (R2 : Mem 64 → Prop),
            (region ng 16 ⋆ R2) m2 ∧
            if nm = 0#64 then
              ∀ m3, (lkNameGenMem ng 1#64 0#64 ⋆ R2) m3 → Q (0#32, ()) m3
            else
              ∀ m3, (lkNameGenMem ng nm 0#64 ⋆ R2) m3 → Q (1#32, ()) m3) m1)

end

private theorem lkExprMapClearLoop_mono {rt es : BitVec 64} {k1 k2 : Mem 64 → Prop}
    (himp : ∀ m, k1 m → k2 m) :
    ∀ {i : Nat} {ss : List LkExprMapSlot} {m : Mem 64},
      lkExprMapClearLoop rt es i ss k1 m → lkExprMapClearLoop rt es i ss k2 m
  | _, [], _, h => himp _ h
  | i, s :: ss, m, ⟨hR, hbr⟩ => by
    refine ⟨hR, ?_⟩
    by_cases h1 : s.st = 1#32
    · rw [ite_eq_left h1] at hbr ⊢
      exact lkCps_mono lkDecCoreSpec_mono hbr fun _ _ ⟨hR1, hd2⟩ =>
        ⟨hR1, lkCps_mono lkDecCoreSpec_mono hd2 fun _ _ ⟨R2, hm2, hk2⟩ =>
          ⟨R2, hm2, fun m3 hm3 => lkExprMapClearLoop_mono himp (hk2 m3 hm3)⟩⟩
    · rw [ite_eq_right h1] at hbr ⊢; exact lkExprMapClearLoop_mono himp hbr

private theorem lkExprMapClearSpec_mono : SpecMono lkExprMapClearSpec := by
  rintro ⟨rt, mp, ⟨⟩⟩ m Q1 Q2 _ _ ⟨es, cap, len, R, hm, hbr⟩ himp
  refine ⟨es, cap, len, R, hm, ?_⟩
  by_cases he : es = 0#64
  · rw [ite_eq_left he] at hbr ⊢; exact fun m1 hm1 => himp _ _ (hbr m1 hm1)
  · rw [ite_eq_right he] at hbr ⊢
    rcases hbr with ⟨slots, hsl, hfit, hlp⟩
    exact ⟨slots, hsl, hfit, lkExprMapClearLoop_mono
      (fun m1 ⟨ol, R1, hm1, hk1⟩ => ⟨ol, R1, hm1, fun m2 hm2 => himp _ _ (hk1 m2 hm2)⟩) hlp⟩

private theorem lkExprMapDestroySpec_mono : SpecMono lkExprMapDestroySpec := by
  rintro ⟨rt, mp, ⟨⟩⟩ m Q1 Q2 _ _ h himp; dsimp only [lkExprMapDestroySpec] at h ⊢
  refine lkCps_mono lkExprMapClearSpec_mono h fun () m1 ⟨es, cap, len, R1, hm1, hbr⟩ =>
    ⟨es, cap, len, R1, hm1, ?_⟩
  by_cases he : es = 0#64
  · rw [ite_eq_left he] at hbr ⊢; exact fun m2 hm2 => himp _ _ (hbr m2 hm2)
  · rw [ite_eq_right he] at hbr ⊢
    exact lkCps_mono c0MheapFreeSpec_mono hbr fun () m2 ⟨e2, c2, l2, R2, hm2, hk2⟩ =>
      ⟨e2, c2, l2, R2, hm2, fun m3 hm3 => himp _ _ (hk2 m3 hm3)⟩

private theorem lkExprPsetClearLoop_mono {rt es : BitVec 64} {k1 k2 : Mem 64 → Prop}
    (himp : ∀ m, k1 m → k2 m) :
    ∀ {i : Nat} {ss : List LkExprPsetSlot} {m : Mem 64},
      lkExprPsetClearLoop rt es i ss k1 m → lkExprPsetClearLoop rt es i ss k2 m
  | _, [], _, h => himp _ h
  | i, s :: ss, m, ⟨hR, hbr⟩ => by
    refine ⟨hR, ?_⟩
    by_cases h1 : s.st = 1#64
    · rw [ite_eq_left h1] at hbr ⊢
      exact lkCps_mono lkDecCoreSpec_mono hbr fun _ _ ⟨hR1, hd2⟩ =>
        ⟨hR1, lkCps_mono lkDecCoreSpec_mono hd2 fun _ _ ⟨R2, hm2, hk2⟩ =>
          ⟨R2, hm2, fun m3 hm3 => lkExprPsetClearLoop_mono himp (hk2 m3 hm3)⟩⟩
    · rw [ite_eq_right h1] at hbr ⊢; exact lkExprPsetClearLoop_mono himp hbr

private theorem lkExprPsetClearSpec_mono : SpecMono lkExprPsetClearSpec := by
  rintro ⟨rt, sp, ⟨⟩⟩ m Q1 Q2 _ _ ⟨es, cap, len, R, hm, hbr⟩ himp
  refine ⟨es, cap, len, R, hm, ?_⟩
  by_cases he : es = 0#64
  · rw [ite_eq_left he] at hbr ⊢; exact fun m1 hm1 => himp _ _ (hbr m1 hm1)
  · rw [ite_eq_right he] at hbr ⊢
    rcases hbr with ⟨slots, hsl, hfit, hlp⟩
    exact ⟨slots, hsl, hfit, lkExprPsetClearLoop_mono
      (fun m1 ⟨ol, R1, hm1, hk1⟩ => ⟨ol, R1, hm1, fun m2 hm2 => himp _ _ (hk1 m2 hm2)⟩) hlp⟩

private theorem lkExprPsetDestroySpec_mono : SpecMono lkExprPsetDestroySpec := by
  rintro ⟨rt, sp, ⟨⟩⟩ m Q1 Q2 _ _ h himp; dsimp only [lkExprPsetDestroySpec] at h ⊢
  refine lkCps_mono lkExprPsetClearSpec_mono h fun () m1 ⟨es, cap, len, R1, hm1, hbr⟩ =>
    ⟨es, cap, len, R1, hm1, ?_⟩
  by_cases he : es = 0#64
  · rw [ite_eq_left he] at hbr ⊢; exact fun m2 hm2 => himp _ _ (hbr m2 hm2)
  · rw [ite_eq_right he] at hbr ⊢
    exact lkCps_mono c0MheapFreeSpec_mono hbr fun () m2 ⟨e2, c2, l2, R2, hm2, hk2⟩ =>
      ⟨e2, c2, l2, R2, hm2, fun m3 hm3 => himp _ _ (hk2 m3 hm3)⟩

private theorem lkNgenInitKernelFreshSpec_mono : SpecMono lkNgenInitKernelFreshSpec := by
  rintro ⟨rt, ng, ⟨⟩⟩ m Q1 Q2 _ _ ⟨regs, live, rm, R, hm, hOom, hCont⟩ himp
  refine ⟨regs, live, rm, R, hm, fun m1 ho hm1 => himp _ _ (hOom m1 ho hm1), fun s m1 hs => ?_⟩
  refine lkCps_mono lkNameMkStrSpec_mono (hCont s m1 hs) fun (nm, ()) m2 ⟨R2, hm2, hbr⟩ =>
    ⟨R2, hm2, ?_⟩
  by_cases h0 : nm = 0#64
  · rw [ite_eq_left h0] at hbr ⊢; exact fun m3 hm3 => himp _ _ (hbr m3 hm3)
  · rw [ite_eq_right h0] at hbr ⊢; exact fun m3 hm3 => himp _ _ (hbr m3 hm3)

public section

theorem lk_expr_map_init_wp (Γ : Env) :
    ∀ xs m Q X, lkExprMapInitSpec xs m Q X → Func.wp Γ lk_expr_map_init.body xs m Q X := by
  dsimp [lk_expr_map_init]; rintro ⟨mp, ⟨⟩⟩ m Q X ⟨R, hm, hQ⟩
  unfold Func.wp lk_expr_map_init_body
  obtain ⟨w0, w1, w2, hc⟩ := region24_to_cells64 hm
  sym => fsteps; ftactic => unfold lkExprMapMem; framecalc

theorem lk_expr_map_clear_wp (Γ : Env) (hDec : Γ.Has "lk_dec" lkDecCoreSpec) :
    ∀ xs m Q X, lkExprMapClearSpec xs m Q X → Func.wp Γ lk_expr_map_clear.body xs m Q X := by
  dsimp [lk_expr_map_clear]; rintro ⟨rt, mp, ⟨⟩⟩ m Q X ⟨es, cap, len, R, hm, hbr⟩
  unfold lkExprMapMem at hm; unfold Func.wp lk_expr_map_clear_body
  by_cases hes : es = 0#64
  · rw [ite_eq_left hes] at hbr; subst hes
    sym => fsteps; ftactic => unfold lkExprMapMem; framecalc
  · rw [ite_eq_right hes] at hbr
    rcases hbr with ⟨slots, hslen, hfit, hLoop⟩
    sym => fsteps_nogrp; ftactic =>
      rintro ⟨_J, ⟨⟩⟩ ⟨hJ, _⟩; dsimp only [Blocks.get] at hJ
      sym => fsteps_nogrp; ftactic =>
        refine wp_while_record (ts := [i64]) (α := BitVec 64)
          (fun i => (i, ())) (fun i => cap.toNat - i.toNat) (fun i => i.toNat ≤ cap.toNat)
          (fun i m1 =>
            lkExprMapClearLoop rt es i.toNat (slots.drop i.toNat) (fun m2 =>
              ∃ (ol : BitVec 64) (R1 : Mem 64 → Prop),
                (cell64 (mp + 16#64) ol ⋆ R1) m2 ∧
                ∀ m3, (cell64 (mp + 16#64) 0#64 ⋆ R1) m3 → Q () m3) m1)
          emp (fun _L hL => hL 0#64 m (Nat.zero_le _) (by simpa [sep_emp] using hLoop))
          fun _L i m1 hile hInv ih => ?_
        rw [sep_emp] at hInv; dsimp only [Blocks.get] at hile hInv ⊢
        by_cases hilt : i.toNat < cap.toNat
        · have hult : i.ult cap = true := by simp [BitVec.ult, hilt]
          have hi1 : (i + 1#64).toNat = i.toNat + 1 := by
            rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl,
              Nat.mod_eq_of_lt (by omega)]
          have hdrop : slots.drop i.toNat =
              (slots[i.toNat]'(by omega)) :: slots.drop (i.toNat + 1) :=
            List.drop_eq_getElem_cons (by omega)
          rw [hdrop] at hInv; unfold lkExprMapClearLoop at hInv
          rcases hInv with ⟨⟨Rk, hmK⟩, hStep⟩
          have hm24 : i * 24#64 = BitVec.ofNat 64 (i.toNat * 24) :=
            bv64_mul_eq i 24 (by decide) (by omega)
          rw [← hm24] at hmK; unfold LkExprMapSlot.atPtr at hmK
          by_cases h1 : (slots[i.toNat]'(by omega)).st = 1#32
          · rw [ite_eq_left h1] at hStep
            sym => fsteps; ftactic =>
              refine wp_call_m hDec lkDecCoreSpec_mono hStep fun _ m2 ⟨⟨R1, hm1⟩, hStep2⟩ => ?_
              rw [← hm24] at hm1; unfold LkExprMapSlot.atPtr at hm1
              sym => fsteps; ftactic =>
                refine wp_call_m hDec lkDecCoreSpec_mono hStep2 fun _ m3 ⟨R2, hm2, hk2⟩ => ?_
                rw [← hm24] at hm2; unfold LkExprMapSlot.atPtr at hm2
                sym =>
                  fsteps
                  · ftactic => rw [show (i + 1 : BitVec 64) = i + 1#64 from rfl, hi1]; omega
                  · ftactic => rw [show (i + 1 : BitVec 64) = i + 1#64 from rfl, hi1]; omega
                  · ftactic =>
                      rename_i hm4
                      rw [sep_emp, show (i + 1 : BitVec 64) = i + 1#64 from rfl, hi1]
                      apply hk2; unfold LkExprMapSlot.empty LkExprMapSlot.atPtr
                      rw [← hm24]; framecalc using hm4
          · rw [ite_eq_right h1] at hStep
            have hgo := ih (i + 1#64) m1 (by rw [hi1]; omega) (by rw [hi1]; omega)
              (by rw [sep_emp, hi1]; exact hStep)
            clear ih; sym => fsteps
        · have hult : i.ult cap = false := by simp [BitVec.ult, hilt]
          rw [List.drop_eq_nil_of_le (by omega)] at hInv
          rcases hInv with ⟨ol, R1, hm1, hk1⟩
          have hgo : _J () m1 := by
            apply hJ; sym => fsteps; ftactic => framecalc
          clear ih hJ; sym => fsteps

theorem lk_expr_map_destroy_wp (Γ : Env)
    (hClr : Γ.Has "lk_expr_map_clear" lkExprMapClearSpec)
    (hFree : Γ.Has "c0_mheap_free" c0MheapFreeSpec) :
    ∀ xs m Q X, lkExprMapDestroySpec xs m Q X → Func.wp Γ lk_expr_map_destroy.body xs m Q X := by
  dsimp [lk_expr_map_destroy]; rintro ⟨rt, mp, ⟨⟩⟩ m Q X hpre
  unfold Func.wp lk_expr_map_destroy_body; dsimp only [lkExprMapDestroySpec] at hpre
  refine wp_call_m hClr lkExprMapClearSpec_mono hpre fun () m1 ⟨es, cap, len, R1, hm1, hbr⟩ => ?_
  unfold lkExprMapMem at hm1
  by_cases hes : es = 0#64
  · rw [ite_eq_left hes] at hbr; subst hes
    sym => fsteps; ftactic => unfold lkExprMapMem; framecalc
  · rw [ite_eq_right hes] at hbr
    sym => fsteps; ftactic =>
      refine wp_call_m hFree c0MheapFreeSpec_mono hbr fun () m2 ⟨e2, c2, l2, R2, hm2, hk2⟩ => ?_
      unfold lkExprMapMem at hm2; clear hm1 R1
      sym => fsteps; ftactic => unfold lkExprMapMem; framecalc

theorem lk_expr_pset_init_wp (Γ : Env) :
    ∀ xs m Q X, lkExprPsetInitSpec xs m Q X → Func.wp Γ lk_expr_pset_init.body xs m Q X := by
  dsimp [lk_expr_pset_init]; rintro ⟨sp, ⟨⟩⟩ m Q X ⟨R, hm, hQ⟩
  unfold Func.wp lk_expr_pset_init_body
  obtain ⟨w0, w1, w2, hc⟩ := region24_to_cells64 hm
  sym => fsteps; ftactic => unfold lkExprPsetMem; framecalc

theorem lk_expr_pset_clear_wp (Γ : Env) (hDec : Γ.Has "lk_dec" lkDecCoreSpec) :
    ∀ xs m Q X, lkExprPsetClearSpec xs m Q X → Func.wp Γ lk_expr_pset_clear.body xs m Q X := by
  dsimp [lk_expr_pset_clear]; rintro ⟨rt, sp, ⟨⟩⟩ m Q X ⟨es, cap, len, R, hm, hbr⟩
  unfold lkExprPsetMem at hm; unfold Func.wp lk_expr_pset_clear_body
  by_cases hes : es = 0#64
  · rw [ite_eq_left hes] at hbr; subst hes
    sym => fsteps; ftactic => unfold lkExprPsetMem; framecalc
  · rw [ite_eq_right hes] at hbr
    rcases hbr with ⟨slots, hslen, hfit, hLoop⟩
    sym => fsteps_nogrp; ftactic =>
      rintro ⟨_J, ⟨⟩⟩ ⟨hJ, _⟩; dsimp only [Blocks.get] at hJ
      sym => fsteps_nogrp; ftactic =>
        refine wp_while_record (ts := [i64]) (α := BitVec 64)
          (fun i => (i, ())) (fun i => cap.toNat - i.toNat) (fun i => i.toNat ≤ cap.toNat)
          (fun i m1 =>
            lkExprPsetClearLoop rt es i.toNat (slots.drop i.toNat) (fun m2 =>
              ∃ (ol : BitVec 64) (R1 : Mem 64 → Prop),
                (cell64 (sp + 16#64) ol ⋆ R1) m2 ∧
                ∀ m3, (cell64 (sp + 16#64) 0#64 ⋆ R1) m3 → Q () m3) m1)
          emp (fun _L hL => hL 0#64 m (Nat.zero_le _) (by simpa [sep_emp] using hLoop))
          fun _L i m1 hile hInv ih => ?_
        rw [sep_emp] at hInv; dsimp only [Blocks.get] at hile hInv ⊢
        by_cases hilt : i.toNat < cap.toNat
        · have hult : i.ult cap = true := by simp [BitVec.ult, hilt]
          have hi1 : (i + 1#64).toNat = i.toNat + 1 := by
            rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl,
              Nat.mod_eq_of_lt (by omega)]
          have hdrop : slots.drop i.toNat =
              (slots[i.toNat]'(by omega)) :: slots.drop (i.toNat + 1) :=
            List.drop_eq_getElem_cons (by omega)
          rw [hdrop] at hInv; unfold lkExprPsetClearLoop at hInv
          rcases hInv with ⟨⟨Rk, hmK⟩, hStep⟩
          have hm32 : i * 32#64 = BitVec.ofNat 64 (i.toNat * 32) :=
            bv64_mul_eq i 32 (by decide) (by omega)
          rw [← hm32] at hmK; unfold LkExprPsetSlot.atPtr at hmK
          by_cases h1 : (slots[i.toNat]'(by omega)).st = 1#64
          · rw [ite_eq_left h1] at hStep
            sym => fsteps; ftactic =>
              refine wp_call_m hDec lkDecCoreSpec_mono hStep fun _ m2 ⟨⟨R1, hm1⟩, hStep2⟩ => ?_
              rw [← hm32] at hm1; unfold LkExprPsetSlot.atPtr at hm1
              sym => fsteps; ftactic =>
                refine wp_call_m hDec lkDecCoreSpec_mono hStep2 fun _ m3 ⟨R2, hm2, hk2⟩ => ?_
                rw [← hm32] at hm2; unfold LkExprPsetSlot.atPtr at hm2
                sym =>
                  fsteps
                  · ftactic => rw [show (i + 1 : BitVec 64) = i + 1#64 from rfl, hi1]; omega
                  · ftactic => rw [show (i + 1 : BitVec 64) = i + 1#64 from rfl, hi1]; omega
                  · ftactic =>
                      rename_i hm4
                      rw [sep_emp, show (i + 1 : BitVec 64) = i + 1#64 from rfl, hi1]
                      apply hk2; unfold LkExprPsetSlot.empty LkExprPsetSlot.atPtr
                      rw [← hm32]; framecalc using hm4
          · rw [ite_eq_right h1] at hStep
            have hgo := ih (i + 1#64) m1 (by rw [hi1]; omega) (by rw [hi1]; omega)
              (by rw [sep_emp, hi1]; exact hStep)
            clear ih; sym => fsteps
        · have hult : i.ult cap = false := by simp [BitVec.ult, hilt]
          rw [List.drop_eq_nil_of_le (by omega)] at hInv
          rcases hInv with ⟨ol, R1, hm1, hk1⟩
          have hgo : _J () m1 := by
            apply hJ; sym => fsteps; ftactic => framecalc
          clear ih hJ; sym => fsteps

theorem lk_expr_pset_destroy_wp (Γ : Env)
    (hClr : Γ.Has "lk_expr_pset_clear" lkExprPsetClearSpec)
    (hFree : Γ.Has "c0_mheap_free" c0MheapFreeSpec) :
    ∀ xs m Q X, lkExprPsetDestroySpec xs m Q X → Func.wp Γ lk_expr_pset_destroy.body xs m Q X := by
  dsimp [lk_expr_pset_destroy]; rintro ⟨rt, sp, ⟨⟩⟩ m Q X hpre
  unfold Func.wp lk_expr_pset_destroy_body; dsimp only [lkExprPsetDestroySpec] at hpre
  refine wp_call_m hClr lkExprPsetClearSpec_mono hpre fun () m1 ⟨es, cap, len, R1, hm1, hbr⟩ => ?_
  unfold lkExprPsetMem at hm1
  by_cases hes : es = 0#64
  · rw [ite_eq_left hes] at hbr; subst hes
    sym => fsteps; ftactic => unfold lkExprPsetMem; framecalc
  · rw [ite_eq_right hes] at hbr
    sym => fsteps; ftactic =>
      refine wp_call_m hFree c0MheapFreeSpec_mono hbr fun () m2 ⟨e2, c2, l2, R2, hm2, hk2⟩ => ?_
      unfold lkExprPsetMem at hm2; clear hm1 R1
      sym => fsteps; ftactic => unfold lkExprPsetMem; framecalc

end

private theorem region13_to_bytes {p : BitVec 64} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (region p 13 ⋆ R) m) :
    ∃ (b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 : BitVec 8),
      (cell (t := i8) p b0 ⋆ cell (t := i8) (p + 1#64) b1 ⋆ cell (t := i8) (p + 2#64) b2 ⋆
       cell (t := i8) (p + 3#64) b3 ⋆ cell (t := i8) (p + 4#64) b4 ⋆ cell (t := i8) (p + 5#64) b5 ⋆
       cell (t := i8) (p + 6#64) b6 ⋆ cell (t := i8) (p + 7#64) b7 ⋆ cell (t := i8) (p + 8#64) b8 ⋆
       cell (t := i8) (p + 9#64) b9 ⋆ cell (t := i8) (p + 10#64) b10 ⋆
       cell (t := i8) (p + 11#64) b11 ⋆ cell (t := i8) (p + 12#64) b12 ⋆ R) m := by
  obtain ⟨b0, h0⟩ := region_step_byte 12 (by decide) (by decide) rfl hm
  obtain ⟨b1, h1⟩ := region_step_byte 11 (by decide) (by decide)
    (bv_add_assoc_eq p 1#64 1#64 2#64 rfl) h0
  obtain ⟨b2, h2⟩ := region_step_byte 10 (by decide) (by decide)
    (bv_add_assoc_eq p 2#64 1#64 3#64 rfl) h1
  obtain ⟨b3, h3⟩ := region_step_byte 9 (by decide) (by decide)
    (bv_add_assoc_eq p 3#64 1#64 4#64 rfl) h2
  obtain ⟨b4, h4⟩ := region_step_byte 8 (by decide) (by decide)
    (bv_add_assoc_eq p 4#64 1#64 5#64 rfl) h3
  obtain ⟨b5, h5⟩ := region_step_byte 7 (by decide) (by decide)
    (bv_add_assoc_eq p 5#64 1#64 6#64 rfl) h4
  obtain ⟨b6, h6⟩ := region_step_byte 6 (by decide) (by decide)
    (bv_add_assoc_eq p 6#64 1#64 7#64 rfl) h5
  obtain ⟨b7, h7⟩ := region_step_byte 5 (by decide) (by decide)
    (bv_add_assoc_eq p 7#64 1#64 8#64 rfl) h6
  obtain ⟨b8, h8⟩ := region_step_byte 4 (by decide) (by decide)
    (bv_add_assoc_eq p 8#64 1#64 9#64 rfl) h7
  obtain ⟨b9, h9⟩ := region_step_byte 3 (by decide) (by decide)
    (bv_add_assoc_eq p 9#64 1#64 10#64 rfl) h8
  obtain ⟨b10, h10⟩ := region_step_byte 2 (by decide) (by decide)
    (bv_add_assoc_eq p 10#64 1#64 11#64 rfl) h9
  obtain ⟨b11, h11⟩ := region_step_byte 1 (by decide) (by decide)
    (bv_add_assoc_eq p 11#64 1#64 12#64 rfl) h10
  obtain ⟨b12, h12⟩ := sep_ex_l.mp (sep_mono (fun _ hx => region_to_cell_bits (b := 1) hx) h11)
  exact ⟨b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, by fperm h12⟩

private theorem kernelFreshBytes_eq_cells (p : BitVec 64) :
    bytes p lkKernelFreshBytes =
      (cell (t := i8) p 0x5F#8 ⋆ cell (t := i8) (p + 1#64) 0x6B#8 ⋆
       cell (t := i8) (p + 2#64) 0x65#8 ⋆ cell (t := i8) (p + 3#64) 0x72#8 ⋆
       cell (t := i8) (p + 4#64) 0x6E#8 ⋆ cell (t := i8) (p + 5#64) 0x65#8 ⋆
       cell (t := i8) (p + 6#64) 0x6C#8 ⋆ cell (t := i8) (p + 7#64) 0x5F#8 ⋆
       cell (t := i8) (p + 8#64) 0x66#8 ⋆ cell (t := i8) (p + 9#64) 0x72#8 ⋆
       cell (t := i8) (p + 10#64) 0x65#8 ⋆ cell (t := i8) (p + 11#64) 0x73#8 ⋆
       cell (t := i8) (p + 12#64) 0x68#8 ⋆ cell (t := i8) (p + 13#64) 0x00#8) := by
  have h13 : cell (t := i8) (p + 13#64) 0x00#8 = bytes (p + 13#64) [0x00] :=
    cell_i8_eq_bytes _ _
  have step : ∀ (k : Nat) (b : BitVec 8) (bs : List UInt8), 1 + bs.length ≤ 2 ^ 64 →
      (cell (t := i8) (p + BitVec.ofNat 64 k) b ⋆ bytes (p + BitVec.ofNat 64 (k + 1)) bs) =
        bytes (p + BitVec.ofNat 64 k) (b.toNat.toUInt8 :: bs) := by
    intro k b bs hfit
    have ha : p + BitVec.ofNat 64 k + 1#64 = p + BitVec.ofNat 64 (k + 1) := by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    rw [← ha]; exact bytes_cons_cell hfit
  unfold lkKernelFreshBytes
  rw [sep_assoc, sep_assoc, sep_assoc, sep_assoc, sep_assoc, sep_assoc, sep_assoc,
    sep_assoc, sep_assoc, sep_assoc, sep_assoc, sep_assoc, h13]
  rw [step 12 0x68#8 _ (by decide), step 11 0x73#8 _ (by decide), step 10 0x65#8 _ (by decide),
    step 9 0x72#8 _ (by decide), step 8 0x66#8 _ (by decide), step 7 0x5F#8 _ (by decide),
    step 6 0x6C#8 _ (by decide), step 5 0x65#8 _ (by decide), step 4 0x6E#8 _ (by decide),
    step 3 0x72#8 _ (by decide), step 2 0x65#8 _ (by decide), step 1 0x6B#8 _ (by decide)]
  exact (bytes_cons_cell (p := p) (b := 0x5F#8) (by decide)).symm

public section

theorem lk_ngen_init_kernel_fresh_wp (Γ : Env)
    (hAllocStr : Γ.Has "lk_alloc_string" lkAllocStringRegionSpec)
    (hAnon : Γ.Has "lk_name_anon" lkNameAnonSpec)
    (hMkStr : Γ.Has "lk_name_mk_str" lkNameMkStrSpec) :
    ∀ xs m Q X, lkNgenInitKernelFreshSpec xs m Q X →
      Func.wp Γ lk_ngen_init_kernel_fresh.body xs m Q X := by
  dsimp [lk_ngen_init_kernel_fresh]
  rintro ⟨rt, ng, ⟨⟩⟩ m Q X ⟨regs, live, rm, R, hm, hOom, hCont⟩
  unfold Func.wp lk_ngen_init_kernel_fresh_body
  apply wp_call_of_spec; apply hAllocStr; dsimp only [vals, Arg.val, lkAllocStringRegionSpec]
  rw [ite_eq_right (by decide)]
  refine ⟨regs, live, rm, region ng 16 ⋆ R, by framecalc using hm, fun s m1 hres => ?_⟩
  rcases hres with ⟨rfl, hoom, hm1⟩ |
      ⟨regs1, cap1, hgeom, hs_ne, hs_al, hs_ns, h46, hcap_ac, hs_fit, hnone, hm1⟩
  · have hm1' : (region ng 16 ⋆ (MultiHeapInv rt regs live ⋆ lkRtMetaMem rt rm ⋆ R)) m1 := by
      framecalc using hm1
    obtain ⟨w0, w1, hm1c⟩ := region16_to_cells64 hm1'
    have hq := hOom
    clear hOom hCont hm hm1 hm1'
    sym =>
      fsteps
      · ftactic => exact hoom
      · ftactic => unfold lkNameGenMem; framecalc
  · change 46 ≤ cap1 at h46; change cap1 = allocCap 46 at hcap_ac
    change (MultiHeapInv rt regs1 (live.insert s cap1) ⋆
      lkRtMetaMem rt { rm with liveObjs := (BitVec.ofNat 64 rm.liveObjs + 1#64).toNat } ⋆
      LeanObjHdr.bytesRep.atPtr s lkStrHdr ⋆
      cell64 (s + 8#64) 14#64 ⋆ cell64 (s + 16#64) 14#64 ⋆ cell64 (s + 24#64) 13#64 ⋆
      region (s + 32#64) 13 ⋆ cell (t := i8) (s + 32#64 + 14#64 - 1#64) 0#8 ⋆
      region (s + 32#64 + 14#64) (cap1 - 46) ⋆ (region ng 16 ⋆ R)) m1 at hm1
    rw [bv64_add_sub1 s 32#64 14#64 45#64 (by decide),
      bv_add_assoc_eq s 32#64 14#64 46#64 (by decide)] at hm1
    have h45 : s + 32#64 + 13#64 = s + 45#64 := bv_add_assoc_eq s 32#64 13#64 45#64 (by decide)
    rw [← h45] at hm1
    have hm1' : (region (s + 32#64) 13 ⋆
      (MultiHeapInv rt regs1 (live.insert s cap1) ⋆
       lkRtMetaMem rt { rm with liveObjs := (BitVec.ofNat 64 rm.liveObjs + 1#64).toNat } ⋆
       LeanObjHdr.bytesRep.atPtr s lkStrHdr ⋆
       cell64 (s + 8#64) 14#64 ⋆ cell64 (s + 16#64) 14#64 ⋆ cell64 (s + 24#64) 13#64 ⋆
       cell (t := i8) (s + 32#64 + 13#64) 0#8 ⋆ region (s + 46#64) (cap1 - 46) ⋆
       region ng 16 ⋆ R)) m1 := by framecalc using hm1
    obtain ⟨b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, hc⟩ := region13_to_bytes hm1'
    clear hOom hm hm1 hm1'
    sym => fsteps; ftactic =>
      rename_i m2 hm2
      apply wp_call_of_spec; apply hAnon; dsimp only [vals, Arg.val, lkNameAnonSpec]
      have hmkPre := hCont s m2 ⟨regs1, cap1, hgeom, hs_ne, hs_al, hs_ns, h46, hcap_ac, hnone, by
        rw [kernelFreshBytes_eq_cells (s + 32#64)]; framecalc using hm2⟩
      clear hCont hm2
      sym => fsteps_nogrp; ftactic =>
        refine wp_call_m hMkStr lkNameMkStrSpec_mono hmkPre fun (nm, ()) m3 ⟨R2, hm3, hbr⟩ => ?_
        obtain ⟨w0, w1, hm3c⟩ := region16_to_cells64 hm3
        clear hm3
        by_cases h0 : nm = 0#64
        · rw [ite_eq_left h0] at hbr; subst h0
          sym => fsteps; ftactic => unfold lkNameGenMem; framecalc
        · rw [ite_eq_right h0] at hbr
          sym => fsteps; ftactic => unfold lkNameGenMem; framecalc

/-! ## 2. `TypeChecker/State` Vector & App-Spine Helpers (`7` fns) -/

/-- Pure capacity growth matching `lk_tc_vec_next_cap`. -/
@[expose] def lkTcVecNextCap (cap want : BitVec 64) : BitVec 64 :=
  if (0x01000000#64 : BitVec 64).ult want then 0#64
  else
    let ncap0 := if cap = 0#64 then 8#64 else cap <<< (1 : Nat)
    let ncap1 := if ncap0.ult want then want else ncap0
    if (0x01000000#64 : BitVec 64).ult ncap1 then want else ncap1

@[expose] def lkTcVecNextCapSpec : Spec [i64, i64] [i64] :=
  fun (cap, want, ()) m Q _ => Q (lkTcVecNextCap cap want, ()) m

@[expose] def lkTcU64VecFreeSpec : Spec [i64, i64] [] :=
  fun (mh, data, ()) m Q _ =>
    if data = 0#64 then Q () m
    else lkCps c0MheapFreeSpec (mh, data, ()) Q m

@[expose] def lkTcU64VecAllocSpec : Spec [i64, i64, i64] [i64] :=
  fun (mh, data, n, ()) m Q _ =>
    if (0x01000000#64 : BitVec 64).ult n then Q (0#64, ()) m
    else if data = 0#64 then lkCps c0MheapMallocSpec (mh, n <<< (3 : Nat), ()) Q m
    else lkCps c0MheapReallocSpec (mh, data, n <<< (3 : Nat), ()) Q m

@[expose] def lkTcObjVecDecLoop (rt data : BitVec 64) (i : Nat) :
    Nat → (Mem 64 → Prop) → Mem 64 → Prop
  | 0, k, m => k m
  | rem + 1, k, m =>
    ∃ (v : BitVec 64) (R : Mem 64 → Prop),
      (cell64 (data + BitVec.ofNat 64 (i * 8)) v ⋆ R) m ∧
      lkCps lkDecCoreSpec (rt, v, ()) (fun _ m1 =>
        lkTcObjVecDecLoop rt data (i + 1) rem k m1) m

@[expose] def lkTcObjVecFreeSpec : Spec [i64, i64, i64] [] :=
  fun (rt, data, size, ()) m Q _ =>
    if data = 0#64 then Q () m
    else
      size.toNat < 2 ^ 61 ∧
      lkTcObjVecDecLoop rt data 0 size.toNat (fun m1 =>
        lkCps c0MheapFreeSpec (rt, data, ()) Q m1) m

/-- Read-only spine of `App` constructors from `p` to `hd`, collecting arguments outermost-first. -/
@[expose] def lkAppRevArgsMem (m : Mem 64) : BitVec 64 → BitVec 64 → List (BitVec 64) → Prop
  | p, hd, [] => p = hd
  | p, hd, arg :: rest =>
    ∃ (fn : BitVec 64) (R0 R1 : Mem 64 → Prop),
      (cell64 (p + 8#64) fn ⋆ R0) m ∧ (cell64 (p + 16#64) arg ⋆ R1) m ∧
      lkAppRevArgsMem m fn hd rest

@[expose] def lkTcU64VecFillFwdSpec : Spec [i64, i64, i64] [i64] :=
  fun (e, data, n, ()) m Q _ =>
    ∃ (hd : BitVec 64) (revArgs old : List (BitVec 64)) (mSp : Mem 64) (R : Mem 64 → Prop),
      revArgs.length = n.toNat ∧ old.length = n.toNat ∧ n.toNat < 2 ^ 61 ∧
      lkAppRevArgsMem mSp e hd revArgs ∧ R mSp ∧
      (array64 data old ⋆ Eq mSp) m ∧
      ∀ m', (array64 data revArgs.reverse ⋆ Eq mSp) m' → Q (hd, ()) m'

@[expose] def lkTcU64VecFillRevSpec : Spec [i64, i64, i64] [i64] :=
  fun (e, data, n, ()) m Q _ =>
    ∃ (hd : BitVec 64) (revArgs old : List (BitVec 64)) (mSp : Mem 64) (R : Mem 64 → Prop),
      revArgs.length = n.toNat ∧ old.length = n.toNat ∧ n.toNat < 2 ^ 61 ∧
      lkAppRevArgsMem mSp e hd revArgs ∧ R mSp ∧
      (array64 data old ⋆ Eq mSp) m ∧
      ∀ m', (array64 data revArgs ⋆ Eq mSp) m' → Q (hd, ()) m'

@[expose] def lkTcMkAppSliceLoop (rt args start : BitVec 64) (i : Nat) :
    Nat → BitVec 64 → Post [i64] → Mem 64 → Prop
  | 0, cur, Q, m => Q (cur, ()) m
  | rem + 1, cur, Q, m =>
    ∃ (a : BitVec 64) (R : Mem 64 → Prop),
      (cell64 (args + (start + BitVec.ofNat 64 i) * 8#64) a ⋆ R) m ∧
      lkCps lkIncSpec (a, ()) (fun () =>
      lkCps lkExprMkAppSpec (rt, cur, a, ()) (fun (nxt, ()) m2 =>
        if nxt = 0#64 then Q (0#64, ()) m2
        else lkTcMkAppSliceLoop rt args start (i + 1) rem nxt Q m2)) m

@[expose] def lkTcMkAppSliceSpec : Spec [i64, i64, i64, i64, i64] [i64] :=
  fun (rt, fnOwned, args, start, count, ()) m Q _ =>
    count.toNat < 2 ^ 61 ∧
    lkTcMkAppSliceLoop rt args start 0 count.toNat fnOwned Q m

theorem lkTcU64VecFreeSpec_mono : SpecMono lkTcU64VecFreeSpec := by
  rintro ⟨mh, data, ⟨⟩⟩ m Q1 Q2 _ _ h himp; dsimp only [lkTcU64VecFreeSpec] at h ⊢
  by_cases hd : data = 0#64
  · rw [ite_eq_left hd] at h ⊢; exact himp _ _ h
  · rw [ite_eq_right hd] at h ⊢; exact lkCps_mono c0MheapFreeSpec_mono h himp

theorem lkTcU64VecAllocSpec_mono : SpecMono lkTcU64VecAllocSpec := by
  rintro ⟨mh, data, n, ⟨⟩⟩ m Q1 Q2 _ _ h himp; dsimp only [lkTcU64VecAllocSpec] at h ⊢
  by_cases hgt : (0x01000000#64 : BitVec 64).ult n = true
  · rw [ite_eq_left hgt] at h ⊢; exact himp _ _ h
  · rw [ite_eq_right hgt] at h ⊢
    by_cases hd : data = 0#64
    · rw [ite_eq_left hd] at h ⊢; exact lkCps_mono c0MheapMallocSpec_mono h himp
    · rw [ite_eq_right hd] at h ⊢; exact lkCps_mono c0MheapReallocSpec_mono h himp

theorem lkTcU64VecFillRevSpec_mono : SpecMono lkTcU64VecFillRevSpec := by
  rintro ⟨e, data, n, ⟨⟩⟩ m Q1 Q2 _ _ ⟨hd, ra, old, mSp, R, h1, h2, h3, h4, h5, hm, hk⟩ himp
  exact ⟨hd, ra, old, mSp, R, h1, h2, h3, h4, h5, hm, fun m' hm' => himp _ _ (hk m' hm')⟩

end

private theorem array64_cell_at {base : BitVec 64} {xs : List (BitVec 64)} {i : Nat}
    (hi : i < xs.length) (_hfit : xs.length * 8 < 2 ^ 64) {F : Mem 64 → Prop} {m : Mem 64}
    (hm : (array64 base xs ⋆ F) m) :
    ∃ R, (cell64 (base + BitVec.ofNat 64 (i * 8)) xs[i] ⋆ R) m ∧
      ∀ (v : BitVec 64) m', (cell64 (base + BitVec.ofNat 64 (i * 8)) v ⋆ R) m' →
        (array64 base (xs.set i v) ⋆ F) m' := by
  have h8 : (8 : BitVec 64) = BitVec.ofNat 64 8 := rfl
  have hmul : 8 * i = i * 8 := Nat.mul_comm 8 i
  have hsp : array64 base xs =
      (cell64 (base + BitVec.ofNat 64 (i * 8)) xs[i] ⋆
       array64 base (xs.take i) ⋆
       array64 (base + BitVec.ofNat 64 ((i + 1) * 8)) (xs.drop (i + 1))) := by
    have heq : xs = xs.take i ++ (xs[i] :: xs.drop (i + 1)) := by
      rw [← List.drop_eq_getElem_cons hi, List.take_append_drop]
    conv => lhs; rw [heq]
    rw [array64_append, List.length_take_of_le (by omega)]
    simp only [array64]
    rw [BitVec.add_assoc, h8, ← BitVec.ofNat_add, hmul, show i * 8 + 8 = (i + 1) * 8 by omega]
    ac_rfl
  refine ⟨array64 base (xs.take i) ⋆
    array64 (base + BitVec.ofNat 64 ((i + 1) * 8)) (xs.drop (i + 1)) ⋆ F,
    by rw [hsp] at hm; fperm hm, fun v m' hm' => ?_⟩
  have hset : array64 base (xs.set i v) =
      (cell64 (base + BitVec.ofNat 64 (i * 8)) v ⋆
       array64 base (xs.take i) ⋆
       array64 (base + BitVec.ofNat 64 ((i + 1) * 8)) (xs.drop (i + 1))) := by
    have hlen : (xs.set i v).length = xs.length := List.length_set
    have heq : xs.set i v =
        (xs.set i v).take i ++ ((xs.set i v)[i] :: (xs.set i v).drop (i + 1)) := by
      rw [← List.drop_eq_getElem_cons (by omega), List.take_append_drop]
    have ht : (xs.set i v).take i = xs.take i := by
      apply List.ext_getElem (by simp)
      intro j hj1 _
      simp only [List.getElem_take, List.getElem_set_ne (by simp at hj1; omega : i ≠ j)]
    have hd : (xs.set i v).drop (i + 1) = xs.drop (i + 1) := by
      apply List.ext_getElem (by simp)
      intro j _ _; simp only [List.getElem_drop, List.getElem_set_ne (by omega : i ≠ i + 1 + j)]
    conv => lhs; rw [heq]
    rw [List.getElem_set_self, ht, hd, array64_append, List.length_take_of_le (by omega)]
    simp only [array64]
    rw [BitVec.add_assoc, h8, ← BitVec.ofNat_add, hmul, show i * 8 + 8 = (i + 1) * 8 by omega]
    ac_rfl
  rw [hset]; fperm hm'

private theorem sep_read_cell64_eq {P : Mem 64 → Prop} {mSp m : Mem 64} {p v : BitVec 64}
    (hm : (P ⋆ Eq mSp) m) {R0 : Mem 64 → Prop} (hc : (cell64 p v ⋆ R0) mSp) :
    ∃ R, (cell64 p v ⋆ R) m := by
  have h1 : (P ⋆ (cell64 p v ⋆ R0)) m :=
    sep_mono_r (fun _ h => by subst h; exact hc) hm
  exact ⟨P ⋆ R0, by fperm h1⟩

public section

theorem lk_tc_vec_next_cap_wp (Γ : Env) :
    ∀ xs m Q X, lkTcVecNextCapSpec xs m Q X → Func.wp Γ lk_tc_vec_next_cap.body xs m Q X := by
  dsimp [lk_tc_vec_next_cap]; rintro ⟨cap, want, ⟨⟩⟩ m Q X hQ
  unfold Func.wp lk_tc_vec_next_cap_body; dsimp only [lkTcVecNextCapSpec, lkTcVecNextCap] at hQ
  cases hgt : (0x01000000#64 : BitVec 64).ult want
  · simp only [hgt, Bool.false_eq_true, ↓reduceIte] at hQ
    by_cases hc0 : cap = 0#64
    · subst hc0; simp only [↓reduceIte] at hQ
      cases h1 : (8#64 : BitVec 64).ult want
      · simp only [h1, Bool.false_eq_true, ↓reduceIte] at hQ
        have h2 : (0x01000000#64 : BitVec 64).ult 8#64 = false := by decide
        simp only [h2, Bool.false_eq_true, ↓reduceIte] at hQ
        sym => fsteps
      · simp only [h1, ↓reduceIte, hgt, Bool.false_eq_true] at hQ
        sym => fsteps
    · rw [ite_eq_right hc0] at hQ
      cases h1 : (cap <<< (1 : Nat)).ult want
      · simp only [h1, Bool.false_eq_true, ↓reduceIte] at hQ
        cases h2 : (0x01000000#64 : BitVec 64).ult (cap <<< (1 : Nat))
        · simp only [h2, Bool.false_eq_true, ↓reduceIte] at hQ
          sym => fsteps
        · simp only [h2, ↓reduceIte] at hQ
          sym => fsteps
      · simp only [h1, ↓reduceIte, hgt, Bool.false_eq_true] at hQ
        sym => fsteps
  · simp only [hgt, ↓reduceIte] at hQ
    sym => fsteps

theorem lk_tc_u64_vec_free_wp (Γ : Env) (hFree : Γ.Has "c0_mheap_free" c0MheapFreeSpec) :
    ∀ xs m Q X, lkTcU64VecFreeSpec xs m Q X → Func.wp Γ lk_tc_u64_vec_free.body xs m Q X := by
  dsimp [lk_tc_u64_vec_free]; rintro ⟨mh, data, ⟨⟩⟩ m Q X hpre
  unfold Func.wp lk_tc_u64_vec_free_body; dsimp only [lkTcU64VecFreeSpec] at hpre
  by_cases hd : data = 0#64
  · rw [ite_eq_left hd] at hpre; subst hd; sym => fsteps
  · rw [ite_eq_right hd] at hpre
    sym => fsteps; ftactic =>
      exact wp_call_m hFree c0MheapFreeSpec_mono hpre fun () _ h => by sym => fsteps

theorem lk_tc_u64_vec_alloc_wp (Γ : Env)
    (hMalloc : Γ.Has "c0_mheap_malloc" c0MheapMallocSpec)
    (hRealloc : Γ.Has "c0_mheap_realloc" c0MheapReallocSpec) :
    ∀ xs m Q X, lkTcU64VecAllocSpec xs m Q X → Func.wp Γ lk_tc_u64_vec_alloc.body xs m Q X := by
  dsimp [lk_tc_u64_vec_alloc]; rintro ⟨mh, data, n, ⟨⟩⟩ m Q X hpre
  unfold Func.wp lk_tc_u64_vec_alloc_body; dsimp only [lkTcU64VecAllocSpec] at hpre
  cases hgt : (0x01000000#64 : BitVec 64).ult n
  · simp only [hgt, Bool.false_eq_true, ↓reduceIte] at hpre
    by_cases hd : data = 0#64
    · rw [ite_eq_left hd] at hpre; subst hd
      sym => fsteps_nogrp; ftactic => apply wp_call_of_spec; apply hMalloc; exact hpre
    · rw [ite_eq_right hd] at hpre
      sym => fsteps_nogrp; ftactic => apply wp_call_of_spec; apply hRealloc; exact hpre
  · simp only [hgt, ↓reduceIte] at hpre; sym => fsteps

theorem lk_tc_obj_vec_free_wp (Γ : Env)
    (hDec : Γ.Has "lk_dec" lkDecCoreSpec)
    (hFree : Γ.Has "c0_mheap_free" c0MheapFreeSpec) :
    ∀ xs m Q X, lkTcObjVecFreeSpec xs m Q X → Func.wp Γ lk_tc_obj_vec_free.body xs m Q X := by
  dsimp [lk_tc_obj_vec_free]; rintro ⟨rt, data, size, ⟨⟩⟩ m Q X hpre
  unfold Func.wp lk_tc_obj_vec_free_body; dsimp only [lkTcObjVecFreeSpec] at hpre
  by_cases hd : data = 0#64
  · rw [ite_eq_left hd] at hpre; subst hd; sym => fsteps
  · rw [ite_eq_right hd] at hpre
    rcases hpre with ⟨hszLt, hLoop⟩
    sym => fsteps_nogrp; ftactic =>
      rintro ⟨_J, ⟨⟩⟩ ⟨hJ, _⟩; dsimp only [Blocks.get] at hJ
      sym => fsteps_nogrp; ftactic =>
        refine wp_while_record (ts := [i64]) (α := BitVec 64)
          (fun i => (i, ())) (fun i => size.toNat - i.toNat) (fun i => i.toNat ≤ size.toNat)
          (fun i m1 =>
            lkTcObjVecDecLoop rt data i.toNat (size.toNat - i.toNat)
              (fun m2 => lkCps c0MheapFreeSpec (rt, data, ()) Q m2) m1)
          emp (fun _L hL => hL 0#64 m (Nat.zero_le _) (by simpa [sep_emp] using hLoop))
          fun _L i m1 hile hInv ih => ?_
        rw [sep_emp] at hInv; dsimp only [Blocks.get] at hile hInv ⊢
        by_cases hilt : i.toNat < size.toNat
        · have hult : i.ult size = true := by simp [BitVec.ult, hilt]
          have hi1 : (i + 1#64).toNat = i.toNat + 1 := by
            rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl,
              Nat.mod_eq_of_lt (by omega)]
          have hrem : size.toNat - i.toNat = (size.toNat - (i.toNat + 1)) + 1 := by omega
          rw [hrem] at hInv; unfold lkTcObjVecDecLoop at hInv
          rcases hInv with ⟨v, R, hmC, hDecPre⟩
          have hm8 : i * 8#64 = BitVec.ofNat 64 (i.toNat * 8) :=
            bv64_mul_eq i 8 (by decide) (by omega)
          rw [← hm8] at hmC
          sym => fsteps; ftactic =>
            refine wp_call_m hDec lkDecCoreSpec_mono hDecPre fun _ m2 hNext => ?_
            have hgo := ih (i + 1#64) m2 (by rw [hi1]; omega) (by rw [hi1]; omega)
              (by rw [sep_emp, hi1]; exact hNext)
            clear ih; sym => fsteps
        · have hult : i.ult size = false := by simp [BitVec.ult, hilt]
          have h0 : size.toNat - i.toNat = 0 := by omega
          rw [h0] at hInv; unfold lkTcObjVecDecLoop at hInv
          clear ih
          sym => fsteps_nogrp; ftactic =>
            exact wp_call_m hFree c0MheapFreeSpec_mono hInv fun () m2 h => hJ () m2 h

theorem lk_tc_u64_vec_fill_fwd_wp (Γ : Env) (hGet : Γ.Has "lk_ctor_get" lkCtorGetSpec) :
    ∀ xs m Q X, lkTcU64VecFillFwdSpec xs m Q X →
      Func.wp Γ lk_tc_u64_vec_fill_fwd.body xs m Q X := by
  dsimp [lk_tc_u64_vec_fill_fwd]
  rintro ⟨e, data, n, ⟨⟩⟩ m Q X ⟨hd, revArgs, old, mSp, R, hrl, hol, hlt, hSp0, _hR0, hm0, hQ⟩
  unfold Func.wp lk_tc_u64_vec_fill_fwd_body
  sym => fsteps_nogrp; ftactic =>
    refine wp_while_record (ts := [i64, i64]) (α := BitVec 64 × BitVec 64 × List (BitVec 64))
      (fun s => (s.1, s.2.1, ())) (fun s => s.2.1.toNat)
      (fun s => s.2.1.toNat ≤ n.toNat ∧ s.2.2.length = n.toNat ∧
        lkAppRevArgsMem mSp s.1 hd (revArgs.drop (n.toNat - s.2.1.toNat)) ∧
        ∀ k, k < n.toNat → s.2.1.toNat ≤ k → s.2.2[k]? = revArgs.reverse[k]?)
      (fun s => array64 data s.2.2 ⋆ Eq mSp) emp
      (fun _L hL => hL (e, n, old) m
        ⟨Nat.le_refl _, hol, by simpa [Nat.sub_self] using hSp0,
         fun _ hk hge => by dsimp only at hge; omega⟩
        (by rw [sep_emp]; exact hm0))
      fun _L ⟨cur, i, xs⟩ m1 ⟨hile, hxl, hsp, hfill⟩ hm1 ih => ?_
    rw [sep_emp] at hm1; dsimp only [Blocks.get] at hile hxl hsp hfill hm1 ⊢
    by_cases hpos : 0 < i.toNat
    · have hult : (0#64 : BitVec 64).ult i = true := by simp [BitVec.ult, hpos]
      have him1 : (i - 1#64).toNat = i.toNat - 1 := by
        rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; change 1 ≤ _; omega),
          show (1#64 : BitVec 64).toNat = 1 from rfl]
      have hdrop : revArgs.drop (n.toNat - i.toNat) =
          revArgs[n.toNat - i.toNat]'(by omega) :: revArgs.drop (n.toNat - i.toNat + 1) :=
        List.drop_eq_getElem_cons (by omega)
      rw [hdrop] at hsp
      rcases hsp with ⟨fn, R0, R1, hc0, hc1, hrest⟩
      obtain ⟨Rarg, hcarg⟩ := sep_read_cell64_eq hm1 hc1
      obtain ⟨Rw, hcw, hupd⟩ := array64_cell_at (i := (i - 1#64).toNat) (by omega) (by omega) hm1
      have hm8 : (i - 1#64) * 8#64 = BitVec.ofNat 64 ((i - 1#64).toNat * 8) :=
        bv64_mul_eq (i - 1#64) 8 (by decide) (by omega)
      rw [← hm8] at hcw
      clear hm1
      sym => fsteps_nogrp; ftactic =>
        apply wp_call_of_spec; apply hGet; dsimp only [vals, Arg.val, lkCtorGetSpec]
        refine ⟨revArgs[n.toNat - i.toNat]'(by omega), Rarg, by rw [bv64_add_off1]; exact hcarg, ?_⟩
        sym => fsteps; ftactic =>
          rename_i m2 hm2
          have hm2' : (array64 data
              (xs.set (i - 1#64).toNat (revArgs[n.toNat - i.toNat]'(by omega))) ⋆ Eq mSp) m2 :=
            hupd _ m2 (by rw [← hm8]; exact hm2)
          obtain ⟨Rfn, hcfn⟩ := sep_read_cell64_eq hm2' hc0
          apply wp_call_of_spec; apply hGet; dsimp only [vals, Arg.val, lkCtorGetSpec]
          refine ⟨fn, Rfn, by rw [bv64_add_off0]; exact hcfn, ?_⟩
          have hsubEq : n.toNat - (i - 1#64).toNat = n.toNat - i.toNat + 1 := by omega
          have hfill' : ∀ k, k < n.toNat → (i - 1#64).toNat ≤ k →
              (xs.set (i - 1#64).toNat (revArgs[n.toNat - i.toNat]'(by omega)))[k]? =
                revArgs.reverse[k]? := by
            intro k hk hge
            rw [List.getElem?_eq_getElem (by simp [hxl]; omega),
              List.getElem?_eq_getElem (by simp [hrl]; omega)]
            by_cases hki : k = (i - 1#64).toNat
            · subst hki; rw [List.getElem_set_self, List.getElem_reverse]; congr 2; omega
            · rw [List.getElem_set_ne (Ne.symm hki)]
              have ho := hfill k hk (by omega)
              rw [List.getElem?_eq_getElem (by omega),
                List.getElem?_eq_getElem (by simp [hrl]; omega)] at ho
              exact ho
          exact ih (fn, i - 1#64,
              xs.set (i - 1#64).toNat (revArgs[n.toNat - i.toNat]'(by omega))) m2
            (by dsimp only; omega)
            ⟨by dsimp only; omega, by simp [hxl], by dsimp only; rw [hsubEq]; exact hrest, hfill'⟩
            (by rw [sep_emp]; exact hm2')
    · have hult : (0#64 : BitVec 64).ult i = false := by simp [BitVec.ult, hpos]
      have hi0 : i.toNat = 0 := by omega
      rw [hi0, Nat.sub_zero, List.drop_eq_nil_of_le (by omega)] at hsp
      have hxsEq : xs = revArgs.reverse := by
        apply List.ext_getElem?
        intro k
        by_cases hk : k < n.toNat
        · exact hfill k hk (by omega)
        · rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by simp [hrl]; omega)]
      subst hsp; subst hxsEq; clear ih
      sym => fsteps; ftactic => exact hm1

theorem lk_tc_u64_vec_fill_rev_wp (Γ : Env) (hGet : Γ.Has "lk_ctor_get" lkCtorGetSpec) :
    ∀ xs m Q X, lkTcU64VecFillRevSpec xs m Q X →
      Func.wp Γ lk_tc_u64_vec_fill_rev.body xs m Q X := by
  dsimp [lk_tc_u64_vec_fill_rev]
  rintro ⟨e, data, n, ⟨⟩⟩ m Q X ⟨hd, revArgs, old, mSp, R, hrl, hol, hlt, hSp0, _hR0, hm0, hQ⟩
  unfold Func.wp lk_tc_u64_vec_fill_rev_body
  sym => fsteps_nogrp; ftactic =>
    refine wp_while_record (ts := [i64, i64]) (α := BitVec 64 × BitVec 64 × List (BitVec 64))
      (fun s => (s.1, s.2.1, ())) (fun s => n.toNat - s.2.1.toNat)
      (fun s => s.2.1.toNat ≤ n.toNat ∧ s.2.2.length = n.toNat ∧
        lkAppRevArgsMem mSp s.1 hd (revArgs.drop s.2.1.toNat) ∧
        ∀ k, k < s.2.1.toNat → s.2.2[k]? = revArgs[k]?)
      (fun s => array64 data s.2.2 ⋆ Eq mSp) emp
      (fun _L hL => hL (e, 0#64, old) m
        ⟨Nat.zero_le _, hol, by simpa using hSp0, fun _ hk => by simp at hk⟩
        (by rw [sep_emp]; exact hm0))
      fun _L ⟨cur, i, xs⟩ m1 ⟨hile, hxl, hsp, hfill⟩ hm1 ih => ?_
    rw [sep_emp] at hm1; dsimp only [Blocks.get] at hile hxl hsp hfill hm1 ⊢
    by_cases hilt : i.toNat < n.toNat
    · have hult : i.ult n = true := by simp [BitVec.ult, hilt]
      have hi1 : (i + 1#64).toNat = i.toNat + 1 := by
        rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl,
          Nat.mod_eq_of_lt (by omega)]
      have hdrop : revArgs.drop i.toNat =
          revArgs[i.toNat]'(by omega) :: revArgs.drop (i.toNat + 1) :=
        List.drop_eq_getElem_cons (by omega)
      rw [hdrop] at hsp
      rcases hsp with ⟨fn, R0, R1, hc0, hc1, hrest⟩
      obtain ⟨Rarg, hcarg⟩ := sep_read_cell64_eq hm1 hc1
      obtain ⟨Rw, hcw, hupd⟩ := array64_cell_at (i := i.toNat) (by omega) (by omega) hm1
      have hm8 : i * 8#64 = BitVec.ofNat 64 (i.toNat * 8) :=
        bv64_mul_eq i 8 (by decide) (by omega)
      rw [← hm8] at hcw
      clear hm1
      sym => fsteps_nogrp; ftactic =>
        apply wp_call_of_spec; apply hGet; dsimp only [vals, Arg.val, lkCtorGetSpec]
        refine ⟨revArgs[i.toNat]'(by omega), Rarg, by rw [bv64_add_off1]; exact hcarg, ?_⟩
        sym => fsteps; ftactic =>
          rename_i m2 hm2
          have hm2' : (array64 data
              (xs.set i.toNat (revArgs[i.toNat]'(by omega))) ⋆ Eq mSp) m2 :=
            hupd _ m2 (by rw [← hm8]; exact hm2)
          obtain ⟨Rfn, hcfn⟩ := sep_read_cell64_eq hm2' hc0
          apply wp_call_of_spec; apply hGet; dsimp only [vals, Arg.val, lkCtorGetSpec]
          refine ⟨fn, Rfn, by rw [bv64_add_off0]; exact hcfn, ?_⟩
          have hfill' : ∀ k, k < (i + 1#64).toNat →
              (xs.set i.toNat (revArgs[i.toNat]'(by omega)))[k]? = revArgs[k]? := by
            intro k hk; rw [hi1] at hk
            rw [List.getElem?_eq_getElem (by simp [hxl]; omega),
              List.getElem?_eq_getElem (by omega)]
            by_cases hki : k = i.toNat
            · subst hki; rw [List.getElem_set_self]
            · rw [List.getElem_set_ne (Ne.symm hki)]
              have ho := hfill k (by omega)
              rw [List.getElem?_eq_getElem (by omega), List.getElem?_eq_getElem (by omega)] at ho
              exact ho
          have hgo := ih (fn, i + 1#64, xs.set i.toNat (revArgs[i.toNat]'(by omega))) m2
            (by dsimp only; rw [hi1]; omega)
            ⟨by dsimp only; rw [hi1]; omega, by simp [hxl],
             by dsimp only; rw [hi1]; exact hrest, hfill'⟩
            (by rw [sep_emp]; exact hm2')
          clear ih; sym => fsteps
    · have hult : i.ult n = false := by simp [BitVec.ult, hilt]
      have hin : i.toNat = n.toNat := by omega
      rw [hin, List.drop_eq_nil_of_le (by omega)] at hsp
      have hxsEq : xs = revArgs := by
        apply List.ext_getElem?
        intro k
        by_cases hk : k < n.toNat
        · exact hfill k (by omega)
        · rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by omega)]
      subst hsp; subst hxsEq; clear ih
      sym => fsteps; ftactic => exact hm1

theorem lk_tc_mk_app_slice_wp (Γ : Env)
    (hInc : Γ.Has "lk_inc" lkIncSpec)
    (hApp : Γ.Has "lk_expr_mk_app" lkExprMkAppSpec) :
    ∀ xs m Q X, lkTcMkAppSliceSpec xs m Q X → Func.wp Γ lk_tc_mk_app_slice.body xs m Q X := by
  dsimp [lk_tc_mk_app_slice]
  rintro ⟨rt, fnOwned, args, start, count, ⟨⟩⟩ m Q X ⟨hcLt, hLoop⟩
  unfold Func.wp lk_tc_mk_app_slice_body
  sym => fsteps_nogrp; ftactic =>
    refine wp_while_record (ts := [i64, i64]) (α := BitVec 64 × BitVec 64)
      (fun s => (s.1, s.2, ())) (fun s => count.toNat - s.2.toNat)
      (fun s => s.2.toNat ≤ count.toNat)
      (fun s m1 => lkTcMkAppSliceLoop rt args start s.2.toNat (count.toNat - s.2.toNat) s.1 Q m1)
      emp (fun _L hL => hL (fnOwned, 0#64) m (Nat.zero_le _) (by simpa [sep_emp] using hLoop))
      fun _L ⟨cur, i⟩ m1 hile hInv ih => ?_
    rw [sep_emp] at hInv; dsimp only [Blocks.get] at hile hInv ⊢
    by_cases hilt : i.toNat < count.toNat
    · have hult : i.ult count = true := by simp [BitVec.ult, hilt]
      have hi1 : (i + 1#64).toNat = i.toNat + 1 := by
        rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl,
          Nat.mod_eq_of_lt (by omega)]
      have hrem : count.toNat - i.toNat = (count.toNat - (i.toNat + 1)) + 1 := by omega
      rw [hrem] at hInv; unfold lkTcMkAppSliceLoop at hInv
      rcases hInv with ⟨a, R, hmA, hIncPre⟩
      have hiBv : BitVec.ofNat 64 i.toNat = i := by simp
      rw [hiBv] at hmA
      sym => fsteps; ftactic =>
        refine wp_call_m hInc lkIncSpec_mono hIncPre fun () m2 hAppPre => ?_
        refine wp_call_m hApp lkExprMkAppSpec_mono hAppPre fun (nxt, ()) m3 hbr => ?_
        dsimp only at hbr
        by_cases h0 : nxt = 0#64
        · rw [ite_eq_left h0] at hbr; subst h0; clear ih; sym => fsteps
        · rw [ite_eq_right h0] at hbr
          have hgo := ih (nxt, i + 1#64) m3 (by dsimp only; rw [hi1]; omega)
            (by dsimp only; rw [hi1]; omega) (by rw [sep_emp, hi1]; exact hbr)
          clear ih; sym => fsteps
    · have hult : i.ult count = false := by simp [BitVec.ult, hilt]
      have h0 : count.toNat - i.toNat = 0 := by omega
      rw [h0] at hInv; unfold lkTcMkAppSliceLoop at hInv
      clear ih; sym => fsteps

/-! ## 3. `LkTcState` (216 B) Layout & Lifecycle / Cache WP Proofs (`4` fns) -/

/-- Exact 216-byte spatial layout of `LkTcState`. -/
@[expose] def lkTcStateMem (st rt pool env ngPfx ngIdx : BitVec 64)
    (c0e c0c c0l c1e c1c c1l c2e c2c c2l c3e c3c c3l c4e c4c c4l : BitVec 64)
    (s0e s0c s0l s1e s1c s1l envVer : BitVec 64) : Mem 64 → Prop :=
  cell64 st rt ⋆ cell64 (st + 8#64) pool ⋆ cell64 (st + 16#64) env ⋆
  lkNameGenMem (st + 24#64) ngPfx ngIdx ⋆
  lkExprMapMem (st + 40#64) c0e c0c c0l ⋆
  lkExprMapMem (st + 64#64) c1e c1c c1l ⋆
  lkExprMapMem (st + 88#64) c2e c2c c2l ⋆
  lkExprMapMem (st + 112#64) c3e c3c c3l ⋆
  lkExprMapMem (st + 136#64) c4e c4c c4l ⋆
  lkExprPsetMem (st + 160#64) s0e s0c s0l ⋆
  lkExprPsetMem (st + 184#64) s1e s1c s1l ⋆
  cell64 (st + 208#64) envVer

@[expose] def lkTcStateInitPreNgen (st rt pool env ver : BitVec 64) : Mem 64 → Prop :=
  cell64 st rt ⋆ cell64 (st + 8#64) pool ⋆ cell64 (st + 16#64) env ⋆
  region (st + 24#64) 16 ⋆
  lkExprMapMem (st + 40#64) 0#64 0#64 0#64 ⋆
  lkExprMapMem (st + 64#64) 0#64 0#64 0#64 ⋆
  lkExprMapMem (st + 88#64) 0#64 0#64 0#64 ⋆
  lkExprMapMem (st + 112#64) 0#64 0#64 0#64 ⋆
  lkExprMapMem (st + 136#64) 0#64 0#64 0#64 ⋆
  lkExprPsetMem (st + 160#64) 0#64 0#64 0#64 ⋆
  lkExprPsetMem (st + 184#64) 0#64 0#64 0#64 ⋆
  cell64 (st + 208#64) ver

/-- Mixed `(env, version)` fingerprint stored in `LkTcState.env_ver` (`P1-6`): bijective in both
`env` pointer identity and `env->version`, equal to `0` when `env = 0`. -/
@[expose] def lkTcEnvVerTag (env ver : BitVec 64) : BitVec 64 :=
  if env = 0#64 then 0#64 else ver ^^^ (env * 0x9E3779B97F4A7C15#64)

@[expose] def lkTcStateInitSpec : Spec [i64, i64, i64, i64] [i32] :=
  fun (st, rt, pool, env, ()) m Q _ =>
    ∃ (ver : BitVec 64) (R : Mem 64 → Prop),
      (if env = 0#64 then ver = 0#64 ∧ (region st 216 ⋆ R) m
       else (cell64 (env + 40#64) ver ⋆ region st 216 ⋆ R) m) ∧
      ∀ m1,
        (if env = 0#64 then (lkTcStateInitPreNgen st rt pool env 0#64 ⋆ R) m1
         else (cell64 (env + 40#64) ver ⋆
               lkTcStateInitPreNgen st rt pool env (lkTcEnvVerTag env ver) ⋆ R) m1) →
        lkCps lkNgenInitKernelFreshSpec (rt, st + 24#64, ()) (fun (ok, ()) m2 =>
          Q (if ok = 0#32 then 0#32 else 1#32, ()) m2) m1

@[expose] def lkTcStateClearCachesSpec : Spec [i64] [] :=
  fun (st, ()) m Q _ =>
    ∃ (rt : BitVec 64) (R : Mem 64 → Prop),
      (cell64 st rt ⋆ R) m ∧
      lkCps lkExprMapClearSpec (rt, st + 40#64, ()) (fun () =>
      lkCps lkExprMapClearSpec (rt, st + 64#64, ()) (fun () =>
      lkCps lkExprMapClearSpec (rt, st + 88#64, ()) (fun () =>
      lkCps lkExprMapClearSpec (rt, st + 112#64, ()) (fun () =>
      lkCps lkExprMapClearSpec (rt, st + 136#64, ()) (fun () =>
      lkCps lkExprPsetClearSpec (rt, st + 160#64, ()) (fun () =>
      lkCps lkExprPsetClearSpec (rt, st + 184#64, ()) Q)))))) m

@[expose] def lkTcStateDestroySpec : Spec [i64] [] :=
  fun (st, ()) m Q _ =>
    ∃ (rt : BitVec 64) (R : Mem 64 → Prop),
      (cell64 st rt ⋆ R) m ∧
      lkCps lkNgenDestroySpec (rt, st + 24#64, ()) (fun () =>
      lkCps lkExprMapDestroySpec (rt, st + 40#64, ()) (fun () =>
      lkCps lkExprMapDestroySpec (rt, st + 64#64, ()) (fun () =>
      lkCps lkExprMapDestroySpec (rt, st + 88#64, ()) (fun () =>
      lkCps lkExprMapDestroySpec (rt, st + 112#64, ()) (fun () =>
      lkCps lkExprMapDestroySpec (rt, st + 136#64, ()) (fun () =>
      lkCps lkExprPsetDestroySpec (rt, st + 160#64, ()) (fun () =>
      lkCps lkExprPsetDestroySpec (rt, st + 184#64, ()) (fun () m1 =>
        ∃ (oldEnv oldVer : BitVec 64) (R1 : Mem 64 → Prop),
          (cell64 (st + 16#64) oldEnv ⋆ cell64 (st + 208#64) oldVer ⋆ R1) m1 ∧
          ∀ m2, (cell64 (st + 16#64) 0#64 ⋆ cell64 (st + 208#64) 0#64 ⋆ R1) m2 →
            Q () m2)))))))) m

@[expose] def lkTcSyncEnvSpec : Spec [i64] [] :=
  fun (tc, ()) m Q _ =>
    ∃ (st env curVer oldVer : BitVec 64) (R : Mem 64 → Prop),
      (if env = 0#64 then
        curVer = 0#64 ∧
        (cell64 tc st ⋆ cell64 (st + 16#64) env ⋆ cell64 (st + 208#64) oldVer ⋆ R) m
       else
        (cell64 tc st ⋆ cell64 (st + 16#64) env ⋆ cell64 (env + 40#64) curVer ⋆
         cell64 (st + 208#64) oldVer ⋆ R) m) ∧
      let tag := lkTcEnvVerTag env curVer
      if tag = oldVer then Q () m
      else
        lkCps lkTcStateClearCachesSpec (st, ()) (fun () m1 =>
          ∃ (v1 : BitVec 64) (R1 : Mem 64 → Prop),
            (cell64 (st + 208#64) v1 ⋆ R1) m1 ∧
            ∀ m2, (cell64 (st + 208#64) tag ⋆ R1) m2 → Q () m2) m

end

private theorem region216_split_tcState {st : BitVec 64} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (region st 216 ⋆ R) m) :
    ∃ (w0 w8 w16 w208 : BitVec 64),
      (cell64 st w0 ⋆ cell64 (st + 8#64) w8 ⋆ cell64 (st + 16#64) w16 ⋆
       region (st + 24#64) 16 ⋆
       region (st + 40#64) 24 ⋆ region (st + 64#64) 24 ⋆ region (st + 88#64) 24 ⋆
       region (st + 112#64) 24 ⋆ region (st + 136#64) 24 ⋆
       region (st + 160#64) 24 ⋆ region (st + 184#64) 24 ⋆
       cell64 (st + 208#64) w208 ⋆ R) m := by
  obtain ⟨w0, h1⟩ := region_step64 208 (by decide) (by decide) rfl hm
  obtain ⟨w8, h2⟩ := region_step64 200 (by decide) (by decide)
    (bv_add_assoc_eq st 8#64 8#64 16#64 rfl) h1
  obtain ⟨w16, h3⟩ := region_step64 192 (by decide) (by decide)
    (bv_add_assoc_eq st 16#64 8#64 24#64 rfl) h2
  have s4 := region_split_r (n1 := 16) (n2 := 176) (n := 192) (by decide) (by decide) h3
  rw [bv_add_assoc_eq st 24#64 16#64 40#64 rfl] at s4
  have h4 : (region (st + 40#64) 176 ⋆ (region (st + 24#64) 16 ⋆
      cell64 (st + 16#64) w16 ⋆ cell64 (st + 8#64) w8 ⋆ cell64 st w0 ⋆ R)) m := by fperm s4
  have s5 := region_split_r (n1 := 24) (n2 := 152) (n := 176) (by decide) (by decide) h4
  rw [bv_add_assoc_eq st 40#64 24#64 64#64 rfl] at s5
  have h5 : (region (st + 64#64) 152 ⋆ (region (st + 40#64) 24 ⋆ region (st + 24#64) 16 ⋆
      cell64 (st + 16#64) w16 ⋆ cell64 (st + 8#64) w8 ⋆ cell64 st w0 ⋆ R)) m := by fperm s5
  have s6 := region_split_r (n1 := 24) (n2 := 128) (n := 152) (by decide) (by decide) h5
  rw [bv_add_assoc_eq st 64#64 24#64 88#64 rfl] at s6
  have h6 : (region (st + 88#64) 128 ⋆ (region (st + 64#64) 24 ⋆ region (st + 40#64) 24 ⋆
      region (st + 24#64) 16 ⋆ cell64 (st + 16#64) w16 ⋆ cell64 (st + 8#64) w8 ⋆
      cell64 st w0 ⋆ R)) m := by fperm s6
  have s7 := region_split_r (n1 := 24) (n2 := 104) (n := 128) (by decide) (by decide) h6
  rw [bv_add_assoc_eq st 88#64 24#64 112#64 rfl] at s7
  have h7 : (region (st + 112#64) 104 ⋆ (region (st + 88#64) 24 ⋆ region (st + 64#64) 24 ⋆
      region (st + 40#64) 24 ⋆ region (st + 24#64) 16 ⋆ cell64 (st + 16#64) w16 ⋆
      cell64 (st + 8#64) w8 ⋆ cell64 st w0 ⋆ R)) m := by fperm s7
  have s8 := region_split_r (n1 := 24) (n2 := 80) (n := 104) (by decide) (by decide) h7
  rw [bv_add_assoc_eq st 112#64 24#64 136#64 rfl] at s8
  have h8 : (region (st + 136#64) 80 ⋆ (region (st + 112#64) 24 ⋆ region (st + 88#64) 24 ⋆
      region (st + 64#64) 24 ⋆ region (st + 40#64) 24 ⋆ region (st + 24#64) 16 ⋆
      cell64 (st + 16#64) w16 ⋆ cell64 (st + 8#64) w8 ⋆ cell64 st w0 ⋆ R)) m := by fperm s8
  have s9 := region_split_r (n1 := 24) (n2 := 56) (n := 80) (by decide) (by decide) h8
  rw [bv_add_assoc_eq st 136#64 24#64 160#64 rfl] at s9
  have h9 : (region (st + 160#64) 56 ⋆ (region (st + 136#64) 24 ⋆ region (st + 112#64) 24 ⋆
      region (st + 88#64) 24 ⋆ region (st + 64#64) 24 ⋆ region (st + 40#64) 24 ⋆
      region (st + 24#64) 16 ⋆ cell64 (st + 16#64) w16 ⋆ cell64 (st + 8#64) w8 ⋆
      cell64 st w0 ⋆ R)) m := by fperm s9
  have s10 := region_split_r (n1 := 24) (n2 := 32) (n := 56) (by decide) (by decide) h9
  rw [bv_add_assoc_eq st 160#64 24#64 184#64 rfl] at s10
  have h10 : (region (st + 184#64) 32 ⋆ (region (st + 160#64) 24 ⋆ region (st + 136#64) 24 ⋆
      region (st + 112#64) 24 ⋆ region (st + 88#64) 24 ⋆ region (st + 64#64) 24 ⋆
      region (st + 40#64) 24 ⋆ region (st + 24#64) 16 ⋆ cell64 (st + 16#64) w16 ⋆
      cell64 (st + 8#64) w8 ⋆ cell64 st w0 ⋆ R)) m := by fperm s10
  have s11 := region_split_r (n1 := 24) (n2 := 8) (n := 32) (by decide) (by decide) h10
  rw [bv_add_assoc_eq st 184#64 24#64 208#64 rfl] at s11
  have h11 : (region (st + 208#64) 8 ⋆ (region (st + 184#64) 24 ⋆ region (st + 160#64) 24 ⋆
      region (st + 136#64) 24 ⋆ region (st + 112#64) 24 ⋆ region (st + 88#64) 24 ⋆
      region (st + 64#64) 24 ⋆ region (st + 40#64) 24 ⋆ region (st + 24#64) 16 ⋆
      cell64 (st + 16#64) w16 ⋆ cell64 (st + 8#64) w8 ⋆ cell64 st w0 ⋆ R)) m := by fperm s11
  obtain ⟨w208, h12⟩ := region_to_cell64 h11
  exact ⟨w0, w8, w16, w208, by fperm h12⟩

private theorem lkTcStateClearCachesSpec_mono : SpecMono lkTcStateClearCachesSpec := by
  rintro ⟨st, ⟨⟩⟩ m Q1 Q2 _ _ ⟨rt, R, hm, hc⟩ himp
  refine ⟨rt, R, hm, lkCps_mono lkExprMapClearSpec_mono hc fun () _ h =>
    lkCps_mono lkExprMapClearSpec_mono h fun () _ h =>
    lkCps_mono lkExprMapClearSpec_mono h fun () _ h =>
    lkCps_mono lkExprMapClearSpec_mono h fun () _ h =>
    lkCps_mono lkExprMapClearSpec_mono h fun () _ h =>
    lkCps_mono lkExprPsetClearSpec_mono h fun () _ h =>
    lkCps_mono lkExprPsetClearSpec_mono h himp⟩

public section

theorem lkTcSyncEnvSpec_mono : SpecMono lkTcSyncEnvSpec := by
  rintro ⟨tc, ⟨⟩⟩ m Q1 Q2 _ _ ⟨st, env, curVer, oldVer, R, hm, hbr⟩ himp
  refine ⟨st, env, curVer, oldVer, R, hm, ?_⟩
  dsimp only at hbr ⊢
  by_cases hveq : lkTcEnvVerTag env curVer = oldVer
  · rw [ite_eq_left hveq] at hbr ⊢; exact himp _ _ hbr
  · rw [ite_eq_right hveq] at hbr ⊢
    exact lkCps_mono lkTcStateClearCachesSpec_mono hbr fun () m1 ⟨v1, R1, hm1, hk1⟩ =>
      ⟨v1, R1, hm1, fun m2 hm2 => himp _ _ (hk1 m2 hm2)⟩

theorem lk_tc_state_init_wp (Γ : Env)
    (hMapI : Γ.Has "lk_expr_map_init" lkExprMapInitSpec)
    (hPsetI : Γ.Has "lk_expr_pset_init" lkExprPsetInitSpec)
    (hNgI : Γ.Has "lk_ngen_init_kernel_fresh" lkNgenInitKernelFreshSpec) :
    ∀ xs m Q X, lkTcStateInitSpec xs m Q X → Func.wp Γ lk_tc_state_init.body xs m Q X := by
  dsimp [lk_tc_state_init]; rintro ⟨st, rt, pool, env, ⟨⟩⟩ m Q X ⟨ver, R, hm, hk⟩
  unfold Func.wp lk_tc_state_init_body
  by_cases he : env = 0#64
  · simp only [ite_eq_left he] at hm hk; rcases hm with ⟨rfl, hm0⟩; subst he
    obtain ⟨w0, w8, w16, w208, hc⟩ := region216_split_tcState hm0; clear hm0
    sym => fsteps_nogrp; ftactic =>
      apply wp_call_of_spec; apply hMapI; dsimp only [vals, Arg.val, lkExprMapInitSpec]
      refine ⟨_, by framecalc, fun m1 hm1 => ?_⟩
      sym => fsteps_nogrp; ftactic =>
        apply wp_call_of_spec; apply hMapI; dsimp only [vals, Arg.val, lkExprMapInitSpec]
        refine ⟨_, by framecalc using hm1, fun m2 hm2 => ?_⟩
        sym => fsteps_nogrp; ftactic =>
          apply wp_call_of_spec; apply hMapI; dsimp only [vals, Arg.val, lkExprMapInitSpec]
          refine ⟨_, by framecalc using hm2, fun m3 hm3 => ?_⟩
          sym => fsteps_nogrp; ftactic =>
            apply wp_call_of_spec; apply hMapI; dsimp only [vals, Arg.val, lkExprMapInitSpec]
            refine ⟨_, by framecalc using hm3, fun m4 hm4 => ?_⟩
            sym => fsteps_nogrp; ftactic =>
              apply wp_call_of_spec; apply hMapI; dsimp only [vals, Arg.val, lkExprMapInitSpec]
              refine ⟨_, by framecalc using hm4, fun m5 hm5 => ?_⟩
              sym => fsteps_nogrp; ftactic =>
                apply wp_call_of_spec; apply hPsetI; dsimp only [vals, Arg.val, lkExprPsetInitSpec]
                refine ⟨_, by framecalc using hm5, fun m6 hm6 => ?_⟩
                sym => fsteps_nogrp; ftactic =>
                  apply wp_call_of_spec; apply hPsetI
                  dsimp only [vals, Arg.val, lkExprPsetInitSpec]
                  refine ⟨_, by framecalc using hm6, fun m7 hm7 => ?_⟩
                  sym => fsteps; ftactic =>
                    rename_i m8 hm8
                    have hng := hk m8 (by unfold lkTcStateInitPreNgen; framecalc using hm8)
                    refine wp_call_m hNgI lkNgenInitKernelFreshSpec_mono hng fun (ok, ()) _ hq => ?_
                    dsimp only at hq
                    by_cases h0 : ok = 0#32
                    · rw [ite_eq_left h0] at hq; subst h0; sym => fsteps
                    · rw [ite_eq_right h0] at hq; sym => fsteps
  · simp only [ite_eq_right he] at hm hk
    have hm0 : (region st 216 ⋆ (cell64 (env + 40#64) ver ⋆ R)) m := by framecalc using hm
    obtain ⟨w0, w8, w16, w208, hc⟩ := region216_split_tcState hm0; clear hm hm0
    sym => fsteps_nogrp; ftactic =>
      apply wp_call_of_spec; apply hMapI; dsimp only [vals, Arg.val, lkExprMapInitSpec]
      refine ⟨_, by framecalc, fun m1 hm1 => ?_⟩
      sym => fsteps_nogrp; ftactic =>
        apply wp_call_of_spec; apply hMapI; dsimp only [vals, Arg.val, lkExprMapInitSpec]
        refine ⟨_, by framecalc using hm1, fun m2 hm2 => ?_⟩
        sym => fsteps_nogrp; ftactic =>
          apply wp_call_of_spec; apply hMapI; dsimp only [vals, Arg.val, lkExprMapInitSpec]
          refine ⟨_, by framecalc using hm2, fun m3 hm3 => ?_⟩
          sym => fsteps_nogrp; ftactic =>
            apply wp_call_of_spec; apply hMapI; dsimp only [vals, Arg.val, lkExprMapInitSpec]
            refine ⟨_, by framecalc using hm3, fun m4 hm4 => ?_⟩
            sym => fsteps_nogrp; ftactic =>
              apply wp_call_of_spec; apply hMapI; dsimp only [vals, Arg.val, lkExprMapInitSpec]
              refine ⟨_, by framecalc using hm4, fun m5 hm5 => ?_⟩
              sym => fsteps_nogrp; ftactic =>
                apply wp_call_of_spec; apply hPsetI; dsimp only [vals, Arg.val, lkExprPsetInitSpec]
                refine ⟨_, by framecalc using hm5, fun m6 hm6 => ?_⟩
                sym => fsteps_nogrp; ftactic =>
                  apply wp_call_of_spec; apply hPsetI
                  dsimp only [vals, Arg.val, lkExprPsetInitSpec]
                  refine ⟨_, by framecalc using hm6, fun m7 hm7 => ?_⟩
                  sym => fsteps; ftactic =>
                    rename_i m8 hm8
                    have hng := hk m8 (by
                      unfold lkTcStateInitPreNgen lkTcEnvVerTag; rw [ite_eq_right he]
                      framecalc using hm8)
                    refine wp_call_m hNgI lkNgenInitKernelFreshSpec_mono hng fun (ok, ()) _ hq => ?_
                    dsimp only at hq
                    by_cases h0 : ok = 0#32
                    · rw [ite_eq_left h0] at hq; subst h0; sym => fsteps
                    · rw [ite_eq_right h0] at hq; sym => fsteps

theorem lk_tc_state_clear_caches_wp (Γ : Env)
    (hMapC : Γ.Has "lk_expr_map_clear" lkExprMapClearSpec)
    (hPsetC : Γ.Has "lk_expr_pset_clear" lkExprPsetClearSpec) :
    ∀ xs m Q X, lkTcStateClearCachesSpec xs m Q X →
      Func.wp Γ lk_tc_state_clear_caches.body xs m Q X := by
  dsimp [lk_tc_state_clear_caches]; rintro ⟨st, ⟨⟩⟩ m Q X ⟨rt, R, hm, h⟩
  unfold Func.wp lk_tc_state_clear_caches_body
  sym => fsteps_nogrp; ftactic =>
    refine wp_call_m hMapC lkExprMapClearSpec_mono h fun () _ h => ?_
    sym => fsteps_nogrp; ftactic =>
      refine wp_call_m hMapC lkExprMapClearSpec_mono h fun () _ h => ?_
      sym => fsteps_nogrp; ftactic =>
        refine wp_call_m hMapC lkExprMapClearSpec_mono h fun () _ h => ?_
        sym => fsteps_nogrp; ftactic =>
          refine wp_call_m hMapC lkExprMapClearSpec_mono h fun () _ h => ?_
          sym => fsteps_nogrp; ftactic =>
            refine wp_call_m hMapC lkExprMapClearSpec_mono h fun () _ h => ?_
            sym => fsteps_nogrp; ftactic =>
              refine wp_call_m hPsetC lkExprPsetClearSpec_mono h fun () _ h => ?_
              sym => fsteps_nogrp; ftactic =>
                apply wp_call_of_spec; apply hPsetC; exact h

theorem lk_tc_state_destroy_wp (Γ : Env)
    (hNgD : Γ.Has "lk_ngen_destroy" lkNgenDestroySpec)
    (hMapD : Γ.Has "lk_expr_map_destroy" lkExprMapDestroySpec)
    (hPsetD : Γ.Has "lk_expr_pset_destroy" lkExprPsetDestroySpec) :
    ∀ xs m Q X, lkTcStateDestroySpec xs m Q X → Func.wp Γ lk_tc_state_destroy.body xs m Q X := by
  dsimp [lk_tc_state_destroy]; rintro ⟨st, ⟨⟩⟩ m Q X ⟨rt, R, hm, h⟩
  unfold Func.wp lk_tc_state_destroy_body
  sym => fsteps_nogrp; ftactic =>
    refine wp_call_m hNgD lkNgenDestroySpec_mono h fun () _ h => ?_
    sym => fsteps_nogrp; ftactic =>
      refine wp_call_m hMapD lkExprMapDestroySpec_mono h fun () _ h => ?_
      sym => fsteps_nogrp; ftactic =>
        refine wp_call_m hMapD lkExprMapDestroySpec_mono h fun () _ h => ?_
        sym => fsteps_nogrp; ftactic =>
          refine wp_call_m hMapD lkExprMapDestroySpec_mono h fun () _ h => ?_
          sym => fsteps_nogrp; ftactic =>
            refine wp_call_m hMapD lkExprMapDestroySpec_mono h fun () _ h => ?_
            sym => fsteps_nogrp; ftactic =>
              refine wp_call_m hMapD lkExprMapDestroySpec_mono h fun () _ h => ?_
              sym => fsteps_nogrp; ftactic =>
                refine wp_call_m hPsetD lkExprPsetDestroySpec_mono h fun () _ h => ?_
                sym => fsteps_nogrp; ftactic =>
                  refine wp_call_m hPsetD lkExprPsetDestroySpec_mono h
                    fun () _ ⟨oe, ov, R1, hm1, hk1⟩ => ?_
                  clear hm R
                  sym => fsteps; ftactic => framecalc

theorem lk_tc_sync_env_wp (Γ : Env)
    (hClr : Γ.Has "lk_tc_state_clear_caches" lkTcStateClearCachesSpec) :
    ∀ xs m Q X, lkTcSyncEnvSpec xs m Q X → Func.wp Γ lk_tc_sync_env.body xs m Q X := by
  dsimp [lk_tc_sync_env]; rintro ⟨tc, ⟨⟩⟩ m Q X ⟨st, env, curVer, oldVer, R, hm, hbr⟩
  unfold Func.wp lk_tc_sync_env_body; dsimp only at hbr
  by_cases he : env = 0#64
  · rw [ite_eq_left he] at hm; rcases hm with ⟨rfl, hm0⟩; subst he
    simp only [lkTcEnvVerTag, ↓reduceIte] at hbr
    by_cases hveq : (0#64 : BitVec 64) = oldVer
    · rw [ite_eq_left hveq] at hbr; subst hveq; sym => fsteps
    · rw [ite_eq_right hveq] at hbr
      sym => fsteps; ftactic =>
        refine wp_call_m hClr lkTcStateClearCachesSpec_mono hbr fun () _ ⟨v1, R1, hm1, hk1⟩ => ?_
        clear hm0 R
        sym => fsteps; ftactic => framecalc
  · rw [ite_eq_right he] at hm
    simp only [lkTcEnvVerTag, ite_eq_right he] at hbr
    by_cases hveq : curVer ^^^ (env * 0x9E3779B97F4A7C15#64) = oldVer
    · rw [ite_eq_left hveq] at hbr; subst hveq; sym => fsteps
    · rw [ite_eq_right hveq] at hbr
      sym => fsteps; ftactic =>
        refine wp_call_m hClr lkTcStateClearCachesSpec_mono hbr fun () _ ⟨v1, R1, hm1, hk1⟩ => ?_
        clear hm R
        sym => fsteps; ftactic => framecalc

end

private theorem lkEngineWpState_std3_bundle : True := by
  let _ := @lk_expr_map_init_wp
  let _ := @lk_expr_map_clear_wp
  let _ := @lk_expr_map_destroy_wp
  let _ := @lk_expr_pset_init_wp
  let _ := @lk_expr_pset_clear_wp
  let _ := @lk_expr_pset_destroy_wp
  let _ := @lk_ngen_init_kernel_fresh_wp
  let _ := @lk_tc_vec_next_cap_wp
  let _ := @lk_tc_u64_vec_free_wp
  let _ := @lk_tc_u64_vec_alloc_wp
  let _ := @lk_tc_obj_vec_free_wp
  let _ := @lk_tc_u64_vec_fill_fwd_wp
  let _ := @lk_tc_u64_vec_fill_rev_wp
  let _ := @lk_tc_mk_app_slice_wp
  let _ := @lk_tc_state_init_wp
  let _ := @lk_tc_state_clear_caches_wp
  let _ := @lk_tc_state_destroy_wp
  let _ := @lk_tc_sync_env_wp
  trivial

#assert_std3 lkEngineWpState_std3_bundle

end LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpState
