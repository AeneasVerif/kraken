/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Flint.Src.Arb
public import LeanQbe.T.Examples.Flint.Spec.BigNumOom
public import LeanQbe.T.Examples.Flint.Spec.ArfOom
public import LeanQbe.T.Examples.Flint.Spec.ArbFull
public import LeanQbe.T.Examples.Flint.Proofs.ArfMath
public import LeanQbe.T.Examples.Flint.Proofs.ArfConv
public import LeanQbe.T.Examples.Flint.Proofs.ArbAlgMath
public import LeanQbe.T.Examples.Flint.Proofs.ArbCore
public import LeanQbe.T.Examples.Flint.Proofs.FrameCalcKit
import LeanQbe.T.Logic.Bytes
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalc.Std.Join
import LeanQbe.T.Logic.C0Grind
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.WPLemmas
import Kraken.Separation
import Init.Data.Rat.Lemmas
import Init.Grind.Ordered.Rat
import Init.Omega


/-!
# Spatial, Scratch, & Mag/Arb WP Helpers for `ArbArith` (`Proofs/ArbArithHelpers.lean`)

Shared FrameCalc spatial packing/unpacking, scratch-slot carving/collapsing, and read-snapshot
`mag_*` / `arb_is_finite` WP wrappers (`set_option framecalc.check true`, `<= std3`, `0` `sorry`)
used by `Proofs/ArbArith.lean`.
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.Flint.Proofs

open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.FC
open LeanQbe.T.FC.Ext
open LeanQbe.T.C0Grind
open LeanQbe.T.Std.BigNum
open LeanQbe.T.Std.BigNum.Proofs
open LeanQbe.T.Examples.Flint.Ref
open LeanQbe.T.Examples.Flint.Src.Arb
open LeanQbe.T.Examples.Flint.Spec
open scoped LeanQbe.T.FC LeanQbe.T.FC.Ext LeanQbe.T.C0Grind

public section

/-! ## Spatial, Scratch, & Arithmetic Helpers -/

theorem arith_arbAt_to_slot_sep {st : PoolState} {p : BitVec 64} {v : ArbVal}
    {R : Mem 64 → Prop} {m : Mem 64} (hm : (ArbAt st p v ⋆ R) m) : (ArbSlot p ⋆ R) m :=
  sep_mono (P' := ArbSlot p) (fun _ h => arb_at_to_slot h) hm

theorem arith_magAt_to_slot_sep {p : BitVec 64} {v : Option Rat}
    {R : Mem 64 → Prop} {m : Mem 64} (hm : (MagAt p v ⋆ R) m) : (MagSlot p ⋆ R) m :=
  sep_mono (P' := MagSlot p) (fun _ h => magAt_to_slot h) hm

theorem arbAt_mono_sep {st st' : PoolState} {p : BitVec 64} {v : ArbVal}
    {R : Mem 64 → Prop} {m : Mem 64} (hExt : st.Extends st') (hm : (ArbAt st p v ⋆ R) m) :
    (ArbAt st' p v ⋆ R) m :=
  sep_mono (P' := ArbAt st' p v) (fun _ h => ArbAt.mono hExt h) hm

theorem arbUnaryPre_mono_sep {st st' : PoolState} {res x : BitVec 64} {vx : ArbVal}
    {R : Mem 64 → Prop} {m : Mem 64} (hExt : st.Extends st')
    (hm : (ArbUnaryPre st res x vx ⋆ R) m) : (ArbUnaryPre st' res x vx ⋆ R) m := by
  refine sep_mono (P' := ArbUnaryPre st' res x vx) (fun _ h => ?_) hm
  unfold ArbUnaryPre at h ⊢
  by_cases heq : res = x
  · simp only [heq, ↓reduceIte] at h ⊢; exact ArbAt.mono hExt h
  · simp only [heq, ↓reduceIte] at h ⊢
    rw [sep_comm] at h ⊢; exact arbAt_mono_sep hExt h

theorem arbUnaryRest_mono_sep {st st' : PoolState} {res x : BitVec 64} {vx : ArbVal}
    {R : Mem 64 → Prop} {m : Mem 64} (hExt : st.Extends st')
    (hm : (ArbUnaryRest st res x vx ⋆ R) m) : (ArbUnaryRest st' res x vx ⋆ R) m :=
  sep_mono (P' := ArbUnaryRest st' res x vx) (fun _ h => ArbUnaryRest.mono hExt h) hm

theorem arbBinRest_mono_sep {st st' : PoolState} {res x y : BitVec 64} {vx vy : ArbVal}
    {R : Mem 64 → Prop} {m : Mem 64} (hExt : st.Extends st')
    (hm : (ArbBinRest st res x y vx vy ⋆ R) m) : (ArbBinRest st' res x y vx vy ⋆ R) m :=
  sep_mono (P' := ArbBinRest st' res x y vx vy) (fun _ h => ArbBinRest.mono hExt h) hm

theorem arbBinPre_mono_sep {st st' : PoolState} {res x y : BitVec 64} {vx vy : ArbVal}
    {R : Mem 64 → Prop} {m : Mem 64} (hExt : st.Extends st')
    (hm : (ArbBinPre st res x y vx vy ⋆ R) m) : (ArbBinPre st' res x y vx vy ⋆ R) m := by
  refine sep_mono (P' := ArbBinPre st' res x y vx vy) (fun m0 h => ?_) hm
  unfold ArbBinPre at h ⊢
  by_cases h1 : res = x
  · subst h1; simp only [↓reduceIte] at h ⊢
    by_cases h2 : res = y
    · subst h2; simp only [↓reduceIte] at h ⊢; exact ⟨h.1, ArbAt.mono hExt h.2⟩
    · simp only [h2, ↓reduceIte] at h ⊢
      have h' := arbAt_mono_sep hExt h; rw [sep_comm] at h' ⊢; exact arbAt_mono_sep hExt h'
  · simp only [h1, ↓reduceIte] at h ⊢
    by_cases h2 : res = y
    · subst h2; simp only [↓reduceIte] at h ⊢
      have h' := arbAt_mono_sep hExt h; rw [sep_comm] at h' ⊢; exact arbAt_mono_sep hExt h'
    · simp only [h2, ↓reduceIte] at h ⊢
      by_cases h3 : x = y
      · subst h3; simp only [↓reduceIte] at h ⊢
        exact ⟨h.1, by rw [sep_comm] at h ⊢; exact arbAt_mono_sep hExt h.2⟩
      · simp only [h3, ↓reduceIte] at h ⊢
        have h' := arbAt_mono_sep hExt (by framecalc using h : (ArbAt st x vx ⋆ _) m0)
        have h'' := arbAt_mono_sep hExt (by framecalc using h' : (ArbAt st y vy ⋆ _) m0)
        framecalc using h''

theorem arith_arbAt_to_region40_sep {st : PoolState} {p : BitVec 64} {v : ArbVal}
    {R : Mem 64 → Prop} {m : Mem 64} (hm : (ArbAt st p v ⋆ R) m) : (region p 40 ⋆ R) m :=
  sep_mono (P' := region p 40) (fun _ h => arbAt_to_region40 h) hm

theorem arith_arbSlot_to_region40_sep {p : BitVec 64}
    {R : Mem 64 → Prop} {m : Mem 64} (hm : (ArbSlot p ⋆ R) m) : (region p 40 ⋆ R) m :=
  sep_mono (P' := region p 40) (fun _ h => arb_slot_to_region40 h) hm

theorem arith_carve_mag2 {p : BitVec 64} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (region p 32 ⋆ R) m) : (MagSlot p ⋆ MagSlot (p + 16#64) ⋆ R) m := by
  have hsp : region p 32 = (region p 16 ⋆ region (p + 16#64) 16) :=
    region_split (a := p) (n1 := 16) (n2 := 16) (by decide)
  rw [hsp] at hm
  have h1 := sep_mono (P' := MagSlot p) (fun _ h => region16_to_magSlot h)
    (by framecalc using hm : (region p 16 ⋆ _) m)
  have h2 := sep_mono (P' := MagSlot (p + 16#64)) (fun _ h => region16_to_magSlot h)
    (by framecalc using h1 : (region (p + 16#64) 16 ⋆ _) m)
  framecalc using h2

theorem arith_collapse_mag2 {p : BitVec 64} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (MagSlot p ⋆ MagSlot (p + 16#64) ⋆ R) m) : (region p 32 ⋆ R) m := by
  have hsp : region p 32 = (region p 16 ⋆ region (p + 16#64) 16) :=
    region_split (a := p) (n1 := 16) (n2 := 16) (by decide)
  have h1 := magSlot_to_region16_sep (by framecalc using hm : (MagSlot p ⋆ _) m)
  have h2 := magSlot_to_region16_sep (by framecalc using h1 : (MagSlot (p + 16#64) ⋆ _) m)
  have h3 : ((region p 16 ⋆ region (p + 16#64) 16) ⋆ R) m := by framecalc using h2
  rwa [← hsp] at h3

theorem arith_carve_mag5 {p : BitVec 64} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (region p 80 ⋆ R) m) :
    (MagSlot p ⋆ MagSlot (p + 16#64) ⋆ MagSlot (p + 32#64) ⋆
      MagSlot (p + 48#64) ⋆ MagSlot (p + 64#64) ⋆ R) m := by
  have h1 := region_split (a := p) (n1 := 32) (n2 := 48) (by decide)
  have h2 := region_split (a := p + 32#64) (n1 := 32) (n2 := 16) (by decide)
  rw [show (80 : Nat) = 32 + 48 by decide, h1] at hm
  have hmA := arith_carve_mag2 (by framecalc using hm : (region p 32 ⋆ _) m)
  rw [show (48 : Nat) = 32 + 16 by decide, h2] at hmA
  have hmB := arith_carve_mag2 (by framecalc using hmA : (region (p + 32#64) 32 ⋆ _) m)
  simp only [BitVec.add_assoc, show (32#64 : BitVec 64) + 16#64 = 48#64 by decide,
    show (32#64 : BitVec 64) + 32#64 = 64#64 by decide] at hmB
  have hmC := sep_mono (P' := MagSlot (p + 64#64)) (fun _ h => region16_to_magSlot h)
    (by framecalc using hmB : (region (p + 64#64) 16 ⋆ _) m)
  framecalc using hmC

theorem arith_collapse_mag5 {p : BitVec 64} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (MagSlot p ⋆ MagSlot (p + 16#64) ⋆ MagSlot (p + 32#64) ⋆
      MagSlot (p + 48#64) ⋆ MagSlot (p + 64#64) ⋆ R) m) : (region p 80 ⋆ R) m := by
  have h1 := arith_collapse_mag2 (p := p)
    (by framecalc using hm : (MagSlot p ⋆ MagSlot (p + 16#64) ⋆ _) m)
  have h1a : (MagSlot (p + 32#64) ⋆ MagSlot (p + 32#64 + 16#64) ⋆
      (region p 32 ⋆ MagSlot (p + 64#64) ⋆ R)) m := by
    rw [BitVec.add_assoc, show (32#64 : BitVec 64) + 16#64 = 48#64 by decide]
    framecalc using h1
  have h2 := arith_collapse_mag2 (p := p + 32#64) h1a
  have h3 := magSlot_to_region16_sep (by framecalc using h2 : (MagSlot (p + 64#64) ⋆ _) m)
  have hsp2 := region_split (a := p + 32#64) (n1 := 32) (n2 := 16) (by decide)
  rw [BitVec.add_assoc, show (32#64 : BitVec 64) + 32#64 = 64#64 by decide] at hsp2
  have h4 : ((region (p + 32#64) 32 ⋆ region (p + 64#64) 16) ⋆ (region p 32 ⋆ R)) m := by
    framecalc using h3
  rw [← hsp2] at h4
  have hsp1 := region_split (a := p) (n1 := 32) (n2 := 48) (by decide)
  have h5 : ((region p 32 ⋆ region (p + 32#64) 48) ⋆ R) m := by framecalc using h4
  rwa [← hsp1] at h5

theorem arith_carve_mag6 {p : BitVec 64} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (region p 96 ⋆ R) m) :
    (MagSlot p ⋆ MagSlot (p + 16#64) ⋆ MagSlot (p + 32#64) ⋆
      MagSlot (p + 48#64) ⋆ MagSlot (p + 64#64) ⋆ MagSlot (p + 80#64) ⋆ R) m := by
  have hsp := region_split (a := p) (n1 := 80) (n2 := 16) (by decide)
  rw [show (96 : Nat) = 80 + 16 by decide, hsp] at hm
  have h1 := arith_carve_mag5 (by framecalc using hm : (region p 80 ⋆ _) m)
  have h2 := sep_mono (P' := MagSlot (p + 80#64)) (fun _ h => region16_to_magSlot h)
    (by framecalc using h1 : (region (p + 80#64) 16 ⋆ _) m)
  framecalc using h2

theorem arith_collapse_mag6 {p : BitVec 64} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (MagSlot p ⋆ MagSlot (p + 16#64) ⋆ MagSlot (p + 32#64) ⋆
      MagSlot (p + 48#64) ⋆ MagSlot (p + 64#64) ⋆ MagSlot (p + 80#64) ⋆ R) m) :
    (region p 96 ⋆ R) m := by
  have h1 := arith_collapse_mag5 (p := p) (by framecalc using hm :
    (MagSlot p ⋆ MagSlot (p + 16#64) ⋆ MagSlot (p + 32#64) ⋆
      MagSlot (p + 48#64) ⋆ MagSlot (p + 64#64) ⋆ _) m)
  have h2 := magSlot_to_region16_sep (by framecalc using h1 : (MagSlot (p + 80#64) ⋆ _) m)
  have hsp := region_split (a := p) (n1 := 80) (n2 := 16) (by decide)
  have h3 : ((region p 80 ⋆ region (p + 80#64) 16) ⋆ R) m := by framecalc using h2
  rwa [← hsp] at h3

theorem arith_carve_arb2 {p : BitVec 64} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (region p 80 ⋆ R) m) : (ArbSlot p ⋆ ArbSlot (p + 40#64) ⋆ R) m := by
  have hsp := region_split (a := p) (n1 := 40) (n2 := 40) (by decide)
  rw [show (80 : Nat) = 40 + 40 by decide, hsp] at hm
  have h1 := sep_mono (P' := ArbSlot p) (fun _ h => arb_region40_to_slot h)
    (by framecalc using hm : (region p 40 ⋆ _) m)
  have h2 := sep_mono (P' := ArbSlot (p + 40#64)) (fun _ h => arb_region40_to_slot h)
    (by framecalc using h1 : (region (p + 40#64) 40 ⋆ _) m)
  framecalc using h2

theorem arith_collapse_arb2 {p : BitVec 64} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (ArbSlot p ⋆ ArbSlot (p + 40#64) ⋆ R) m) : (region p 80 ⋆ R) m := by
  have h1 := arith_arbSlot_to_region40_sep (by framecalc using hm : (ArbSlot p ⋆ _) m)
  have h2 := arith_arbSlot_to_region40_sep (by framecalc using h1 : (ArbSlot (p + 40#64) ⋆ _) m)
  have hsp := region_split (a := p) (n1 := 40) (n2 := 40) (by decide)
  have h3 : ((region p 40 ⋆ region (p + 40#64) 40) ⋆ R) m := by framecalc using h2
  rwa [← hsp] at h3

theorem arith_carve_arb3 {p : BitVec 64} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (region p 120 ⋆ R) m) :
    (ArbSlot p ⋆ ArbSlot (p + 40#64) ⋆ ArbSlot (p + 80#64) ⋆ R) m := by
  have hsp := region_split (a := p) (n1 := 80) (n2 := 40) (by decide)
  rw [show (120 : Nat) = 80 + 40 by decide, hsp] at hm
  have h1 := arith_carve_arb2 (by framecalc using hm : (region p 80 ⋆ _) m)
  have h2 := sep_mono (P' := ArbSlot (p + 80#64)) (fun _ h => arb_region40_to_slot h)
    (by framecalc using h1 : (region (p + 80#64) 40 ⋆ _) m)
  framecalc using h2

theorem arith_collapse_arb3 {p : BitVec 64} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (ArbSlot p ⋆ ArbSlot (p + 40#64) ⋆ ArbSlot (p + 80#64) ⋆ R) m) :
    (region p 120 ⋆ R) m := by
  have h1 := arith_collapse_arb2 (p := p)
    (by framecalc using hm : (ArbSlot p ⋆ ArbSlot (p + 40#64) ⋆ _) m)
  have h2 := arith_arbSlot_to_region40_sep (by framecalc using h1 : (ArbSlot (p + 80#64) ⋆ _) m)
  have hsp := region_split (a := p) (n1 := 80) (n2 := 40) (by decide)
  have h3 : ((region p 80 ⋆ region (p + 80#64) 40) ⋆ R) m := by framecalc using h2
  rwa [← hsp] at h3

theorem bv64_sext1_mul16 :
    BitVec.signExtend 64 (1 : BitVec 32) * (16 : BitVec 64) = 16#64 := by decide
theorem bv64_sext2_mul16 :
    BitVec.signExtend 64 (2 : BitVec 32) * (16 : BitVec 64) = 32#64 := by decide
theorem bv64_sext3_mul16 :
    BitVec.signExtend 64 (3 : BitVec 32) * (16 : BitVec 64) = 48#64 := by decide
theorem bv64_sext4_mul16 :
    BitVec.signExtend 64 (4 : BitVec 32) * (16 : BitVec 64) = 64#64 := by decide
theorem bv64_sext5_mul16 :
    BitVec.signExtend 64 (5 : BitVec 32) * (16 : BitVec 64) = 80#64 := by decide
theorem bv64_sext1_mul40 :
    BitVec.signExtend 64 (1 : BitVec 32) * (40 : BitVec 64) = 40#64 := by decide
theorem bv64_sext2_mul40 :
    BitVec.signExtend 64 (2 : BitVec 32) * (40 : BitVec 64) = 80#64 := by decide

theorem magAt_unpack {p : BitVec 64} {v : Option Rat} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (MagAt p v ⋆ R) m) :
    ∃ man exp : BitVec 64, MagWord.Wf man exp ∧ MagWord.val man exp = v ∧
      (cell64 p man ⋆ cell64 (p + 8#64) exp ⋆ R) m := by
  obtain ⟨m1, m2, hu, hd, ⟨man, exp, hwf, hval, hm1⟩, hm2⟩ := sep_iff.mp hm
  have h := sep_iff.mpr ⟨m1, m2, hu, hd, hm1, hm2⟩
  exact ⟨man, exp, hwf, hval, by framecalc using h⟩

theorem magAt_pack {p man exp : BitVec 64} {v : Option Rat} {R : Mem 64 → Prop} {m : Mem 64}
    (hwf : MagWord.Wf man exp) (hval : MagWord.val man exp = v)
    (hm : (cell64 p man ⋆ cell64 (p + 8#64) exp ⋆ R) m) : (MagAt p v ⋆ R) m := by
  obtain ⟨m1, m2, hu, hd, hm1, hm2⟩ :=
    sep_iff.mp (by framecalc using hm : ((cell64 p man ⋆ cell64 (p + 8#64) exp) ⋆ R) m)
  exact sep_iff.mpr ⟨m1, m2, hu, hd, ⟨man, exp, hwf, hval, hm1⟩, hm2⟩

theorem magWord_val_normal {man exp : BitVec 64}
    (h0 : man ≠ 0#64) (hfin : man ≠ magInfMan) :
    MagWord.val man exp = some (dyadicVal (man.toNat : Int) (exp.toInt - 30)) := by
  unfold MagWord.val; simp [h0, hfin]

theorem magWord_wf_normal {man exp : BitVec 64}
    (hwf : MagWord.Wf man exp) (h0 : man ≠ 0#64) (hfin : man ≠ magInfMan) :
    magLimbMin ≤ man.toNat ∧ man.toNat < magLimbTop ∧
    -magExpBound ≤ exp.toInt ∧ exp.toInt ≤ magExpBound := by
  rcases hwf with ⟨rfl, _⟩ | ⟨rfl, _⟩ | h
  · exact absurd rfl h0
  · exact absurd rfl hfin
  · exact h

theorem wp_group_fwd_i64 {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {J : Cont [i64]} {P : BitVec 64 → Mem 64 → Prop}
    (hJ : ∀ v m', P v m' → J (v, ()) m')
    {body : Tup Cont [[i64]] → Expr Val Cont rs} {m : Mem 64}
    (h : ∀ J' : Cont [i64], (∀ v m', P v m' → J' (v, ()) m') →
      wp Γ Q X (body (J', ())) m) :
    wp Γ Q X (Expr.group (sig := [[i64]])
      (fun _ => Blocks.cons (fun p => Expr.jump J (Arg.var p.1, ())) Blocks.nil) body) m :=
  wp_join_vars1 (t1 := i64) P
    (fun _ v m' hp => by dsimp only [Blocks.get_here]; wp_unfold; exact hJ v m' hp) h

theorem wp_group_fwd0 {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {J : Cont []} {P : Mem 64 → Prop}
    (hJ : ∀ m', P m' → J () m')
    {body : Tup Cont [[]] → Expr Val Cont rs} {m : Mem 64}
    (h : ∀ J' : Cont [], (∀ m', P m' → J' () m') → wp Γ Q X (body (J', ())) m) :
    wp Γ Q X (Expr.group (sig := [[]])
      (fun _ => Blocks.cons (fun _ => Expr.jump J ()) Blocks.nil) body) m :=
  wp_join0 P (fun _ m' hp => by dsimp only [Blocks.get_here]; wp_unfold; exact hJ m' hp) h

theorem arbSlot_ne_arbAt {st : PoolState} {p q : BitVec 64} {v : ArbVal}
    {R : Mem 64 → Prop} {m : Mem 64} (hm : (ArbSlot p ⋆ ArbAt st q v ⋆ R) m) : p ≠ q := by
  intro heq; subst heq
  have hs := arb_slot_unpack (by framecalc using hm : (ArbSlot p ⋆ _) m)
  obtain ⟨_, _, _, ha⟩ := arb_at_unpack (by framecalc using hs : (ArbAt st p v ⋆ _) m)
  obtain ⟨_, _, _, hu⟩ := arfSlot_unpack (by framecalc using ha : (ArfSlot p ⋆ _) m)
  obtain ⟨_, _, _, _, hv⟩ := arfAt_unpack (by framecalc using hu : (ArfAt st p _ ⋆ _) m)
  exact sep_cell64_disjoint (by framecalc using hv : (cell64 p _ ⋆ cell64 p _ ⋆ _) m)

theorem arbAt_ne_arbAt {st : PoolState} {p q : BitVec 64} {vp vq : ArbVal}
    {R : Mem 64 → Prop} {m : Mem 64} (hm : (ArbAt st p vp ⋆ ArbAt st q vq ⋆ R) m) : p ≠ q :=
  arbSlot_ne_arbAt (by
    have h := arith_arbAt_to_slot_sep (by framecalc using hm : (ArbAt st p vp ⋆ (ArbAt st q vq ⋆
      R)) m)
    framecalc using h : (ArbSlot p ⋆ ArbAt st q vq ⋆ R) m)

theorem arbUnaryPre_to_binPre_fresh_y {st : PoolState} {res x y : BitVec 64}
    {vx vy : ArbVal} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (ArbUnaryPre st res x vx ⋆ ArbAt st y vy ⋆ R) m) :
    (ArbBinPre st res x y vx vy ⋆ R) m ∧
    (∀ st' m' P, (ArbBinRest st' res x y vx vy ⋆ P) m' →
      (ArbUnaryRest st' res x vx ⋆ ArbAt st' y vy ⋆ P) m') := by
  unfold ArbUnaryPre at hm; unfold ArbBinPre ArbBinRest ArbUnaryRest
  by_cases h1 : res = x
  · subst h1; simp only [↓reduceIte] at hm ⊢
    have h2 : res ≠ y := arbAt_ne_arbAt hm
    simp only [h2, ↓reduceIte]
    exact ⟨hm, fun _ _ _ h => by framecalc using h⟩
  · simp only [h1, ↓reduceIte] at hm ⊢
    have h2 : res ≠ y := arbSlot_ne_arbAt
      (by framecalc using hm : (ArbSlot res ⋆ ArbAt st y vy ⋆ _) m)
    have h3 : x ≠ y := arbAt_ne_arbAt
      (by framecalc using hm : (ArbAt st x vx ⋆ ArbAt st y vy ⋆ _) m)
    simp only [h2, h3, ↓reduceIte]
    exact ⟨by framecalc using hm, fun _ _ _ h => by framecalc using h⟩

theorem arbUnaryPre_to_binPre_fresh_x {st : PoolState} {res x y : BitVec 64}
    {vx vy : ArbVal} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (ArbUnaryPre st res y vy ⋆ ArbAt st x vx ⋆ R) m) :
    (ArbBinPre st res x y vx vy ⋆ R) m ∧
    (∀ st' m' P, (ArbBinRest st' res x y vx vy ⋆ P) m' →
      (ArbUnaryRest st' res y vy ⋆ ArbAt st' x vx ⋆ P) m') := by
  unfold ArbUnaryPre at hm; unfold ArbBinPre ArbBinRest ArbUnaryRest
  by_cases h2 : res = y
  · subst h2; simp only [↓reduceIte] at hm ⊢
    have h1 : res ≠ x := arbAt_ne_arbAt hm
    simp only [h1, ↓reduceIte]
    exact ⟨by framecalc using hm, fun _ _ _ h => by framecalc using h⟩
  · simp only [h2, ↓reduceIte] at hm ⊢
    have h1 : res ≠ x := arbSlot_ne_arbAt
      (by framecalc using hm : (ArbSlot res ⋆ ArbAt st x vx ⋆ _) m)
    have h3 : x ≠ y := (arbAt_ne_arbAt
      (by framecalc using hm : (ArbAt st y vy ⋆ ArbAt st x vx ⋆ _) m)).symm
    simp only [h1, h3, ↓reduceIte]
    exact ⟨by framecalc using hm, fun _ _ _ h => by framecalc using h⟩

theorem arbBinPre_to_fresh_unary_x {st : PoolState} {w res x y : BitVec 64}
    {vx vy : ArbVal} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (ArbSlot w ⋆ ArbBinPre st res x y vx vy ⋆ R) m) :
    ∃ Extra : PoolState → Mem 64 → Prop,
      (∀ st1 st2 m', st1.Extends st2 → Extra st1 m' → Extra st2 m') ∧
      (ArbUnaryPre st w x vx ⋆ Extra st ⋆ R) m ∧
      (∀ st' m' P, (ArbUnaryRest st' w x vx ⋆ Extra st' ⋆ P) m' →
        (ArbBinPre st' res x y vx vy ⋆ P) m') := by
  unfold ArbBinPre at hm ⊢; unfold ArbUnaryPre ArbUnaryRest
  by_cases h1 : res = x
  · subst h1; simp only [↓reduceIte] at hm ⊢
    by_cases h2 : res = y
    · subst h2; simp only [↓reduceIte] at hm ⊢
      let Qx : Mem 64 → Prop := fun m => vx = vy ∧ ArbAt st res vx m
      change (ArbSlot w ⋆ Qx ⋆ R) m at hm
      obtain ⟨ma, mb, hu, hd, ⟨rfl, hma⟩, hmb⟩ :=
        sep_iff.mp (by framecalc using hm : (Qx ⋆ (ArbSlot w ⋆ R)) m)
      have h0 : (ArbSlot w ⋆ ArbAt st res vx ⋆ R) m := by
        have ht : (ArbAt st res vx ⋆ (ArbSlot w ⋆ R)) m := sep_iff.mpr ⟨ma, mb, hu, hd, hma, hmb⟩
        framecalc using ht
      have hw : w ≠ res := arbSlot_ne_arbAt h0
      simp only [hw, ↓reduceIte]
      refine ⟨fun _ => emp, fun _ _ _ _ h => h,
        by dsimp only; framecalc using h0, fun st' m' P hm' => ?_⟩
      dsimp only at hm'
      obtain ⟨mc, md, huc, hdc, hmc, hmd⟩ :=
        sep_iff.mp (by framecalc using hm' : (ArbAt st' res vx ⋆ P) m')
      exact sep_iff.mpr ⟨mc, md, huc, hdc, ⟨trivial, hmc⟩, hmd⟩
    · simp only [h2, ↓reduceIte] at hm ⊢
      have hw : w ≠ res := arbSlot_ne_arbAt
        (by framecalc using hm : (ArbSlot w ⋆ ArbAt st res vx ⋆ _) m)
      simp only [hw, ↓reduceIte]
      exact ⟨fun st' => ArbAt st' y vy, fun _ _ _ hE h => ArbAt.mono hE h,
        by dsimp only; framecalc using hm,
        fun _ _ _ hm' => by dsimp only at hm'; framecalc using hm'⟩
  · simp only [h1, ↓reduceIte] at hm ⊢
    by_cases h2 : res = y
    · subst h2; simp only [↓reduceIte] at hm ⊢
      have hw : w ≠ x := arbSlot_ne_arbAt
        (by framecalc using hm : (ArbSlot w ⋆ ArbAt st x vx ⋆ _) m)
      simp only [hw, ↓reduceIte]
      exact ⟨fun st' => ArbAt st' res vy, fun _ _ _ hE h => ArbAt.mono hE h,
        by dsimp only; framecalc using hm,
        fun _ _ _ hm' => by dsimp only at hm'; framecalc using hm'⟩
    · simp only [h2, ↓reduceIte] at hm ⊢
      by_cases h3 : x = y
      · subst h3; simp only [↓reduceIte] at hm ⊢
        let Qx : Mem 64 → Prop := fun m => vx = vy ∧ (ArbSlot res ⋆ ArbAt st x vx) m
        change (ArbSlot w ⋆ Qx ⋆ R) m at hm
        obtain ⟨ma, mb, hu, hd, ⟨rfl, hma⟩, hmb⟩ :=
          sep_iff.mp (by framecalc using hm : (Qx ⋆ (ArbSlot w ⋆ R)) m)
        have h0 : (ArbSlot w ⋆ ArbAt st x vx ⋆ ArbSlot res ⋆ R) m := by
          have ht : ((ArbSlot res ⋆ ArbAt st x vx) ⋆ (ArbSlot w ⋆ R)) m :=
            sep_iff.mpr ⟨ma, mb, hu, hd, hma, hmb⟩
          framecalc using ht
        have hw : w ≠ x := arbSlot_ne_arbAt
          (by framecalc using h0 : (ArbSlot w ⋆ ArbAt st x vx ⋆ _) m)
        simp only [hw, ↓reduceIte]
        refine ⟨fun _ => ArbSlot res, fun _ _ _ _ h => h, by dsimp only; framecalc using h0,
          fun st' m' P hm' => ?_⟩
        dsimp only at hm'
        obtain ⟨mc, md, huc, hdc, hmc, hmd⟩ := sep_iff.mp
          (by framecalc using hm' : ((ArbSlot res ⋆ ArbAt st' x vx) ⋆ P) m')
        exact sep_iff.mpr ⟨mc, md, huc, hdc, ⟨trivial, hmc⟩, hmd⟩
      · simp only [h3, ↓reduceIte] at hm ⊢
        have hw : w ≠ x := arbSlot_ne_arbAt
          (by framecalc using hm : (ArbSlot w ⋆ ArbAt st x vx ⋆ _) m)
        simp only [hw, ↓reduceIte]
        exact ⟨fun st' => ArbSlot res ⋆ ArbAt st' y vy,
          fun _ st2 _ hE h => by
            dsimp only at h ⊢; rw [sep_comm] at h ⊢; exact arbAt_mono_sep hE h,
          by dsimp only; framecalc using hm,
          fun _ _ _ hm' => by dsimp only at hm'; framecalc using hm'⟩

theorem arbBinPre_to_fresh_unary_y {st : PoolState} {w res x y : BitVec 64}
    {vx vy : ArbVal} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (ArbSlot w ⋆ ArbBinPre st res x y vx vy ⋆ R) m) :
    ∃ Extra : PoolState → Mem 64 → Prop,
      (∀ st1 st2 m', st1.Extends st2 → Extra st1 m' → Extra st2 m') ∧
      (ArbUnaryPre st w y vy ⋆ Extra st ⋆ R) m ∧
      (∀ st' m' P, (ArbUnaryRest st' w y vy ⋆ Extra st' ⋆ P) m' →
        (ArbBinPre st' res x y vx vy ⋆ P) m') := by
  have hcomm : ∀ (st' : PoolState) (m' : Mem 64),
      ArbBinPre st' res x y vx vy m' ↔ ArbBinPre st' res y x vy vx m' := by
    intro st' m'; unfold ArbBinPre
    by_cases h1 : res = x <;> by_cases h2 : res = y
    · subst h1; subst h2; simp only [↓reduceIte]; constructor <;>
        (rintro ⟨heq, h⟩; exact ⟨heq.symm, heq ▸ h⟩)
    · subst h1; simp only [h2, ↓reduceIte]
    · subst h2; simp only [h1, ↓reduceIte]
    · by_cases h3 : x = y
      · subst h3; simp only [h1, ↓reduceIte]
        constructor <;> (rintro ⟨heq, hm'⟩; exact ⟨heq.symm, heq ▸ hm'⟩)
      · have h3' : y ≠ x := fun h => h3 h.symm
        simp only [h1, h2, h3, h3', ↓reduceIte]
        constructor <;> intro h <;> framecalc using h
  have hm' := sep_mono (P' := ArbBinPre st res y x vy vx) (fun _ h => (hcomm st _).mp h)
    (by framecalc using hm : (ArbBinPre st res x y vx vy ⋆ _) m)
  obtain ⟨Ex, hmono, hpre, hback⟩ := arbBinPre_to_fresh_unary_x
    (by framecalc using hm' : (ArbSlot w ⋆ ArbBinPre st res y x vy vx ⋆ R) m)
  exact ⟨Ex, hmono, hpre, fun st' m' P hp =>
    sep_mono (P' := ArbBinPre st' res x y vx vy)
      (fun _ h => (hcomm st' _).mpr h) (hback st' m' P hp)⟩

theorem arbUnaryPre_to_fresh_set {st : PoolState} {w res x : BitVec 64} {vx : ArbVal}
    {R : Mem 64 → Prop} {m : Mem 64} (hm : (ArbSlot w ⋆ ArbUnaryPre st res x vx ⋆ R) m) :
    ∃ Extra : Mem 64 → Prop,
      (ArbUnaryPre st w x vx ⋆ Extra ⋆ R) m ∧
      (∀ m' P, (ArbUnaryRest st w x vx ⋆ Extra ⋆ P) m' →
        (ArbSlot res ⋆ ArbUnaryRest st res x vx ⋆ P) m') := by
  unfold ArbUnaryPre at hm ⊢; unfold ArbUnaryRest
  by_cases h1 : res = x
  · subst h1; simp only [↓reduceIte] at hm ⊢
    have hw : w ≠ res := arbSlot_ne_arbAt hm
    simp only [hw, ↓reduceIte]
    exact ⟨emp, by framecalc using hm, fun m' _ hp => by
      have h := arith_arbAt_to_slot_sep (by framecalc using hp : (ArbAt st res vx ⋆ _) m')
      framecalc using h⟩
  · simp only [h1, ↓reduceIte] at hm ⊢
    have hw : w ≠ x := arbSlot_ne_arbAt (by framecalc using hm : (ArbSlot w ⋆ ArbAt st x vx ⋆ _) m)
    simp only [hw, ↓reduceIte]
    exact ⟨ArbSlot res, by framecalc using hm, fun _ _ hp => by framecalc using hp⟩

theorem magLe_add_trans {a b c d : Option Rat}
    (h1 : magLe a b) (h2 : magLe (magAddOpt b c) d) : magLe (magAddOpt a c) d := by
  cases d with
  | none => trivial
  | some qd =>
    cases b with
    | none => cases c <;> simp [magAddOpt, magLe] at h2
    | some qb =>
      cases a with
      | none => simp [magLe] at h1
      | some qa =>
        cases c with
        | none => simp [magAddOpt, magLe] at h2
        | some qc => simp only [magAddOpt, magLe] at h1 h2 ⊢; grind

theorem arith_magWord_val_nonneg_opt {p : BitVec 64} {v : Option Rat} {R : Mem 64 → Prop}
    {m : Mem 64} (hm : (MagAt p v ⋆ R) m) : ∀ q, v = some q → 0 ≤ q := by
  intro q hq
  obtain ⟨man, exp, hwf, hval, _, _⟩ := MagReads.load_pair (MagReads.of_magAt hm)
  exact magVal_nonneg hwf (hval.trans hq)

theorem arf_cmp_abs_mag_ge_zero_iff {rc : BitVec 64} {q r : Rat}
    (hspec : (rc = BitVec.ofInt 64 (-1) ↔ q.abs < r) ∧
      (rc = 0#64 ↔ q.abs = r) ∧ (rc = 1#64 ↔ r < q.abs)) :
    (0 ≤ rc.toInt ↔ r ≤ q.abs) ∧ (rc.toInt < 0 ↔ q.abs < r) := by
  have hcases : rc = BitVec.ofInt 64 (-1) ∨ rc = 0#64 ∨ rc = 1#64 := by
    by_cases h1 : q.abs < r
    · exact Or.inl (hspec.1.mpr h1)
    · by_cases h2 : q.abs = r
      · exact Or.inr (Or.inl (hspec.2.1.mpr h2))
      · exact Or.inr (Or.inr (hspec.2.2.mpr (by grind)))
  rcases hcases with rfl | rfl | rfl
  · have hlt := hspec.1.mp rfl
    have hi : (BitVec.ofInt 64 (-1)).toInt = -1 := by decide
    rw [hi]; exact ⟨by simp [show ¬ r ≤ q.abs by grind], by simp [hlt]⟩
  · have heq := hspec.2.1.mp rfl
    have hi : (0#64 : BitVec 64).toInt = 0 := by decide
    rw [hi]; exact ⟨by simp [heq], by simp [heq, Rat.lt_irrefl]⟩
  · have hgt := hspec.2.2.mp rfl
    have hi : (1#64 : BitVec 64).toInt = 1 := by decide
    rw [hi]; exact ⟨by simp [Rat.le_of_lt hgt], by simp [show ¬ q.abs < r by grind]⟩

theorem arith_cSqrt_zero : cSqrt 0 = 0 := cSqrt_zero_eq

theorem magWord_clamp_emin_safe {man exp : BitVec 64} {q : Rat}
    (hwf : MagWord.Wf man exp) (hval : MagWord.val man exp = some q)
    (hmNz : man ≠ 0#64) (hlt : exp.toInt < (-arfExpBound + 32)) :
    let eSafe : BitVec 64 := BitVec.ofInt 64 (-arfExpBound + 32)
    let mMin : BitVec 64 := BitVec.ofNat 64 magLimbMin
    MagWord.Wf mMin eSafe ∧
    ∃ q' : Rat, MagWord.val mMin eSafe = some q' ∧ q ≤ q' ∧ 0 ≤ q' ∧
      eSafe.toInt = -arfExpBound + 32 ∧
      q' = dyadicVal (mMin.toNat : Int) (eSafe.toInt - 30) := by
  dsimp only
  have hfin : man ≠ magInfMan := fun h => by
    have := (magWord_val_is_inf_iff hwf).mpr h; rw [hval] at this; cases this
  have hbound : magLimbMin ≤ man.toNat ∧ man.toNat < magLimbTop ∧
      -magExpBound ≤ exp.toInt ∧ exp.toInt ≤ magExpBound := by
    rcases hwf with ⟨h0, _⟩ | ⟨hi, _⟩ | hnorm
    · exact absurd h0 hmNz
    · exact absurd hi hfin
    · exact hnorm
  have heSafe : (BitVec.ofInt 64 (-arfExpBound + 32)).toInt = -arfExpBound + 32 := by
    unfold arfExpBound; decide
  have hmMinN : (BitVec.ofNat 64 magLimbMin).toNat = magLimbMin := by
    unfold magLimbMin; decide
  obtain ⟨hwf', hval'⟩ := magWord_wf_val_of_norm (man := BitVec.ofNat 64 magLimbMin)
    (exp := BitVec.ofInt 64 (-arfExpBound + 32))
    (by rw [hmMinN]; exact Nat.le_refl _) (by rw [hmMinN]; unfold magLimbMin magLimbTop; decide)
    (by rw [heSafe]; unfold arfExpBound magExpBound; omega)
    (by rw [heSafe]; unfold arfExpBound magExpBound; omega)
  have hqEq : q = dyadicVal (man.toNat : Int) (exp.toInt - 30) := by
    have h1 : MagWord.val man exp = some (dyadicVal (man.toNat : Int) (exp.toInt - 30)) := by
      unfold MagWord.val; simp [hmNz, hfin]
    exact Option.some.inj (hval.symm.trans h1)
  let q' : Rat := dyadicVal ((BitVec.ofNat 64 magLimbMin).toNat : Int)
    ((BitVec.ofInt 64 (-arfExpBound + 32)).toInt - 30)
  have hqLe : q ≤ q' := by
    rw [hqEq]; dsimp only [q']; rw [heSafe, hmMinN]
    have h1 : dyadicVal (man.toNat : Int) (exp.toInt - 30) ≤
        dyadicVal (magLimbTop : Int) (exp.toInt - 30) :=
      dyadicVal_mono_mant (by omega) _
    have h2 : dyadicVal (magLimbTop : Int) (exp.toInt - 30) = dyadicVal 1 exp.toInt := by
      have ht : (magLimbTop : Int) = ((1 * 2 ^ 30 : Nat) : Int) := by decide
      rw [ht, show exp.toInt - 30 = exp.toInt - (30 : Nat) by omega]
      exact dyadicVal_shift_left 1 30 exp.toInt
    have h3 : dyadicVal 1 exp.toInt ≤ dyadicVal 1 (-arfExpBound + 31) :=
      dyadicVal_mono_exp (by omega) (by omega)
    have h4 : dyadicVal 1 (-arfExpBound + 31) =
        dyadicVal (magLimbMin : Int) ((-arfExpBound + 32) - 30) := by
      have ht : (magLimbMin : Int) = ((1 * 2 ^ 29 : Nat) : Int) := by decide
      rw [ht, show (-arfExpBound + 32) - 30 = (-arfExpBound + 31) - (29 : Nat) by omega]
      exact (dyadicVal_shift_left 1 29 (-arfExpBound + 31)).symm
    exact Rat.le_trans h1 (h2 ▸ Rat.le_trans h3 (h4 ▸ Rat.le_refl))
  exact ⟨hwf', q', hval', hqLe, magVal_nonneg hwf' hval', heSafe, rfl⟩

theorem arith_wp_mag_add_reads {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {z x y : BitVec 64} {vx vy : Option Rat} {R : Mem 64 → Prop} {m : Mem 64}
    (hMagAdd : Γ.Has "mag_add" magAddSpec)
    (hx : MagReads m x vx) (hy : MagReads m y vy) (hm : (MagSlot z ⋆ R) m)
    {k : Tup Val [] → Expr Val Cont rs}
    (hK : ∀ vz m', magLe (magAddOpt vx vy) vz → (MagAt z vz ⋆ R) m' → wp Γ Q X (k ()) m') :
    wp Γ Q X (Expr.call (as := [i64, i64, i64]) (bs := []) "mag_add"
      (Arg.var z, Arg.var x, Arg.var y, ()) k) m := by
  obtain ⟨xm, xe, hwfx, hvalx, hldx0, hldx1⟩ := MagReads.load_pair hx
  obtain ⟨ym, ye, hwfy, hvaly, hldy0, hldy1⟩ := MagReads.load_pair hy
  refine wp_call_spec hMagAdd ?_; dsimp only [vals, Arg.val]
  refine ⟨xm, xe, ym, ye, R, hldx0, hldx1, hldy0, hldy1, hwfx, hwfy, hm,
    fun vz m' hle hm' => ?_⟩
  rw [hvalx, hvaly] at hle; exact hK vz m' hle hm'

theorem arith_wp_mag_mul_reads {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {z x y : BitVec 64} {vx vy : Option Rat} {R : Mem 64 → Prop} {m : Mem 64}
    (hMagMul : Γ.Has "mag_mul" magMulSpec)
    (hx : MagReads m x vx) (hy : MagReads m y vy) (hm : (MagSlot z ⋆ R) m)
    {k : Tup Val [] → Expr Val Cont rs}
    (hK : ∀ vz m', magLe (magMulOpt vx vy) vz → (MagAt z vz ⋆ R) m' → wp Γ Q X (k ()) m') :
    wp Γ Q X (Expr.call (as := [i64, i64, i64]) (bs := []) "mag_mul"
      (Arg.var z, Arg.var x, Arg.var y, ()) k) m := by
  obtain ⟨xm, xe, hwfx, hvalx, hldx0, hldx1⟩ := MagReads.load_pair hx
  obtain ⟨ym, ye, hwfy, hvaly, hldy0, hldy1⟩ := MagReads.load_pair hy
  refine wp_call_spec hMagMul ?_; dsimp only [vals, Arg.val]
  refine ⟨xm, xe, ym, ye, R, hldx0, hldx1, hldy0, hldy1, hwfx, hwfy, hm,
    fun vz m' hle hm' => ?_⟩
  rw [hvalx, hvaly] at hle; exact hK vz m' hle hm'

theorem arith_wp_mag_div_reads {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {z x y : BitVec 64} {vx vy : Option Rat} {R : Mem 64 → Prop} {m : Mem 64}
    (hMagDiv : Γ.Has "mag_div" magDivSpec)
    (hx : MagReads m x vx) (hy : MagReads m y vy) (hm : (MagSlot z ⋆ R) m)
    {k : Tup Val [] → Expr Val Cont rs}
    (hK : ∀ vz m', magLe (magDivOpt vx vy) vz → (MagAt z vz ⋆ R) m' → wp Γ Q X (k ()) m') :
    wp Γ Q X (Expr.call (as := [i64, i64, i64]) (bs := []) "mag_div"
      (Arg.var z, Arg.var x, Arg.var y, ()) k) m := by
  obtain ⟨xm, xe, hwfx, hvalx, hldx0, hldx1⟩ := MagReads.load_pair hx
  obtain ⟨ym, ye, hwfy, hvaly, hldy0, hldy1⟩ := MagReads.load_pair hy
  refine wp_call_spec hMagDiv ?_; dsimp only [vals, Arg.val]
  refine ⟨xm, xe, ym, ye, R, hldx0, hldx1, hldy0, hldy1, hwfx, hwfy, hm,
    fun vz m' hle hm' => ?_⟩
  rw [hvalx, hvaly] at hle; exact hK vz m' hle hm'

theorem wp_mag_sub_lower_reads {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {z x y : BitVec 64} {vx vy : Option Rat} {R : Mem 64 → Prop} {m : Mem 64}
    (hMagSubL : Γ.Has "mag_sub_lower" magSubLowerSpec)
    (hx : MagReads m x vx) (hy : MagReads m y vy) (hm : (MagSlot z ⋆ R) m)
    {k : Tup Val [] → Expr Val Cont rs}
    (hK : ∀ vz m', magLe vz (magSubLowerOpt vx vy) → (MagAt z vz ⋆ R) m' → wp Γ Q X (k ()) m') :
    wp Γ Q X (Expr.call (as := [i64, i64, i64]) (bs := []) "mag_sub_lower"
      (Arg.var z, Arg.var x, Arg.var y, ()) k) m := by
  obtain ⟨xm, xe, hwfx, hvalx, hldx0, hldx1⟩ := MagReads.load_pair hx
  obtain ⟨ym, ye, hwfy, hvaly, hldy0, hldy1⟩ := MagReads.load_pair hy
  refine wp_call_spec hMagSubL ?_; dsimp only [vals, Arg.val]
  refine ⟨xm, xe, ym, ye, R, hldx0, hldx1, hldy0, hldy1, hwfx, hwfy, hm,
    fun vz m' hle hm' => ?_⟩
  rw [hvalx, hvaly] at hle; exact hK vz m' hle hm'

theorem wp_arb_normalize_fin {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {st : PoolState} {res : BitVec 64} {v : ArbVal} {R : Mem 64 → Prop} {m : Mem 64}
    (hFin : Γ.Has "arb_is_finite" arbIsFiniteFullSpec)
    (hIndet : Γ.Has "arb_indeterminate" arbIndeterminateSpec)
    (hwf : st.Wf) (hm : (ArbAt st res v ⋆ R) m)
    {k : Expr Val Cont rs}
    (hK : ∀ m', (ArbAt st res v ⋆ R) m' → wp Γ Q X k m') :
    wp Γ Q X (Expr.group (sig := [[]])
      (fun _ => Blocks.cons (fun _ => k) Blocks.nil)
      (fun Js =>
        Expr.call (as := [i64]) (bs := [i64]) "arb_is_finite" (Arg.var res, ()) fun p =>
          Expr.let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.eq i64 Ty.bool (by decide),
                      args := (Arg.var p.1, Arg.imm 0, ()) } fun p =>
            Expr.jnz (Arg.var p.1)
              (Expr.call (as := [i64]) (bs := []) "arb_indeterminate" (Arg.var res, ()) fun _ =>
                Expr.jump Js.1 ())
              (Expr.jump Js.1 ()))) m := by
  refine wp_join0 (fun m' => (ArbAt st res v ⋆ R) m') (fun _ m' hm' => by
    dsimp only [Blocks.get_here]; exact hK m' hm') ?_
  intro _ hJ
  refine wp_call_spec hFin ?_; dsimp only [vals, Arg.val]
  refine ⟨st, v, hwf, ArbReads.of_arbAt hm, ?_⟩; dsimp only
  fbranch hnf _hf
  · have hvI : v = .indet := by
      cases v with | indet => rfl | ball _ => simp [ArbVal.isFinite] at hnf
    subst hvI
    refine wp_call_spec hIndet ?_; dsimp only [vals, Arg.val]
    exact ⟨st, R, hwf, arith_arbAt_to_slot_sep hm, fun m' hm' => by dsimp only; exact hJ m' hm'⟩
  · exact hJ m hm


end

end LeanQbe.T.Examples.Flint.Proofs
