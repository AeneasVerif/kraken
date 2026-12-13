/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Flint.Src.Ca
public import LeanQbe.T.Examples.Flint.Spec.CaFull
public import LeanQbe.T.Examples.Flint.Proofs.CaMath
public import LeanQbe.T.Examples.Flint.Proofs.CaHeap
public import LeanQbe.T.Examples.Flint.Proofs.CaFieldCore
public import LeanQbe.T.Examples.Flint.Proofs.CaCore
public import LeanQbe.T.Examples.Flint.Proofs.CaArith
public import LeanQbe.T.Examples.Flint.Proofs.CaArithOps
public import LeanQbe.T.Examples.Flint.Proofs.CaArithInv
import LeanQbe.T.Examples.Flint.Proofs.RealAlgebra
import LeanQbe.T.Examples.Flint.Proofs.RealGrind
import LeanQbe.T.Logic.Bytes
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.Std.Index64
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalc.Std.Join
import LeanQbe.T.Logic.C0Grind
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.WPLemmas
import Kraken.Separation
import Init.Omega
import Init.Grind.Ordered.Rat

/-!
# FrameCalc WP Proofs for Calcium Inversion (`ca_inv_quad_monomial_fast`, `ca_inv`, Fns 20–21)

`Γ`-parametric FrameCalc WP soundness (`set_option framecalc.check true`, `<= std3`, `0` `sorry`)
for quadratic-monomial fast inversion and general exact inversion in `Flint/Src/Ca.lean`:
* `ca_inv_quad_monomial_fast` (Fn 20)
* `ca_inv` (Fn 21).
-/

set_option autoImplicit false
set_option maxRecDepth 2048
set_option framecalc.check true
set_option framecalc.canonAddr true
set_option framecalc.foldPk true

namespace LeanQbe.T.Examples.Flint.Proofs

open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.FC
open LeanQbe.T.FC.Ext
open LeanQbe.T.C0Grind
open LeanQbe.T.Std.BigNum
open LeanQbe.T.Std.BigNum.Proofs
open LeanQbe.T.Examples.Flint.Ref
open LeanQbe.T.Examples.Flint.Src.Ca
open LeanQbe.T.Examples.Flint.Spec
open LeanQbe.T.Examples.Flint.Spec.CaDeps
open scoped LeanQbe.T.FC LeanQbe.T.FC.Ext LeanQbe.T.C0Grind

@[expose] public section

/-! ## 20. `ca_inv_quad_monomial_fast_wp` Helpers & Proof (Fn 20) -/

private theorem ca_quad_retire4_setGen_oom {L : CaCtxLayout} {ctx res x gen den_ca num_q tmp :
    BitVec 64} {st1 st2 : PoolState} {ar : ArenaState} {cs cs1 : CaCtxState} {xv : CaElemRef}
    {R : Mem 64 → Prop} {m : Mem 64} (har : ar.Wf)
    (hm : (CaCtxFullAt L ctx st2 ar cs1 ⋆ CaFullSlot gen ⋆ region den_ca 144 ⋆
      region num_q 144 ⋆ CaFullSlot tmp ⋆ CaUnaryPre L st1 cs res x xv R) m) :
    ∃ ar' : ArenaState, ar'.Wf ∧ ar.Extends ar' ∧
      (CaCtxFullAt L ctx st2 ar' cs1 ⋆ CaFullSlot res ⋆ R) m := by
  have h1 := sep_mono (P' := CaFullSlot den_ca) (fun _ h => caHdrSlot_to_caFullSlot h)
    (by framecalc using hm : (region den_ca 144 ⋆ _) m)
  have h2 := sep_mono (P' := CaFullSlot num_q) (fun _ h => caHdrSlot_to_caFullSlot h)
    (by framecalc using h1 : (region num_q 144 ⋆ _) m)
  have h3 := sep_mono (P' := CaFullSlot res ⋆ R) (fun _ h => caUnaryPre_to_slot h)
    (by framecalc using h2 : (CaUnaryPre L st1 cs res x xv R ⋆ _) m)
  obtain ⟨ar', har', hE', hC'⟩ := caCtxFullAt_retire_4slots har
    (by framecalc using h3 : (CaCtxFullAt L ctx st2 ar cs1 ⋆ CaFullSlot gen ⋆
      CaFullSlot den_ca ⋆ CaFullSlot num_q ⋆ CaFullSlot tmp ⋆ (CaFullSlot res ⋆ R)) m)
  exact ⟨ar', har', hE', by framecalc using hC'⟩

private theorem ca_quad_retire4_mpOne_oom {L : CaCtxLayout} {ctx res x gen den_ca num_q tmp :
    BitVec 64} {st : PoolState} {ar : ArenaState} {cs : CaCtxState} {fi nv : Nat}
    {xv genE : CaElemRef} {R : Mem 64 → Prop} {m : Mem 64} (har : ar.Wf)
    (hm : (CaCtxFullAt L ctx st ar cs ⋆ cell64 num_q (BitVec.ofNat 64 fi) ⋆
      cell64 (num_q + 8#64) 0#64 ⋆ BigRat.AtRat st (num_q + 16#64) 0 ⋆ region (num_q + 32#64) 32 ⋆
      cell64 (num_q + 64#64) 0#64 ⋆ cell64 (num_q + 72#64) 0#64 ⋆ cell64 (num_q + 80#64) 0#64 ⋆
      cell64 (num_q + 88#64) 0#64 ⋆ cell64 (num_q + 96#64) (BitVec.ofNat 64 nv) ⋆
      FmpzMpolySlot (num_q + 104#64) ⋆ CaFullAt st gen genE ⋆ region den_ca 144 ⋆
      CaFullSlot tmp ⋆ CaUnaryPre L st cs res x xv R) m) :
    ∃ ar' : ArenaState, ar'.Wf ∧ ar.Extends ar' ∧
      (CaCtxFullAt L ctx st ar' cs ⋆ CaFullSlot res ⋆ R) m := by
  have h1 := sep_mono (P' := CaFullSlot num_q) (fun _ h => ca_num_q_oom_to_slot h)
    (by framecalc using hm : ((cell64 num_q (BitVec.ofNat 64 fi) ⋆ cell64 (num_q + 8#64) 0#64 ⋆
      BigRat.AtRat st (num_q + 16#64) 0 ⋆ region (num_q + 32#64) 32 ⋆
      cell64 (num_q + 64#64) 0#64 ⋆ cell64 (num_q + 72#64) 0#64 ⋆ cell64 (num_q + 80#64) 0#64 ⋆
      cell64 (num_q + 88#64) 0#64 ⋆ cell64 (num_q + 96#64) (BitVec.ofNat 64 nv) ⋆
      FmpzMpolySlot (num_q + 104#64)) ⋆ _) m)
  have h2 := sep_mono (P' := CaFullSlot gen) (fun _ h => caFullAt_to_caFullSlot h)
    (by framecalc using h1 : (CaFullAt st gen genE ⋆ _) m)
  have h3 := sep_mono (P' := CaFullSlot den_ca) (fun _ h => caHdrSlot_to_caFullSlot h)
    (by framecalc using h2 : (region den_ca 144 ⋆ _) m)
  have h4 := sep_mono (P' := CaFullSlot res ⋆ R) (fun _ h => caUnaryPre_to_slot h)
    (by framecalc using h3 : (CaUnaryPre L st cs res x xv R ⋆ _) m)
  obtain ⟨ar', har', hE', hC'⟩ := caCtxFullAt_retire_4slots har
    (by framecalc using h4 : (CaCtxFullAt L ctx st ar cs ⋆ CaFullSlot num_q ⋆
      CaFullSlot gen ⋆ CaFullSlot den_ca ⋆ CaFullSlot tmp ⋆ (CaFullSlot res ⋆ R)) m)
  exact ⟨ar', har', hE', by framecalc using hC'⟩

private theorem ca_quad_retire4_mul1_oom {L : CaCtxLayout} {ctx res x gen den_ca num_q tmp
    dc de dl da : BitVec 64} {st4 st5 : PoolState} {ar : ArenaState} {cs1 cs2 : CaCtxState}
    {fi nv : Nat} {xv genE denE : CaElemRef} {R : Mem 64 → Prop} {m : Mem 64} (har : ar.Wf)
    (hm : (CaCtxFullAt L ctx st5 ar cs2 ⋆ CaFullSlot tmp ⋆
      NumQOwned st4 num_q fi nv dc de dl da ⋆ CaFullAt st4 gen genE ⋆
      CaFullAt st4 den_ca denE ⋆ CaUnaryPre L st4 cs1 res x xv R) m) :
    ∃ ar' : ArenaState, ar'.Wf ∧ ar.Extends ar' ∧
      (CaCtxFullAt L ctx st5 ar' cs2 ⋆ CaFullSlot res ⋆ R) m := by
  have h1 := sep_mono (P' := CaFullSlot num_q) (fun _ h => numQOwned_to_fullSlot h)
    (by framecalc using hm : (NumQOwned st4 num_q fi nv dc de dl da ⋆ _) m)
  have h2 := sep_mono (P' := CaFullSlot gen) (fun _ h => caFullAt_to_caFullSlot h)
    (by framecalc using h1 : (CaFullAt st4 gen genE ⋆ _) m)
  have h3 := sep_mono (P' := CaFullSlot den_ca) (fun _ h => caFullAt_to_caFullSlot h)
    (by framecalc using h2 : (CaFullAt st4 den_ca denE ⋆ _) m)
  have h4 := sep_mono (P' := CaFullSlot res ⋆ R) (fun _ h => caUnaryPre_to_slot h)
    (by framecalc using h3 : (CaUnaryPre L st4 cs1 res x xv R ⋆ _) m)
  obtain ⟨ar', har', hE', hC'⟩ := caCtxFullAt_retire_4slots har
    (by framecalc using h4 : (CaCtxFullAt L ctx st5 ar cs2 ⋆ CaFullSlot tmp ⋆
      CaFullSlot num_q ⋆ CaFullSlot gen ⋆ CaFullSlot den_ca ⋆ (CaFullSlot res ⋆ R)) m)
  exact ⟨ar', har', hE', by framecalc using hC'⟩

private theorem ca_quad_prep_mul2 {L : CaCtxLayout} {ctx res x gen den_ca num_q tmp
    dc de dl da : BitVec 64} {st4 st5 : PoolState} {ar : ArenaState} {cs1 cs2 : CaCtxState}
    {fi nv : Nat} {xv genE denE tmpE : CaElemRef} {R : Mem 64 → Prop} {m : Mem 64}
    (har : ar.Wf) (hExt : st4.Extends st5)
    (hm : (CaCtxFullAt L ctx st5 ar cs2 ⋆ CaFullAt st5 tmp tmpE ⋆
      NumQOwned st4 num_q fi nv dc de dl da ⋆ CaFullAt st4 gen genE ⋆
      CaFullAt st4 den_ca denE ⋆ CaUnaryPre L st4 cs1 res x xv R) m) :
    ∃ ar' : ArenaState, ar'.Wf ∧ ar.Extends ar' ∧
      (CaCtxFullAt L ctx st5 ar' cs2 ⋆
        CaBinPre L st5 cs2 res tmp den_ca tmpE denE
          (CaFullAt st5 tmp tmpE ⋆ CaFullAt st5 den_ca denE ⋆ R)) m := by
  have h1 := sep_mono (P' := CaFullSlot num_q) (fun _ h => numQOwned_to_fullSlot h)
    (by framecalc using hm : (NumQOwned st4 num_q fi nv dc de dl da ⋆ _) m)
  have h2 := sep_mono (P' := CaFullSlot gen) (fun _ h => caFullAt_to_caFullSlot h)
    (by framecalc using h1 : (CaFullAt st4 gen genE ⋆ _) m)
  have h3 := sep_mono (P' := CaFullAt st5 den_ca denE) (fun _ h => CaFullAt.mono hExt h)
    (by framecalc using h2 : (CaFullAt st4 den_ca denE ⋆ _) m)
  have h4 := sep_mono (P' := CaFullSlot res ⋆ R) (fun _ h => caUnaryPre_to_slot h)
    (by framecalc using h3 : (CaUnaryPre L st4 cs1 res x xv R ⋆ _) m)
  obtain ⟨ar', har', hE', hC'⟩ := caCtxFullAt_retire_2slots har
    (by framecalc using h4 : (CaCtxFullAt L ctx st5 ar cs2 ⋆ CaFullSlot num_q ⋆
      CaFullSlot gen ⋆ (CaFullSlot res ⋆ CaFullAt st5 tmp tmpE ⋆
      CaFullAt st5 den_ca denE ⋆ R)) m)
  have hBin := sep_mono
    (P' := CaBinPre L st5 cs2 res tmp den_ca tmpE denE
      (CaFullAt st5 tmp tmpE ⋆ CaFullAt st5 den_ca denE ⋆ R))
    (fun _ h => ca_fullSlot_pair_to_binPre h)
    (by framecalc using hC' : ((CaFullSlot res ⋆ CaFullAt st5 tmp tmpE ⋆
      CaFullAt st5 den_ca denE ⋆ R) ⋆ _) m)
  exact ⟨ar', har', hE', by framecalc using hBin⟩

private theorem ca_quad_retire2_mul2 {L : CaCtxLayout} {ctx tmp den_ca : BitVec 64}
    {st5 st6 : PoolState} {ar : ArenaState} {cs : CaCtxState} {tmpE denE : CaElemRef}
    {P : Mem 64 → Prop} {m : Mem 64} (har : ar.Wf)
    (hm : (CaCtxFullAt L ctx st6 ar cs ⋆ P ⋆ CaFullAt st5 tmp tmpE ⋆
      CaFullAt st5 den_ca denE) m) :
    ∃ ar' : ArenaState, ar'.Wf ∧ ar.Extends ar' ∧ (CaCtxFullAt L ctx st6 ar' cs ⋆ P) m := by
  have h1 := sep_mono (P' := CaFullSlot tmp) (fun _ h => caFullAt_to_caFullSlot h)
    (by framecalc using hm : (CaFullAt st5 tmp tmpE ⋆ _) m)
  have h2 := sep_mono (P' := CaFullSlot den_ca) (fun _ h => caFullAt_to_caFullSlot h)
    (by framecalc using h1 : (CaFullAt st5 den_ca denE ⋆ _) m)
  exact caCtxFullAt_retire_2slots har
    (by framecalc using h2 : (CaCtxFullAt L ctx st6 ar cs ⋆ CaFullSlot tmp ⋆
      CaFullSlot den_ca ⋆ P) m)

private theorem bigRat_mkNorm_eq_ofRat_div (n d : Int) (hd : d ≠ 0) :
    BigRat.mkNorm n d hd = BigRat.ofRat ((n : Rat) / (d : Rat)) := by
  have h1 := BigRat.toRat_mkNorm n d hd
  have h2 : Rat.divInt n d = (n : Rat) / (d : Rat) := Rat.divInt_eq_div n d
  rw [h2] at h1
  have h3 : BigRat.ofRat (BigRat.mkNorm n d hd).toRat = BigRat.mkNorm n d hd := by
    cases BigRat.mkNorm n d hd; rfl
  rw [← h1, h3]

private theorem caUnaryPre_reads_x_frame {L : CaCtxLayout} {ctx res x : BitVec 64}
    {st : PoolState} {ar : ArenaState} {cs : CaCtxState} {xv : CaElemRef}
    {P R : Mem 64 → Prop} {m : Mem 64}
    (hm : (CaCtxFullAt L ctx st ar cs ⋆ CaUnaryPre L st cs res x xv R ⋆ P) m) :
    CaReads st m x xv := by
  have h := sep_mono (P' := CaUnaryPre L st cs res x xv (P ⋆ R))
    (fun _ hu => caUnaryPre_frame_right hu)
    (by framecalc using hm : ((P ⋆ CaUnaryPre L st cs res x xv R) ⋆
      CaCtxFullAt L ctx st ar cs) m)
  exact caUnaryPre_reads_x (by framecalc using h)

private theorem ca_quad_copy5_prep_pool {L : CaCtxLayout} {ctx res x num_q gen den_ca tmp :
    BitVec 64} {st : PoolState} {ar : ArenaState} {cs : CaCtxState} {fi : Nat} {c : Int}
    {exps : List Nat} {Dx : FmpzMpoly} {genE : CaElemRef} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (CaCtxFullAt L ctx st ar cs ⋆ cell64 num_q (BitVec.ofNat 64 fi) ⋆
      cell64 (num_q + 8#64) 0#64 ⋆ BigRat.AtRat st (num_q + 16#64) 0 ⋆ region (num_q + 32#64) 32 ⋆
      cell64 (num_q + 64#64) 0#64 ⋆ cell64 (num_q + 72#64) 0#64 ⋆ cell64 (num_q + 80#64) 0#64 ⋆
      cell64 (num_q + 88#64) 0#64 ⋆ cell64 (num_q + 96#64) (BitVec.ofNat 64 exps.length) ⋆
      FmpzMpolyAt st (num_q + 104#64) (mpolyOne exps.length) ⋆
      CaFullAt st gen genE ⋆ region den_ca 144 ⋆ CaFullSlot tmp ⋆
      CaUnaryPre L st cs res x (.mpolyQ fi ⟨exps.length, [⟨c, exps⟩]⟩ Dx) R) m) :
    ∃ (dc de dl da nc hc : BitVec 64) (FP : PoolState → Mem 64 → Prop),
      let m1 := storeMem m i64 (num_q + 64#64) dc
      let m2 := storeMem m1 i64 (num_q + 72#64) de
      let m3 := storeMem m2 i64 (num_q + 80#64) dl
      let m4 := storeMem m3 i64 (num_q + 88#64) da
      let m5 := storeMem m4 i64 (num_q + 96#64) (BitVec.ofNat 64 exps.length)
      BigInt.Denotes st hc c ∧
      loadVal m i64 (x + 104#64) = some dc ∧ storeOk m i64 (num_q + 64#64) ∧
      loadVal m1 i64 (x + 112#64) = some de ∧ storeOk m1 i64 (num_q + 72#64) ∧
      loadVal m2 i64 (x + 120#64) = some dl ∧ storeOk m2 i64 (num_q + 80#64) ∧
      loadVal m3 i64 (x + 128#64) = some da ∧ storeOk m3 i64 (num_q + 88#64) ∧
      storeOk m4 i64 (num_q + 96#64) ∧
      loadVal m5 i64 (x + 64#64) = some nc ∧ loadVal m5 i64 (nc + 0#64 * 8#64) = some hc ∧
      (BiPool.At L.poolPtr st ⋆ region den_ca 144 ⋆
        caQuadDenPin x dc de dl da (FP st ⋆ NumQOwned st num_q fi exps.length dc de dl da ⋆
          CaFullAt st gen genE ⋆ CaFullSlot tmp ⋆
          CaUnaryPre L st cs res x (.mpolyQ fi ⟨exps.length, [⟨c, exps⟩]⟩ Dx) R)) m5 ∧
      (∀ s1 s2 m0, s1.Extends s2 → FP s1 m0 → FP s2 m0) ∧
      ∀ s' R' m', (BiPool.At L.poolPtr s' ⋆ FP s' ⋆ R') m' →
        (CaCtxFullAt L ctx s' ar cs ⋆ R') m' := by
  have hrx : CaReads st m x (.mpolyQ fi ⟨exps.length, [⟨c, exps⟩]⟩ Dx) :=
    caUnaryPre_reads_x_frame (by framecalc using hm :
      (CaCtxFullAt L ctx st ar cs ⋆
        CaUnaryPre L st cs res x (.mpolyQ fi ⟨exps.length, [⟨c, exps⟩]⟩ Dx) R ⋆
        (cell64 num_q (BitVec.ofNat 64 fi) ⋆ cell64 (num_q + 8#64) 0#64 ⋆
         BigRat.AtRat st (num_q + 16#64) 0 ⋆ region (num_q + 32#64) 32 ⋆
         cell64 (num_q + 64#64) 0#64 ⋆ cell64 (num_q + 72#64) 0#64 ⋆
         cell64 (num_q + 80#64) 0#64 ⋆ cell64 (num_q + 88#64) 0#64 ⋆
         cell64 (num_q + 96#64) (BitVec.ofNat 64 exps.length) ⋆
         FmpzMpolyAt st (num_q + 104#64) (mpolyOne exps.length) ⋆
         CaFullAt st gen genE ⋆ region den_ca 144 ⋆ CaFullSlot tmp)) m)
  obtain ⟨nc, _, nhs, _, _, _, _, hhs, _, _, hden, hldNc, _, _, _, _, hldNci, _⟩ :=
    fmpzMpolyAt_unpack_reads hrx.2.2.2.2.1
  rcases nhs with _ | ⟨hcH, _ | _⟩
  all_goals first | simp at hhs | skip
  have hrxD := hrx.2.2.2.2.2
  rw [show x + 64#64 + 40#64 = x + 104#64 by rw [BitVec.add_assoc]; rfl] at hrxD
  obtain ⟨dc, de, dhs, dcT, _, _, _, _, _, _, _, hldDc, hldDe, hldDl, hldDa, _, _, _⟩ :=
    fmpzMpolyAt_unpack_reads hrxD
  let dl := BitVec.ofNat 64 Dx.terms.length
  let da := BitVec.ofNat 64 (dhs.length + dcT.length)
  obtain ⟨hs0, hs1, hs2, hs3, hs4,
    ⟨mF, hF, hsub0, hsub1, hsub2, hsub3, hsub4, hsub5⟩, hst5⟩ :=
    ca_store5_mpoly_hdr (p := num_q) (v0 := dc) (v1 := de) (v2 := dl) (v3 := da)
      (v4 := BitVec.ofNat 64 exps.length) (m := m)
      (F := CaCtxFullAt L ctx st ar cs ⋆ cell64 num_q (BitVec.ofNat 64 fi) ⋆
        cell64 (num_q + 8#64) 0#64 ⋆ BigRat.AtRat st (num_q + 16#64) 0 ⋆
        region (num_q + 32#64) 32 ⋆ FmpzMpolyAt st (num_q + 104#64) (mpolyOne exps.length) ⋆
        CaFullAt st gen genE ⋆ region den_ca 144 ⋆ CaFullSlot tmp ⋆
        CaUnaryPre L st cs res x (.mpolyQ fi ⟨exps.length, [⟨c, exps⟩]⟩ Dx) R)
      (by framecalc using hm)
  have hrxF : CaReads st mF x (.mpolyQ fi ⟨exps.length, [⟨c, exps⟩]⟩ Dx) :=
    caUnaryPre_reads_x_frame (by framecalc using hF :
      (CaCtxFullAt L ctx st ar cs ⋆
        CaUnaryPre L st cs res x (.mpolyQ fi ⟨exps.length, [⟨c, exps⟩]⟩ Dx) R ⋆
        (cell64 num_q (BitVec.ofNat 64 fi) ⋆ cell64 (num_q + 8#64) 0#64 ⋆
         BigRat.AtRat st (num_q + 16#64) 0 ⋆ region (num_q + 32#64) 32 ⋆
         FmpzMpolyAt st (num_q + 104#64) (mpolyOne exps.length) ⋆
         CaFullAt st gen genE ⋆ region den_ca 144 ⋆ CaFullSlot tmp)) mF)
  have hldF_eq : ∀ off v, loadVal m i64 (x + off) = some v →
      (∃ w, loadVal mF i64 (x + off) = some w) → loadVal mF i64 (x + off) = some v := by
    intro off v hmV ⟨w, hw⟩
    have := Option.some.inj ((loadVal_of_memSub hsub0 hw).symm.trans hmV); subst this; exact hw
  have hrxFD := hrxF.2.2.2.2.2
  rw [show x + 64#64 + 40#64 = x + 104#64 by rw [BitVec.add_assoc]; rfl] at hrxFD
  obtain ⟨dcF, deF, dhsF, dcTF, _, _, _, _, _, _, _, hldDcF, hldDeF, hldDlF, hldDaF, _, _, _⟩ :=
    fmpzMpolyAt_unpack_reads hrxFD
  obtain ⟨ncF, _, nhsF, _, _, _, _, hhsF, _, _, _, hldNcF, _, _, _, _, hldNciF, _⟩ :=
    fmpzMpolyAt_unpack_reads hrxF.2.2.2.2.1
  rcases nhsF with _ | ⟨hcHF, _ | _⟩
  all_goals first | simp at hhsF | skip
  have hNcEq : ncF = nc := Option.some.inj ((loadVal_of_memSub hsub0 hldNcF).symm.trans hldNc)
  subst hNcEq
  have hHcEq : hcHF = hcH := Option.some.inj
    ((loadVal_of_memSub hsub0 (by simpa using hldNciF 0 (by simp))).symm.trans
      (by simpa using hldNci 0 (by simp)))
  subst hHcEq
  have ha112 : x + 104#64 + 8#64 = x + 112#64 := by rw [BitVec.add_assoc]; rfl
  have ha120 : x + 104#64 + 16#64 = x + 120#64 := by rw [BitVec.add_assoc]; rfl
  have ha128 : x + 104#64 + 24#64 = x + 128#64 := by rw [BitVec.add_assoc]; rfl
  have hDcF := hldF_eq 104#64 dc hldDc ⟨dcF, hldDcF⟩
  have hDeF := hldF_eq 112#64 de (by rwa [← ha112]) ⟨deF, by rwa [← ha112]⟩
  have hDlF := hldF_eq 120#64 dl (by rwa [← ha120]) ⟨_, by rwa [← ha120]⟩
  have hDaF := hldF_eq 128#64 da (by rwa [← ha128]) ⟨_, by rwa [← ha128]⟩
  have hNQ : (CaCtxFullAt L ctx st ar cs ⋆ NumQOwned st num_q fi exps.length dc de dl da ⋆
      CaFullAt st gen genE ⋆ region den_ca 144 ⋆ CaFullSlot tmp ⋆
      CaUnaryPre L st cs res x (.mpolyQ fi ⟨exps.length, [⟨c, exps⟩]⟩ Dx) R)
      (storeMem (storeMem (storeMem (storeMem (storeMem m i64 (num_q + 64#64) dc)
        i64 (num_q + 72#64) de) i64 (num_q + 80#64) dl) i64 (num_q + 88#64) da)
        i64 (num_q + 96#64) (BitVec.ofNat 64 exps.length)) := by
    unfold NumQOwned; framecalc using hst5
  obtain ⟨FP, hSp, hMono, hRe⟩ := ca_quad_den_pin_split_pool (loadVal_of_memSub hsub5 hDcF)
    (loadVal_of_memSub hsub5 hDeF) (loadVal_of_memSub hsub5 hDlF)
    (loadVal_of_memSub hsub5 hDaF) hNQ
  exact ⟨dc, de, dl, da, ncF, hcHF, FP, hden.1, loadVal_of_memSub hsub0 hDcF, hs0,
    loadVal_of_memSub hsub1 hDeF, hs1, loadVal_of_memSub hsub2 hDlF, hs2,
    loadVal_of_memSub hsub3 hDaF, hs3, hs4, loadVal_of_memSub hsub5 hldNcF,
    loadVal_of_memSub hsub5 (by simpa using hldNciF 0 (by simp)), hSp, hMono, hRe⟩

private theorem ca_quad_poly_len_lt {L : CaCtxLayout} {ctx : BitVec 64} {st : PoolState}
    {ar : ArenaState} {cs : CaCtxState} {eidx : Nat} {P : FmpzPoly} {zSv : CComplex}
    {R : Mem 64 → Prop} {m : Mem 64} (helt : eidx < cs.exts.length)
    (hkE : (cs.exts[eidx]'helt).kind = .qqbar P zSv)
    (hm : (CaCtxFullAt L ctx st ar cs ⋆ R) m) : P.length < 2 ^ 58 := by
  obtain ⟨_, hu⟩ := caCtxFullAt_unpack hm
  obtain ⟨_, hSp, _, _⟩ := caExtArrayAt_split_idx helt
    (by framecalc using hu : (CaExtArrayAt st L.extsPtr cs.exts ⋆ _) m)
  obtain ⟨mE, _, _, _, ⟨_, _, hEm⟩, _⟩ := sep_iff.mp hSp
  rw [hkE] at hEm; dsimp only at hEm
  obtain ⟨_, _, _, _, ⟨_, _, hs', tail', hlen', hlt', _, _⟩, _⟩ := sep_iff.mp
    (by framecalc using hEm :
      (FmpzPolyAt st (L.extsPtr + BitVec.ofNat 64 (224 * eidx) + 32#64) P ⋆ _) mE)
  omega

private theorem ca_quad_alloc4_ready {L : CaCtxLayout} {ctx res x gen den_ca num_q tmp : BitVec 64}
    {st : PoolState} {ar : ArenaState} {cs : CaCtxState} {xv : CaElemRef} {R : Mem 64 → Prop}
    {m : Mem 64} (hg : gen ≠ 0#64) (hd : den_ca ≠ 0#64) (hn : num_q ≠ 0#64) (ht : tmp ≠ 0#64)
    (hm : (CaCtxFullAt L ctx st ar cs ⋆ caOptReg gen 144 ⋆ caOptReg den_ca 144 ⋆
      caOptReg num_q 144 ⋆ caOptReg tmp 144 ⋆ CaUnaryPre L st cs res x xv R) m) :
    (CaCtxFullAt L ctx st ar cs ⋆ CaFullSlot gen ⋆ region den_ca 144 ⋆
      region num_q 144 ⋆ CaFullSlot tmp ⋆ CaUnaryPre L st cs res x xv R) m := by
  simp only [caOptReg, hg, hd, hn, ht, ↓reduceIte] at hm
  have h1 := sep_mono (P' := CaFullSlot gen) (fun _ hr => caHdrSlot_to_caFullSlot hr)
    (by framecalc using hm : (region gen 144 ⋆ _) m)
  have h2 := sep_mono (P' := CaFullSlot tmp) (fun _ hr => caHdrSlot_to_caFullSlot hr)
    (by framecalc using h1 : (region tmp 144 ⋆ _) m)
  framecalc using h2

private theorem ca_quad_init_den_ca_slot {st : PoolState} {p : BitVec 64} {m : Mem 64}
    (h0 : CaInitAt st p m) :
    (cell64 p 0#64 ⋆ cell64 (p + 8#64) 0#64 ⋆ BigRat.Slot (p + 16#64) ⋆
      region (p + 32#64) 112) m := by
  have h1 := caInitAt_to_rat0 h0; dsimp only [CaFullAt] at h1
  have h2 := sep_mono (P' := BigRat.Slot (p + 16#64)) (fun _ hb => bigRatAtRat_to_slot hb)
    (by framecalc using h1 : (BigRat.AtRat st (p + 16#64) 0 ⋆ _) m)
  framecalc using h2

private theorem ca_quad_neg_pack {L : CaCtxLayout} {ctx res x : BitVec 64} {st st1 : PoolState}
    {ar : ArenaState} {cs : CaCtxState} {xv : CaElemRef} {FP : PoolState → Mem 64 → Prop}
    {R : Mem 64 → Prop} {m1 : Mem 64} (hESt1 : st.Extends st1)
    (hMonoP : ∀ s1 s2 m0, s1.Extends s2 → FP s1 m0 → FP s2 m0)
    (hReP : ∀ s' R' m', (BiPool.At L.poolPtr s' ⋆ FP s' ⋆ R') m' →
      (CaCtxFullAt L ctx s' ar cs ⋆ R') m')
    (hm1 : (BiPool.At L.poolPtr st1 ⋆ FP st ⋆ CaUnaryPre L st cs res x xv R) m1) :
    (CaCtxFullAt L ctx st1 ar cs ⋆ CaUnaryPre L st1 cs res x xv R) m1 := by
  have h1 := sep_mono (P' := FP st1) (fun _ h => hMonoP st st1 _ hESt1 h)
    (by framecalc using hm1 : (FP st ⋆ _) m1)
  have h2 := sep_mono (P' := CaUnaryPre L st1 cs res x xv R)
    (fun _ h => caUnaryPre_monoA hESt1 (CaCtxState.Extends.refl cs) h)
    (by framecalc using h1 : (CaUnaryPre L st cs res x xv R ⋆ _) m1)
  exact hReP st1 _ m1 (by framecalc using h2)

private theorem ca_quad_init_num_q_split_arena {L : CaCtxLayout}
    {ctx res x num_q gen den_ca tmp : BitVec 64} {st : PoolState} {ar : ArenaState}
    {cs : CaCtxState} {fi nv : Nat} {xv genE : CaElemRef} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (CaInitAt st num_q ⋆ CaCtxFullAt L ctx st ar cs ⋆ CaFullAt st gen genE ⋆
      region den_ca 144 ⋆ CaFullSlot tmp ⋆ CaUnaryPre L st cs res x xv R) m) :
    let m1 := storeMem m i64 num_q (BitVec.ofNat 64 fi)
    let m2 := storeMem m1 i64 (num_q + 96#64) (BitVec.ofNat 64 nv)
    let m3 := storeMem m2 i64 (num_q + 136#64) (BitVec.ofNat 64 nv)
    storeOk m i64 num_q ∧ storeOk m1 i64 (num_q + 96#64) ∧ storeOk m2 i64 (num_q + 136#64) ∧
    ∃ FA : Mem 64 → Prop,
      (FlintArenaAt L.arenaPtr ar ⋆
        (fun m0 => ∃ c e : BitVec 64,
          (cell64 (num_q + 104#64) c ⋆ cell64 (num_q + 104#64 + 8#64) e ⋆
           cell64 (num_q + 104#64 + 16#64) 0#64 ⋆ cell64 (num_q + 104#64 + 24#64) 0#64 ⋆
           cell64 (num_q + 104#64 + 32#64) (BitVec.ofNat 64 nv)) m0) ⋆
        (FA ⋆ cell64 num_q (BitVec.ofNat 64 fi) ⋆ cell64 (num_q + 8#64) 0#64 ⋆
        BigRat.AtRat st (num_q + 16#64) 0 ⋆ region (num_q + 32#64) 32 ⋆
        cell64 (num_q + 64#64) 0#64 ⋆ cell64 (num_q + 72#64) 0#64 ⋆
        cell64 (num_q + 80#64) 0#64 ⋆ cell64 (num_q + 88#64) 0#64 ⋆
        cell64 (num_q + 96#64) (BitVec.ofNat 64 nv) ⋆ CaFullAt st gen genE ⋆
        region den_ca 144 ⋆ CaFullSlot tmp ⋆ CaUnaryPre L st cs res x xv R)) m3 ∧
      ∀ ar' R' m', (FlintArenaAt L.arenaPtr ar' ⋆ FA ⋆ R') m' →
        (CaCtxFullAt L ctx st ar' cs ⋆ R') m' := by
  obtain ⟨hok0, hok1, hok2, hst⟩ := ca_init_num_q_store3 (fi := fi) (nv := nv) (m := m)
    (F := CaCtxFullAt L ctx st ar cs ⋆ CaFullAt st gen genE ⋆ region den_ca 144 ⋆
      CaFullSlot tmp ⋆ CaUnaryPre L st cs res x xv R) (by framecalc using hm)
  obtain ⟨FA, hSpA, hReA⟩ := caCtxFullAt_split_arena
    (m := storeMem (storeMem (storeMem m i64 num_q (BitVec.ofNat 64 fi)) i64 (num_q + 96#64)
      (BitVec.ofNat 64 nv)) i64 (num_q + 136#64) (BitVec.ofNat 64 nv))
    (R := cell64 num_q (BitVec.ofNat 64 fi) ⋆ cell64 (num_q + 8#64) 0#64 ⋆
      BigRat.AtRat st (num_q + 16#64) 0 ⋆ region (num_q + 32#64) 32 ⋆
      cell64 (num_q + 64#64) 0#64 ⋆ cell64 (num_q + 72#64) 0#64 ⋆
      cell64 (num_q + 80#64) 0#64 ⋆ cell64 (num_q + 88#64) 0#64 ⋆
      cell64 (num_q + 96#64) (BitVec.ofNat 64 nv) ⋆
      (fun m0 => ∃ c e : BitVec 64,
        (cell64 (num_q + 104#64) c ⋆ cell64 (num_q + 104#64 + 8#64) e ⋆
         cell64 (num_q + 104#64 + 16#64) 0#64 ⋆ cell64 (num_q + 104#64 + 24#64) 0#64 ⋆
         cell64 (num_q + 104#64 + 32#64) (BitVec.ofNat 64 nv)) m0) ⋆
      CaFullAt st gen genE ⋆ region den_ca 144 ⋆ CaFullSlot tmp ⋆
      CaUnaryPre L st cs res x xv R) (by framecalc using hst)
  exact ⟨hok0, hok1, hok2, FA, by framecalc using hSpA, hReA⟩

private theorem ca_quad_finalize_ok {L : CaCtxLayout} {ctx res tmp den_ca : BitVec 64}
    {st st5 st6 : PoolState} {ar ar8 ar9 : ArenaState} {cs cs1 cs2 cs3 : CaCtxState}
    {fi sv eidx : Nat} {es : List Nat} {ideal : List FmpzMpoly} {sc : Int}
    {vp : FmpzPoly} {c c0 : Int} {exps : List Nat} {Dx : FmpzMpoly} {zSv : CComplex}
    {genE tmpE xr : CaElemRef} {R : Mem 64 → Prop} {Q : Post [i64]} {m12 m13 : Mem 64}
    (hwf0 : cs.Wf L) (hfiLt : fi < cs.fields.length)
    (hget : cs.fields[fi]? = some (.mpoly es ideal false sc vp))
    (hsvLt : sv < es.length) (heidx : es[sv]'hsvLt = eidx) (helt : eidx < cs.exts.length)
    (hexpsLen : exps.length = es.length) (hExps1 : exps[sv]? = some 1)
    (hExps0 : ∀ j, j < es.length → j ≠ sv → exps[j]? = some 0)
    (hkE : (cs.exts[eidx]'helt).kind = .qqbar [c0, 0, 1] zSv)
    (hcNe : c ≠ 0) (hdNe : -c0 ≠ 0) (hE01 : cs.Extends cs1) (hExts1 : cs1.exts = cs.exts)
    (hscG : caFieldScale cs1 (caElemFieldIdx genE) = 1)
    (hdenG : ∀ e, cs1.exts[eidx]? = some e → caDen cs1.toRef genE = some e.kind.denote)
    (hscT : caFieldScale cs1 fi = 1 → caFieldScale cs1 (caElemFieldIdx genE) = 1 →
      caFieldScale cs2 (caElemFieldIdx tmpE) = 1)
    (hdenT : ∀ zx zy, caDen cs1.toRef (.mpolyQ fi Dx (mpolyOne es.length)) = some zx →
      caDen cs1.toRef genE = some zy → caDen cs2.toRef tmpE = some (CComplex.cMul zx zy))
    (hwfX : CaElemWf cs3 xr)
    (hscX : caFieldScale cs2 (caElemFieldIdx tmpE) = 1 →
      caFieldScale cs2 0 = 1 → caFieldScale cs3 (caElemFieldIdx xr) = 1)
    (hdenX : ∀ zx zy, caDen cs2.toRef tmpE = some zx →
      caDen cs2.toRef (.rat (1 / ((c * -c0 : Int) : Rat))) = some zy →
      caDen cs3.toRef xr = some (CComplex.cMul zx zy))
    (hStep013 : CaStep st st6 ar ar9 cs cs3) (hst6 : st6.Wf) (har9 : ar9.Wf)
    (hCtx12 : (CaCtxFullAt L ctx st5 ar8 cs2 ⋆
      CaBinPre L st5 cs2 res tmp den_ca tmpE (.rat (1 / ((c * -c0 : Int) : Rat)))
        (CaFullAt st5 tmp tmpE ⋆ CaFullAt st5 den_ca (.rat (1 / ((c * -c0 : Int) : Rat))) ⋆ R))
      m12)
    (hm13 : (CaCtxFullAt L ctx st6 ar9 cs3 ⋆ CaFullAt st6 res xr ⋆
      CaFullAt st5 tmp tmpE ⋆ CaFullAt st5 den_ca (.rat (1 / ((c * -c0 : Int) : Rat))) ⋆ R) m13)
    (hQ : ∀ (rc : BitVec 64) (st' : PoolState) (ar' : ArenaState) (cs' : CaCtxState)
      (xr' : CaElemRef) (m' : Mem 64), (rc = 0#64 ∨ rc = 1#64) → CaStep st st' ar ar' cs cs' →
      (rc = 1#64 → CaElemWf cs' xr' →
        (caFieldScale cs fi = 1 → caFieldScale cs' (caElemFieldIdx xr') = 1) →
        caDen cs.toRef (.mpolyQ fi ⟨es.length, [⟨c, exps⟩]⟩ Dx) ≠ some (0, 0) →
        (∀ z, caDen cs.toRef (.mpolyQ fi ⟨es.length, [⟨c, exps⟩]⟩ Dx) = some z → z ≠ (0, 0) →
          caDen cs'.toRef xr' = some (caComplexInv z)) →
        (CaCtxFullAt L ctx st' ar' cs' ⋆ CaFullAt st' res xr' ⋆ R) m' → Q (1#64, ()) m') ∧
      (rc = 0#64 → (CaCtxFullAt L ctx st' ar' cs' ⋆ CaFullSlot res ⋆ R) m' → Q (0#64, ()) m')) :
    Q (1#64, ()) m13 := by
  obtain ⟨arF, harF, hEF, hCF⟩ := ca_quad_retire2_mul2 har9 (by framecalc using hm13 :
    (CaCtxFullAt L ctx st6 ar9 cs3 ⋆ (CaFullAt st6 res xr ⋆ R) ⋆ CaFullAt st5 tmp tmpE ⋆
      CaFullAt st5 den_ca (.rat (1 / ((c * -c0 : Int) : Rat)))) m13)
  have hStepFin := CaStep.trans hStep013
    ⟨hst6, PoolState.Extends.refl st6, harF, hEF, CaCtxState.Extends.refl cs3, id, id⟩
  have hwf2 : cs2.Wf L := (caCtxFullAt_unpack
    (by framecalc using hCtx12 : (CaCtxFullAt L ctx st5 ar8 cs2 ⋆ _) m12)).1
  have hsc1 : caFieldScale cs fi = 1 → caFieldScale cs1 fi = 1 := fun h => by
    rwa [caFieldScale_mono_ctx hE01 hfiLt]
  have hscX1 : caFieldScale cs fi = 1 → caFieldScale cs3 (caElemFieldIdx xr) = 1 :=
    fun h => hscX (hscT (hsc1 h) hscG) (caFieldScale_zeroA hwf2)
  have hgenD : caDen cs1.toRef genE = some zSv := by
    have he1 : cs1.exts[eidx]? = some (cs.exts[eidx]'helt) := by
      rw [hExts1, List.getElem?_eq_getElem helt]
    have := hdenG _ he1; rw [hkE] at this; exact this
  have hSem := ca_quad_sem_close hwf0 hE01 hget hsvLt heidx helt hexpsLen hExps1 hExps0 hkE
    hcNe hdNe hExts1 hgenD hdenT hdenX
  exact (hQ 1#64 st6 arF cs3 xr m13 (Or.inr rfl) hStepFin).1 rfl hwfX hscX1 hSem.1 hSem.2
    (by framecalc using hCF)

private theorem ca_quad_brnorm_oom {L : CaCtxLayout}
    {ctx res x num_q gen den_ca tmp dc de dl da : BitVec 64} {st2 st4 : PoolState}
    {ar : ArenaState} {cs : CaCtxState} {fi nv : Nat} {Nx Dx : FmpzMpoly} {genE : CaElemRef}
    {FP : PoolState → Mem 64 → Prop} {R : Mem 64 → Prop} {m : Mem 64}
    (har : ar.Wf) (hExt : st2.Extends st4)
    (hMono : ∀ s1 s2 m0, s1.Extends s2 → FP s1 m0 → FP s2 m0)
    (hRe : ∀ s' R' m', (BiPool.At L.poolPtr s' ⋆ FP s' ⋆ R') m' →
      (CaCtxFullAt L ctx s' ar cs ⋆ R') m')
    (hm : (BiPool.At L.poolPtr st4 ⋆ BigRat.Slot (den_ca + 16#64) ⋆ cell64 den_ca 0#64 ⋆
      cell64 (den_ca + 8#64) 0#64 ⋆ region (den_ca + 32#64) 112 ⋆
      caQuadDenPin x dc de dl da (FP st2 ⋆ NumQOwned st2 num_q fi nv dc de dl da ⋆
        CaFullAt st2 gen genE ⋆ CaFullSlot tmp ⋆
        CaUnaryPre L st2 cs res x (.mpolyQ fi Nx Dx) R)) m) :
    ∃ ar' : ArenaState, ar'.Wf ∧ ar.Extends ar' ∧
      (CaCtxFullAt L ctx st4 ar' cs ⋆ CaFullSlot res ⋆ R) m := by
  have hmS := sep_mono (P' := CaFullSlot den_ca) (fun _ h => ca_quad_den_ca_slot_to_fullSlot h)
    (by framecalc using hm : ((cell64 den_ca 0#64 ⋆ cell64 (den_ca + 8#64) 0#64 ⋆
      BigRat.Slot (den_ca + 16#64) ⋆ region (den_ca + 32#64) 112) ⋆ _) m)
  exact ca_quad_retire4_gen_numq_den_tmp har hExt hMono hRe (by framecalc using hmS)

private theorem ca_quad_cmp_eq1 {c2 : Int} (h : cmpInt64 c2 1 = 0#64) : c2 = 1 := by
  unfold cmpInt64 at h; split at h
  · exact absurd h (by decide)
  · split at h
    · exact absurd h (by decide)
    · omega

private theorem ca_quad_step_retire_oom {L : CaCtxLayout} {ctx res : BitVec 64}
    {st st' : PoolState} {ar ar' arF : ArenaState} {cs cs' : CaCtxState} {R : Mem 64 → Prop}
    {Q : Post [i64]} {P1 : BitVec 64 → PoolState → ArenaState → CaCtxState → CaElemRef →
      Mem 64 → Prop} {m' : Mem 64} (hStep : CaStep st st' ar ar' cs cs')
    (harF : arF.Wf) (hEF : ar'.Extends arF)
    (hCF : (CaCtxFullAt L ctx st' arF cs' ⋆ CaFullSlot res ⋆ R) m')
    (hQ : ∀ (rc : BitVec 64) (st1 : PoolState) (ar1 : ArenaState) (cs1 : CaCtxState)
      (xr : CaElemRef) (m1 : Mem 64), (rc = 0#64 ∨ rc = 1#64) → CaStep st st1 ar ar1 cs cs1 →
      P1 rc st1 ar1 cs1 xr m1 ∧
      (rc = 0#64 → (CaCtxFullAt L ctx st1 ar1 cs1 ⋆ CaFullSlot res ⋆ R) m1 → Q (0#64, ()) m1)) :
    Q (0#64, ()) m' :=
  (hQ 0#64 st' arF cs' (.rat 0) m' (Or.inl rfl)
    (CaStep.trans hStep ⟨hStep.1, PoolState.Extends.refl st', harF, hEF,
      CaCtxState.Extends.refl cs', id, id⟩)).2 rfl hCF

private theorem ca_quad_fail_unary {L : CaCtxLayout} {ctx res x : BitVec 64}
    {st st' : PoolState} {ar ar' : ArenaState} {cs cs' : CaCtxState} {xv : CaElemRef}
    {R : Mem 64 → Prop} {Q : Post [i64]} {P1 : BitVec 64 → PoolState → ArenaState → CaCtxState →
      CaElemRef → Mem 64 → Prop} {m' : Mem 64} (hStep : CaStep st st' ar ar' cs cs')
    (hm' : (CaCtxFullAt L ctx st' ar' cs' ⋆ CaUnaryPre L st' cs' res x xv R) m')
    (hQ : ∀ (rc : BitVec 64) (st1 : PoolState) (ar1 : ArenaState) (cs1 : CaCtxState)
      (xr : CaElemRef) (m1 : Mem 64), (rc = 0#64 ∨ rc = 1#64) → CaStep st st1 ar ar1 cs cs1 →
      P1 rc st1 ar1 cs1 xr m1 ∧
      (rc = 0#64 → (CaCtxFullAt L ctx st1 ar1 cs1 ⋆ CaFullSlot res ⋆ R) m1 → Q (0#64, ()) m1)) :
    Q (0#64, ()) m' :=
  (hQ 0#64 st' ar' cs' (.rat 0) m' (Or.inl rfl) hStep).2 rfl
    (by have h := sep_mono (P' := CaFullSlot res ⋆ R) (fun _ hu => caUnaryPre_to_slot hu)
          (by framecalc using hm' : (CaUnaryPre L st' cs' res x xv R ⋆ _) m'); framecalc using h)

private theorem ca_quad_load_is_vieta {L : CaCtxLayout} {ctx : BitVec 64}
    {st : PoolState} {ar : ArenaState} {cs : CaCtxState} {fi : Nat}
    {es : List Nat} {id : List FmpzMpoly} {iv : Bool} {sc : Int} {vp : FmpzPoly}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hget : cs.fields[fi]? = some (.mpoly es id iv sc vp))
    (hm : (CaCtxFullAt L ctx st ar cs ⋆ R) m) :
    loadVal m i64 (L.fieldsPtr + BitVec.ofNat 64 fi * 96 + 80) =
      some (if iv then 1#64 else 0#64) := by
  rw [show (96 : BitVec 64) = 96#64 from rfl, show (80 : BitVec 64) = 80#64 from rfl,
    bv64_mul_nat_ofNat 96 fi]
  exact caCtxFullAt_load_mpoly_is_vieta (m := m) hget hm

theorem ca_inv_quad_monomial_fast_wp (Γ : Env)
    (hBiCmp : Γ.Has "bi_cmp" biCmpSpec)
    (hBiNeg : Γ.Has "bi_neg" biNegOomSpec)
    (hBiMul : Γ.Has "bi_mul" biMulOomSpec)
    (hBrNorm : Γ.Has "br_normalize" brNormalizeOomSpec)
    (hAlloc : Γ.Has "ca_field_arena_alloc" caFieldArenaAllocSpec)
    (hInit : Γ.Has "ca_init" caInitFullSpec)
    (hMpOne : Γ.Has "fmpz_mpoly_one" fmpzMpolyOneSpec)
    (hSetGen : Γ.Has "ca_set_ext_gen" caSetExtGenFullSpec)
    (hMul : Γ.Has "ca_mul" caMulFullSpec) :
    ∀ xs m Q X, caInvQuadMonomialFastFullSpec xs m Q X →
      Func.wp Γ ca_inv_quad_monomial_fast.body xs m Q X := by
  rintro ⟨ctx, res, x, ⟨⟩⟩ m Q X ⟨L, st, ar, cs, xv, R, hst, har, hxwf, hnsX, hm, hQ⟩
  have hwf0 := (caCtxFullAt_unpack (by framecalc using hm : (CaCtxFullAt L ctx st ar cs ⋆ _) m)).1
  have hFail0 : Q (0#64, ()) m := ca_quad_fail_unary (CaStep.refl cs hst har) hm hQ
  have hrx : CaReads st m x xv := caUnaryPre_reads_x hm
  have hfiLt : caElemFieldIdx xv < cs.fields.length := (caElemWf_field_lt hwf0 hxwf).1
  have hldFk : loadVal m i64 (L.fieldsPtr + BitVec.ofNat 64 (caElemFieldIdx xv) * 96#64) =
      some (caFieldKindBv (cs.fields[caElemFieldIdx xv]'hfiLt)) := by
    rw [bv64_mul_nat_ofNat 96 (caElemFieldIdx xv)]
    exact caCtxFullAt_load_field_kind hfiLt (by framecalc using hm)
  dsimp only [Func.wp, ca_inv_quad_monomial_fast, ca_inv_quad_monomial_fast_body]; wp_unfold
  refine ⟨L.fieldsPtr, caCtxFullAt_load_fields (by framecalc using hm),
    BitVec.ofNat 64 (caElemFieldIdx xv), caReads_load_field hnsX hrx,
    caFieldKindBv (cs.fields[caElemFieldIdx xv]'hfiLt), hldFk, ?_⟩
  fbranch hNotMp hIsMp; · exact hFail0
  · cases hfv : cs.fields[caElemFieldIdx xv]'hfiLt with
    | qq => rw [hfv] at hIsMp; exact absurd hIsMp (by decide)
    | nf _ _ => rw [hfv] at hIsMp; simp [caFieldKindBv] at hIsMp
    | mpoly es ideal iv sc vp =>
    have hget : cs.fields[caElemFieldIdx xv]? = some (.mpoly es ideal iv sc vp) := by
      rw [List.getElem?_eq_getElem hfiLt, hfv]
    obtain ⟨Nx, Dx, hxvEq⟩ := ca_elem_of_mpoly_field hxwf hnsX rfl hget hwf0.2.2.2.2.1
    generalize hfiDef : caElemFieldIdx xv = fi at hget hxvEq hfiLt hldFk; subst hxvEq
    have hFwf := hwf0.2.2.2.2.2.2.1 (.mpoly es ideal iv sc vp) (List.mem_of_getElem? hget)
    have hnvLt24 : es.length < 2 ^ 24 := hFwf.2.2.1
    have ⟨es', ideal', iv', sc', vp', hget', hnvN, hnvD, _, _, _⟩ := hxwf
    have hfeq := Option.some.inj (hget'.symm.trans hget); cases hfeq
    obtain ⟨ncPtr, nePtr, nhs, ncTail, neTail, hcanN, hu32N, hhsN, hallocN, _, hdenN,
      hldNc, hldNe, hldNl, _, hldNnv, hldNci, hldNej⟩ :=
      fmpzMpolyAt_unpack_reads hrx.2.2.2.2.1
    dsimp only at hhsN hallocN hldNl hldNnv hldNe hldNej
    have ha72 : x + 64#64 + 8#64 = x + 72#64 := by rw [BitVec.add_assoc]; rfl
    have ha80 : x + 64#64 + 16#64 = x + 80#64 := by rw [BitVec.add_assoc]; rfl
    have ha96 : x + 64#64 + 32#64 = x + 96#64 := by rw [BitVec.add_assoc]; rfl
    refine ⟨if iv then 1#64 else 0#64, ca_quad_load_is_vieta hget (by framecalc using hm), ?_⟩
    fbranch hIsVieta hNotVieta; · exact hFail0
    have hivFalse : iv = false := by cases iv; rfl; exact absurd hNotVieta (by decide)
    subst hivFalse
    have hNlenLt : Nx.terms.length < 2 ^ 56 := by omega
    refine ⟨BitVec.ofNat 64 Nx.terms.length,
      by rw [show (80 : BitVec 64) = 80#64 from rfl, ← ha80]; exact hldNl, ?_⟩
    fbranch hLenNe1 hLen1; · exact hFail0
    · have hNlen1 : Nx.terms.length = 1 := by
        have := congrArg BitVec.toNat hLen1
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
          show (1 : BitVec 64).toNat = 1 from rfl] at this; exact this
      rcases hNt : Nx.terms with _ | ⟨⟨c, exps⟩, _ | _⟩
      all_goals first | (rw [hNt] at hNlen1; simp at hNlen1) | skip
      have hNxEq : Nx = ⟨es.length, [⟨c, exps⟩]⟩ := by
        cases Nx; simp only at hnvN hNt; subst hnvN hNt; rfl
      subst hNxEq
      rcases nhs with _ | ⟨hcH, _ | _⟩; all_goals first | simp at hhsN | skip
      have hcNe : c ≠ 0 := (hcanN.1 ⟨c, exps⟩ (by simp)).1
      have hexpsLen : exps.length = es.length := (hcanN.1 ⟨c, exps⟩ (by simp)).2
      have hnvToNat : (BitVec.ofNat 64 es.length).toNat = es.length := by
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
      refine ⟨BitVec.ofNat 64 es.length,
        by rw [show (96 : BitVec 64) = 96#64 from rfl, ← ha96]; exact hldNnv, ?_⟩
      fwhile_vars (μ := fun _ v => es.length - v.toNat)
        (inv := fun single_v v ml =>
          ml = m ∧ v.toNat ≤ es.length ∧
          (single_v.toNat = es.length ∨
            (single_v.toNat < v.toNat ∧ exps[single_v.toNat]? = some 1)) ∧
          ∀ j, j < v.toNat → j ≠ single_v.toNat → exps[j]? = some 0)
      · rintro ⟨hml, hvLe, hSvInv, hZeroInv⟩; subst ml
        wp_unfold; fbranch hltV hgeV
        · have hvLt : v.toNat < es.length := by rwa [hnvToNat] at hltV
          have hvLtE : v.toNat < exps.length := by omega
          have hldEv : loadVal m i32 (nePtr + v * 4#64) =
              some (BitVec.ofNat 32 (exps[v.toNat]'hvLtE)) := by
            have h0 := hldNej v.toNat (by simp [mpolyEncodeExps, hexpsLen]; omega)
            rw [bv64_ofNat_toNat_eq] at h0
            simpa [mpolyEncodeExps, List.getElem_map] using h0
          have heU32 : exps[v.toNat]'hvLtE < 2 ^ 32 :=
            hu32N ⟨c, exps⟩ (by simp) _ (List.getElem_mem hvLtE)
          have heToNat : (BitVec.ofNat 32 (exps[v.toNat]'hvLtE)).toNat = exps[v.toNat]'hvLtE := by
            rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt heU32]
          refine ⟨nePtr, by rw [show (72 : BitVec 64) = 72#64 from rfl, ← ha72]; exact hldNe,
            BitVec.ofNat 32 (exps[v.toNat]'hvLtE), hldEv, ?_⟩
          fjoin_vars (inv := fun svN ml =>
            ml = m ∧
            (svN.toNat = es.length ∨ (svN.toNat < v.toNat + 1 ∧ exps[svN.toNat]? = some 1)) ∧
            ∀ j, j < v.toNat + 1 → j ≠ svN.toNat → exps[j]? = some 0)
          · rintro ⟨hml2, hSvN, hZeroN⟩; subst ml
            have hv1 : (v + 1#64).toNat = v.toNat + 1 := by
              rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl,
                Nat.mod_eq_of_lt (by omega)]
            wp_unfold
            exact hBack svN (v + 1#64) m (by rw [hv1]; omega)
              ⟨rfl, by omega, by rw [hv1]; exact hSvN,
                fun j hj => by rw [hv1] at hj; exact hZeroN j hj⟩
          · fbranch he1 hne1
            · have heEq1 : exps[v.toNat]'hvLtE = 1 := by
                have := congrArg BitVec.toNat he1
                rw [heToNat, show (1 : BitVec 32).toNat = 1 from rfl] at this; exact this
              fbranch hSvLt hSvGe; · exact hFail0
              · have hSvEq : single_v.toNat = es.length := by
                  rcases hSvInv with h | ⟨hlt, _⟩
                  · exact h
                  · exfalso; rw [hnvToNat] at hSvGe; omega
                wp_unfold; exact hJ v m ⟨rfl, Or.inr ⟨by omega,
                  by rw [List.getElem?_eq_getElem hvLtE, heEq1]⟩,
                  fun j hj hne => hZeroInv j (by omega) (by omega)⟩
            · fbranch heGt1 heLe1; · exact hFail0
              · have heEq0 : exps[v.toNat]'hvLtE = 0 := by
                  have hne : exps[v.toNat]'hvLtE ≠ 1 := fun h => hne1 (by
                    apply BitVec.eq_of_toNat_eq; rw [heToNat, h]; rfl)
                  rw [heToNat, show (1 : BitVec 32).toNat = 1 from rfl] at heLe1; omega
                wp_unfold; exact hJ single_v m ⟨rfl, by
                  rcases hSvInv with h | ⟨hlt, h1⟩
                  · exact Or.inl h
                  · exact Or.inr ⟨by omega, h1⟩,
                  fun j hj hne => by
                    by_cases hjv : j = v.toNat
                    · subst hjv; rw [List.getElem?_eq_getElem hvLtE, heEq0]
                    · exact hZeroInv j (by omega) hne⟩
        · have hvEq : v.toNat = es.length := by rw [hnvToNat] at hgeV; omega
          fbranch hSvBad hSvOk; · exact hFail0
          · have hsvLt : single_v.toNat < es.length := by rw [hnvToNat] at hSvOk; omega
            have hExps1 : exps[single_v.toNat]? = some 1 := by
              rcases hSvInv with h | ⟨_, h1⟩
              · omega
              · exact h1
            have hExps0 : ∀ j, j < es.length → j ≠ single_v.toNat → exps[j]? = some 0 := by
              simpa [hvEq] using hZeroInv
            let sv := single_v.toNat
            have hsvOf : BitVec.ofNat 64 sv = single_v := bv64_ofNat_toNat_eq single_v
            have heidxLt : es[sv]'hsvLt < cs.exts.length := hFwf.2.1 _ (List.getElem_mem hsvLt)
            let eidx := es[sv]'hsvLt
            obtain ⟨extPtr, hldExtPtr, hldEidx⟩ :=
              caCtxFullAt_load_mpoly_ext_idx (m := m) hget hsvLt (by framecalc using hm)
            have hfAddr : L.fieldsPtr + BitVec.ofNat 64 fi * 96 + 16 =
                L.fieldsPtr + BitVec.ofNat 64 (96 * fi) + 16#64 := by
              rw [show (96 : BitVec 64) = 96#64 from rfl, show (16 : BitVec 64) = 16#64 from rfl,
                bv64_mul_nat_ofNat 96 fi]
            have heAddr : L.extsPtr + BitVec.ofNat 64 eidx * 224 =
                L.extsPtr + BitVec.ofNat 64 (224 * eidx) := by
              rw [show (224 : BitVec 64) = 224#64 from rfl, bv64_mul_nat_ofNat 224 eidx]
            obtain ⟨hldEkind, hQqLoad⟩ := caCtxFullAt_load_ext_qqbar_poly (m := m) heidxLt
              (by framecalc using hm)
            refine ⟨L.extsPtr, caCtxFullAt_load_exts (by framecalc using hm),
              extPtr, by rw [hfAddr]; exact hldExtPtr,
              BitVec.ofNat 64 eidx, by rw [← hsvOf]; exact hldEidx,
              caExtTag (cs.exts[eidx]'heidxLt).kind, by rw [heAddr]; exact hldEkind, ?_⟩
            fbranch hNotQq hIsQq; · exact hFail0
            · rcases hkE : (cs.exts[eidx]'heidxLt).kind with
                ⟨P, zSv⟩ | _ | _ | _ | _ | _ | _ | _
              all_goals first | (rw [hkE] at hIsQq; simp [caExtTag] at hIsQq) | skip
              obtain ⟨pcPtr, phs, hphsLen, hPden, hldPc, hldPlen, hldPci⟩ := hQqLoad P zSv hkE
              have hPlenLt : P.length < 2 ^ 58 :=
                ca_quad_poly_len_lt (m := m) heidxLt hkE (by framecalc using hm)
              refine ⟨BitVec.ofNat 64 P.length,
                by rw [heAddr, show (40 : BitVec 64) = 40#64 from rfl]; exact hldPlen, ?_⟩
              fbranch hPlenNe3 hPlen3; · exact hFail0
              · have hPlenEq3 : P.length = 3 := by
                  have := congrArg BitVec.toNat hPlen3
                  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
                    show (3 : BitVec 64).toNat = 3 from rfl] at this; exact this
                rcases P with _ | ⟨c0, _ | ⟨c1, _ | ⟨c2, _ | _⟩⟩⟩
                all_goals first | simp at hPlenEq3 | skip
                rcases phs with _ | ⟨ph0, _ | ⟨ph1, _ | ⟨ph2, _ | _⟩⟩⟩
                all_goals first | simp at hphsLen | skip
                have hldPc' : loadVal m i64 (L.extsPtr + BitVec.ofNat 64 eidx * 224 + 32) =
                    some pcPtr := by
                  rw [heAddr, show (32 : BitVec 64) = 32#64 from rfl]; exact hldPc
                refine ⟨L.polyPtr, caCtxFullAt_load_poly (by framecalc using hm),
                  L.poolPtr, caCtxFullAt_load_pool (by framecalc using hm),
                  pcPtr, hldPc', ph1, by simpa using hldPci 1 (by simp), ?_⟩
                fbranch hC1Nz hC1Z; · exact hFail0
                · have hc1Eq0 : c1 = 0 := (BigInt.Denotes.eq_one_iff hPden.2.1).mp hC1Z
                  subst hc1Eq0
                  obtain ⟨FP, hSpP, hMonoP, hReP⟩ := caCtxFullAt_split_pool (m := m)
                    (R := CaUnaryPre L st cs res x (.mpolyQ fi ⟨es.length, [⟨c, exps⟩]⟩ Dx) R)
                    (by framecalc using hm)
                  refine ⟨pcPtr, hldPc', ph2, by simpa using hldPci 2 (by simp), ?_⟩
                  refine wp_call_spec hBiCmp ?_; dsimp only [vals, Arg.val]
                  refine ⟨st, c2, 1,
                    FP st ⋆ CaUnaryPre L st cs res x (.mpolyQ fi ⟨es.length, [⟨c, exps⟩]⟩ Dx) R,
                    hst, hPden.2.2.1, BigInt.Denotes.one st, by framecalc using hSpP, ?_⟩
                  fbranch hC2Ne1 hC2Eq1; · exact hFail0
                  · have hc2Eq1 : c2 = 1 := ca_quad_cmp_eq1 hC2Eq1
                    subst hc2Eq1; wp_unfold
                    refine ⟨pcPtr, hldPc', ph0, by simpa using hldPci 0 (by simp), ?_⟩
                    refine wp_call_spec hBiNeg ?_; dsimp only [vals, Arg.val]
                    refine ⟨st, c0,
                      FP st ⋆ CaUnaryPre L st cs res x (.mpolyQ fi ⟨es.length, [⟨c, exps⟩]⟩ Dx) R,
                      hst, hPden.1, by framecalc using hSpP,
                      fun d st1 m1 hst1 hESt1 hDcase hm1 => ?_⟩
                    dsimp only
                    have hCtx1 := ca_quad_neg_pack (m1 := m1) hESt1 hMonoP hReP
                      (by framecalc using hm1)
                    have hFail1 : Q (0#64, ()) m1 := ca_quad_fail_unary
                      ⟨hst1, hESt1, har, ArenaState.Extends.refl ar,
                        CaCtxState.Extends.refl cs, id, id⟩ hCtx1 hQ
                    fbranch hDOom hDNoOom; · exact hFail1
                    · rcases hDcase with rfl | hDenD; · exact absurd rfl hDNoOom
                      · fbranch hDZero hDNz; · exact hFail1
                        · have hdNe : -c0 ≠ 0 := fun h0 =>
                            hDNz ((BigInt.Denotes.eq_one_iff hDenD).mpr h0)
                          obtain ⟨FA, hSpA, hReA⟩ := caCtxFullAt_split_arena
                            (R := CaUnaryPre L st1 cs res x _ R) hCtx1
                          refine ⟨L.polyPtr, caCtxFullAt_load_poly hCtx1,
                            L.arenaPtr, caCtxFullAt_load_arena hCtx1, ?_⟩
                          refine wp_call_spec hAlloc ?_; dsimp only [vals, Arg.val]
                          refine ⟨ar, FA ⋆ CaUnaryPre L st1 cs res x _ R, har,
                            by framecalc using hSpA, fun gen m2 hA1 => ?_⟩
                          obtain ⟨ar1, har1, hEA1, hm2⟩ :=
                            ca_alloc_to_opt (al := 144) har (by decide) hA1
                          dsimp only; refine wp_call_spec hAlloc ?_; dsimp only [vals, Arg.val]
                          refine ⟨ar1, caOptReg gen 144 ⋆ FA ⋆ CaUnaryPre L st1 cs res x _ R,
                            har1, by framecalc using hm2, fun den_ca m3 hA2 => ?_⟩
                          obtain ⟨ar2, har2, hEA2, hm3⟩ :=
                            ca_alloc_to_opt (al := 144) har1 (by decide) hA2
                          dsimp only; refine wp_call_spec hAlloc ?_; dsimp only [vals, Arg.val]
                          refine ⟨ar2, caOptReg gen 144 ⋆ caOptReg den_ca 144 ⋆ FA ⋆
                            CaUnaryPre L st1 cs res x _ R, har2, by framecalc using hm3,
                            fun num_q m4 hA3 => ?_⟩
                          obtain ⟨ar3, har3, hEA3, hm4⟩ :=
                            ca_alloc_to_opt (al := 144) har2 (by decide) hA3
                          dsimp only; refine wp_call_spec hAlloc ?_; dsimp only [vals, Arg.val]
                          refine ⟨ar3, caOptReg gen 144 ⋆ caOptReg den_ca 144 ⋆
                            caOptReg num_q 144 ⋆ FA ⋆ CaUnaryPre L st1 cs res x _ R, har3,
                            by framecalc using hm4, fun tmp m5 hA4 => ?_⟩
                          obtain ⟨ar4, har4, hEA4, hm5⟩ :=
                            ca_alloc_to_opt (al := 144) har3 (by decide) hA4
                          have hEA04 : ar.Extends ar4 := ArenaState.Extends.trans hEA1
                            (ArenaState.Extends.trans hEA2 (ArenaState.Extends.trans hEA3 hEA4))
                          have hCtx5 : (CaCtxFullAt L ctx st1 ar4 cs ⋆ caOptReg gen 144 ⋆
                              caOptReg den_ca 144 ⋆ caOptReg num_q 144 ⋆ caOptReg tmp 144 ⋆
                              CaUnaryPre L st1 cs res x
                                (.mpolyQ fi ⟨es.length, [⟨c, exps⟩]⟩ Dx) R) m5 := by
                            have h := hReA ar4 _ m5 (by framecalc using hm5); framecalc using h
                          have hFail5 : Q (0#64, ()) m5 := by
                            obtain ⟨arF, harF, hEAF, hCF⟩ := ca_quad_alloc4_fail har4 hCtx5
                            exact (hQ 0#64 st1 arF cs (.rat 0) m5 (Or.inl rfl)
                              ⟨hst1, hESt1, harF, ArenaState.Extends.trans hEA04 hEAF,
                               CaCtxState.Extends.refl cs, id, id⟩).2 rfl hCF
                          dsimp only
                          fbranch hG0 hGnz; · exact hFail5
                          fbranch hD0 hDnz; · exact hFail5
                          fbranch hN0 hNnz; · exact hFail5
                          fbranch hT0 hTnz; · exact hFail5
                          have hR4 := ca_quad_alloc4_ready hGnz hDnz hNnz hTnz hCtx5
                          obtain ⟨extPtr5, hldExtPtr5, hldEidx5⟩ :=
                            caCtxFullAt_load_mpoly_ext_idx (m := m5) hget hsvLt
                              (by framecalc using hR4)
                          wp_unfold; refine ⟨extPtr5, by rw [hfAddr]; exact hldExtPtr5,
                            BitVec.ofNat 64 eidx, by rw [← hsvOf]; exact hldEidx5, ?_⟩
                          refine wp_call_spec hSetGen ?_; dsimp only [vals, Arg.val]
                          refine ⟨L, st1, ar4, cs, region den_ca 144 ⋆ region num_q 144 ⋆
                            CaFullSlot tmp ⋆ CaUnaryPre L st1 cs res x _ R, hst1, har4,
                            by framecalc using hR4,
                            fun rcG st2 ar5 cs1 genE m6 hrcG hStepG hExts1 => ?_⟩
                          have hStep02 : CaStep st st2 ar ar5 cs cs1 :=
                            CaStep.trans ⟨hst1, hESt1, har4, hEA04,
                              CaCtxState.Extends.refl cs, id, id⟩ hStepG
                          dsimp only; refine ⟨fun h1g hwfG hscG hdenG hm6 => ?_, fun h0g hm6 => ?_⟩
                          · subst h1g; fbranch hbadg _hg; · exact absurd hbadg (by decide)
                            have hUn6 := sep_mono (P' := CaUnaryPre L st2 cs1 res x _ R)
                              (fun _ hu => caUnaryPre_monoA hStepG.2.1 hStepG.2.2.2.2.1 hu)
                              (by framecalc using hm6 : (CaUnaryPre L st1 cs res x _ R ⋆ _) m6)
                            refine wp_call_spec hInit ?_; dsimp only [vals, Arg.val]
                            refine ⟨st2, CaCtxFullAt L ctx st2 ar5 cs1 ⋆ CaFullAt st2 gen genE ⋆
                              region den_ca 144 ⋆ CaFullSlot tmp ⋆ CaUnaryPre L st2 cs1 res x _ R,
                              hStepG.1, by unfold CaHdrSlot; framecalc using hUn6, fun m7 hm7 => ?_⟩
                            dsimp only
                            have hrx7 : CaReads st2 m7 x (.mpolyQ fi ⟨es.length, [⟨c, exps⟩]⟩ Dx) :=
                              caUnaryPre_reads_x_frame (by framecalc using hm7 :
                                (CaCtxFullAt L ctx st2 ar5 cs1 ⋆ CaUnaryPre L st2 cs1 res x _ R ⋆
                                  (CaInitAt st2 num_q ⋆ CaFullAt st2 gen genE ⋆
                                   region den_ca 144 ⋆ CaFullSlot tmp)) m7)
                            obtain ⟨hok0, hok1, hok2, FA7, hSpA7, hReA7⟩ :=
                              ca_quad_init_num_q_split_arena (fi := fi) (nv := es.length) (m := m7)
                                (by framecalc using hm7)
                            wp_unfold; refine ⟨BitVec.ofNat 64 fi, caReads_load_field hnsX hrx7,
                              hok0, hok1, hok2, ?_⟩
                            refine wp_call_spec hMpOne ?_; dsimp only [vals, Arg.val]
                            refine ⟨st2, ar5, es.length, FA7 ⋆ cell64 num_q (BitVec.ofNat 64 fi) ⋆
                              cell64 (num_q + 8#64) 0#64 ⋆ BigRat.AtRat st2 (num_q + 16#64) 0 ⋆
                              region (num_q + 32#64) 32 ⋆ cell64 (num_q + 64#64) 0#64 ⋆
                              cell64 (num_q + 72#64) 0#64 ⋆ cell64 (num_q + 80#64) 0#64 ⋆
                              cell64 (num_q + 88#64) 0#64 ⋆
                              cell64 (num_q + 96#64) (BitVec.ofNat 64 es.length) ⋆
                              CaFullAt st2 gen genE ⋆ region den_ca 144 ⋆ CaFullSlot tmp ⋆
                              CaUnaryPre L st2 cs1 res x (.mpolyQ fi ⟨es.length, [⟨c, exps⟩]⟩ Dx) R,
                              hStepG.1, hStepG.2.2.1, hnvLt24,
                              by rw [show (104 : BitVec 64) = 104#64 from rfl,
                                  show (96 : BitVec 64) = 96#64 from rfl,
                                  show (136 : BitVec 64) = 136#64 from rfl]
                                 exact hSpA7, fun rcO ar6 m8 hrcO har6 hEA6 => ?_⟩
                            have hStep06 := CaStep.trans hStep02
                              ⟨hStepG.1, PoolState.Extends.refl st2, har6, hEA6,
                               CaCtxState.Extends.refl cs1, id, id⟩
                            dsimp only; refine ⟨fun h1o hm8 => ?_, fun h0o hm8 => ?_⟩
                            · subst h1o; fbranch hbado _ho; · exact absurd hbado (by decide)
                              have hCtx8 := hReA7 ar6 _ m8 (by framecalc using hm8)
                              rw [← hexpsLen] at hCtx8
                              obtain ⟨dc8, de8, dl8, da8, nc8, hc8, FP9, hDenC8,
                                hldDc, hs0, hldDe, hs1, hldDl, hs2, hldDa, hs3, hs4,
                                hldNc8, hldHc8, hSpP9, hMonoP9, hReP9⟩ :=
                                ca_quad_copy5_prep_pool (m := m8) (by framecalc using hCtx8)
                              rw [hexpsLen] at hldNc8 hldHc8 hSpP9
                              wp_unfold
                              refine ⟨dc8, hldDc, hs0, de8, hldDe, hs1, dl8, hldDl, hs2,
                                da8, hldDa, hs3, hs4, nc8, hldNc8, hc8, hldHc8, ?_⟩
                              refine wp_call_spec hBiMul ?_; dsimp only [vals, Arg.val]
                              let P9 := caQuadDenPin x dc8 de8 dl8 da8 (FP9 st2 ⋆
                                NumQOwned st2 num_q fi es.length dc8 de8 dl8 da8 ⋆
                                CaFullAt st2 gen genE ⋆ CaFullSlot tmp ⋆
                                CaUnaryPre L st2 cs1 res x
                                  (.mpolyQ fi ⟨es.length, [⟨c, exps⟩]⟩ Dx) R)
                              refine ⟨st2, c, -c0, region den_ca 144 ⋆ P9, hStepG.1, hDenC8,
                                BigInt.Denotes.mono hStepG.2.1 hDenD,
                                by dsimp only [P9]; framecalc using hSpP9,
                                fun cd st3 m9 hst3 hESt3 hCdCase hm9 => ?_⟩
                              have hStep09 := CaStep.trans hStep06
                                ⟨hst3, hESt3, har6, ArenaState.Extends.refl ar6,
                                 CaCtxState.Extends.refl cs1, id, id⟩
                              dsimp only; fbranch hCdOom hCdOk
                              · have hm9S := sep_mono (P' := CaFullSlot den_ca)
                                  (fun _ hr => caHdrSlot_to_caFullSlot hr)
                                  (by dsimp only [P9] at hm9; framecalc using hm9 :
                                    (region den_ca 144 ⋆ _) m9)
                                obtain ⟨arF, harF, hEF, hCF⟩ := ca_quad_retire4_gen_numq_den_tmp
                                  (m := m9) har6 hESt3 hMonoP9 hReP9 (by framecalc using hm9S)
                                exact ca_quad_step_retire_oom hStep09 harF hEF hCF hQ
                              · rcases hCdCase with rfl | hDenCd
                                · exact absurd rfl hCdOk
                                · refine wp_call_spec hInit ?_; dsimp only [vals, Arg.val]
                                  refine ⟨st3, BiPool.At L.poolPtr st3 ⋆ P9, hst3,
                                    by unfold CaHdrSlot; framecalc using hm9, fun m10 hm10 => ?_⟩
                                  dsimp only
                                  have hDenSlot := sep_mono
                                    (P' := cell64 den_ca 0#64 ⋆ cell64 (den_ca + 8#64) 0#64 ⋆
                                      BigRat.Slot (den_ca + 16#64) ⋆ region (den_ca + 32#64) 112)
                                    (fun _ h0 => ca_quad_init_den_ca_slot h0)
                                    (by framecalc using hm10 : (CaInitAt st3 den_ca ⋆ _) m10)
                                  wp_unfold; refine wp_call_spec hBrNorm ?_
                                  dsimp only [vals, Arg.val]
                                  refine ⟨st3, 1, c * -c0, cell64 den_ca 0#64 ⋆
                                    cell64 (den_ca + 8#64) 0#64 ⋆ region (den_ca + 32#64) 112 ⋆ P9,
                                    hst3, BigInt.Denotes.one st3, hDenCd,
                                    by dsimp only [P9]; framecalc using hDenSlot,
                                    fun rcB st4 m11 hrcB hst4 hESt4 => ?_⟩
                                  have hStep011 := CaStep.trans hStep09
                                    ⟨hst4, hESt4, har6, ArenaState.Extends.refl ar6,
                                     CaCtxState.Extends.refl cs1, id, id⟩
                                  have hESt24 := PoolState.Extends.trans hESt3 hESt4
                                  dsimp only; refine ⟨fun h1b hcdNe hm11 => ?_, fun h0b hm11 => ?_⟩
                                  · subst h1b; fbranch hbadb _hb; · exact absurd hbadb (by decide)
                                    rw [bigRat_mkNorm_eq_ofRat_div 1 (c * -c0) hcdNe] at hm11
                                    let qDen : Rat := 1 / ((c * -c0 : Int) : Rat)
                                    obtain ⟨hCtx11, hdc11, hde11, hdl11, hda11⟩ :=
                                      ca_quad_den_pin_unpack (denE := .rat qDen) (m := m11) hESt24
                                        hMonoP9 hReP9 (by dsimp only [CaFullAt, BigRat.AtRat, P9]
                                                            at hm11 ⊢
                                                          framecalc using hm11)
                                    have hBin1 := ca_num_q_binPre_pack
                                      (caElemWf_mono_ctx hStepG.2.2.2.2.1 hxwf) hnvD
                                      hdc11 hde11 hdl11 hda11 hCtx11
                                    have hwfNQ : CaElemWf cs1
                                        (.mpolyQ fi Dx (mpolyOne es.length)) := by
                                      rw [← hnvD]
                                      exact caElemWf_mpolyQ_one
                                        (caElemWf_mono_ctx hStepG.2.2.2.2.1 hxwf)
                                    refine wp_call_spec hMul ?_; dsimp only [vals, Arg.val]
                                    refine ⟨L, st4, ar6, cs1, .mpolyQ fi Dx (mpolyOne es.length),
                                      genE, NumQOwned st4 num_q fi es.length dc8 de8 dl8 da8 ⋆
                                        CaFullAt st4 gen genE ⋆ CaFullAt st4 den_ca (.rat qDen) ⋆
                                        CaUnaryPre L st4 cs1 res x _ R,
                                      hst4, har6, hwfNQ, hwfG, hBin1,
                                      fun rcM1 st5 ar7 cs2 tmpE m12 hrcM1 hStepM1 => ?_⟩
                                    have hStep012 := CaStep.trans hStep011 hStepM1
                                    dsimp only; refine ⟨fun h1m hwfT hscT hdenT _ _ hm12 => ?_,
                                      fun h0m hm12 => ?_⟩
                                    · subst h1m; fbranch hbadm _hm; · exact absurd hbadm (by decide)
                                      obtain ⟨ar8, har8, hEA8, hBin2⟩ :=
                                        ca_quad_prep_mul2 (m := m12)
                                        hStepM1.2.2.1 hStepM1.2.1 (by framecalc using hm12)
                                      have hStep012' := CaStep.trans hStep012
                                        ⟨hStepM1.1, PoolState.Extends.refl st5, har8, hEA8,
                                         CaCtxState.Extends.refl cs2, id, id⟩
                                      refine wp_call_spec hMul ?_; dsimp only [vals, Arg.val]
                                      refine ⟨L, st5, ar8, cs2, tmpE, .rat qDen,
                                        CaFullAt st5 tmp tmpE ⋆ CaFullAt st5 den_ca (.rat qDen) ⋆ R,
                                        hStepM1.1, har8, hwfT, trivial, hBin2,
                                        fun rcM2 st6 ar9 cs3 xr m13 hrcM2 hStepM2 => ?_⟩
                                      have hStep013 := CaStep.trans hStep012' hStepM2
                                      dsimp only; refine ⟨fun h1m2 hwfX hscX hdenX _ _ hm13 => ?_,
                                        fun h0m2 hm13 => ?_⟩
                                      · subst h1m2; wp_unfold
                                        have heNat : (BitVec.ofNat 64 eidx).toNat = eidx := by
                                          rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by
                                            have := hwf0.2.1; have := hwf0.1.2.2.2.2.1; omega)]
                                        exact ca_quad_finalize_ok hwf0 hfiLt hget hsvLt rfl heidxLt
                                          hexpsLen hExps1 hExps0 hkE hcNe hdNe hStepG.2.2.2.2.1
                                          hExts1 hscG (by simpa [heNat] using hdenG) hscT hdenT
                                          hwfX hscX hdenX hStep013 hStepM2.1 hStepM2.2.2.1 hBin2
                                          (by framecalc using hm13) hQ
                                      · subst h0m2; wp_unfold
                                        obtain ⟨arF, harF, hEF, hCF⟩ := ca_quad_retire2_mul2
                                          hStepM2.2.2.1 (by framecalc using hm13 :
                                            (CaCtxFullAt L ctx st6 ar9 cs3 ⋆ (CaFullSlot res ⋆ R) ⋆
                                             CaFullAt st5 tmp tmpE ⋆
                                             CaFullAt st5 den_ca (.rat qDen)) m13)
                                        exact ca_quad_step_retire_oom hStep013 harF hEF
                                          (by framecalc using hCF) hQ
                                    · subst h0m; fbranch _hm hbadm
                                      · obtain ⟨arF, harF, hEF, hCF⟩ := ca_quad_retire4_mul1_oom
                                          (m := m12) hStepM1.2.2.1 (by framecalc using hm12)
                                        exact ca_quad_step_retire_oom hStep012 harF hEF hCF hQ
                                      · exact absurd rfl hbadm
                                  · subst h0b; fbranch _hb hbadb
                                    · obtain ⟨arF, harF, hEF, hCF⟩ := ca_quad_brnorm_oom (m := m11)
                                        har6 hESt24 hMonoP9 hReP9 (by dsimp only [P9] at hm11
                                                                      framecalc using hm11)
                                      exact ca_quad_step_retire_oom hStep011 harF hEF hCF hQ
                                    · exact absurd rfl hbadb
                            · subst h0o; fbranch _ho hbado
                              · have hCtx8 := hReA7 ar6 _ m8 (by framecalc using hm8)
                                obtain ⟨arF, harF, hEF, hCF⟩ := ca_quad_retire4_mpOne_oom (m := m8)
                                  har6 (by framecalc using hCtx8)
                                exact ca_quad_step_retire_oom hStep06 harF hEF hCF hQ
                              · exact absurd rfl hbado
                          · subst h0g; fbranch _hg hbadg
                            · obtain ⟨arF, harF, hEF, hCF⟩ := ca_quad_retire4_setGen_oom (m := m6)
                                hStepG.2.2.1 (by framecalc using hm6)
                              exact ca_quad_step_retire_oom hStep02 harF hEF hCF hQ
                            · exact absurd rfl hbadg
      · wp_unfold; exact hJ (BitVec.ofNat 64 es.length) 0#64 m
          ⟨rfl, Nat.zero_le _, Or.inl hnvToNat, fun _ hj _ => nomatch hj⟩

/-! ## 21. `ca_inv_wp` Helpers & Proof (Fn 21) -/

private theorem caCtxFullAt_split_poly_with_fields_args {L : CaCtxLayout} {ctxPtr : BitVec 64}
    {st : PoolState} {ar : ArenaState} {cs : CaCtxState} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (CaCtxFullAt L ctxPtr st ar cs ⋆ R) m) :
    ∃ F : PoolState → Mem 64 → Prop,
      (CaPolyCtxPtrs L.polyPtr L.poolPtr L.arenaPtr st ar ⋆ F st ⋆ R) m ∧
      (∀ s1 s2 m0, s1.Extends s2 → F s1 m0 → F s2 m0) ∧
      (∀ mF, F st mF → ∀ fi e nfMod, cs.fields[fi]? = some (.nf e nfMod) →
        FmpqPolyReads st mF (L.fieldsPtr + BitVec.ofNat 64 (96 * fi) + 24#64) nfMod) ∧
      (∀ mF, F st mF → ∀ aidx (hlt : aidx < cs.args.length),
        memSub (cs.argSnap aidx) mF ∧
        CaFullAt st (L.argsPtr + BitVec.ofNat 64 (144 * aidx)) (cs.args[aidx]'hlt)
          (cs.argSnap aidx)) ∧
      ∀ st' ar' R' m',
        (CaPolyCtxPtrs L.polyPtr L.poolPtr L.arenaPtr st' ar' ⋆ F st' ⋆ R') m' →
        (CaCtxFullAt L ctxPtr st' ar' cs ⋆ R') m' := by
  obtain ⟨hwf, _⟩ := caCtxFullAt_unpack hm
  obtain ⟨mCtx, mR, rfl, hdisjR, ⟨_, hu0⟩, hR⟩ := sep_iff.mp hm
  obtain ⟨mQ, mT, rfl, hdisjQT, ⟨h1, h2, h3, hQm⟩, hT⟩ := sep_iff.mp
    (by framecalc using hu0 :
      (CaQqbarCtxPtrs L.qctxPtr L.polyPtr L.arbPtr L.poolPtr L.arenaPtr L.scrPtr L.scrCap st ar ⋆
       (cell64 ctxPtr L.polyPtr ⋆ cell64 (ctxPtr + 8#64) L.arbPtr ⋆
        cell64 (ctxPtr + 16#64) L.qctxPtr ⋆ cell64 (ctxPtr + 24#64) L.extsPtr ⋆
        cell64 (ctxPtr + 32#64) (BitVec.ofNat 64 cs.exts.length) ⋆
        cell64 (ctxPtr + 40#64) (BitVec.ofNat 64 L.extCap) ⋆
        cell64 (ctxPtr + 48#64) L.fieldsPtr ⋆
        cell64 (ctxPtr + 56#64) (BitVec.ofNat 64 cs.fields.length) ⋆
        cell64 (ctxPtr + 64#64) (BitVec.ofNat 64 L.fieldCap) ⋆
        cell64 (ctxPtr + 72#64) L.argsPtr ⋆
        cell64 (ctxPtr + 80#64) (BitVec.ofNat 64 cs.args.length) ⋆
        cell64 (ctxPtr + 88#64) (BitVec.ofNat 64 L.argCap) ⋆
        cell64 (ctxPtr + 96#64) cs.precLim ⋆ cell64 (ctxPtr + 104#64) cs.vietaLim ⋆
        cell64 (ctxPtr + 112#64) cs.trigForm ⋆ CaExtArrayAt st L.extsPtr cs.exts ⋆
        region (L.extsPtr + BitVec.ofNat 64 (224 * cs.exts.length))
          (224 * (L.extCap - cs.exts.length)) ⋆ CaFieldArrayAt st L.fieldsPtr cs.fields ⋆
        region (L.fieldsPtr + BitVec.ofNat 64 (96 * cs.fields.length))
          (96 * (L.fieldCap - cs.fields.length)) ⋆
        CaArgArrayAt st L.argsPtr cs.args cs.argSnap ⋆
        region (L.argsPtr + BitVec.ofNat 64 (144 * cs.args.length))
          (144 * (L.argCap - cs.args.length)))) mCtx)
  let F : PoolState → Mem 64 → Prop := fun s =>
    cell64 L.qctxPtr L.polyPtr ⋆ cell64 (L.qctxPtr + 8#64) L.arbPtr ⋆
    cell64 L.arbPtr L.poolPtr ⋆ cell64 (L.arbPtr + 8#64) L.scrPtr ⋆
    cell64 (L.arbPtr + 16#64) (BitVec.ofNat 64 L.scrCap) ⋆ region L.scrPtr L.scrCap ⋆
    cell64 ctxPtr L.polyPtr ⋆ cell64 (ctxPtr + 8#64) L.arbPtr ⋆
    cell64 (ctxPtr + 16#64) L.qctxPtr ⋆ cell64 (ctxPtr + 24#64) L.extsPtr ⋆
    cell64 (ctxPtr + 32#64) (BitVec.ofNat 64 cs.exts.length) ⋆
    cell64 (ctxPtr + 40#64) (BitVec.ofNat 64 L.extCap) ⋆ cell64 (ctxPtr + 48#64) L.fieldsPtr ⋆
    cell64 (ctxPtr + 56#64) (BitVec.ofNat 64 cs.fields.length) ⋆
    cell64 (ctxPtr + 64#64) (BitVec.ofNat 64 L.fieldCap) ⋆ cell64 (ctxPtr + 72#64) L.argsPtr ⋆
    cell64 (ctxPtr + 80#64) (BitVec.ofNat 64 cs.args.length) ⋆
    cell64 (ctxPtr + 88#64) (BitVec.ofNat 64 L.argCap) ⋆
    cell64 (ctxPtr + 96#64) cs.precLim ⋆ cell64 (ctxPtr + 104#64) cs.vietaLim ⋆
    cell64 (ctxPtr + 112#64) cs.trigForm ⋆ CaExtArrayAt s L.extsPtr cs.exts ⋆
    region (L.extsPtr + BitVec.ofNat 64 (224 * cs.exts.length))
      (224 * (L.extCap - cs.exts.length)) ⋆ CaFieldArrayAt s L.fieldsPtr cs.fields ⋆
    region (L.fieldsPtr + BitVec.ofNat 64 (96 * cs.fields.length))
      (96 * (L.fieldCap - cs.fields.length)) ⋆
    CaArgArrayAt s L.argsPtr cs.args cs.argSnap ⋆
    region (L.argsPtr + BitVec.ofNat 64 (144 * cs.args.length))
      (144 * (L.argCap - cs.args.length))
  refine ⟨F, ?_, ?_, ?_, ?_, fun st' ar' R' m' hm' => ?_⟩
  · have hAll := sep_iff.mpr ⟨mQ.union mT, mR, rfl, hdisjR,
      sep_iff.mpr ⟨mQ, mT, rfl, hdisjQT, hQm, hT⟩, hR⟩
    unfold CaPolyCtxPtrs; dsimp only [F]; framecalc using hAll
  · intro s1 s2 m0 hExt hF0; dsimp only [F] at hF0 ⊢
    have hE := sep_mono (P' := CaExtArrayAt s2 L.extsPtr cs.exts)
      (fun _ h => CaExtArrayAt.mono hExt h)
      (by framecalc using hF0 : (CaExtArrayAt s1 L.extsPtr cs.exts ⋆ _) m0)
    have hFi := sep_mono (P' := CaFieldArrayAt s2 L.fieldsPtr cs.fields)
      (fun _ h => CaFieldArrayAt.mono hExt h)
      (by framecalc using hE : (CaFieldArrayAt s1 L.fieldsPtr cs.fields ⋆ _) m0)
    have hAr := sep_mono (P' := CaArgArrayAt s2 L.argsPtr cs.args cs.argSnap)
      (fun _ h => CaArgArrayAt.mono hExt h)
      (by framecalc using hFi : (CaArgArrayAt s1 L.argsPtr cs.args cs.argSnap ⋆ _) m0)
    framecalc using hAr
  · intro mF hF fi e nfMod hget
    have hfi : fi < cs.fields.length := by
      apply Classical.byContradiction; intro h
      rw [List.getElem?_eq_none (by omega)] at hget; cases hget
    dsimp only [F] at hF
    obtain ⟨_, hSpF, _, _⟩ := caFieldArrayAt_split_idx hfi
      (by framecalc using hF : (CaFieldArrayAt st L.fieldsPtr cs.fields ⋆ _) mF)
    have hfEq : cs.fields[fi]'hfi = .nf e nfMod :=
      Option.some.inj ((List.getElem?_eq_getElem hfi).symm.trans hget)
    rw [hfEq] at hSpF
    obtain ⟨mFl, _, huFl, hdFl, ⟨_, hFl⟩, _⟩ := sep_iff.mp hSpF
    obtain ⟨mQp, _, huQp, hdQp, hQp, _⟩ := sep_iff.mp
      (by framecalc using hFl :
        (FmpqPolyAt st (L.fieldsPtr + BitVec.ofNat 64 (96 * fi) + 24#64) nfMod ⋆ _) mFl)
    exact ⟨mQp, memSub_trans (m2 := mFl) (by rw [← huQp]; exact memSub_union_left hdQp)
      (by rw [← huFl]; exact memSub_union_left hdFl), hQp⟩
  · intro mF hF aidx hlt; dsimp only [F] at hF
    exact caArgArrayAt_extract_snap (i := aidx) hlt
      (by framecalc using hF : (CaArgArrayAt st L.argsPtr cs.args cs.argSnap 0 ⋆ _) mF)
  · unfold CaPolyCtxPtrs at hm'; dsimp only [F] at hm'
    have hq' := caQqbarCtxPtrs_pack (qctx := L.qctxPtr) (poly := L.polyPtr) (arb := L.arbPtr)
      (pool := L.poolPtr) (arena := L.arenaPtr) (scr := L.scrPtr) (cap := L.scrCap)
      h1 h2 h3 (by framecalc using hm' : (cell64 L.qctxPtr L.polyPtr ⋆
        cell64 (L.qctxPtr + 8#64) L.arbPtr ⋆ cell64 L.polyPtr L.poolPtr ⋆
        cell64 (L.polyPtr + 8#64) L.arenaPtr ⋆ cell64 L.arbPtr L.poolPtr ⋆
        cell64 (L.arbPtr + 8#64) L.scrPtr ⋆ cell64 (L.arbPtr + 16#64) (BitVec.ofNat 64 L.scrCap) ⋆
        BiPool.At L.poolPtr st' ⋆ FlintArenaAt L.arenaPtr ar' ⋆ region L.scrPtr L.scrCap ⋆ _) m')
    exact caCtxFullAt_pack hwf (by framecalc using hq')

private theorem ca_poly_unary_reads_x {L : CaCtxLayout} {st : PoolState} {cs : CaCtxState}
    {res x : BitVec 64} {xv : CaElemRef} {F R P : Mem 64 → Prop} {m : Mem 64}
    (hArgs : ∀ mF, F mF → ∀ aidx (hlt : aidx < cs.args.length),
      memSub (cs.argSnap aidx) mF ∧
      CaFullAt st (L.argsPtr + BitVec.ofNat 64 (144 * aidx)) (cs.args[aidx]'hlt) (cs.argSnap aidx))
    (hm : (F ⋆ CaUnaryPre L st cs res x xv R ⋆ P) m) : CaReads st m x xv := by
  obtain ⟨mF, mB, rfl, hdFB, hF, hB⟩ := sep_iff.mp
    (by framecalc using hm : (F ⋆ (CaUnaryPre L st cs res x xv R ⋆ P)) m)
  obtain ⟨mU, _, huU, hdU, hU, _⟩ := sep_iff.mp hB
  unfold CaUnaryPre at hU
  obtain ⟨mRes, mRx, huRx, hdRx, hRes, hRd, _⟩ := sep_iff.mp hU
  by_cases hrx : res = x
  · subst hrx; simp only [↓reduceIte] at hRes
    exact CaReads.mono_mem (memSub_trans (m2 := mB)
      (memSub_trans (m2 := mU) (by rw [← huRx]; exact memSub_union_left hdRx)
        (by rw [← huU]; exact memSub_union_left hdU)) memSub_union_right)
      (caFullAt_to_caReads (R := emp) (m := mRes) (by framecalc using hRes))
  · rcases hRd hrx with hr | ⟨aidx, hlt, hp, ha⟩ |
      ⟨fi, aidx, Nx, Dx, P0, hlt, ha, _, rfl, h0, h8, hq, hcan, hden, hnum⟩
    · exact CaReads.mono_mem (memSub_trans (m2 := mB)
        (memSub_trans (m2 := mU) (by rw [← huRx]; exact memSub_union_right)
          (by rw [← huU]; exact memSub_union_left hdU)) memSub_union_right) hr
    · obtain ⟨hsubS, hAt⟩ := hArgs mF hF aidx hlt
      have hxeq : cs.args[aidx]'hlt = xv :=
        Option.some.inj ((List.getElem?_eq_getElem hlt).symm.trans ha)
      rw [← hp, hxeq] at hAt
      exact CaReads.mono_mem (memSub_trans (m2 := mF) hsubS (memSub_union_left hdFB))
        (caFullAt_to_caReads (R := emp) (m := cs.argSnap aidx) (by framecalc using hAt))
    · obtain ⟨hsubS, _⟩ := hArgs mF hF aidx hlt
      have hsubRxB : memSub mRx mB :=
        memSub_trans (m2 := mU) (by rw [← huRx]; exact memSub_union_right)
          (by rw [← huU]; exact memSub_union_left hdU)
      have hsubRx : memSub mRx (mF.union mB) := memSub_trans (m2 := mB) hsubRxB memSub_union_right
      have hdSR : (cs.argSnap aidx).inter mRx = ∅ := by
        rw [inter_eq]; ext k; simp only [getElem?_inter]
        by_cases hk : k ∈ mRx
        · obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp
            (Std.ExtHashMap.mem_iff_isSome_getElem?.mp hk)
          have hbV : mB[k]? = some v := hsubRxB k v hv
          have hnS : (cs.argSnap aidx)[k]? = none := Std.ExtHashMap.getElem?_eq_none fun hmS => by
            obtain ⟨w, hw⟩ := Option.isSome_iff_exists.mp
              (Std.ExtHashMap.mem_iff_isSome_getElem?.mp hmS)
            have hfV : mF[k]? = some w := hsubS k w hw
            exact (eq_empty_iff_forall_not_mem.mp hdFB k) (by
              rw [inter_eq, mem_inter_iff]
              exact ⟨Std.ExtHashMap.mem_iff_isSome_getElem?.mpr (by rw [hfV]; rfl),
                Std.ExtHashMap.mem_iff_isSome_getElem?.mpr (by rw [hbV]; rfl)⟩)
          simp only [hk, ↓reduceIte, hnS, getElem?_empty]
        · simp only [hk, ↓reduceIte, getElem?_empty]
      have hsubSR : memSub ((cs.argSnap aidx).union mRx) (mF.union mB) := by
        intro k v hk; simp only [union_eq, getElem?_union] at hk ⊢
        cases hr : mRx[k]? with
        | some w => rw [hr] at hk; cases hk; rw [hsubRxB k v hr]; rfl
        | none =>
          rw [hr] at hk; dsimp only [Option.or] at hk
          cases hb : mB[k]? with
          | some w =>
            exfalso; exact (eq_empty_iff_forall_not_mem.mp hdFB k) (by
              rw [inter_eq, mem_inter_iff]
              exact ⟨Std.ExtHashMap.mem_iff_isSome_getElem?.mpr (by rw [hsubS k v hk]; rfl),
                Std.ExtHashMap.mem_iff_isSome_getElem?.mpr (by rw [hb]; rfl)⟩)
          | none => dsimp only [Option.or]; exact hsubS k v hk
      have ha104 : x + 64#64 + 40#64 = x + 104#64 := by rw [BitVec.add_assoc]; rfl
      obtain ⟨qn, qd, hqn, hqd⟩ := hq
      exact ⟨loadVal_of_memSub hsubRx h0, loadVal_of_memSub hsubRx h8,
        ⟨qn, qd, loadVal_of_memSub hsubRx hqn, loadVal_of_memSub hsubRx hqd⟩, hcan,
        FmpzMpolyReads.mono_mem hsubSR (hnum hdSR),
        by rw [ha104]; exact FmpzMpolyReads.mono_mem hsubRx hden⟩

private theorem ca_inv_retire_out_fullAt {L : CaCtxLayout} {ctx out : BitVec 64}
    {st : PoolState} {ar : ArenaState} {cs : CaCtxState} {outR : CaElemRef}
    {P : Mem 64 → Prop} {m : Mem 64} (har : ar.Wf)
    (hm : (CaCtxFullAt L ctx st ar cs ⋆ CaFullAt st out outR ⋆ P) m) :
    ∃ ar' : ArenaState, ar'.Wf ∧ ar.Extends ar' ∧ (CaCtxFullAt L ctx st ar' cs ⋆ P) m := by
  have hSl := sep_mono (P' := CaFullSlot out) (fun _ h => caFullAt_to_caFullSlot h)
    (by framecalc using hm : (CaFullAt st out outR ⋆ _) m)
  obtain ⟨ar1, har1, hE1, hH1⟩ := caCtxFullAt_retire_slot (m := m) har
    (by framecalc using hSl : (CaCtxFullAt L ctx st ar cs ⋆ CaFullSlot out ⋆ P) m)
  obtain ⟨ar2, har2, hE2, hC2⟩ := caCtxFullAt_retire_region (n := 144) (m := m) har1 (by decide)
    (by unfold CaHdrSlot at hH1; framecalc using hH1)
  exact ⟨ar2, har2, ArenaState.Extends.trans hE1 hE2, hC2⟩

private theorem ca_inv_retire_out_slot {L : CaCtxLayout} {ctx out : BitVec 64}
    {st : PoolState} {ar : ArenaState} {cs : CaCtxState} {P : Mem 64 → Prop} {m : Mem 64}
    (har : ar.Wf) (hm : (CaCtxFullAt L ctx st ar cs ⋆ CaFullSlot out ⋆ P) m) :
    ∃ ar' : ArenaState, ar'.Wf ∧ ar.Extends ar' ∧ (CaCtxFullAt L ctx st ar' cs ⋆ P) m := by
  obtain ⟨ar1, har1, hE1, hH1⟩ := caCtxFullAt_retire_slot (m := m) har hm
  obtain ⟨ar2, har2, hE2, hC2⟩ := caCtxFullAt_retire_region (n := 144) (m := m) har1 (by decide)
    (by unfold CaHdrSlot at hH1; framecalc using hH1)
  exact ⟨ar2, har2, ArenaState.Extends.trans hE1 hE2, hC2⟩

private theorem ca_inv_nf_pre_pack {L : CaCtxLayout} {res x out : BitVec 64}
    {st : PoolState} {ar : ArenaState} {cs : CaCtxState} {fi e0 : Nat} {P nfMod : FmpqPoly}
    {FP : PoolState → Mem 64 → Prop} {R : Mem 64 → Prop} {m : Mem 64}
    (hget : cs.fields[fi]? = some (.nf e0 nfMod))
    (hFields : ∀ mF, FP st mF → ∀ fi' e' nf', cs.fields[fi']? = some (.nf e' nf') →
      FmpqPolyReads st mF (L.fieldsPtr + BitVec.ofNat 64 (96 * fi') + 24#64) nf')
    (hArgs : ∀ mF, FP st mF → ∀ aidx (hlt : aidx < cs.args.length),
      memSub (cs.argSnap aidx) mF ∧
      CaFullAt st (L.argsPtr + BitVec.ofNat 64 (144 * aidx)) (cs.args[aidx]'hlt) (cs.argSnap aidx))
    (hm : (CaPolyCtxPtrs L.polyPtr L.poolPtr L.arenaPtr st ar ⋆ FP st ⋆
      cell64 out (BitVec.ofNat 64 fi) ⋆ cell64 (out + 8#64) 0#64 ⋆
      BigRat.Slot (out + 16#64) ⋆ FmpqPolySlot (out + 32#64) ⋆
      region (out + 64#64) 80 ⋆ CaUnaryPre L st cs res x (.nf fi P) R) m) :
    (CaPolyCtxPtrs L.polyPtr L.poolPtr L.arenaPtr st ar ⋆ FmpqPolySlot (out + 32#64) ⋆
      (fun mR => FmpqPolyReads st mR (x + 32#64) P ∧
        FmpqPolyReads st mR (L.fieldsPtr + BitVec.ofNat 64 fi * 96#64 + 24#64) nfMod ∧
        (FP st ⋆ cell64 out (BitVec.ofNat 64 fi) ⋆ cell64 (out + 8#64) 0#64 ⋆
         BigRat.Slot (out + 16#64) ⋆ region (out + 64#64) 80 ⋆
         CaUnaryPre L st cs res x (.nf fi P) R) mR)) m := by
  obtain ⟨mA, mR, hu, hd, hA, hR⟩ := sep_iff.mp
    (by framecalc using hm :
      ((CaPolyCtxPtrs L.polyPtr L.poolPtr L.arenaPtr st ar ⋆ FmpqPolySlot (out + 32#64)) ⋆
       (FP st ⋆ cell64 out (BitVec.ofNat 64 fi) ⋆ cell64 (out + 8#64) 0#64 ⋆
        BigRat.Slot (out + 16#64) ⋆ region (out + 64#64) 80 ⋆
        CaUnaryPre L st cs res x (.nf fi P) R)) m)
  have hRdX := ca_poly_unary_reads_x hArgs
    (by framecalc using hR : (FP st ⋆ CaUnaryPre L st cs res x (.nf fi P) R ⋆ _) mR)
  obtain ⟨mF, _, huF, hdF, hF, _⟩ := sep_iff.mp (by framecalc using hR : (FP st ⋆ _) mR)
  have hRdM : FmpqPolyReads st mR (L.fieldsPtr + BitVec.ofNat 64 (96 * fi) + 24#64) nfMod :=
    FmpqPolyReads.mono_mem (by rw [← huF]; exact memSub_union_left hdF)
      (hFields mF hF fi e0 nfMod hget)
  rw [← bv64_mul_nat_ofNat 96 fi] at hRdM
  have h0 : (CaPolyCtxPtrs L.polyPtr L.poolPtr L.arenaPtr st ar ⋆ FmpqPolySlot (out + 32#64) ⋆
      (fun mR => FmpqPolyReads st mR (x + 32#64) P ∧
        FmpqPolyReads st mR (L.fieldsPtr + BitVec.ofNat 64 fi * 96#64 + 24#64) nfMod ∧
        (FP st ⋆ cell64 out (BitVec.ofNat 64 fi) ⋆ cell64 (out + 8#64) 0#64 ⋆
         BigRat.Slot (out + 16#64) ⋆ region (out + 64#64) 80 ⋆
         CaUnaryPre L st cs res x (.nf fi P) R) mR)) m :=
    sep_iff.mpr ⟨mA, mR, hu, hd, hA, ⟨hRdX.2.2.2, hRdM, hR⟩⟩
  exact h0

private theorem ca_inv_mq_pre_pack {L : CaCtxLayout} {res x out : BitVec 64}
    {st : PoolState} {ar : ArenaState} {cs : CaCtxState} {fi : Nat} {Nx Dx : FmpzMpoly}
    {FP : PoolState → Mem 64 → Prop} {R : Mem 64 → Prop} {m : Mem 64}
    (hArgs : ∀ mF, FP st mF → ∀ aidx (hlt : aidx < cs.args.length),
      memSub (cs.argSnap aidx) mF ∧
      CaFullAt st (L.argsPtr + BitVec.ofNat 64 (144 * aidx)) (cs.args[aidx]'hlt) (cs.argSnap aidx))
    (hm : (CaPolyCtxPtrs L.polyPtr L.poolPtr L.arenaPtr st ar ⋆ FP st ⋆
      cell64 out (BitVec.ofNat 64 fi) ⋆ cell64 (out + 8#64) 0#64 ⋆
      BigRat.Slot (out + 16#64) ⋆ region (out + 32#64) 32 ⋆
      FmpzMpolyQSlot (out + 64#64) ⋆ CaUnaryPre L st cs res x (.mpolyQ fi Nx Dx) R) m) :
    (CaPolyCtxPtrs L.polyPtr L.poolPtr L.arenaPtr st ar ⋆ FmpzMpolyQSlot (out + 64#64) ⋆
      (fun mR => FmpzMpolyQReads st mR (x + 64#64) ⟨Nx, Dx⟩ ∧
        (FP st ⋆ cell64 out (BitVec.ofNat 64 fi) ⋆ cell64 (out + 8#64) 0#64 ⋆
         BigRat.Slot (out + 16#64) ⋆ region (out + 32#64) 32 ⋆
         CaUnaryPre L st cs res x (.mpolyQ fi Nx Dx) R) mR)) m := by
  obtain ⟨mA, mR, hu, hd, hA, hR⟩ := sep_iff.mp
    (by framecalc using hm :
      ((CaPolyCtxPtrs L.polyPtr L.poolPtr L.arenaPtr st ar ⋆ FmpzMpolyQSlot (out + 64#64)) ⋆
       (FP st ⋆ cell64 out (BitVec.ofNat 64 fi) ⋆ cell64 (out + 8#64) 0#64 ⋆
        BigRat.Slot (out + 16#64) ⋆ region (out + 32#64) 32 ⋆
        CaUnaryPre L st cs res x (.mpolyQ fi Nx Dx) R)) m)
  have hRdX := ca_poly_unary_reads_x hArgs
    (by framecalc using hR : (FP st ⋆ CaUnaryPre L st cs res x (.mpolyQ fi Nx Dx) R ⋆ _) mR)
  have h0 : (CaPolyCtxPtrs L.polyPtr L.poolPtr L.arenaPtr st ar ⋆ FmpzMpolyQSlot (out + 64#64) ⋆
      (fun mR => FmpzMpolyQReads st mR (x + 64#64) ⟨Nx, Dx⟩ ∧
        (FP st ⋆ cell64 out (BitVec.ofNat 64 fi) ⋆ cell64 (out + 8#64) 0#64 ⋆
         BigRat.Slot (out + 16#64) ⋆ region (out + 32#64) 32 ⋆
         CaUnaryPre L st cs res x (.mpolyQ fi Nx Dx) R) mR)) m :=
    sep_iff.mpr ⟨mA, mR, hu, hd, hA, ⟨hRdX.2.2.2, hR⟩⟩
  exact h0

private theorem ca_inv_retire_reg_set_special {L : CaCtxLayout} {ctx res x out : BitVec 64}
    {st : PoolState} {ar : ArenaState} {cs : CaCtxState} {xv : CaElemRef}
    {R : Mem 64 → Prop} {m : Mem 64} (har : ar.Wf)
    (hm : (CaCtxFullAt L ctx st ar cs ⋆ region out 144 ⋆ CaUnaryPre L st cs res x xv R) m) :
    ∃ ar' : ArenaState, ar'.Wf ∧ ar.Extends ar' ∧
      (CaCtxFullAt L ctx st ar' cs ⋆ CaHdrSlot res ⋆ R) m := by
  obtain ⟨ar1, har1, hE1, h1⟩ := caCtxFullAt_retire_region har (by decide)
    (by framecalc using hm :
      (CaCtxFullAt L ctx st ar cs ⋆ region out 144 ⋆ CaUnaryPre L st cs res x xv R) m)
  have hResSl := sep_mono (P' := CaFullSlot res ⋆ R) (fun _ hu => caUnaryPre_to_slot hu)
    (by framecalc using h1 : (CaUnaryPre L st cs res x xv R ⋆ _) m)
  obtain ⟨ar2, har2, hE2, h2⟩ := caCtxFullAt_retire_slot (m := m) har1
    (by framecalc using hResSl)
  exact ⟨ar2, har2, ArenaState.Extends.trans hE1 hE2, h2⟩

private theorem caReads_nf_len_unpack {st : PoolState} {m : Mem 64} {x : BitVec 64}
    {fi : Nat} {P : FmpqPoly} (hrx : CaReads st m x (.nf fi P)) :
    ∃ len : Nat, len < 2 ^ 58 ∧ loadVal m i64 (x + 48#64) = some (BitVec.ofNat 64 len) ∧
      (BitVec.ofNat 64 len = 0#64 → P = []) := by
  obtain ⟨_, _, _, mFp, hsubFp, zs, den, _, _, _, _, hPolyEq, _, _, hs, tail, _, hhsLen,
    hAl58, _, _, hFpCells⟩ := hrx
  have hld : loadVal m i64 (x + 32#64 + 16#64) = some (BitVec.ofNat 64 zs.length) :=
    loadVal_of_memSub hsubFp (loadVal_cell64 (by framecalc using hFpCells))
  rw [show x + 32#64 + 16#64 = x + 48#64 by rw [BitVec.add_assoc]; rfl] at hld
  refine ⟨zs.length, by omega, hld, fun hz => ?_⟩
  have hlen0 : zs.length = 0 := by
    have := congrArg BitVec.toNat hz
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
      show (0#64 : BitVec 64).toNat = 0 from rfl] at this
    exact this
  cases zs with
  | nil => rw [hPolyEq]; rfl
  | cons _ _ => simp at hlen0

private theorem caReads_mq_num_len_unpack {st : PoolState} {m : Mem 64} {x : BitVec 64}
    {fi : Nat} {Nx Dx : FmpzMpoly} (hrx : CaReads st m x (.mpolyQ fi Nx Dx)) :
    ∃ len : Nat, len < 2 ^ 56 ∧ loadVal m i64 (x + 80#64) = some (BitVec.ofNat 64 len) ∧
      (BitVec.ofNat 64 len = 0#64 → Nx.terms = []) := by
  obtain ⟨_, _, nhs, ncTail, _, _, _, hhsN, hallocN, _, _, _, _, hldNl, _, _, _, _⟩ :=
    fmpzMpolyAt_unpack_reads hrx.2.2.2.2.1
  dsimp only at hhsN hallocN hldNl
  rw [show x + 64#64 + 16#64 = x + 80#64 by rw [BitVec.add_assoc]; rfl] at hldNl
  refine ⟨Nx.terms.length, by omega, hldNl, fun hz => ?_⟩
  have hlen0 : Nx.terms.length = 0 := by
    have := congrArg BitVec.toNat hz
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
      show (0#64 : BitVec 64).toNat = 0 from rfl] at this
    exact this
  exact List.eq_nil_of_length_eq_zero hlen0

private theorem ca_inv_nf_zero_den {cs : CaCtxState} {fi : Nat} :
    ∀ z : CComplex, caDen cs.toRef (.nf fi []) = some z → z ≠ (0, 0) →
      caDen cs.toRef (.special 3) = some (caComplexInv z) := by
  intro z hz hne
  simp only [caDen] at hz
  cases h : cs.toRef.fields[fi]? with
  | none => rw [h] at hz; cases hz
  | some _ =>
    rw [h] at hz; simp only [evalQPolyC, Option.some.injEq] at hz; exact absurd hz.symm hne

private theorem ca_inv_mq_zero_den {cs : CaCtxState} {fi : Nat} {es : List Nat}
    {ideal : List FmpzMpoly} {iv : Bool} {sc : Int} {vp : FmpzPoly} {Nx Dx : FmpzMpoly}
    (hget : cs.fields[fi]? = some (.mpoly es ideal iv sc vp)) (hNil : Nx.terms = []) :
    ∀ z : CComplex, caDen cs.toRef (.mpolyQ fi Nx Dx) = some z → z ≠ (0, 0) →
      caDen cs.toRef (.special 3) = some (caComplexInv z) := by
  intro z hz hne
  have hNx0 :
      evalMpolyC Nx ((CaFieldEntry.mpoly es ideal iv sc vp).toRef cs.exts).env = (0, 0) := by
    unfold evalMpolyC; rw [hNil]; rfl
  simp only [caDen, CaCtxState.toRef, List.getElem?_map, hget, Option.map_some, hNx0] at hz
  split at hz
  · cases hz
  · rw [caComplexDiv_zero_num] at hz; exact absurd (Option.some.inj hz).symm hne

private theorem ca_inv_nf_oom_retire {L : CaCtxLayout} {ctx res x out : BitVec 64}
    {st st2 : PoolState} {ar2 : ArenaState} {cs : CaCtxState} {fi : Nat} {P : FmpqPoly}
    {FP : PoolState → Mem 64 → Prop} {R : Mem 64 → Prop} {m3 : Mem 64}
    (har2 : ar2.Wf) (hESt : st.Extends st2)
    (hMono : ∀ s1 s2 m0, s1.Extends s2 → FP s1 m0 → FP s2 m0)
    (hRe : ∀ s' a' R' m',
      (CaPolyCtxPtrs L.polyPtr L.poolPtr L.arenaPtr s' a' ⋆ FP s' ⋆ R') m' →
      (CaCtxFullAt L ctx s' a' cs ⋆ R') m')
    (hm3 : (CaPolyCtxPtrs L.polyPtr L.poolPtr L.arenaPtr st2 ar2 ⋆ FmpqPolySlot (out + 32#64) ⋆
      (FP st ⋆ cell64 out (BitVec.ofNat 64 fi) ⋆ cell64 (out + 8#64) 0#64 ⋆
       BigRat.Slot (out + 16#64) ⋆ region (out + 64#64) 80 ⋆
       CaUnaryPre L st cs res x (.nf fi P) R)) m3) :
    ∃ ar' : ArenaState, ar'.Wf ∧ ar2.Extends ar' ∧
      (CaCtxFullAt L ctx st2 ar' cs ⋆ CaFullSlot res ⋆ R) m3 := by
  have hFP2 := sep_mono (P' := FP st2) (fun _ h => hMono st st2 _ hESt h)
    (by framecalc using hm3 : (FP st ⋆ _) m3)
  have hOutSl := sep_mono (P' := CaFullSlot out) (fun _ h => ca_nf_slot_to_fullSlot h)
    (by framecalc using hFP2 : ((cell64 out (BitVec.ofNat 64 fi) ⋆ cell64 (out + 8#64) 0#64 ⋆
      BigRat.Slot (out + 16#64) ⋆ FmpqPolySlot (out + 32#64) ⋆ region (out + 64#64) 80) ⋆ _) m3)
  have hSl3 := sep_mono (P' := CaFullSlot res ⋆ R) (fun _ hu => caUnaryPre_to_slot hu)
    (by framecalc using hOutSl : (CaUnaryPre L st cs res x (.nf fi P) R ⋆ _) m3)
  have hCtx3 := hRe st2 ar2 (CaFullSlot out ⋆ CaFullSlot res ⋆ R) m3 (by framecalc using hSl3)
  obtain ⟨ar', har', hE', hC'⟩ := ca_inv_retire_out_slot har2 (by framecalc using hCtx3 :
    (CaCtxFullAt L ctx st2 ar2 cs ⋆ CaFullSlot out ⋆ (CaFullSlot res ⋆ R)) m3)
  exact ⟨ar', har', hE', by framecalc using hC'⟩

private theorem ca_inv_mq_oom_retire {L : CaCtxLayout} {ctx res x out : BitVec 64}
    {st2 st3 : PoolState} {ar4 : ArenaState} {cs1 : CaCtxState} {fi : Nat} {Nx Dx : FmpzMpoly}
    {FP : PoolState → Mem 64 → Prop} {R : Mem 64 → Prop} {m4 : Mem 64}
    (har4 : ar4.Wf) (hESt : st2.Extends st3)
    (hMono : ∀ s1 s2 m0, s1.Extends s2 → FP s1 m0 → FP s2 m0)
    (hRe : ∀ s' a' R' m',
      (CaPolyCtxPtrs L.polyPtr L.poolPtr L.arenaPtr s' a' ⋆ FP s' ⋆ R') m' →
      (CaCtxFullAt L ctx s' a' cs1 ⋆ R') m')
    (hm4 : (CaPolyCtxPtrs L.polyPtr L.poolPtr L.arenaPtr st3 ar4 ⋆ FmpzMpolyQSlot (out + 64#64) ⋆
      (FP st2 ⋆ cell64 out (BitVec.ofNat 64 fi) ⋆ cell64 (out + 8#64) 0#64 ⋆
       BigRat.Slot (out + 16#64) ⋆ region (out + 32#64) 32 ⋆
       CaUnaryPre L st2 cs1 res x (.mpolyQ fi Nx Dx) R)) m4) :
    ∃ ar' : ArenaState, ar'.Wf ∧ ar4.Extends ar' ∧
      (CaCtxFullAt L ctx st3 ar' cs1 ⋆ CaFullSlot res ⋆ R) m4 := by
  have hFP3 := sep_mono (P' := FP st3) (fun _ h => hMono st2 st3 _ hESt h)
    (by framecalc using hm4 : (FP st2 ⋆ _) m4)
  have hOutSl := sep_mono (P' := CaFullSlot out) (fun _ h => ca_mq_slot_to_fullSlot h)
    (by framecalc using hFP3 : ((cell64 out (BitVec.ofNat 64 fi) ⋆ cell64 (out + 8#64) 0#64 ⋆
      BigRat.Slot (out + 16#64) ⋆ region (out + 32#64) 32 ⋆ FmpzMpolyQSlot (out + 64#64)) ⋆ _) m4)
  have hSl4 := sep_mono (P' := CaFullSlot res ⋆ R) (fun _ hu => caUnaryPre_to_slot hu)
    (by framecalc using hOutSl : (CaUnaryPre L st2 cs1 res x (.mpolyQ fi Nx Dx) R ⋆ _) m4)
  have hCtx4 := hRe st3 ar4 (CaFullSlot out ⋆ CaFullSlot res ⋆ R) m4 (by framecalc using hSl4)
  obtain ⟨ar', har', hE', hC'⟩ := ca_inv_retire_out_slot har4 (by framecalc using hCtx4 :
    (CaCtxFullAt L ctx st3 ar4 cs1 ⋆ CaFullSlot out ⋆ (CaFullSlot res ⋆ R)) m4)
  exact ⟨ar', har', hE', by framecalc using hC'⟩

private theorem ca_inv_prep_copy_out {L : CaCtxLayout} {ctx res out : BitVec 64}
    {st : PoolState} {ar : ArenaState} {cs : CaCtxState} {outR : CaElemRef}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (CaCtxFullAt L ctx st ar cs ⋆ CaFullAt st out outR ⋆ CaFullSlot res ⋆ R) m) :
    (CaCtxFullAt L ctx st ar cs ⋆
      CaUnaryPre L st cs res out outR (CaFullAt st out outR ⋆ R)) m := by
  have h := sep_mono
    (P' := CaUnaryPre L st cs res out outR (CaFullAt st out outR ⋆ R))
    (fun _ h => ca_fullSlot_to_unaryPre_out h)
    (by framecalc using hm : ((CaFullSlot res ⋆ CaFullAt st out outR ⋆ R) ⋆
      CaCtxFullAt L ctx st ar cs) m)
  framecalc using h

private theorem ca_inv_rat_sem_close {cs : CaCtxState} {q : Rat} (hqNe : q ≠ 0) :
    (∀ z : CComplex, caDen cs.toRef (.rat q) = some z → z ≠ (0, 0) →
      caDen cs.toRef (.rat (1 / q)) = some (caComplexInv z)) ∧
    (caDen cs.toRef (.rat q) = some (0, 0) → CaIsPole cs (.rat (1 / q))) :=
  ⟨fun z hz _ => by
      simp only [caDen] at hz ⊢; cases hz; congr 1
      have hmul : CComplex.cMul (CReal.ofRat q, 0) (CReal.ofRat (1 / q), 0) = (1, 0) := by
        simp only [CComplex.cMul]; apply Prod.ext
        · rw [← CReal.ofRat_mul, show q * (1 / q) = 1 by grind, CReal.ofRat_one]; grind
        · grind
      exact (ca_nf_inv_algebra hmul).2,
    fun hz => by
      simp only [caDen] at hz
      exact absurd (congrArg Prod.fst (Option.some.inj hz)) (cReal_ofRat_ne_zero hqNe)⟩

private theorem ca_inv_mq_sem_close {L : CaCtxLayout} {cs cs1 : CaCtxState} {fi : Nat}
    {es : List Nat} {ideal : List FmpzMpoly} {iv : Bool} {sc : Int} {vp : FmpzPoly}
    {Nx Dx : FmpzMpoly} {resQ : FmpzMpolyQ} {outR : CaElemRef}
    (hwf0 : cs.Wf L) (hE01 : cs.Extends cs1) (hfiLt : fi < cs.fields.length)
    (hget : cs.fields[fi]? = some (.mpoly es ideal iv sc vp))
    (hInvNz : ∀ v, evalMpolyC Dx v ≠ (0, 0) → evalMpolyC Nx v ≠ (0, 0) →
      evalMpolyC resQ.den v ≠ (0, 0) ∧
      caComplexDiv (evalMpolyC resQ.num v) (evalMpolyC resQ.den v) =
        caComplexInv (caComplexDiv (evalMpolyC Nx v) (evalMpolyC Dx v)))
    (hInvZ : ∀ v, evalMpolyC Dx v ≠ (0, 0) → evalMpolyC Nx v = (0, 0) →
      evalMpolyC resQ.num v ≠ (0, 0) ∧ evalMpolyC resQ.den v = (0, 0))
    (hdenR : ∀ z, caDen cs1.toRef (.mpolyQ fi resQ.num resQ.den) = some z →
      caDen cs1.toRef outR = some z)
    (hpoleR : CaIsPole cs1 (.mpolyQ fi resQ.num resQ.den) → CaIsPole cs1 outR) :
    (∀ z, caDen cs.toRef (.mpolyQ fi Nx Dx) = some z → z ≠ (0, 0) →
      caDen cs1.toRef outR = some (caComplexInv z)) ∧
    (caDen cs.toRef (.mpolyQ fi Nx Dx) = some (0, 0) → CaIsPole cs1 outR) := by
  have hget1 : cs1.fields[fi]? = some (.mpoly es ideal iv sc vp) :=
    (hE01.2.2.2.2.1 fi hfiLt).trans hget
  refine ⟨fun z hz hzn => ?_, fun hz => ?_⟩
  · have hz1 := caDen_mono_ctx hwf0 hE01 hz
    simp only [caDen, CaCtxState.toRef, List.getElem?_map, hget1, Option.map_some] at hz1
    split at hz1
    · cases hz1
    · rename_i hdzNe
      have hzEq := Option.some.inj hz1; subst hzEq
      have hnxNe : evalMpolyC Nx ((CaFieldEntry.mpoly es ideal iv sc vp).toRef cs1.exts).env ≠
          (0, 0) := fun h0 => hzn (by rw [h0, caComplexDiv_zero_num])
      obtain ⟨hdR, hdivR⟩ := hInvNz _ hdzNe hnxNe
      apply hdenR
      simp only [caDen, CaCtxState.toRef, List.getElem?_map, hget1, Option.map_some,
        hdR, ↓reduceIte, hdivR]
  · have hz1 := caDen_mono_ctx hwf0 hE01 hz
    simp only [caDen, CaCtxState.toRef, List.getElem?_map, hget1, Option.map_some] at hz1
    split at hz1
    · cases hz1
    · rename_i hdzNe
      have hdiv0 := Option.some.inj hz1
      have hnx0 : evalMpolyC Nx ((CaFieldEntry.mpoly es ideal iv sc vp).toRef cs1.exts).env =
          (0, 0) := by
        have := cComplex_cDiv_mul_cancel
          (z := evalMpolyC Nx ((CaFieldEntry.mpoly es ideal iv sc vp).toRef cs1.exts).env) hdzNe
        rw [hdiv0, zero_cMul_pair] at this; exact this.symm
      obtain ⟨hnR, hdR⟩ := hInvZ _ hdzNe hnx0
      exact hpoleR ⟨.mpoly es ideal iv sc vp, hget1, hnR, hdR⟩

private theorem ca_inv_mq_wf_reduce {cs cs1 : CaCtxState} {fi : Nat} {es : List Nat}
    {ideal : List FmpzMpoly} {iv : Bool} {sc : Int} {vp : FmpzPoly} {Nx Dx : FmpzMpoly}
    {resQ : FmpzMpolyQ} {st : PoolState} {p : BitVec 64} {P : Mem 64 → Prop} {m : Mem 64}
    (hxwf : CaElemWf cs (.mpolyQ fi Nx Dx)) (hfiLt : fi < cs.fields.length)
    (hget : cs.fields[fi]? = some (.mpoly es ideal iv sc vp)) (hE : cs.Extends cs1)
    (hnvR : resQ.num.nvars = Nx.nvars) (hm : (FmpzMpolyQAt st p resQ ⋆ P) m) :
    CaElemReduceWf cs1 (.mpolyQ fi resQ.num resQ.den) := by
  obtain ⟨_, _, _, _, ⟨hcanR, hND⟩, _⟩ := sep_iff.mp hm
  obtain ⟨_, _, _, _, hNAt, hDAt⟩ := sep_iff.mp hND
  obtain ⟨_, _, _, _, _, _, hu32N, _⟩ := hNAt
  obtain ⟨_, _, _, _, _, _, hu32D, _⟩ := hDAt
  have hget1 : cs1.fields[fi]? = some (.mpoly es ideal iv sc vp) :=
    (hE.2.2.2.2.1 fi hfiLt).trans hget
  obtain ⟨es', ideal', iv', sc', vp', hget', hnvN, _, _, _, _⟩ := hxwf
  have hfeq := Option.some.inj (hget'.symm.trans hget); cases hfeq
  exact ⟨es, ideal, iv, sc, vp, hget1, hnvR.trans hnvN, hcanR.1.symm.trans (hnvR.trans hnvN),
    hcanR.2.1, hcanR.2.2.1, hcanR.2.2.2.1, hu32N, hu32D⟩

theorem ca_inv_wp (Γ : Env)
    (hInit : Γ.Has "ca_init" caInitFullSpec)
    (hBrNorm : Γ.Has "br_normalize" brNormalizeOomSpec)
    (hAlloc : Γ.Has "ca_field_arena_alloc" caFieldArenaAllocSpec)
    (hQpInv : Γ.Has "fmpq_poly_invmod" CaDeps.fmpqPolyInvmodSpec)
    (hMqInv : Γ.Has "fmpz_mpoly_q_inv" CaDeps.fmpzMpolyQInvSpec)
    (hFast : Γ.Has "ca_inv_quad_monomial_fast" caInvQuadMonomialFastFullSpec)
    (hRed : Γ.Has "ca_reduce_in_field" caReduceInFieldFullSpec)
    (hCopy : Γ.Has "ca_copy_struct" caCopyStructFullSpec) :
    ∀ xs m Q X, caInvFullSpec xs m Q X → Func.wp Γ ca_inv.body xs m Q X := by
  rintro ⟨ctx, res, x, ⟨⟩⟩ m Q X ⟨L, st, ar, cs, xv, R, hst, har, hxwf, hm, hQ⟩
  have hwf0 : cs.Wf L := (caCtxFullAt_unpack (by framecalc using hm :
    (CaCtxFullAt L ctx st ar cs ⋆ _) m)).1
  have hrx : CaReads st m x xv := caUnaryPre_reads_x hm
  dsimp only [Func.wp, ca_inv, ca_inv_body]
  wp_unfold; refine ⟨caElemSpecBv xv, caReads_load_special hrx, ?_⟩
  fbranch hSp hNs
  · have ⟨tag, hxvSp⟩ := ca_binop_spec_exists hSp
    have hSl := sep_mono (P' := CaFullSlot res ⋆ R) (fun _ hu => caUnaryPre_to_slot hu)
      (by framecalc using hm : (CaUnaryPre L st cs res x xv R ⋆ _) m)
    obtain ⟨ar1, har1, hEA1, hHdr⟩ := caCtxFullAt_retire_slot (m := m) har (by framecalc using hSl)
    refine wp_call_spec hInit ?_; dsimp only [vals, Arg.val]
    refine ⟨st, CaCtxFullAt L ctx st ar1 cs ⋆ R, hst, by framecalc using hHdr, fun m1 hm1 => ?_⟩
    dsimp only; obtain ⟨hok, hAtSp⟩ := caInitAt_set_special (tag := 1) hm1
    wp_unfold; refine ⟨hok, ?_⟩
    exact (hQ 1#64 st ar1 cs (.special 1) _ (Or.inr rfl)
      ⟨hst, PoolState.Extends.refl st, har1, hEA1, CaCtxState.Extends.refl cs, id, id⟩).1 rfl
      ⟨by decide, by decide⟩ (fun _ => caFieldScale_zeroA hwf0) (fun _ => rfl)
      (fun _ h _ => by rw [hxvSp] at h; cases h)
      (fun _ hz _ => by rw [hxvSp] at hz; simp [caDen] at hz)
      (fun hz => by rw [hxvSp] at hz; simp [caDen] at hz)
      (fun _ => ⟨1, rfl⟩) (by framecalc using hAtSp)
  · have hnsX : ∀ tag, xv ≠ .special tag := ca_binop_spec_nonneg hxwf hNs
    have hfiLt : caElemFieldIdx xv < cs.fields.length := (caElemWf_field_lt hwf0 hxwf).1
    have hldFk : loadVal m i64 (L.fieldsPtr + BitVec.ofNat 64 (caElemFieldIdx xv) * 96#64) =
        some (caFieldKindBv (cs.fields[caElemFieldIdx xv]'hfiLt)) := by
      rw [bv64_mul_nat_ofNat 96 (caElemFieldIdx xv)]
      exact caCtxFullAt_load_field_kind hfiLt (by framecalc using hm)
    refine ⟨L.fieldsPtr, caCtxFullAt_load_fields (by framecalc using hm),
      BitVec.ofNat 64 (caElemFieldIdx xv), caReads_load_field hnsX hrx,
      L.polyPtr, caCtxFullAt_load_poly (by framecalc using hm),
      L.poolPtr, caCtxFullAt_load_pool (by framecalc using hm),
      caFieldKindBv (cs.fields[caElemFieldIdx xv]'hfiLt), hldFk, ?_⟩
    fbranch hIsQq hNotQq
    · have hfi0 : caElemFieldIdx xv = 0 := by
        cases hfv : cs.fields[caElemFieldIdx xv]'hfiLt with
        | qq => exact hwf0.2.2.2.2.2.2.2.2 _ (by rw [List.getElem?_eq_getElem hfiLt, hfv])
        | nf _ _ | mpoly _ _ _ _ _ => rw [hfv] at hIsQq; simp [caFieldKindBv] at hIsQq
      obtain ⟨q, rfl⟩ := (ca_elem_field_zero_iff_rat hwf0 hxwf hnsX).mp (by simp [hfi0])
      obtain ⟨qxn, qxd, hldXn, hldXd, hqxn, hqxd⟩ := caReads_rat_unpack hrx
      refine ⟨qxn, hldXn, qxd, hldXd, ?_⟩
      fbranch hXnZ hXnNz
      · have hq0 : q = 0 := (bi_zero_iff_rat_zero hqxn).mp hXnZ; subst hq0
        have hSl := sep_mono (P' := CaFullSlot res ⋆ R) (fun _ hu => caUnaryPre_to_slot hu)
          (by framecalc using hm : (CaUnaryPre L st cs res x (.rat 0) R ⋆ _) m)
        obtain ⟨ar1, har1, hEA1, hHdr⟩ := caCtxFullAt_retire_slot (m := m) har
          (by framecalc using hSl)
        refine wp_call_spec hInit ?_; dsimp only [vals, Arg.val]
        refine ⟨st, CaCtxFullAt L ctx st ar1 cs ⋆ R, hst, by framecalc using hHdr, fun m1 hm1 => ?_⟩
        dsimp only; obtain ⟨hok, hAtSp⟩ := caInitAt_set_special (tag := 3) hm1
        wp_unfold; refine ⟨hok, ?_⟩
        exact (hQ 1#64 st ar1 cs (.special 3) _ (Or.inr rfl)
          ⟨hst, PoolState.Extends.refl st, har1, hEA1, CaCtxState.Extends.refl cs, id, id⟩).1 rfl
          ⟨by decide, by decide⟩ (fun _ => caFieldScale_zeroA hwf0) (fun _ => rfl)
          (fun _ h hne => by cases h; exact absurd rfl hne)
          (fun z hz hne => by
            simp only [caDen, CReal.ofRat_zero, Option.some.injEq] at hz
            exact absurd hz.symm hne)
          (fun _ => trivial)
          (fun ⟨_, h⟩ => nomatch h) (by framecalc using hAtSp)
      · have hqNe : q ≠ 0 := fun h0 => hXnNz ((bi_zero_iff_rat_zero hqxn).mpr h0)
        have hSl := sep_mono (P' := CaFullSlot res ⋆ R) (fun _ hu => caUnaryPre_to_slot hu)
          (by framecalc using hm : (CaUnaryPre L st cs res x (.rat q) R ⋆ _) m)
        obtain ⟨ar1, har1, hEA1, hHdr⟩ := caCtxFullAt_retire_slot (m := m) har
          (by framecalc using hSl)
        obtain ⟨w0, w1, hSpR⟩ := caHdrSlot_split_rat (F := CaCtxFullAt L ctx st ar1 cs ⋆ R)
          (m := m) (by framecalc using hHdr)
        obtain ⟨hs0, hm0⟩ := store_cell64 0#64 (by framecalc using hSpR : (cell64 res w0 ⋆ _) m)
        obtain ⟨hs1, hm1⟩ := store_cell64 0#64
          (by framecalc using hm0 : (cell64 (res + 8#64) w1 ⋆ _) (storeMem m i64 res 0#64))
        obtain ⟨FP, hSpP, hMonoP, hReP⟩ := caCtxFullAt_split_pool
          (m := storeMem (storeMem m i64 res 0#64) i64 (res + 8#64) 0#64)
          (R := cell64 res 0#64 ⋆ cell64 (res + 8#64) 0#64 ⋆ BigRat.Slot (res + 16#64) ⋆
            region (res + 32#64) 112 ⋆ R) (by framecalc using hm1)
        refine ⟨hs0, hs1, ?_⟩
        refine wp_call_spec hBrNorm ?_; dsimp only [vals, Arg.val]
        refine ⟨st, (q.den : Int), q.num, FP st ⋆ cell64 res 0#64 ⋆ cell64 (res + 8#64) 0#64 ⋆
          region (res + 32#64) 112 ⋆ R, hst, hqxd, hqxn, by framecalc using hSpP,
          fun rc st1 m2 hrc hst1 hESt1 => ?_⟩
        have hStep1 : CaStep st st1 ar ar1 cs cs :=
          ⟨hst1, hESt1, har1, hEA1, CaCtxState.Extends.refl cs, id, id⟩
        dsimp only; refine ⟨fun h1 hqnNe hm2 => ?_, fun h0 hm2 => ?_⟩
        · subst h1; wp_unfold
          rw [bigRat_mkNorm_eq_ofRat_div (q.den : Int) q.num hqnNe, ca_rat_inv_eq_div hqNe] at hm2
          have hFP1 := sep_mono (P' := FP st1) (fun _ h => hMonoP st st1 _ hESt1 h)
            (by framecalc using hm2 : (FP st ⋆ _) m2)
          have hCtx2 := hReP st1 (CaFullAt st1 res (.rat (1 / q)) ⋆ R) m2
            (by dsimp only [CaFullAt, BigRat.AtRat]; framecalc using hFP1)
          exact (hQ 1#64 st1 ar1 cs (.rat (1 / q)) m2 (Or.inr rfl) hStep1).1 rfl trivial
            (fun _ => caFieldScale_zeroA hwf0) (fun _ => rfl) (fun q' h _ => by cases h; rfl)
            (ca_inv_rat_sem_close hqNe).1 (ca_inv_rat_sem_close hqNe).2
            (fun ⟨_, h⟩ => nomatch h) (by framecalc using hCtx2)
        · subst h0; wp_unfold
          have hFP1 := sep_mono (P' := FP st1) (fun _ h => hMonoP st st1 _ hESt1 h)
            (by framecalc using hm2 : (FP st ⋆ _) m2)
          have hSl2 := sep_mono (P' := CaFullSlot res)
            (fun _ h => ca_quad_den_ca_slot_to_fullSlot h)
            (by framecalc using hFP1 : ((cell64 res 0#64 ⋆ cell64 (res + 8#64) 0#64 ⋆
              BigRat.Slot (res + 16#64) ⋆ region (res + 32#64) 112) ⋆ _) m2)
          have hCtx2 := hReP st1 (CaFullSlot res ⋆ R) m2 (by framecalc using hSl2)
          exact (hQ 0#64 st1 ar1 cs (.rat 0) m2 (Or.inl rfl) hStep1).2 rfl
            (by framecalc using hCtx2)
    · obtain ⟨FA, hSpA, hReA⟩ := caCtxFullAt_split_arena (m := m)
        (R := CaUnaryPre L st cs res x xv R) (by framecalc using hm)
      refine ⟨L.polyPtr, caCtxFullAt_load_poly (by framecalc using hm),
        L.arenaPtr, caCtxFullAt_load_arena (by framecalc using hm), ?_⟩
      refine wp_call_spec hAlloc ?_; dsimp only [vals, Arg.val]
      refine ⟨ar, FA ⋆ CaUnaryPre L st cs res x xv R, har, by framecalc using hSpA,
        fun out m1 hA1 => ?_⟩
      obtain ⟨ar1, har1, hEA1, hm1⟩ := ca_alloc_to_opt (al := 144) har (by decide) hA1
      have hCtx1 : (CaCtxFullAt L ctx st ar1 cs ⋆ caOptReg out 144 ⋆
          CaUnaryPre L st cs res x xv R) m1 := by
        have h := hReA ar1 (caOptReg out 144 ⋆ CaUnaryPre L st cs res x xv R) m1
          (by framecalc using hm1)
        framecalc using h
      dsimp only; fbranch hOutZ hOutNz
      · have hOutZ' : out = 0#64 := hOutZ
        simp only [caOptReg, hOutZ', ↓reduceIte] at hCtx1
        have hSl := sep_mono (P' := CaFullSlot res ⋆ R) (fun _ hu => caUnaryPre_to_slot hu)
          (by framecalc using hCtx1 : (CaUnaryPre L st cs res x xv R ⋆ _) m1)
        exact (hQ 0#64 st ar1 cs (.rat 0) m1 (Or.inl rfl)
          ⟨hst, PoolState.Extends.refl st, har1, hEA1, CaCtxState.Extends.refl cs, id, id⟩).2 rfl
          (by framecalc using hSl)
      · have hOutNz' : out ≠ 0#64 := hOutNz
        simp only [caOptReg, hOutNz', ↓reduceIte] at hCtx1
        have hldFk1 : loadVal m1 i64 (L.fieldsPtr + BitVec.ofNat 64 (caElemFieldIdx xv) * 96#64) =
            some (caFieldKindBv (cs.fields[caElemFieldIdx xv]'hfiLt)) := by
          rw [bv64_mul_nat_ofNat 96 (caElemFieldIdx xv)]
          exact caCtxFullAt_load_field_kind hfiLt (by framecalc using hCtx1)
        refine ⟨caFieldKindBv (cs.fields[caElemFieldIdx xv]'hfiLt), hldFk1, ?_⟩
        fbranch hIsNf hNotNf
        · cases hfv : cs.fields[caElemFieldIdx xv]'hfiLt with
          | qq => rw [hfv] at hIsNf; simp [caFieldKindBv] at hIsNf
          | mpoly _ _ _ _ _ => rw [hfv] at hIsNf; simp [caFieldKindBv] at hIsNf
          | nf e0 nfMod =>
          have hget : cs.fields[caElemFieldIdx xv]? = some (.nf e0 nfMod) := by
            rw [List.getElem?_eq_getElem hfiLt, hfv]
          obtain ⟨P, hxvEq⟩ := ca_elem_of_nf_field hxwf hnsX rfl hget hwf0.2.2.2.2.1
          generalize hfiDef : caElemFieldIdx xv = fi at hget hxvEq hfiLt hldFk hldFk1
          subst hxvEq
          have hfiNe0 : fi ≠ 0 := fun h0 => by
            rw [h0, hwf0.2.2.2.2.1] at hget; cases hget
          have hFwf := hwf0.2.2.2.2.2.2.1 (.nf e0 nfMod) (List.mem_of_getElem? hget)
          obtain ⟨P0, z0, ent0, hent0, hk0, _, hModLen, hModRoot⟩ := hFwf.2
          have hModNe : nfMod ≠ [] := fun h => by rw [h] at hModLen; simp at hModLen
          have hrx1 := caUnaryPre_reads_x_frame (by framecalc using hCtx1 :
            (CaCtxFullAt L ctx st ar1 cs ⋆ CaUnaryPre L st cs res x (.nf fi P) R ⋆
              region out 144) m1)
          obtain ⟨nfLen, _, hldNfL, hNfNil⟩ := caReads_nf_len_unpack hrx1
          wp_unfold; refine ⟨BitVec.ofNat 64 nfLen, hldNfL, ?_⟩
          fbranch hNfZ hNfNz
          · have hPNil : P = [] := hNfNil hNfZ; subst hPNil
            obtain ⟨ar2, har2, hEA2, hHdr2⟩ := ca_inv_retire_reg_set_special har1 hCtx1
            refine wp_call_spec hInit ?_; dsimp only [vals, Arg.val]
            refine ⟨st, CaCtxFullAt L ctx st ar2 cs ⋆ R, hst,
              by framecalc using hHdr2, fun m2 hm2 => ?_⟩
            dsimp only; obtain ⟨hok, hAtSp⟩ := caInitAt_set_special (tag := 3) hm2
            wp_unfold; refine ⟨hok, ?_⟩
            exact (hQ 1#64 st ar2 cs (.special 3) _ (Or.inr rfl)
              ⟨hst, PoolState.Extends.refl st, har2, ArenaState.Extends.trans hEA1 hEA2,
                CaCtxState.Extends.refl cs, id, id⟩).1 rfl ⟨by decide, by decide⟩
              (fun _ => caFieldScale_zeroA hwf0) (fun h => absurd h hfiNe0)
              (fun _ h _ => nomatch h) ca_inv_nf_zero_den (fun _ => trivial)
              (fun ⟨_, h⟩ => nomatch h) (by framecalc using hAtSp)
          refine wp_call_spec hInit ?_; dsimp only [vals, Arg.val]
          refine ⟨st, CaCtxFullAt L ctx st ar1 cs ⋆ CaUnaryPre L st cs res x (.nf fi P) R, hst,
            by unfold CaHdrSlot; framecalc using hCtx1, fun m2 hm2 => ?_⟩
          dsimp only
          have hrx2 := caUnaryPre_reads_x_frame (by framecalc using hm2 :
            (CaCtxFullAt L ctx st ar1 cs ⋆ CaUnaryPre L st cs res x (.nf fi P) R ⋆
              CaInitAt st out) m2)
          obtain ⟨hokF, hst2⟩ := caInitAt_set_field_nf (fi := fi) hm2
          have hldPoly2 : loadVal (storeMem m2 i64 out (BitVec.ofNat 64 fi)) i64 ctx =
              some L.polyPtr := caCtxFullAt_load_poly (by framecalc using hst2)
          obtain ⟨FP, hSpP, hMonoP, hFields, hArgs, hReP⟩ :=
            caCtxFullAt_split_poly_with_fields_args (m := storeMem m2 i64 out (BitVec.ofNat 64 fi))
              (R := cell64 out (BitVec.ofNat 64 fi) ⋆ cell64 (out + 8#64) 0#64 ⋆
                BigRat.Slot (out + 16#64) ⋆ FmpqPolySlot (out + 32#64) ⋆
                region (out + 64#64) 80 ⋆ CaUnaryPre L st cs res x (.nf fi P) R)
              (by framecalc using hst2)
          have hPreInv := ca_inv_nf_pre_pack (m := storeMem m2 i64 out (BitVec.ofNat 64 fi))
            hget hFields hArgs (by framecalc using hSpP)
          wp_unfold; refine ⟨BitVec.ofNat 64 fi, caReads_load_field hnsX hrx2, hokF,
            L.polyPtr, hldPoly2, ?_⟩
          refine wp_call_spec hQpInv ?_; dsimp only [vals, Arg.val]
          refine ⟨L.poolPtr, L.arenaPtr, st, ar1, P, nfMod,
            FP st ⋆ cell64 out (BitVec.ofNat 64 fi) ⋆ cell64 (out + 8#64) 0#64 ⋆
              BigRat.Slot (out + 16#64) ⋆ region (out + 64#64) 80 ⋆
              CaUnaryPre L st cs res x (.nf fi P) R,
            hst, har1, hModNe, hPreInv, fun rcI st2 ar2 invP m3 hrcI hPolyI => ?_⟩
          have hStep03 : CaStep st st2 ar ar2 cs cs :=
            ⟨hPolyI.1, hPolyI.2.1, hPolyI.2.2.1, ArenaState.Extends.trans hEA1 hPolyI.2.2.2,
             CaCtxState.Extends.refl cs, id, id⟩
          dsimp only; refine ⟨fun h1i hInvRel hm3 => ?_, fun h0i hm3 => ?_⟩
          · subst h1i; fbranch hbadi _hi; · exact absurd hbadi (by decide)
            have hFP2 := sep_mono (P' := FP st2) (fun _ h => hMonoP st st2 _ hPolyI.2.1 h)
              (by framecalc using hm3 : (FP st ⋆ _) m3)
            have hSl3 := sep_mono (P' := CaFullSlot res ⋆ R) (fun _ hu => caUnaryPre_to_slot hu)
              (by framecalc using hFP2 : (CaUnaryPre L st cs res x (.nf fi P) R ⋆ _) m3)
            have hCtx3 := hReP st2 ar2 (CaFullReduceAt st2 out (.nf fi invP) ⋆ CaFullSlot res ⋆ R)
              m3 (by dsimp only [CaFullReduceAt, CaFullAt]; framecalc using hSl3)
            have hNormInv : qPolyIsNormal invP := by
              obtain ⟨_, _, _, _, ⟨_, _, _, _, _, _, rfl, _⟩, _⟩ := sep_iff.mp
                (by framecalc using hm3 : (FmpqPolyAt st2 (out + 32#64) invP ⋆ _) m3)
              exact (qPolyNormalise_idem_ops _).symm
            have hwfOut : CaElemReduceWf cs (.nf fi invP) := ⟨hfiLt, ⟨e0, nfMod, hget⟩, hNormInv⟩
            refine wp_call_spec hRed ?_; dsimp only [vals, Arg.val]
            refine ⟨L, st2, ar2, cs, .nf fi invP, CaFullSlot res ⋆ R, hPolyI.1, hPolyI.2.2.1,
              hwfOut, by framecalc using hCtx3, fun rcR st3 ar3 outR m4 hrcR hPolyR => ?_⟩
            have hStep04 := CaStep.trans hStep03 (CaStep.of_poly (cs := cs) hPolyR)
            dsimp only; refine ⟨fun h1r hwfR hscR hdenR _ hm4 => ?_, fun h0r hm4 => ?_⟩
            · subst h1r; fbranch hbadr _hr; · exact absurd hbadr (by decide)
              have hPreC := ca_inv_prep_copy_out (m := m4) (by framecalc using hm4)
              refine wp_call_spec hCopy ?_; dsimp only [vals, Arg.val]
              refine Or.inl ⟨L, st3, ar3, cs, outR, CaFullAt st3 out outR ⋆ R,
                hPolyR.1, hPolyR.2.2.1, hwfR, hPreC, fun rcC ar4 m5 hrcC har4 hEC => ?_⟩
              dsimp only; refine ⟨fun h1c hm5 => ?_, fun h0c hm5 => ?_⟩
              · subst h1c; wp_unfold
                obtain ⟨ar6, har6, hE6, hC6⟩ := ca_inv_retire_out_fullAt har4
                  (by framecalc using hm5 : (CaCtxFullAt L ctx st3 ar4 cs ⋆
                    CaFullAt st3 out outR ⋆ (CaFullAt st3 res outR ⋆ R)) m5)
                have hStepFin := CaStep.trans hStep04 ⟨hPolyR.1, PoolState.Extends.refl st3, har6,
                  ArenaState.Extends.trans hEC hE6, CaCtxState.Extends.refl cs, id, id⟩
                have hInvZ := ca_nf_inv_algebra (hInvRel z0 hModRoot)
                have hDenX : caDen cs.toRef (.nf fi P) = some (evalQPolyC P z0) := by
                  simp only [caDen, CaCtxState.toRef, List.getElem?_map, hget, Option.map_some,
                    CaFieldEntry.toRef, hent0, hk0, CaFieldRef.env, List.getElem?_cons_zero,
                    CaExtKind.denote]
                have hDenO : caDen cs.toRef (.nf fi invP) = some (evalQPolyC invP z0) := by
                  simp only [caDen, CaCtxState.toRef, List.getElem?_map, hget, Option.map_some,
                    CaFieldEntry.toRef, hent0, hk0, CaFieldRef.env, List.getElem?_cons_zero,
                    CaExtKind.denote]
                exact (hQ 1#64 st3 ar6 cs outR m5 (Or.inr rfl) hStepFin).1 rfl hwfR
                  (fun h => hscR h) (fun h => absurd h hfiNe0) (fun _ h _ => nomatch h)
                  (fun z hz _ => by
                    rw [hDenX] at hz; cases hz; rw [← hInvZ.2]; exact hdenR _ hDenO)
                  (fun hz => by rw [hDenX] at hz; exact absurd (Option.some.inj hz) hInvZ.1)
                  (fun ⟨_, h⟩ => nomatch h) (by framecalc using hC6)
              · subst h0c; wp_unfold
                obtain ⟨ar6, har6, hE6, hC6⟩ := ca_inv_retire_out_fullAt har4
                  (by framecalc using hm5 : (CaCtxFullAt L ctx st3 ar4 cs ⋆
                    CaFullAt st3 out outR ⋆ (CaFullSlot res ⋆ R)) m5)
                exact (hQ 0#64 st3 ar6 cs (.rat 0) m5 (Or.inl rfl)
                  (CaStep.trans hStep04 ⟨hPolyR.1, PoolState.Extends.refl st3, har6,
                    ArenaState.Extends.trans hEC hE6, CaCtxState.Extends.refl cs, id, id⟩)).2 rfl
                  (by framecalc using hC6)
            · subst h0r; fbranch _hr hbadr
              · obtain ⟨ar5, har5, hE5, hC5⟩ := ca_inv_retire_out_slot hPolyR.2.2.1
                  (by framecalc using hm4 :
                    (CaCtxFullAt L ctx st3 ar3 cs ⋆ CaFullSlot out ⋆ (CaFullSlot res ⋆ R)) m4)
                exact (hQ 0#64 st3 ar5 cs (.rat 0) m4 (Or.inl rfl)
                  (CaStep.trans hStep04 ⟨hPolyR.1, PoolState.Extends.refl st3, har5, hE5,
                    CaCtxState.Extends.refl cs, id, id⟩)).2 rfl (by framecalc using hC5)
              · exact absurd rfl hbadr
          · subst h0i; fbranch _hi hbadi
            · obtain ⟨ar3, har3, hEA3, hC3⟩ := ca_inv_nf_oom_retire (m3 := m3) hPolyI.2.2.1
                hPolyI.2.1 hMonoP hReP (by framecalc using hm3)
              exact (hQ 0#64 st2 ar3 cs (.rat 0) m3 (Or.inl rfl)
                (CaStep.trans hStep03 ⟨hPolyI.1, PoolState.Extends.refl st2, har3, hEA3,
                  CaCtxState.Extends.refl cs, id, id⟩)).2 rfl (by framecalc using hC3)
            · exact absurd rfl hbadi
        · cases hfv : cs.fields[caElemFieldIdx xv]'hfiLt with
          | qq => rw [hfv] at hNotQq; exact absurd rfl hNotQq
          | nf _ _ => rw [hfv] at hNotNf; exact absurd rfl hNotNf
          | mpoly es ideal iv sc vp =>
          have hget : cs.fields[caElemFieldIdx xv]? = some (.mpoly es ideal iv sc vp) := by
            rw [List.getElem?_eq_getElem hfiLt, hfv]
          obtain ⟨Nx, Dx, hxvEq⟩ := ca_elem_of_mpoly_field hxwf hnsX rfl hget hwf0.2.2.2.2.1
          generalize hfiDef : caElemFieldIdx xv = fi at hget hxvEq hfiLt hldFk hldFk1
          subst hxvEq
          have hfiNe0 : fi ≠ 0 := fun h0 => by rw [h0, hwf0.2.2.2.2.1] at hget; cases hget
          have hrx1 := caUnaryPre_reads_x_frame (by framecalc using hCtx1 :
            (CaCtxFullAt L ctx st ar1 cs ⋆ CaUnaryPre L st cs res x (.mpolyQ fi Nx Dx) R ⋆
              region out 144) m1)
          obtain ⟨mqLen, _, hldMqL, hMqNil⟩ := caReads_mq_num_len_unpack hrx1
          wp_unfold; refine ⟨BitVec.ofNat 64 mqLen, hldMqL, ?_⟩
          fbranch hMqZ hMqNz
          · obtain ⟨ar2, har2, hEA2, hHdr2⟩ := ca_inv_retire_reg_set_special har1 hCtx1
            refine wp_call_spec hInit ?_; dsimp only [vals, Arg.val]
            refine ⟨st, CaCtxFullAt L ctx st ar2 cs ⋆ R, hst,
              by framecalc using hHdr2, fun m2 hm2 => ?_⟩
            dsimp only; obtain ⟨hok, hAtSp⟩ := caInitAt_set_special (tag := 3) hm2
            wp_unfold; refine ⟨hok, ?_⟩
            exact (hQ 1#64 st ar2 cs (.special 3) _ (Or.inr rfl)
              ⟨hst, PoolState.Extends.refl st, har2, ArenaState.Extends.trans hEA1 hEA2,
                CaCtxState.Extends.refl cs, id, id⟩).1 rfl ⟨by decide, by decide⟩
              (fun _ => caFieldScale_zeroA hwf0) (fun h => absurd h hfiNe0)
              (fun _ h _ => nomatch h) (ca_inv_mq_zero_den hget (hMqNil hMqZ)) (fun _ => trivial)
              (fun ⟨_, h⟩ => nomatch h) (by framecalc using hAtSp)
          have hOutSl1 := sep_mono (P' := CaFullSlot out) (fun _ hr => caHdrSlot_to_caFullSlot hr)
            (by framecalc using hCtx1 : (region out 144 ⋆ _) m1)
          have hPreFast := caUnaryPre_with_slot_to_unary_temp
            (by framecalc using hOutSl1 : (CaCtxFullAt L ctx st ar1 cs ⋆ CaFullSlot out ⋆
              CaUnaryPre L st cs res x (.mpolyQ fi Nx Dx) R) m1)
          refine wp_call_spec hFast ?_; dsimp only [vals, Arg.val]
          refine ⟨L, st, ar1, cs, .mpolyQ fi Nx Dx, CaUnaryPre L st cs res x (.mpolyQ fi Nx Dx) R,
            hst, har1, hxwf, hnsX, hPreFast, fun rcF st2 ar2 cs1 outR m2 hrcF hStepF => ?_⟩
          have hStep02 := CaStep.trans ⟨hst, PoolState.Extends.refl st, har1, hEA1,
            CaCtxState.Extends.refl cs, id, id⟩ hStepF
          dsimp only; refine ⟨fun h1f hwfF hscF hnzF hdenF hm2 => ?_, fun h0f hm2 => ?_⟩
          · subst h1f; fbranch _hf hbadf
            · have hSl2 := sep_mono (P' := CaFullSlot res ⋆ R) (fun _ hu => caUnaryPre_to_slot hu)
                (by framecalc using hm2 : (CaUnaryPre L st cs res x (.mpolyQ fi Nx Dx) R ⋆ _) m2)
              have hPreC := ca_inv_prep_copy_out (m := m2) (by framecalc using hSl2)
              refine wp_call_spec hCopy ?_; dsimp only [vals, Arg.val]
              refine Or.inl ⟨L, st2, ar2, cs1, outR, CaFullAt st2 out outR ⋆ R,
                hStepF.1, hStepF.2.2.1, hwfF, hPreC, fun rcC ar3 m3 hrcC har3 hEC => ?_⟩
              dsimp only; refine ⟨fun h1c hm3 => ?_, fun h0c hm3 => ?_⟩
              · subst h1c; wp_unfold
                obtain ⟨ar5, har5, hE5, hC5⟩ := ca_inv_retire_out_fullAt har3
                  (by framecalc using hm3 : (CaCtxFullAt L ctx st2 ar3 cs1 ⋆
                    CaFullAt st2 out outR ⋆ (CaFullAt st2 res outR ⋆ R)) m3)
                exact (hQ 1#64 st2 ar5 cs1 outR m3 (Or.inr rfl)
                  (CaStep.trans hStep02 ⟨hStepF.1, PoolState.Extends.refl st2, har5,
                    ArenaState.Extends.trans hEC hE5, CaCtxState.Extends.refl cs1, id, id⟩)).1
                  rfl hwfF hscF (fun h => absurd h hfiNe0) (fun _ h _ => nomatch h)
                  hdenF (fun hz => absurd hz hnzF)
                  (fun ⟨_, h⟩ => nomatch h) (by framecalc using hC5)
              · subst h0c; wp_unfold
                obtain ⟨ar5, har5, hE5, hC5⟩ := ca_inv_retire_out_fullAt har3
                  (by framecalc using hm3 : (CaCtxFullAt L ctx st2 ar3 cs1 ⋆
                    CaFullAt st2 out outR ⋆ (CaFullSlot res ⋆ R)) m3)
                exact (hQ 0#64 st2 ar5 cs1 (.rat 0) m3 (Or.inl rfl)
                  (CaStep.trans hStep02 ⟨hStepF.1, PoolState.Extends.refl st2, har5,
                    ArenaState.Extends.trans hEC hE5, CaCtxState.Extends.refl cs1, id, id⟩)).2
                  rfl (by framecalc using hC5)
            · exact absurd hbadf (by decide)
          · subst h0f; fbranch hbadf _hf; · exact absurd hbadf (by decide)
            have hUn2 := sep_mono (P' := CaUnaryPre L st2 cs1 res x (.mpolyQ fi Nx Dx) R)
              (fun _ hu => caUnaryPre_monoA hStepF.2.1 hStepF.2.2.2.2.1 hu)
              (by framecalc using hm2 : (CaUnaryPre L st cs res x (.mpolyQ fi Nx Dx) R ⋆ _) m2)
            obtain ⟨ar3, har3, hEA3, hHdr2⟩ := caCtxFullAt_retire_slot hStepF.2.2.1
              (by framecalc using hUn2 :
                (CaCtxFullAt L ctx st2 ar2 cs1 ⋆ CaFullSlot out ⋆
                  CaUnaryPre L st2 cs1 res x (.mpolyQ fi Nx Dx) R) m2)
            refine wp_call_spec hInit ?_; dsimp only [vals, Arg.val]
            refine ⟨st2, CaCtxFullAt L ctx st2 ar3 cs1 ⋆
              CaUnaryPre L st2 cs1 res x (.mpolyQ fi Nx Dx) R, hStepF.1,
              by framecalc using hHdr2, fun m3 hm3 => ?_⟩
            dsimp only
            have hrx3 := caUnaryPre_reads_x_frame (by framecalc using hm3 :
              (CaCtxFullAt L ctx st2 ar3 cs1 ⋆
                CaUnaryPre L st2 cs1 res x (.mpolyQ fi Nx Dx) R ⋆ CaInitAt st2 out) m3)
            obtain ⟨hokF, hst3⟩ := caInitAt_set_field_mq (fi := fi) hm3
            have hldPoly3 : loadVal (storeMem m3 i64 out (BitVec.ofNat 64 fi)) i64 ctx =
                some L.polyPtr := caCtxFullAt_load_poly (by framecalc using hst3)
            obtain ⟨FP, hSpP, hMonoP, _, hArgs, hReP⟩ := caCtxFullAt_split_poly_with_fields_args
              (m := storeMem m3 i64 out (BitVec.ofNat 64 fi))
              (R := cell64 out (BitVec.ofNat 64 fi) ⋆ cell64 (out + 8#64) 0#64 ⋆
                BigRat.Slot (out + 16#64) ⋆ region (out + 32#64) 32 ⋆
                FmpzMpolyQSlot (out + 64#64) ⋆
                CaUnaryPre L st2 cs1 res x (.mpolyQ fi Nx Dx) R) (by framecalc using hst3)
            have hPreMq := ca_inv_mq_pre_pack (m := storeMem m3 i64 out (BitVec.ofNat 64 fi))
              hArgs (by framecalc using hSpP)
            wp_unfold; refine ⟨BitVec.ofNat 64 fi, caReads_load_field hnsX hrx3, hokF,
              L.polyPtr, hldPoly3, ?_⟩
            refine wp_call_spec hMqInv ?_; dsimp only [vals, Arg.val]
            refine ⟨L.poolPtr, L.arenaPtr, st2, ar3, ⟨Nx, Dx⟩,
              FP st2 ⋆ cell64 out (BitVec.ofNat 64 fi) ⋆ cell64 (out + 8#64) 0#64 ⋆
                BigRat.Slot (out + 16#64) ⋆ region (out + 32#64) 32 ⋆
                CaUnaryPre L st2 cs1 res x (.mpolyQ fi Nx Dx) R,
              hStepF.1, har3, hPreMq, fun rcI st3 ar4 resQ m4 hrcI hPolyI => ?_⟩
            have hStep04 := CaStep.trans hStep02
              ⟨hPolyI.1, hPolyI.2.1, hPolyI.2.2.1, ArenaState.Extends.trans hEA3 hPolyI.2.2.2,
               CaCtxState.Extends.refl cs1, id, id⟩
            dsimp only; refine ⟨fun h1i hnvR hInvNz hInvZ hm4 => ?_, fun h0i hm4 => ?_⟩
            · subst h1i; fbranch hbadi _hi; · exact absurd hbadi (by decide)
              have hFP3 := sep_mono (P' := FP st3) (fun _ h => hMonoP st2 st3 _ hPolyI.2.1 h)
                (by framecalc using hm4 : (FP st2 ⋆ _) m4)
              have hSl4 := sep_mono (P' := CaFullSlot res ⋆ R) (fun _ hu => caUnaryPre_to_slot hu)
                (by framecalc using hFP3 : (CaUnaryPre L st2 cs1 res x (.mpolyQ fi Nx Dx) R ⋆ _) m4)
              have hCtx4 := hReP st3 ar4 (CaFullReduceAt st3 out (.mpolyQ fi resQ.num resQ.den) ⋆
                CaFullSlot res ⋆ R) m4 (by
                  obtain ⟨mQ, mRest, hu, hd, ⟨_, hND⟩, hRest⟩ := sep_iff.mp
                    (by framecalc using hSl4 : (FmpzMpolyQAt st3 (out + 64#64) resQ ⋆ _) m4)
                  have h0 := sep_iff.mpr ⟨mQ, mRest, hu, hd, hND, hRest⟩
                  dsimp only [CaFullReduceAt]
                  rw [show out + 64#64 + 40#64 = out + 104#64 by rw [BitVec.add_assoc]; rfl] at h0
                  framecalc using h0)
              have hwfQ := ca_inv_mq_wf_reduce hxwf hfiLt hget hStepF.2.2.2.2.1 hnvR
                (by framecalc using hm4 : (FmpzMpolyQAt st3 (out + 64#64) resQ ⋆ _) m4)
              refine wp_call_spec hRed ?_; dsimp only [vals, Arg.val]
              refine ⟨L, st3, ar4, cs1, .mpolyQ fi resQ.num resQ.den, CaFullSlot res ⋆ R,
                hPolyI.1, hPolyI.2.2.1, hwfQ, by framecalc using hCtx4,
                fun rcR st4 ar5 outR m5 hrcR hPolyR => ?_⟩
              have hStep05 := CaStep.trans hStep04 (CaStep.of_poly (cs := cs1) hPolyR)
              dsimp only; refine ⟨fun h1r hwfR hscR hdenR hpoleR hm5 => ?_, fun h0r hm5 => ?_⟩
              · subst h1r; fbranch hbadr _hr; · exact absurd hbadr (by decide)
                have hPreC := ca_inv_prep_copy_out (m := m5) (by framecalc using hm5)
                refine wp_call_spec hCopy ?_; dsimp only [vals, Arg.val]
                refine Or.inl ⟨L, st4, ar5, cs1, outR, CaFullAt st4 out outR ⋆ R,
                  hPolyR.1, hPolyR.2.2.1, hwfR, hPreC, fun rcC ar6 m6 hrcC har6 hEC => ?_⟩
                dsimp only; refine ⟨fun h1c hm6 => ?_, fun h0c hm6 => ?_⟩
                · subst h1c; wp_unfold
                  obtain ⟨ar8, har8, hE8, hC8⟩ := ca_inv_retire_out_fullAt har6
                    (by framecalc using hm6 : (CaCtxFullAt L ctx st4 ar6 cs1 ⋆
                      CaFullAt st4 out outR ⋆ (CaFullAt st4 res outR ⋆ R)) m6)
                  have hStepFin := CaStep.trans hStep05 ⟨hPolyR.1, PoolState.Extends.refl st4,
                    har8, ArenaState.Extends.trans hEC hE8, CaCtxState.Extends.refl cs1, id, id⟩
                  have hsc1 : caFieldScale cs fi = 1 → caFieldScale cs1 fi = 1 := fun h => by
                    rwa [caFieldScale_mono_ctx hStepF.2.2.2.2.1 hfiLt]
                  have hSemQ := ca_inv_mq_sem_close hwf0 hStepF.2.2.2.2.1 hfiLt hget hInvNz hInvZ
                    hdenR hpoleR
                  exact (hQ 1#64 st4 ar8 cs1 outR m6 (Or.inr rfl) hStepFin).1 rfl hwfR
                    (fun h => hscR (hsc1 h)) (fun h => absurd h hfiNe0) (fun _ h _ => nomatch h)
                    hSemQ.1 hSemQ.2
                    (fun ⟨_, h⟩ => nomatch h) (by framecalc using hC8)
                · subst h0c; wp_unfold
                  obtain ⟨ar8, har8, hE8, hC8⟩ := ca_inv_retire_out_fullAt har6
                    (by framecalc using hm6 : (CaCtxFullAt L ctx st4 ar6 cs1 ⋆
                      CaFullAt st4 out outR ⋆ (CaFullSlot res ⋆ R)) m6)
                  exact (hQ 0#64 st4 ar8 cs1 (.rat 0) m6 (Or.inl rfl)
                    (CaStep.trans hStep05 ⟨hPolyR.1, PoolState.Extends.refl st4, har8,
                      ArenaState.Extends.trans hEC hE8, CaCtxState.Extends.refl cs1, id, id⟩)).2
                    rfl (by framecalc using hC8)
              · subst h0r; fbranch _hr hbadr
                · obtain ⟨ar7, har7, hE7, hC7⟩ := ca_inv_retire_out_slot hPolyR.2.2.1
                    (by framecalc using hm5 :
                      (CaCtxFullAt L ctx st4 ar5 cs1 ⋆ CaFullSlot out ⋆ (CaFullSlot res ⋆ R)) m5)
                  exact (hQ 0#64 st4 ar7 cs1 (.rat 0) m5 (Or.inl rfl)
                    (CaStep.trans hStep05 ⟨hPolyR.1, PoolState.Extends.refl st4, har7, hE7,
                      CaCtxState.Extends.refl cs1, id, id⟩)).2 rfl (by framecalc using hC7)
                · exact absurd rfl hbadr
            · subst h0i; fbranch _hi hbadi
              · obtain ⟨ar5, har5, hEA5, hC5⟩ := ca_inv_mq_oom_retire (m4 := m4) hPolyI.2.2.1
                  hPolyI.2.1 hMonoP hReP (by framecalc using hm4)
                exact (hQ 0#64 st3 ar5 cs1 (.rat 0) m4 (Or.inl rfl)
                  (CaStep.trans hStep04 ⟨hPolyI.1, PoolState.Extends.refl st3, har5, hEA5,
                    CaCtxState.Extends.refl cs1, id, id⟩)).2 rfl (by framecalc using hC5)
              · exact absurd rfl hbadi

end

end LeanQbe.T.Examples.Flint.Proofs
