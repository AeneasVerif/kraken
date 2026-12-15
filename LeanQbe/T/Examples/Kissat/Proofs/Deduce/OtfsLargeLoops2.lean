/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Proofs.Deduce.OtfsLargeLoops1
import LeanQbe.T.Examples.Kissat.Proofs.Lib.ProofPrelude
import LeanQbe.T.Logic.ControlComb
import LeanQbe.T.Examples.Kissat.Proofs.Common.BitVec

/-!
# Watch & Header Loops for `kissat_large_on_the_fly_strengthen`
(`Proofs.Deduce.OtfsLargeLoops2`)
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.canonAddr true
namespace LeanQbe.T.Examples.Kissat.Proofs.Deduce
open Std.Internal.Sat LeanQbe.T LeanQbe.T.FC
open LeanQbe.T.Examples.Kissat.Ref LeanQbe.T.Examples.Kissat.Spec
open scoped LeanQbe.T.FC
open LeanQbe.T.Examples.Kissat.Spec.Arena LeanQbe.T.Examples.Kissat.Spec.Limits
open LeanQbe.T.Examples.Kissat.Spec.Reduce
open LeanQbe.T.Examples.Kissat.Spec.Deduce LeanQbe.T.Examples.Kissat.Src.Deduce
open LeanQbe.T.Examples.Kissat.Proofs.Common hiding bv32_setWidth64_toNat
local macro "fs" ppSpace "{" t:tacticSeq "}" : tactic =>
  `(tactic| sym => (fsteps_nogrp; ftactic => $t))
local macro "fsa" ppSpace "{" t:tacticSeq "}" : tactic =>
  `(tactic| sym => (fsteps_nogrp; all_goals ftactic =>
    (first | (exfalso; first | omega | (simp_all; done)) | ($t))))
/-! ## 4. Header, Glue Tightening, Flags Marking & Shrink Sentinel -/

@[expose] public noncomputable def otfsFlagsLoopAst {V : Ty → Type} {L : List Ty → Type} {rs
    : List Ty}
    (hdr pArena cr3 : V i64) (nsz hdr0 : V i32) (J_out : L [i32]) : Expr V L rs :=
  Expr.group (sig := [[i32]]) (fun Js_1 => Blocks.cons (fun p =>
    eCmp32 .ult (Arg.var p.fst) (Arg.var nsz) fun p_48 => Expr.jnz (Arg.var p_48)
      (eIdxBase pArena cr3 p.fst fun p_52 => Expr.load i32 (Arg.var p_52) fun ld_a =>
       Expr.call (as := [i64, i32]) (bs := []) "kissat_mark_added_literal"
         (Arg.var hdr, Arg.var ld_a, ()) fun _ =>
       e32 (OpCode.add i32) (Arg.var p.fst) (Arg.imm 1) fun p_n =>
       Expr.jump Js_1.fst (Arg.var p_n, ()))
      (Expr.jump J_out (Arg.var hdr0, ()))) Blocks.nil)
  fun Js_1 => Expr.jump Js_1.fst (Arg.imm 1, ())
@[expose] public noncomputable def otfsFlagsAst {V : Ty → Type} {L : List Ty → Type} {rs : List Ty}
    (hdr pArena cr3 : V i64) (uip nsz hdr0 : V i32) (J_out : L [i32]) : Expr V L rs :=
  eFld hdr 800 fun ld_6 => eLitArr ld_6 uip fun p_47 => eLitArr ld_6 uip fun p3 =>
  Expr.load i32 (Arg.var p3) fun ld_7 => e32 (OpCode.or i32) (Arg.var ld_7) (Arg.imm 16) fun p_or =>
  Expr.store (Arg.var p_or) (Arg.var p_47) (otfsFlagsLoopAst hdr pArena cr3 nsz hdr0 J_out)
private theorem otfs_flags_loop_wp {Γ : Env} {Q : Post [.bool]} {X : XPost}
    {hp : BitVec 64} {h : FullHdr} {R : Mem 64 → Prop} {m : Mem 64} {cref hdr0 : BitVec 32}
    {ar_a fl0 gu0 : List (BitVec 32)} {old_sz nsz : Nat} {J_out : Cont [i32]}
    (hMark : Γ.Has "kissat_mark_added_literal" markAddedLiteralSpec)
    (hac : h.arena_cap.toNat < 2 * 2 ^ 28) (hcv_le : h.cur_vars.toNat ≤ h.max_vars.toNat)
    (hcv_32 : h.cur_vars.toNat < 2 ^ 32)
    (har_len : ar_a.length = h.arena_cap.toNat) (h3o : cref.toNat + 3 + old_sz ≤ h.arena_cap.toNat)
    (hnsz1 : 1 ≤ nsz) (hnsz_lt : nsz < old_sz)
    (hlits_a : ∀ k < nsz, (ar_a[cref.toNat + 3 + k]?.getD 0#32).toNat < 2 * h.cur_vars.toNat)
    (hm : (Eq (h.At hp) ⋆ array (t := i32) h.arena ar_a ⋆ array (t := i32) h.flags fl0 ⋆
      array (t := i32) h.glue_used gu0 ⋆ R) m)
    (hfl0 : fl0.length = h.max_vars.toNat) (hgu0 : gu0.length = 64)
    (hJ_out : ∀ (fl3 gu3 : List (BitVec 32)) (m' : Mem 64), fl3.length = h.max_vars.toNat →
      gu3.length = 64 → gu3[23]? = gu0[23]? → (Eq (h.At hp) ⋆ array (t := i32) h.arena ar_a ⋆
        array (t := i32) h.flags fl3 ⋆ array (t := i32) h.glue_used gu3 ⋆ R) m' →
      J_out (hdr0, ()) m') :
    wp Γ Q X (otfsFlagsLoopAst hp h.arena (cref.setWidth 64 + 3#64)
      (BitVec.ofNat 32 nsz) hdr0 J_out) m := by
  have hns_32 : (BitVec.ofNat 32 nsz).toNat = nsz := bv32_ofNat_toNat (by omega)
  unfold otfsFlagsLoopAst
  refine wp_while_state1 (t := i32)
    (fun p : Nat × List (BitVec 32) × List (BitVec 32) => BitVec.ofNat 32 p.1)
    (fun p => nsz - p.1) (fun p m1 => 1 ≤ p.1 ∧ p.1 ≤ nsz ∧
      p.2.1.length = h.max_vars.toNat ∧ p.2.2.length = 64 ∧ p.2.2[23]? = gu0[23]? ∧
      (Eq (h.At hp) ⋆ array (t := i32) h.arena ar_a ⋆ array (t := i32) h.flags p.2.1 ⋆
        array (t := i32) h.glue_used p.2.2 ⋆ R) m1) ?_ ?_
  · intro J hJ; fs { refine hJ (1, fl0, gu0) m ⟨Nat.le_refl _, hnsz1, hfl0, hgu0, rfl, hm⟩ }
  · intro J ⟨k_nat, fl, gu⟩ ml ⟨hk1, hk_le, hfl_l, hgu_l, hgu_23, hml⟩ ih
    have hk_32 : (BitVec.ofNat 32 k_nat).toNat = k_nat := bv32_ofNat_toNat (by omega)
    have hk1_32 : BitVec.ofNat 32 k_nat + 1#32 = BitVec.ofNat 32 (k_nat + 1) :=
      otfs_bv32_ofNat_add1 k_nat
    rw [Blocks.get_here]
    by_cases hk_lt : k_nat < nsz
    · have har_k : cref.toNat + k_nat + 3 < ar_a.length := by rw [har_len]; omega
      let lit := ar_a[cref.toNat + k_nat + 3]'har_k
      have hlit_lt : lit.toNat < 2 * h.cur_vars.toNat := by
        dsimp only [lit]
        have h1 := hlits_a k_nat hk_lt
        rw [show cref.toNat + 3 + k_nat = cref.toNat + k_nat + 3 by omega,
          List.getElem?_eq_getElem har_k, Option.getD_some] at h1
        exact h1
      have hlit_not : ¬ h.cur_vars.toNat ≤ lit.toNat / 2 := by omega
      dsimp only [lit] at hlit_not
      sym =>
        fsteps_nogrp
        ftactic =>
          refine wp_call_of_spec _ _ (hMark _ _ _ _ ⟨h, fl, gu,
            (array (t := i32) h.arena ar_a ⋆ R), hcv_32, (by rw [hfl_l]; exact hcv_le), hgu_l,
            (by dsimp only [Arg.val]; fperm), ?_⟩)
          split; { next h_abs => exact absurd h_abs hlit_not }
          dsimp only [Arg.val]
          intro m_n hm_n
          let v := lit.toNat / 2
          let fv := fl[v]?.getD 0#32
          let fbit := if (lit &&& 1#32) ≠ 0#32 then 64#32 else 32#32
          let fl' := fl.set v (fv ||| 8#32 ||| fbit)
          let gu' := if (fv &&& fbit) = 0#32 then
            extSet64List gu 24 (extGet64Val gu 24 + 1#64) else gu
          have hfl' : fl'.length = h.max_vars.toNat := by
            dsimp only [fl']; rw [List.length_set]; exact hfl_l
          have hgu' : gu'.length = 64 := by
            dsimp only [gu']; split
            · simp only [extSet64List, List.length_set, hgu_l]
            · exact hgu_l
          have hgu'_23 : gu'[23]? = gu0[23]? := by
            refine Eq.trans ?_ hgu_23
            dsimp only [gu']; split
            · simp only [Spec.Limits.extSet64List]
              rw [List.getElem?_set_ne (by decide), List.getElem?_set_ne (by decide)]
            · rfl
          fsa
            { rw [show BitVec.ofNat 32 k_nat + (1 : BitVec 32) = BitVec.ofNat 32 (k_nat + 1) from by
                rw [show (1 : BitVec 32) = 1#32 from rfl, hk1_32]]
              exact ih (k_nat + 1, fl', gu') _ (by omega)
                ⟨by omega, by omega, hfl', hgu', hgu'_23, by fperm⟩ }
    · fsa { exact hJ_out fl gu ml hfl_l hgu_l hgu_23 hml }
@[expose] public noncomputable def otfsHdrShrinkAst {V : Ty → Type} {L : List Ty → Type} {rs
    : List Ty}
    (hdr pArena cr3 : V i64) (cref old_sz nsz uip : V i32) (cont : Expr V L rs) : Expr V L rs :=
  eZext (Arg.var cref) fun p_30 => eArr4 pArena p_30 fun p_32 => Expr.load i32 (Arg.var p_32)
    fun ld_5 => eZext (Arg.var cref) fun p_33 => e64 (OpCode.add i64) (Arg.var p_33) (Arg.imm 2)
    fun p_34 => eArr4 pArena p_34 fun p_36 => Expr.store (Arg.var nsz) (Arg.var p_36)
    (eZext (Arg.var cref) fun p_37 => e64 (OpCode.add i64) (Arg.var p_37) (Arg.imm 1) fun p_38 =>
     eArr4 pArena p_38 fun p_40 => Expr.store (t := i32) (Arg.imm 2) (Arg.var p_40)
       (Expr.group (sig := [[i32]]) (fun _ => Blocks.cons (fun p_41 =>
         Expr.group (sig := [[]]) (fun _ => Blocks.cons (fun _ => cont) Blocks.nil)
         fun Js_s => e32 (OpCode.and i32) (Arg.var p_41.fst) (Arg.imm 8388608) fun p_42 =>
           eCmp32 .eq (Arg.var p_42) (Arg.imm 0) fun p_43 => Expr.jnz (Arg.var p_43)
             (eZext (Arg.var cref) fun pa0 => eArr4 pArena pa0 fun pa2 =>
              e32 (OpCode.or i32) (Arg.var p_41.fst) (Arg.imm 8388608) fun p_44 =>
              Expr.store (Arg.var p_44) (Arg.var pa2) (eZext (Arg.var old_sz) fun pb0 =>
                e64 (OpCode.add i64) (Arg.var cr3) (Arg.var pb0) fun pb1 =>
                e64 (OpCode.sub i64) (Arg.var pb1) (Arg.imm 1) fun pb2 => eArr4 pArena pb2
                  fun pb4 => Expr.store (t := i32) (Arg.imm 4294967295) (Arg.var pb4)
                    (Expr.jump Js_s.fst ()))) (Expr.jump Js_s.fst ())) Blocks.nil)
        fun Js => e32 (OpCode.and i32) (Arg.var ld_5) (Arg.imm 4194304) fun p_41 =>
          eCmp32 .ne (Arg.var p_41) (Arg.imm 0) fun p_42 => Expr.jnz (Arg.var p_42)
            (Expr.group (sig := [[i32]]) (fun _ => Blocks.cons (fun p =>
               Expr.jump Js.fst (Arg.var p.fst, ())) Blocks.nil)
             fun Js_g => e32 (OpCode.and i32) (Arg.var ld_5) (Arg.imm 524287) fun p_43 =>
               eCmp32 .uge (Arg.var p_43) (Arg.var nsz) fun p_44 => Expr.jnz (Arg.var p_44)
                 (Expr.let_ { sig := [i32], code := OpCode.not i32, args := (Arg.imm 524287, ()) }
                    fun p_45 => e32 (OpCode.and i32) (Arg.var ld_5) (Arg.var p_45.fst) fun p_46 =>
                  e32 (OpCode.sub i32) (Arg.var nsz) (Arg.imm 1) fun p_47 =>
                  e32 (OpCode.or i32) (Arg.var p_46) (Arg.var p_47) fun p_48 =>
                  eZext (Arg.var cref) fun pc0 => eArr4 pArena pc0 fun pc2 =>
                  Expr.store (Arg.var p_48) (Arg.var pc2) (Expr.jump Js_g.fst (Arg.var p_48, ())))
                 (Expr.jump Js_g.fst (Arg.var ld_5, ())))
            (otfsFlagsAst hdr pArena cr3 uip nsz ld_5 Js.fst)))
private theorem otfs_shrk_bit_wp {Γ : Env} {Q : Post [.bool]} {X : XPost}
    {h2 : FullHdr} {vs2 vs : ArrVals} {R : Mem 64 → Prop} {m_g : Mem 64}
    {cref l0 uip hdr0 hdr_g : BitVec 32} {ar_a ar_g : List (BitVec 32)}
    {old_sz nsz : Nat} {origMap : List Nat}
    (hac_lt : h2.arena_cap.toNat < 2 ^ 62) (_hc_eq : h2.arena_cap = FullHdr.arena_cap h2)
    (hcap_eq : h2.arena_cap.toNat = ar_g.length)
    (_hvs2_ar : vs2.arena = (vs.arena.set (cref.toNat + 3) l0).set (cref.toNat + 4) uip)
    (h3o : cref.toNat + 3 + old_sz ≤ h2.arena_cap.toNat) (hold_lt32 : old_sz < 2 ^ 32)
    (hnsz_lt : nsz < old_sz) (h4_old : 4 ≤ old_sz) (hgb_eq : (hdr_g &&& phGarb) = (hdr0 &&& phGarb))
    (hsh_eq : (hdr_g &&& phShrk) = (hdr0 &&& phShrk)) (har0_eq : ar_g[cref.toNat]? = some hdr_g)
    (har_oth : ∀ q, q ≠ cref.toNat → ar_g[q]? = ar_a[q]?)
    (har_a_srch : ar_a[cref.toNat + 1]? = some 2#32)
    (har_a_sz : ar_a[cref.toNat + 2]? = some (BitVec.ofNat 32 nsz))
    (har_a_pad : ∀ j, nsz ≤ j → j < old_sz - 1 →
      ar_a[cref.toNat + 3 + j]? = vs2.arena[cref.toNat + 3 + j]?)
    (hout_ar_a : ∀ q, q < cref.toNat ∨ cref.toNat + 3 + old_sz ≤ q → ar_a[q]? = vs2.arena[q]?)
    (hlast_old : ar_a[cref.toNat + 3 + old_sz - 1]? = vs2.arena[cref.toNat + 3 + old_sz - 1]?)
    (hmap_a : ∀ k < nsz,
      ar_a[cref.toNat + 3 + k]? = vs.arena[cref.toNat + 3 + origMap[k]?.getD 0]?)
    (hm_g : (array (t := i32) h2.arena ar_g ⋆ R) m_g)
    (cont : Expr Val Cont [.bool])
    (hcont : ∀ (ar3 : List (BitVec 32)) (m3 : Mem 64), ar3.length = h2.arena_cap.toNat →
      OtfsShrkArrPost vs2 vs cref hdr0 old_sz nsz origMap ar3 →
      (array (t := i32) h2.arena ar3 ⋆ R) m3 →
      wp Γ Q X cont m3) :
    wp Γ Q X (Expr.group (sig := [[]]) (fun _ => Blocks.cons (fun _ => cont) Blocks.nil)
      fun Js_s => e32 (OpCode.and i32) (Arg.var hdr_g) (Arg.imm 8388608) fun p_42 =>
        eCmp32 .eq (Arg.var p_42) (Arg.imm 0) fun p_43 => Expr.jnz (Arg.var p_43)
          (eZext (Arg.var cref) fun pa0 => eArr4 h2.arena pa0 fun pa2 =>
           e32 (OpCode.or i32) (Arg.var hdr_g) (Arg.imm 8388608) fun p_44 =>
           Expr.store (Arg.var p_44) (Arg.var pa2)
             (eZext (Arg.var (BitVec.ofNat 32 old_sz)) fun pb0 =>
              e64 (OpCode.add i64) (Arg.var (cref.setWidth 64 + 3#64)) (Arg.var pb0) fun pb1 =>
              e64 (OpCode.sub i64) (Arg.var pb1) (Arg.imm 1) fun pb2 =>
              eArr4 h2.arena pb2 fun pb4 => Expr.store (t := i32) (Arg.imm 4294967295) (Arg.var pb4)
                (Expr.jump Js_s.fst ())))
          (Expr.jump Js_s.fst ())) m_g := by
  have hout_g : ∀ q, q < cref.toNat ∨ cref.toNat + 3 + old_sz ≤ q → ar_g[q]? = vs2.arena[q]? :=
    fun q hq => (har_oth q (by rcases hq with h1 | h1 <;> omega)).trans (hout_ar_a q hq)
  have hsh_iff : (hdr_g &&& phShrk) = 0#32 ↔ (hdr0 &&& phShrk) = 0#32 := by rw [hsh_eq]
  refine wp_join_state0 (fun ar3 m3 => ar3.length = h2.arena_cap.toNat ∧
    OtfsShrkArrPost vs2 vs cref hdr0 old_sz nsz origMap ar3 ∧
    (array (t := i32) h2.arena ar3 ⋆ R) m3) ?_ ?_
  · intro _ ar3 m3 ⟨har3_l, hrest, hm3⟩; rw [Blocks.get_here]; exact hcont ar3 m3 har3_l hrest hm3
  · intro Js_s hJs_s; by_cases hsh0 : (hdr_g &&& 0x00800000#32) = 0#32
    · have hsh0' : (hdr0 &&& phShrk) = 0#32 := hsh_iff.mp hsh0
      have hcr0_g : (cref.setWidth 64).toNat < ar_g.length := by
        rw [bv32_setWidth64_toNat, ← hcap_eq]; omega
      have ho_sub : (cref.setWidth 64 + 3#64 + (BitVec.ofNat 32 old_sz).setWidth 64 - 1#64).toNat =
          cref.toNat + 3 + old_sz - 1 := by
        have ho := otfs_bv_idx3_64 cref old_sz (by omega) (by omega)
        rw [show (1#64 : BitVec 64) = 1 from rfl, otfs_bv64_sub1_toNat (by rw [ho]; omega), ho]
      have hlast_g : (cref.setWidth 64 + 3#64 + (BitVec.ofNat 32 old_sz).setWidth 64 - 1#64).toNat <
          (ar_g.set (cref.setWidth 64).toNat (hdr_g ||| 0x00800000#32)).length := by
        rw [List.length_set, ho_sub, ← hcap_eq]; omega
      let ar3 := (ar_g.set cref.toNat (hdr_g ||| phShrk)).set (cref.toNat + 3 + old_sz - 1)
        0xFFFFFFFF#32
      fsa
        { rename_i hm_s; (iterate 2 fold_pk at hm_s)
          simp only [bv32_setWidth64_toNat, ho_sub, show (8388608#32 : BitVec 32) = phShrk from rfl]
            at *
          refine hJs_s ar3 _ ⟨by simp [ar3, ← hcap_eq], ⟨hdr_g ||| phShrk,
            by rw [(bv32_or_shrk_bits hdr_g).1, hgb_eq],
            by simp only [hsh0', ↓reduceIte, bv32_or_shrk_eq],
            by dsimp only [ar3]; rw [List.getElem?_set_ne (by omega),
              List.getElem?_set_self (by rw [← hcap_eq]; omega)],
            by dsimp only [ar3]; rw [List.getElem?_set_ne (by omega),
              List.getElem?_set_ne (by omega), har_oth _ (by omega)]; exact har_a_srch,
            by dsimp only [ar3]; rw [List.getElem?_set_ne (by omega),
              List.getElem?_set_ne (by omega), har_oth _ (by omega)]; exact har_a_sz,
            fun j hj1 hj2 => by dsimp only [ar3]; rw [List.getElem?_set_ne (by omega),
              List.getElem?_set_ne (by omega), har_oth _ (by omega)]; exact har_a_pad j hj1 hj2,
            fun _ => by dsimp only [ar3]; rw [List.getElem?_set_self (by simp [← hcap_eq]; omega)],
            fun hk => absurd hsh0' hk,
            fun q hq => by dsimp only [ar3]; rw [List.getElem?_set_ne (by rcases hq with h1 | h1 <;>
              omega), List.getElem?_set_ne (by rcases hq with h1 | h1 <;> omega), hout_g q hq],
            fun k hk => by dsimp only [ar3]; rw [List.getElem?_set_ne (by omega),
              List.getElem?_set_ne (by omega), har_oth _ (by omega)]; exact hmap_a k hk⟩,
            by dsimp only [ar3]
               rw [show cref.toNat + 3 + old_sz - 1 = cref.toNat + old_sz + 2 by omega]
               fperm hm_s⟩ }
    · have hsh0' : (hdr0 &&& phShrk) ≠ 0#32 := fun hc => hsh0 (hsh_iff.mpr hc)
      fsa { exact hJs_s ar_g _ ⟨hcap_eq.symm, ⟨hdr_g, hgb_eq,
              by simp only [hsh0', ↓reduceIte, hsh_eq], har0_eq,
              by rw [har_oth _ (by omega)]; exact har_a_srch,
              by rw [har_oth _ (by omega)]; exact har_a_sz,
              fun j hj1 hj2 => by rw [har_oth _ (by omega)]; exact har_a_pad j hj1 hj2,
              fun hs => absurd hs hsh0', fun _ => (har_oth _ (by omega)).trans hlast_old,
              hout_g, fun k hk => by rw [har_oth _ (by omega)]; exact hmap_a k hk⟩, hm_g⟩ }
private theorem otfs_glue_tighten_wp {Γ : Env} {Q : Post [.bool]} {X : XPost}
    {h2 : FullHdr} {R : Mem 64 → Prop} {m_a : Mem 64}
    {cref hdr0 : BitVec 32} {ar_a : List (BitVec 32)} {nsz : Nat} {Js : Cont [i32]}
    (_hcap_lt : h2.arena_cap.toNat < 2 ^ 62) (har_a_len : ar_a.length = h2.arena_cap.toNat)
    (hcr0_lt : cref.toNat < h2.arena_cap.toNat) (har_a_hdr : ar_a[cref.toNat]? = some hdr0)
    (hnsz3 : 3 ≤ nsz) (hnsz_lt32 : nsz < 2 ^ 32)
    (hm_a : (array (t := i32) h2.arena ar_a ⋆ R) m_a)
    (hJs : ∀ p : BitVec 32 × List (BitVec 32), ∀ m_g, p.2.length = h2.arena_cap.toNat ∧
      (p.1 &&& phGarb) = (hdr0 &&& phGarb) ∧ (p.1 &&& phShrk) = (hdr0 &&& phShrk) ∧
      p.2[cref.toNat]? = some p.1 ∧ (∀ q, q ≠ cref.toNat → p.2[q]? = ar_a[q]?) ∧
      (array (t := i32) h2.arena p.2 ⋆ R)
        m_g → Js (p.1, ()) m_g) :
    wp Γ Q X (Expr.group (sig := [[i32]]) (fun _ => Blocks.cons (fun p =>
      Expr.jump Js (Arg.var p.fst, ())) Blocks.nil)
      fun Js_g => e32 (OpCode.and i32) (Arg.var hdr0) (Arg.imm 524287) fun p_43 =>
        eCmp32 .uge (Arg.var p_43) (Arg.var (BitVec.ofNat 32 nsz)) fun p_44 =>
        Expr.jnz (Arg.var p_44)
          (Expr.let_ { sig := [i32], code := OpCode.not i32, args := (Arg.imm 524287, ()) }
             fun p_45 => e32 (OpCode.and i32) (Arg.var hdr0) (Arg.var p_45.fst) fun p_46 =>
           e32 (OpCode.sub i32) (Arg.var (BitVec.ofNat 32 nsz)) (Arg.imm 1) fun p_47 =>
           e32 (OpCode.or i32) (Arg.var p_46) (Arg.var p_47) fun p_48 =>
           eZext (Arg.var cref) fun pc0 => eArr4 h2.arena pc0 fun pc2 =>
           Expr.store (Arg.var p_48) (Arg.var pc2) (Expr.jump Js_g.fst (Arg.var p_48, ())))
          (Expr.jump Js_g.fst (Arg.var hdr0, ()))) m_a := by
  have hcr0_64 : (cref.setWidth 64).toNat < ar_a.length := by
    rw [bv32_setWidth64_toNat, har_a_len]; exact hcr0_lt
  refine wp_join_state1 (t := i32) (fun p : BitVec 32 × List (BitVec 32) => p.1)
    (fun ⟨hdr_g, ar_g⟩ m_g => ar_g.length = h2.arena_cap.toNat ∧
      (hdr_g &&& phGarb) = (hdr0 &&& phGarb) ∧ (hdr_g &&& phShrk) = (hdr0 &&& phShrk) ∧
      ar_g[cref.toNat]? = some hdr_g ∧ (∀ q, q ≠ cref.toNat → ar_g[q]? = ar_a[q]?) ∧
      (array (t := i32) h2.arena ar_g ⋆ R)
        m_g) ?_ ?_
  · intro _ ⟨hdr_g, ar_g⟩ m_g h; rw [Blocks.get_here]; exact hJs (hdr_g, ar_g) m_g h
  · intro J_g hJ_g; by_cases hgl : nsz ≤ (hdr0 &&& 524287#32).toNat
    · have hgl_32 : (BitVec.ofNat 32 nsz).toNat ≤ (hdr0 &&& 524287#32).toNat := by
        rw [bv32_ofNat_toNat hnsz_lt32]; exact hgl
      have htb := otfs_glue_tighten_bits hdr0 nsz hnsz3 hgl
      let hg := (hdr0 &&& ~~~524287#32) ||| (BitVec.ofNat 32 nsz - 1#32)
      fsa { try simp only [bv32_setWidth64_toNat, show (1 : BitVec 32) = 1#32 from rfl] at *
            refine hJ_g (hg, ar_a.set cref.toNat hg) _ ⟨by simp [har_a_len], htb.1, htb.2,
              by rw [List.getElem?_set_self (by rw [har_a_len]; exact hcr0_lt)],
              fun q hq => by rw [List.getElem?_set_ne (Ne.symm hq)],
              by rename_i hm_s; fold_pk at hm_s; fperm hm_s⟩ }
    · have hgl_32 : ¬ (BitVec.ofNat 32 nsz).toNat ≤ (hdr0 &&& 524287#32).toNat := by
        rw [bv32_ofNat_toNat hnsz_lt32]; exact hgl
      fsa { exact hJ_g (hdr0, ar_a) _ ⟨har_a_len, rfl, rfl, har_a_hdr, fun _ _ => rfl, hm_a⟩ }
private def OtfsHdrTail (hp : BitVec 64) (h2_real : FullHdr) (fl gu : List (BitVec 32))
    (R : Mem 64 → Prop) : Mem 64 → Prop :=
  Eq (h2_real.At hp) ⋆ array (t := i32) h2_real.flags fl ⋆ array (t := i32) h2_real.glue_used gu ⋆ R

public theorem otfs_hdr_wp {Γ : Env} {Q : Post [.bool]} {X : XPost}
    {F0 : CNF Nat} {F_cur : List (List Nat)} {cut idx_u nsz old_sz : Nat}
    {hp pArena : BitVec 64} {h h2 h2_real : FullHdr} {vs vs2 : ArrVals} {R : Mem 64 → Prop}
    {m : Mem 64} {cref l0 uip : BitVec 32} {ar_cur : List (BitVec 32)} {origMap : List Nat}
    (hMark : Γ.Has "kissat_mark_added_literal" markAddedLiteralSpec)
    (ctx : OtfsTailCtx F0 F_cur cut idx_u old_sz h h2 vs vs2 cref l0 uip)
    (hoom2_eq : h2 = h2_real.set_oom 1#64)
    (hnsz3 : 3 ≤ nsz) (hnsz_lt : nsz < old_sz)
    (hinv : OtfsShrinkInv h vs vs2.arena cref l0 uip old_sz 0 old_sz nsz ar_cur origMap)
    (hm : (Eq (h2_real.At hp) ⋆ array (t := i32) h2_real.arena ar_cur ⋆
      array (t := i32) h2_real.flags vs2.flags ⋆
      array (t := i32) h2_real.glue_used vs2.glue_used ⋆ R) m)
    (har_p : pArena = h2_real.arena) (cont : Expr Val Cont [.bool])
    (hcont : ∀ (fl3 ar3 gu3 : List (BitVec 32)) (m3 : Mem 64),
      let vs3 := { vs2 with flags := fl3, arena := ar3, glue_used := gu3 }
      OtfsLargeOk h2 vs3 → DeduceCutCoreInvW F0 F_cur idx_u h2 vs3 →
      arenaClauseRefs h2 ar3 = arenaClauseRefs h2 vs2.arena → gu3[23]? = vs2.glue_used[23]? →
      cref.toNat ∈ arenaClauseRefs h2 ar3 →
      arenaClauseSize ar3 cref.toNat = nsz → arenaClauseGarb ar3 cref.toNat = false →
      ar3[cref.toNat + 3]? = some l0 →
      (∀ l ∈ arenaClauseLits ar3 cref.toNat,
        l ≠ uip.toNat ∧ l ∈ arenaClauseLits vs.arena cref.toNat) →
      (ar3[cref.toNat + 4]?.getD 0#32).toNat < 2 * h2.cur_vars.toNat →
      (∀ q, q < cref.toNat ∨ cref.toNat + 3 + old_sz ≤ q → ar3[q]? = vs2.arena[q]?) →
      (∀ k < nsz, ar3[cref.toNat + 3 + k]? = vs.arena[cref.toNat + 3 + origMap[k]?.getD 0]?) →
      (Eq (h2_real.At hp) ⋆ array (t := i32) h2_real.arena ar3 ⋆
        array (t := i32) h2_real.flags fl3 ⋆
        array (t := i32) h2_real.glue_used gu3 ⋆ R) m3 →
      wp Γ Q X cont m3) :
    wp Γ Q X (otfsHdrShrinkAst hp pArena (cref.setWidth 64 + 3#64) cref
      (BitVec.ofNat 32 old_sz) (BitVec.ofNat 32 nsz) uip cont) m := by
  have h2r_ac : h2_real.arena_cap = h2.arena_cap := by rw [hoom2_eq]; cases h2_real; rfl
  have h2r_mv : h2_real.max_vars = h2.max_vars := by rw [hoom2_eq]; cases h2_real; rfl
  have h2r_cv : h2_real.cur_vars = h2.cur_vars := by rw [hoom2_eq]; cases h2_real; rfl
  have h2r_ar : h2_real.arena = h2.arena := by rw [hoom2_eq]; cases h2_real; rfl
  have h2r_fl : h2_real.flags = h2.flags := by rw [hoom2_eq]; cases h2_real; rfl
  subst har_p; have hmv2 := otfs_hmv ctx.hpr2; have hac2 := otfs_hac ctx.hpr2
  have h2ac : h2_real.arena_cap.toNat = h.arena_cap.toNat := by
    rw [h2r_ac]; exact congrArg BitVec.toNat hac2
  have h2mv : h2_real.max_vars.toNat = h.max_vars.toNat := by
    rw [h2r_mv]; exact congrArg BitVec.toNat hmv2
  have hcv2 := otfs_hcv ctx.hpr2; have hac := ctx.hok.arena_cap_lt
  have har2_len := ctx.hok2.arena_len_arr; have hmv := ctx.hok.max_vars_lt
  unfold dimacsBound at hac hmv; have h3o := ctx.h3o; have h4_old := ctx.h4_old
  have huip_idx : ((uip >>> (1 : BitVec 32)).setWidth 64).toNat < vs2.flags.length := by
    rw [bv32_setWidth64_toNat, otfs_bv32_ushr1_toNat, ctx.hok2.flags_len,
      congrArg BitVec.toNat hmv2]
    have := ctx.hok.cur_vars_le; have := ctx.huip_bd; omega
  have hcr0_lt : (cref.setWidth 64).toNat < ar_cur.length := by
    rw [bv32_setWidth64_toNat, hinv.ar_len]; omega
  have hcr2_lt : (cref.setWidth 64 + 2#64).toNat < ar_cur.length := by
    rw [BitVec.toNat_add, bv32_setWidth64_toNat, show (2#64 : BitVec 64).toNat = 2 from rfl,
      Nat.mod_eq_of_lt (by omega), hinv.ar_len]; omega
  have hcr1_lt : (cref.setWidth 64 + 1#64).toNat < ar_cur.length := by
    rw [BitVec.toNat_add, bv32_setWidth64_toNat, show (1#64 : BitVec 64).toNat = 1 from rfl,
      Nat.mod_eq_of_lt (by omega), hinv.ar_len]; omega
  have hhdr_eq0 : ar_cur[(cref.setWidth 64).toNat]'hcr0_lt = arenaHdr vs2.arena cref.toNat := by
    unfold arenaHdr; rw [← Option.some_inj, ← List.getElem?_eq_getElem hcr0_lt,
      bv32_setWidth64_toNat, hinv.hout _ (Or.inl (by omega)),
      List.getElem?_eq_getElem (by rw [har2_len, hac2]; omega), Option.getD_some]
  have hhdr_eq0' : ar_cur[cref.toNat]'(by rw [hinv.ar_len]; omega) =
      arenaHdr vs2.arena cref.toNat := by simpa only [bv32_setWidth64_toNat] using hhdr_eq0
  let hdr0 := arenaHdr vs2.arena cref.toNat
  let ar_a := (ar_cur.set (cref.toNat + 2) (BitVec.ofNat 32 nsz)).set (cref.toNat + 1) 2#32
  have har_a_len : ar_a.length = h.arena_cap.toNat := by simp [ar_a, hinv.ar_len]
  have hmap_a : ∀ k < nsz,
      ar_a[cref.toNat + 3 + k]? = vs.arena[cref.toNat + 3 + origMap[k]?.getD 0]? := fun k hk => by
    dsimp only [ar_a]; rw [List.getElem?_set_ne (by omega), List.getElem?_set_ne (by omega)]
    exact hinv.hmap_eq k hk
  have hlits_a : ∀ k < nsz,
      (ar_a[cref.toNat + 3 + k]?.getD 0#32).toNat < 2 * h2_real.cur_vars.toNat := by
    intro k hk; rw [hmap_a k hk, h2r_cv, hcv2]
    have hkl : k < origMap.length := by rw [hinv.hlen_map]; exact hk
    rw [List.getElem?_eq_getElem hkl, Option.getD_some]
    exact ctx.hlits _ (hinv.hlt_map _ (List.getElem_mem hkl))
  have har_a_hdr : ar_a[cref.toNat]? = some hdr0 := by
    dsimp only [ar_a, hdr0]; unfold arenaHdr; rw [List.getElem?_set_ne (by omega),
      List.getElem?_set_ne (by omega), hinv.hout _ (Or.inl (by omega)),
      List.getElem?_eq_getElem (by rw [har2_len, hac2]; omega), Option.getD_some]
  have har_a_srch : ar_a[cref.toNat + 1]? = some 2#32 := by
    dsimp only [ar_a]; rw [List.getElem?_set_self (by simp [List.length_set, hinv.ar_len]; omega)]
  have har_a_sz : ar_a[cref.toNat + 2]? = some (BitVec.ofNat 32 nsz) := by
    dsimp only [ar_a]; rw [List.getElem?_set_ne (by omega),
      List.getElem?_set_self (by rw [hinv.ar_len]; omega)]
  have har_a_pad : ∀ j, nsz ≤ j → j < old_sz - 1 →
      ar_a[cref.toNat + 3 + j]? = vs2.arena[cref.toNat + 3 + j]? := fun j _ _ => by
    dsimp only [ar_a]; rw [List.getElem?_set_ne (by omega), List.getElem?_set_ne (by omega),
      hinv.hout _ (Or.inr (by omega)), ctx.hvs2_ar, List.getElem?_set_ne (by omega),
      List.getElem?_set_ne (by omega)]
  have hout_ar_a : ∀ q, q < cref.toNat ∨ cref.toNat + 3 + old_sz ≤ q → ar_a[q]? = vs2.arena[q]? :=
    fun q hq => by
      dsimp only [ar_a]; rw [List.getElem?_set_ne (by rcases hq with h1 | h1 <;> omega),
        List.getElem?_set_ne (by rcases hq with h1 | h1 <;> omega), hinv.hout q (hq.elim (fun h1 =>
        Or.inl (by omega)) (fun h1 => Or.inr (by omega))), ctx.hvs2_ar, List.getElem?_set_ne
        (by rcases hq with h1 | h1 <;> omega),
        List.getElem?_set_ne (by rcases hq with h1 | h1 <;> omega)]
  have hlast_old : ar_a[cref.toNat + 3 + old_sz - 1]? = vs2.arena[cref.toNat + 3 + old_sz - 1]? :=
    by dsimp only [ar_a]; rw [List.getElem?_set_ne (by omega), List.getElem?_set_ne (by omega),
      hinv.hout _ (Or.inr (by omega)), ctx.hvs2_ar, List.getElem?_set_ne (by omega),
      List.getElem?_set_ne (by omega)]
  let JSt := BitVec 32 × List (BitVec 32) × List (BitVec 32) × List (BitVec 32)
  unfold otfsHdrShrinkAst otfsFlagsAst
  fs
    { try rw [hhdr_eq0] at *; try rw [hhdr_eq0'] at *
      have har_a_eq : ((ar_cur.set (cref.setWidth 64 + 2#64).toNat (BitVec.ofNat 32 nsz)).set
          (cref.setWidth 64 + 1#64).toNat 2#32) = ar_a := by
        dsimp only [ar_a]; rw [BitVec.toNat_add, BitVec.toNat_add, bv32_setWidth64_toNat,
          show (2#64 : BitVec 64).toNat = 2 from rfl, show (1#64 : BitVec 64).toNat = 1 from rfl,
          Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
      rw [har_a_eq] at *
      refine wp_join_state (ts := [i32]) (fun p : JSt => (p.1, ()))
        (fun ⟨hdr_g, fl_g, ar_g, gu_g⟩ m_g =>
          fl_g.length = h2_real.max_vars.toNat ∧ ar_g.length = h.arena_cap.toNat ∧
          gu_g.length = 64 ∧ gu_g[23]? = vs2.glue_used[23]? ∧
          (hdr_g &&& phGarb) = (hdr0 &&& phGarb) ∧
          (hdr_g &&& phShrk) = (hdr0 &&& phShrk) ∧ ar_g[cref.toNat]? = some hdr_g ∧
          (∀ q, q ≠ cref.toNat → ar_g[q]? = ar_a[q]?) ∧
          (Eq (h2_real.At hp) ⋆ array (t := i32) h2_real.arena ar_g ⋆
            array (t := i32) h2_real.flags fl_g ⋆
            array (t := i32) h2_real.glue_used gu_g ⋆ R) m_g)
        ?_ ?_
      · intro _ ⟨hdr_g, fl_g, ar_g, gu_g⟩ m_g
          ⟨hfl_l, har_g_l, hgu_l, hgu_23, hgb_eq, hsh_eq, har0_eq, har_oth, hm_g⟩
        rw [Blocks.get_here]; exact otfs_shrk_bit_wp (h2 := h2_real)
          (R := OtfsHdrTail hp h2_real fl_g gu_g R) (by omega) rfl
          (h2ac ▸ har_g_l.symm) ctx.hvs2_ar (h2ac ▸ h3o) (by omega) hnsz_lt h4_old hgb_eq hsh_eq
          har0_eq har_oth har_a_srch har_a_sz har_a_pad hout_ar_a hlast_old hmap_a
          (by unfold OtfsHdrTail; fperm hm_g) cont
          fun ar3 m3 har3_l ⟨_, hgb_f, hsh_f, hhdr3, hsrch3, hsz3, hpad3, hs3, hk3, hout3, hmap3⟩
            hm3 =>
            let P := otfs_hdr_post ctx hnsz3 hnsz_lt hinv (h2r_mv ▸ hfl_l) (h2ac ▸ har3_l) hgb_f
              hsh_f hhdr3 hsrch3 hsz3 hpad3 hs3 hk3 hout3 hmap3
            let vs3 := { vs2 with flags := fl_g, arena := ar3, glue_used := gu_g }
            have hok3 : OtfsLargeOk h2 vs3 :=
              otfsLargeOk_with P.1 (otfsLargeHdrPres_refl h2) P.1.wlen_le P.1.arena_len_arr
                P.1.level_len P.1.flags_len P.1.watch_vec_len P.1.watch_stk_len P.1.wsort_len
                hgu_l
            hcont fl_g ar3 gu_g m3 hok3 (otfs_cutCore_with_gu gu_g P.2.1)
              P.2.2.1 hgu_23 P.2.2.2.1 P.2.2.2.2.1 P.2.2.2.2.2.1 P.2.2.2.2.2.2.1
              P.2.2.2.2.2.2.2.1 P.2.2.2.2.2.2.2.2 hout3 hmap3
              (by unfold OtfsHdrTail at hm3; fperm hm3)
      · intro Js hJs; by_cases hred : (hdr0 &&& 4194304#32) ≠ 0#32
        · fsa { exact otfs_glue_tighten_wp (h2 := h2_real) (hdr0 := hdr0)
                  (R := OtfsHdrTail hp h2_real vs2.flags vs2.glue_used R) (by omega)
                  (h2ac ▸ har_a_len) (h2ac ▸ by omega) har_a_hdr hnsz3 (by omega)
                  (by unfold OtfsHdrTail; rename_i hm_s; (iterate 2 fold_pk at hm_s)
                      dsimp only [ar_a]; fperm hm_s)
                  fun ⟨hdr_g, ar_g⟩ m_g ⟨har_l, hgb, hsh, h0, ho, hm_g⟩ =>
                  hJs (hdr_g, vs2.flags, ar_g, vs2.glue_used) m_g
                    ⟨h2r_mv ▸ ctx.hok2.flags_len, h2ac ▸ har_l, ctx.hok2.glue_used_len, rfl,
                      hgb, hsh, h0, ho, by unfold OtfsHdrTail at hm_g; fperm hm_g⟩ }
        · fsa { have hcv_le2r : h2_real.cur_vars.toNat ≤ h2_real.max_vars.toNat := by
                  rw [h2r_cv, h2r_mv]; exact ctx.hok2.cur_vars_le
                have hcv_32 : h2_real.cur_vars.toNat < 2 ^ 32 := by
                  have := h2mv ▸ hmv; omega
                exact otfs_flags_loop_wp hMark (h := h2_real) (hdr0 := hdr0)
                  (by rw [h2ac]; exact hac) hcv_le2r hcv_32 (by rw [h2ac]; exact har_a_len)
                  (by rw [h2ac]; exact h3o) (by omega) hnsz_lt hlits_a
                  (by rename_i hm_s; (iterate 3 fold_pk at hm_s); dsimp only [ar_a]; fperm hm_s)
                  (by simp_all [ctx.hok2.flags_len]) ctx.hok2.glue_used_len
                  fun fl3 gu3 m' hfl3 hgu3 hgu3_23 hm' =>
                  hJs (hdr0, fl3, ar_a, gu3) m'
                    ⟨hfl3, har_a_len, hgu3, hgu3_23, rfl, rfl, har_a_hdr,
                      fun _ _ => rfl, hm'⟩ } }

/-! ## 5. Swap `best_pos`, Watch-Stack Loop 4 & `otfs_cnt++` -/

@[expose] public noncomputable def otfsSwapBpAst {V : Ty → Type} {L : List Ty → Type} {rs : List Ty}
    (pArena cr3 : V i64) (best_pos : V i32) (cont : Expr V L rs) : Expr V L rs :=
  Expr.group (sig := [[]]) (fun _ => Blocks.cons (fun _ => cont) Blocks.nil) fun Js =>
  eCmp32 .ne (Arg.var best_pos) (Arg.imm 1) fun p => Expr.jnz (Arg.var p)
    (e64 (OpCode.add i64) (Arg.var cr3) (Arg.imm 1) fun p0 => eArr4 pArena p0 fun p2 =>
     Expr.load i32 (Arg.var p2) fun ld_6 => e64 (OpCode.add i64) (Arg.var cr3) (Arg.imm 1) fun q0 =>
     eArr4 pArena q0 fun q2 => eIdxBase pArena cr3 best_pos fun p_46 =>
     Expr.load i32 (Arg.var p_46) fun ld_7 => Expr.store (Arg.var ld_7) (Arg.var q2)
       (eIdxBase pArena cr3 best_pos fun r3 => Expr.store (Arg.var ld_6) (Arg.var r3)
         (Expr.jump Js.fst ())))
    (Expr.jump Js.fst ())
public theorem otfs_swap_bp_wp {Γ : Env} {Q : Post [.bool]} {X : XPost}
    {F0 : CNF Nat} {F_cur : List (List Nat)} {cut : Nat} {h : FullHdr} {pArena : BitVec 64}
    {vs3 : ArrVals} {R : Mem 64 → Prop} {m : Mem 64} {cref : BitVec 32} {bp : Nat}
    (hok3 : OtfsLargeOk h vs3) (hw3 : DeduceCutCoreInvW F0 F_cur cut h vs3) (hoom : h.oom ≠ 0#64)
    (hcref3 : cref.toNat ∈ arenaClauseRefs h vs3.arena)
    (hng3 : arenaClauseGarb vs3.arena cref.toNat = false) (hbp_ge1 : 1 ≤ bp)
    (hbp_lt : bp < arenaClauseSize vs3.arena cref.toNat)
    (hm : (array (t := i32) h.arena vs3.arena ⋆ R) m) (har_p : pArena = h.arena)
    (cont : Expr Val Cont [.bool])
    (hcont : ∀ (ar4 : List (BitVec 32)) (m' : Mem 64), let vs4 := { vs3 with arena := ar4 }
      OtfsLargeOk h vs4 → DeduceCutCoreInvW F0 F_cur cut h vs4 →
      arenaClauseRefs h ar4 = arenaClauseRefs h vs3.arena →
      arenaClauseGarb ar4 cref.toNat = false →
      (arenaClauseLits ar4 cref.toNat).Perm (arenaClauseLits vs3.arena cref.toNat) →
      ar4[cref.toNat + 3]? = vs3.arena[cref.toNat + 3]? →
      ar4[cref.toNat + 4]? = vs3.arena[cref.toNat + 3 + bp]? →
      (∀ q, q < cref.toNat ∨ cref.toNat + 3 + arenaClauseSize vs3.arena cref.toNat ≤ q →
        ar4[q]? = vs3.arena[q]?) →
      (array (t := i32) h.arena ar4 ⋆ R) m' → wp Γ Q X cont m') :
    wp Γ Q X (otfsSwapBpAst pArena (cref.setWidth 64 + 3#64) (BitVec.ofNat 32 bp) cont) m := by
  subst har_p; have hac := hok3.arena_cap_lt; have har_len := hok3.arena_len_arr
  have hal := hok3.arena_len_le; have hmv := hok3.max_vars_lt; unfold dimacsBound at hac hmv
  have hwf := hw3.arena.refs_wf cref.toNat hcref3
  have h3_lt_cap : cref.toNat + 3 + arenaClauseSize vs3.arena cref.toNat ≤ h.arena_cap.toNat := by
    omega
  have hbp_32 : (BitVec.ofNat 32 bp).toNat = bp := bv32_ofNat_toNat (by omega)
  unfold otfsSwapBpAst; refine wp_join_state0 (fun ar4 m' => let vs4 := { vs3 with arena := ar4 }
      OtfsLargeOk h vs4 ∧ DeduceCutCoreInvW F0 F_cur cut h vs4 ∧
      arenaClauseRefs h ar4 = arenaClauseRefs h vs3.arena ∧ arenaClauseGarb ar4 cref.toNat = false ∧
      (arenaClauseLits ar4 cref.toNat).Perm (arenaClauseLits vs3.arena cref.toNat) ∧
      ar4[cref.toNat + 3]? = vs3.arena[cref.toNat + 3]? ∧
      ar4[cref.toNat + 4]? = vs3.arena[cref.toNat + 3 + bp]? ∧
      (∀ q, q < cref.toNat ∨ cref.toNat + 3 + arenaClauseSize vs3.arena cref.toNat ≤ q →
        ar4[q]? = vs3.arena[q]?) ∧
      (array (t := i32) h.arena ar4 ⋆ R) m') ?_ ?_
  · intro _ ar4 m' ⟨hok4, hw4, hr4, hg4, hp4, h3, h4, hout, hm'⟩
    rw [Blocks.get_here]; fs { exact hcont ar4 m' hok4 hw4 hr4 hg4 hp4 h3 h4 hout hm' }
  · intro J hJ; by_cases hbp_ne1 : bp ≠ 1
    · have hbp_gt : 1 < bp := by omega
      have hcr4_64 := otfs_bv_idx3_64 cref 1 (by omega) (by decide)
      have hcr4_bd : (cref.setWidth 64 + 3#64 + (1#32 : BitVec 32).setWidth 64).toNat <
          vs3.arena.length := by rw [hcr4_64, har_len]; omega
      have hcr4_64' : (cref.setWidth 64 + 3#64 + 1#64).toNat = cref.toNat + 4 := by
        rw [show (1#64 : BitVec 64) = (1#32 : BitVec 32).setWidth 64 from rfl]; exact hcr4_64
      have hcr4_bd' : (cref.setWidth 64 + 3#64 + 1#64).toNat < vs3.arena.length := by
        rw [hcr4_64', har_len]; omega
      have hbp_64 := otfs_bv_idx3_64 cref bp (by omega) (by omega)
      have hbp_bd : (cref.setWidth 64 + 3#64 + (BitVec.ofNat 32 bp).setWidth 64).toNat <
          vs3.arena.length := by rw [hbp_64, har_len]; omega
      obtain ⟨hw4, hok4, hr4, _, hg4, hp4, _⟩ :=
        otfs_cut_swap1 hok3 hw3 hoom hcref3 hng3 hbp_gt hbp_lt
      let ar4 := (vs3.arena.set (cref.toNat + 4) (vs3.arena[cref.toNat + 3 + bp]?.getD 0#32)).set
        (cref.toNat + 3 + bp) (vs3.arena[cref.toNat + 4]?.getD 0#32)
      have hbp_val : vs3.arena[(cref.setWidth 64 + 3#64 +
          (BitVec.ofNat 32 bp).setWidth 64).toNat]'hbp_bd =
          vs3.arena[cref.toNat + 3 + bp]?.getD 0#32 := by
        rw [← Option.some_inj, ← List.getElem?_eq_getElem hbp_bd, hbp_64,
          List.getElem?_eq_getElem (by rw [har_len]; omega), Option.getD_some]
      have h1_val : vs3.arena[(cref.setWidth 64 + 3#64 + 1#64).toNat]'hcr4_bd' =
          vs3.arena[cref.toNat + 4]?.getD 0#32 := by
        rw [← Option.some_inj, ← List.getElem?_eq_getElem hcr4_bd', hcr4_64',
          List.getElem?_eq_getElem (by rw [har_len]; omega), Option.getD_some]
      have har4_3 : ar4[cref.toNat + 3]? = vs3.arena[cref.toNat + 3]? := by
        dsimp only [ar4]; rw [List.getElem?_set_ne (by omega), List.getElem?_set_ne (by omega)]
      have har4_4 : ar4[cref.toNat + 4]? = vs3.arena[cref.toNat + 3 + bp]? := by
        dsimp only [ar4]; rw [List.getElem?_set_ne (by omega),
          List.getElem?_set_self (by rw [har_len]; omega),
          List.getElem?_eq_getElem (by rw [har_len]; omega), Option.getD_some]
      have hout4 : ∀ q, q < cref.toNat ∨ cref.toNat + 3 + arenaClauseSize vs3.arena cref.toNat ≤ q →
          ar4[q]? = vs3.arena[q]? := fun q hq => by
        dsimp only [ar4]; rw [List.getElem?_set_ne (by rcases hq with h1 | h1 <;> omega),
          List.getElem?_set_ne (by rcases hq with h1 | h1 <;> omega)]
      fsa
        { simp only [hcr4_64', hbp_64] at hbp_val h1_val
          exact hJ ar4 _ ⟨hok4, hw4, hr4, hg4, hp4, har4_3, har4_4, hout4,
            by rename_i hm_s; (iterate 2 fold_pk at hm_s); dsimp only [ar4]
               simp only [Nat.add_right_comm cref.toNat bp 3] at hm_s
               rw [hbp_val, h1_val] at hm_s; fperm hm_s⟩ }
    · obtain rfl : bp = 1 := by omega
      fs { exact hJ vs3.arena m ⟨hok3, hw3, rfl, hng3, List.Perm.refl _, rfl, rfl, fun _ _ => rfl,
             hm⟩ }
@[expose] public noncomputable def otfsLoop4Ast {V : Ty → Type} {L : List Ty → Type}
    (hdr pArena cr3 : V i64) (l0 cref : V i32) : Expr V L [.bool] :=
  e64 (OpCode.add i64) (Arg.var cr3) (Arg.imm 1) fun p_44 => eArr4 pArena p_44 fun p_46 =>
  Expr.load i32 (Arg.var p_46) fun ld_l1 => eFld hdr 104 fun ld_6 => eFld hdr 120 fun ld_7 =>
  Expr.group (sig := [[]]) (fun _ => Blocks.cons (fun _ => eFld hdr 960 fun ld_cnt =>
    e64 (OpCode.add i64) (Arg.var ld_cnt) (Arg.imm 1) fun p_51 => e64 (OpCode.add i64)
      (Arg.var hdr) (Arg.imm 960) fun p_c => Expr.store (Arg.var p_51) (Arg.var p_c)
        (Expr.ret (Arg.imm true, ()))) Blocks.nil) fun Js_cnt =>
  e32 (OpCode.and i32) (Arg.var cref) (Arg.imm 2147483648) fun p_49 => eCmp32 .eq (Arg.var p_49)
    (Arg.imm 0) fun p_50 => Expr.jnz (Arg.var p_50)
      (eZext (Arg.var l0) fun p_51 =>
       Expr.let_ { sig := [i32], code := OpCode.sext 32 64, args := (Arg.imm 1, ()) } fun p_52 =>
       e64 (OpCode.shl i64) (Arg.var p_51) (Arg.var p_52.fst) fun p_53 => eArr4 ld_6 p_53
       fun p_55 => Expr.load i32 (Arg.var p_55) fun ld_8 => eZext (Arg.var ld_8) fun p_56 =>
       eZext (Arg.var l0) fun p_57 =>
       Expr.let_ { sig := [i32], code := OpCode.sext 32 64, args := (Arg.imm 1, ()) } fun p_58 =>
       e64 (OpCode.shl i64) (Arg.var p_57) (Arg.var p_58.fst) fun p_59 => e64 (OpCode.add i64)
         (Arg.var p_59) (Arg.imm 1) fun p_60 => eArr4 ld_6 p_60 fun p_62 => Expr.load i32
         (Arg.var p_62) fun ld_9 => eZext (Arg.var ld_9) fun p_63 => Expr.group (sig := [[]])
         (fun _ => Blocks.cons (fun _ => Expr.jump Js_cnt.fst ()) Blocks.nil) fun Js_out =>
       eCmp64 .uge (Arg.var p_63) (Arg.imm 2) fun p_64 => Expr.jnz (Arg.var p_64)
         (e64 (OpCode.add i64) (Arg.var p_56) (Arg.var p_63) fun p_65 => e64 (OpCode.add i64)
            (Arg.var p_56) (Arg.imm 2) fun p_66 => Expr.group (sig := [[i64]])
            (fun _ => Blocks.cons (fun _ => Expr.jump Js_out.fst ()) Blocks.nil) fun Js_done =>
          Expr.group (sig := [[i64]]) (fun Js_1 => Blocks.cons (fun p_67 =>
            eCmp64 .uge (Arg.var p_67.fst) (Arg.var p_66) fun p_68 => Expr.jnz (Arg.var p_68)
              (e64 (OpCode.sub i64) (Arg.var p_67.fst) (Arg.imm 1) fun p_69 => eArr4 ld_7 p_69
               fun p_71 => Expr.load i32 (Arg.var p_71) fun ld_10 => eCmp32 .eq (Arg.var ld_10)
                 (Arg.var cref) fun p_eq => Expr.jnz (Arg.var p_eq)
                 (e64 (OpCode.sub i64) (Arg.var p_67.fst) (Arg.imm 2) fun px => eArr4 ld_7 px
                    fun pz => e32 (OpCode.and i32) (Arg.var ld_l1) (Arg.imm 2147483647) fun p_72 =>
                  Expr.store (Arg.var p_72) (Arg.var pz) (Expr.jump Js_done.fst (Arg.var p_67.fst,
                    ()))) (e64 (OpCode.sub i64) (Arg.var p_67.fst) (Arg.imm 2) fun pn =>
                    e32 (OpCode.lshr i32) (Arg.var ld_10) (Arg.imm 31) fun p_72 =>
                    eZext (Arg.var p_72) fun p_73 => e64 (OpCode.add i64) (Arg.var pn)
                      (Arg.var p_73) fun p_nxt => Expr.jump Js_1.fst (Arg.var p_nxt, ())))
              (Expr.jump Js_done.fst (Arg.var p_67.fst, ()))) Blocks.nil)
          fun Js_1 => Expr.jump Js_1.fst (Arg.var p_65, ())) (Expr.jump Js_out.fst ()))
      (Expr.jump Js_cnt.fst ())
private theorem otfs_cnt_step_wp {Γ : Env} {Q : Post [.bool]} {X : XPost}
    {F0 : CNF Nat} {F_cur : List (List Nat)} {cut : Nat} {hp : BitVec 64} {h4 : FullHdr}
    {vs4 : ArrVals} {R : Mem 64 → Prop} {m : Mem 64} {wstk' : List (BitVec 32)}
    (hok4 : OtfsLargeOk h4 vs4) (hw4 : DeduceCutCoreInvW F0 F_cur cut h4 vs4)
    (hwsl : wstk'.length = h4.wcap.toNat)
    (hmw' : SparseWatchesInv F_cur h4 vs4.arena vs4.watch_vec wstk')
    (hlp' : SparseWatchLargePairs0 h4 { vs4 with watch_stk := wstk' })
    (hm' : (Eq (h4.At hp) ⋆ ArrSet h4 otfsLargeArrs { vs4 with watch_stk := wstk' } ⋆ R) m)
    (hPost : ∀ (h5 : FullHdr) (wstk1 : List (BitVec 32)) (m' : Mem 64),
      let vs5 := { vs4 with watch_stk := wstk1 }
      OtfsLargeHdrPres h4 h5 → OtfsLargeOk h5 vs5 → DeduceCutCoreInvW F0 F_cur cut h5 vs5 →
      SparseWatchLargePairs0 h5 vs5 →
      (Eq (h5.At hp) ⋆ ArrSet h5 otfsLargeArrs vs5 ⋆ R) m' → Q (true, ()) m') :
    wp Γ Q X (eFld hp 960 fun ld_cnt => e64 (OpCode.add i64) (Arg.var ld_cnt) (Arg.imm 1)
      fun p_51 => e64 (OpCode.add i64) (Arg.var hp) (Arg.imm 960) fun p_c =>
      Expr.store (Arg.var p_51) (Arg.var p_c) (Expr.ret (Arg.imm true, ()))) m := by
  let h5 := h4.set_otfs_cnt (h4.otfs_cnt + 1#64)
  have hpr5 := otfsLargeHdr_set_otfs_cnt h4 (h4.otfs_cnt + 1#64)
  have hok5 := otfsLargeOk_with (vs' := { vs4 with watch_stk := wstk' }) hok4 hpr5 hok4.wlen_le
    hok4.arena_len_arr hok4.level_len hok4.flags_len hok4.watch_vec_len
    (by rw [show h5.wcap = h4.wcap by cases h4; rfl]; exact hwsl) hok4.wsort_len
    hok4.glue_used_len
  have hcv5 := otfs_hcv hpr5; have hal5 := otfs_hal hpr5
  have hdm5 : h5.dense_mode = h4.dense_mode := congrArg DeduceStaticHdr.dense_mode hpr5.static
  have hmw5 : SparseWatchesInv F_cur h5 vs4.arena vs4.watch_vec wstk' :=
    ⟨fun l hl => hmw'.bounds l (hcv5 ▸ hl), fun l hl => hmw'.pos_off l (hcv5 ▸ hl),
     fun l1 l2 h1 h2 => hmw'.disjoint l1 l2 (hcv5 ▸ h1) (hcv5 ▸ h2),
     fun l hl => hmw'.no_sentinel l (hcv5 ▸ hl), fun l hl => sparseWatchSliceOk_mono
       (hcv5 ▸ Nat.le_refl _) (fun r hr => by unfold arenaClauseRefs at hr ⊢; rwa [hal5])
       (fun _ _ _ => rfl) (hmw'.slices l (hcv5 ▸ hl)),
     by unfold arenaClauseRefs; rw [hal5]; exact hmw'.srch_ok,
     fun l hl => by
       have hp := hmw'.large_pairs_ok l (hcv5 ▸ hl)
       refine ⟨hp.1, fun pr hmem => ⟨hcv5 ▸ (hp.2 pr hmem).1,
         by have hr := (hp.2 pr hmem).2.1; unfold arenaClauseRefs at hr ⊢; rwa [hal5],
         fun ho hng => (hp.2 pr hmem).2.2 (by rw [← ho]; cases h4; rfl) hng⟩⟩⟩
  have hlp5 : SparseWatchLargePairs0 h5 { vs4 with watch_stk := wstk' } := by
    intro hdm0 l hl
    have hp := hlp' (hdm5 ▸ hdm0) l (hcv5.symm ▸ hl)
    exact ⟨hp.1, fun pr hmem => ⟨hcv5 ▸ (hp.2 pr hmem).1,
      by have hr := (hp.2 pr hmem).2.1; unfold arenaClauseRefs at hr ⊢; rwa [hal5],
      fun h0 hng => (hp.2 pr hmem).2.2 h0 hng⟩⟩
  have hw5 := otfs_cutCore_watches (wso' := vs4.wsort) hw4 hpr5 hmw5
  rw [arrSet_unpack_otfsLarge] at hm'
  fs { refine hPost h5 wstk' _ hpr5 hok5 hw5 hlp5 ?_; dsimp only [h5]
       rw [← ArrSet.congr_hdr hpr5.cfg (as := otfsLargeArrs)
         (vs := { vs4 with watch_stk := wstk' }), arrSet_unpack_otfsLarge]; fperm }
private def OtfsLoop4Tail (hp : BitVec 64) (h4 : FullHdr) (vs4 : ArrVals)
    (R : Mem 64 → Prop) : Mem 64 → Prop :=
  Eq (h4.At hp) ⋆ array (t := i32) h4.arena vs4.arena ⋆
    array (t := i32) h4.level vs4.level ⋆ array (t := i32) h4.flags vs4.flags ⋆
    array (t := i32) h4.watch_vec vs4.watch_vec ⋆ array (t := i32) h4.wsort vs4.wsort ⋆
    array (t := i32) h4.glue_used vs4.glue_used ⋆ R

private theorem otfs_watch_loop4_wp {Γ : Env} {Q : Post [.bool]} {X : XPost}
    {F0 : CNF Nat} {F_cur : List (List Nat)} {cut off0 sz0 : Nat} {hp : BitVec 64} {h4 : FullHdr}
    {vs4 : ArrVals} {R : Mem 64 → Prop} {m : Mem 64} {cref l0 ld_l1 : BitVec 32} {J_out : Cont []}
    (hok4 : OtfsLargeOk h4 vs4) (hw4 : DeduceCutCoreInvW F0 F_cur cut h4 vs4)
    (hlp4 : SparseWatchLargePairs0 h4 vs4)
    (hcref4 : cref.toNat ∈ arenaClauseRefs h4 vs4.arena) (hl0 : l0.toNat < 2 * h4.cur_vars.toNat)
    (hld_lt : (ld_l1 &&& 2147483647#32).toNat < 2 * h4.cur_vars.toNat)
    (hslot : ((vs4.arena[cref.toNat]?.getD 0#32 &&& 0x00080000#32) != 0#32) = false →
      (vs4.arena[cref.toNat + 3]?.getD 0#32).toNat = l0.toNat ∨
      (vs4.arena[cref.toNat + 4]?.getD 0#32).toNat = l0.toNat)
    (hoff0 : off0 = watchOff vs4.watch_vec l0.toNat) (hsz0 : sz0 = watchSize vs4.watch_vec l0.toNat)
    (hsz2 : 2 ≤ sz0) (hm : (Eq (h4.At hp) ⋆ ArrSet h4 otfsLargeArrs vs4 ⋆ R) m)
    (hJ_out : ∀ (wstk' : List (BitVec 32)) (m' : Mem 64), wstk'.length = h4.wcap.toNat →
      SparseWatchesInv F_cur h4 vs4.arena vs4.watch_vec wstk' →
      SparseWatchLargePairs0 h4 { vs4 with watch_stk := wstk' } →
      (Eq (h4.At hp) ⋆ ArrSet h4 otfsLargeArrs { vs4 with watch_stk := wstk' } ⋆ R) m' →
      J_out () m') :
    wp Γ Q X (Expr.group (sig := [[i64]]) (fun _ => Blocks.cons (fun _ => Expr.jump J_out ())
        Blocks.nil) fun Js_done => Expr.group (sig := [[i64]]) (fun Js_1 => Blocks.cons (fun p_67 =>
        eCmp64 .uge (Arg.var p_67.fst) (Arg.var (BitVec.ofNat 64 (off0 + 2))) fun p_68 =>
        Expr.jnz (Arg.var p_68) (e64 (OpCode.sub i64) (Arg.var p_67.fst) (Arg.imm 1) fun p_69 =>
          eArr4 h4.watch_stk p_69 fun p_71 => Expr.load i32 (Arg.var p_71) fun ld_10 =>
          eCmp32 .eq (Arg.var ld_10) (Arg.var cref) fun p_eq => Expr.jnz (Arg.var p_eq)
            (e64 (OpCode.sub i64) (Arg.var p_67.fst) (Arg.imm 2) fun px => eArr4 h4.watch_stk px
               fun pz => e32 (OpCode.and i32) (Arg.var ld_l1) (Arg.imm 2147483647) fun p_72 =>
             Expr.store (Arg.var p_72) (Arg.var pz) (Expr.jump Js_done.fst (Arg.var p_67.fst, ())))
            (e64 (OpCode.sub i64) (Arg.var p_67.fst) (Arg.imm 2) fun pn => e32 (OpCode.lshr i32)
               (Arg.var ld_10) (Arg.imm 31) fun p_72 => eZext (Arg.var p_72) fun p_73 =>
             e64 (OpCode.add i64) (Arg.var pn) (Arg.var p_73) fun p_nxt =>
             Expr.jump Js_1.fst (Arg.var p_nxt, ())))
          (Expr.jump Js_done.fst (Arg.var p_67.fst, ()))) Blocks.nil)
      fun Js_1 => Expr.jump Js_1.fst (Arg.var (BitVec.ofNat 64 (off0 + sz0)), ())) m := by
  subst hoff0; subst hsz0; have hws_len := hok4.watch_stk_len; have hwl_le := hok4.wlen_le
  have hwc := hok4.wcap_lt; have hac := hok4.arena_cap_lt; unfold dimacsBound at hwc hac
  have hwf := hw4.arena.refs_wf cref.toNat hcref4; have hal := hok4.arena_len_le
  have hbd_end := hw4.watches.bounds l0.toNat hl0
  let off0 := watchOff vs4.watch_vec l0.toNat; let sz0 := watchSize vs4.watch_vec l0.toNat
  have hend64 : (BitVec.ofNat 64 (off0 + sz0)).toNat = off0 + sz0 :=
    (BitVec.toNat_ofNat _ _).trans (Nat.mod_eq_of_lt (by omega))
  have hoff2_64 : (BitVec.ofNat 64 (off0 + 2)).toNat = off0 + 2 :=
    (BitVec.toNat_ofNat _ _).trans (Nat.mod_eq_of_lt (by omega))
  let Inv4 : Nat → Mem 64 → Prop := fun p_nat ml => ml = m ∧ off0 ≤ p_nat ∧ p_nat ≤ off0 + sz0 ∧
    SparseWatchSliceOk F_cur h4 vs4.arena vs4.watch_stk l0.toNat off0 (p_nat - off0) ∧
    SparseWatchSliceOk F_cur h4 vs4.arena vs4.watch_stk l0.toNat p_nat (off0 + sz0 - p_nat)
  refine wp_while_break_state (fun p : BitVec 64 => (p, ())) (fun (_ : BitVec 64) m' => ∃ wstk',
      wstk'.length = h4.wcap.toNat ∧ SparseWatchesInv F_cur h4 vs4.arena vs4.watch_vec wstk' ∧
      SparseWatchLargePairs0 h4 { vs4 with watch_stk := wstk' } ∧
      (Eq (h4.At hp) ⋆ ArrSet h4 otfsLargeArrs { vs4 with watch_stk := wstk' } ⋆ R) m')
    (fun p_nat => (BitVec.ofNat 64 p_nat, ())) (fun p_nat => p_nat - off0) Inv4 ?_ ?_ ?_
  · intro _ _ m' ⟨wstk', h1, h2, h3, h4'⟩; rw [Blocks.get_here]
    fs { exact hJ_out wstk' m' h1 h2 h3 h4' }
  · intro B L p_nat ml hB ihL ⟨hm1, hp_lo, hp_hi, hpre, hsuf⟩; subst ml
    have hp_64 : (BitVec.ofNat 64 p_nat).toNat = p_nat := Nat.mod_eq_of_lt (by omega)
    rw [Blocks.get_here]; by_cases hp_ge2 : off0 + 2 ≤ p_nat
    · have hm_stk :
          (array (t := i32) h4.watch_stk vs4.watch_stk ⋆ OtfsLoop4Tail hp h4 vs4 R) m := by
        rw [arrSet_unpack_otfsLarge] at hm; unfold OtfsLoop4Tail; fperm hm
      clear hm
      have hp1_eq : (BitVec.ofNat 64 p_nat - (1 : BitVec 64)).toNat = p_nat - 1 := by
        rw [otfs_bv64_sub1_toNat (p := BitVec.ofNat 64 p_nat) (by omega), hp_64]
      have hp1_lt : (BitVec.ofNat 64 p_nat - (1 : BitVec 64)).toNat < vs4.watch_stk.length := by
        rw [hp1_eq, hws_len]; omega
      have hm_p1 : vs4.watch_stk[(BitVec.ofNat 64 p_nat - (1 : BitVec 64)).toNat]'hp1_lt =
          vs4.watch_stk[p_nat - 1]?.getD 0#32 := by
        rw [getElem_eq_of_idx hp1_eq (hj := (by rw [hws_len]; omega)),
          List.getElem?_eq_getElem (by rw [hws_len]; omega), Option.getD_some]
      have hp_off1 : off0 + (p_nat - off0) - 1 = p_nat - 1 := by omega
      have hp_off2 : off0 + (p_nat - off0) - 2 = p_nat - 2 := by omega
      by_cases hw_hit : vs4.watch_stk[(BitVec.ofNat 64 p_nat - (1 : BitVec 64)).toNat]'hp1_lt = cref
      · have hcr_ws : vs4.watch_stk[p_nat - 1]? = some cref := by
          rw [List.getElem?_eq_getElem (by rw [hws_len]; omega), ← hw_hit, hm_p1,
            List.getElem?_eq_getElem (by rw [hws_len]; omega), Option.getD_some]
        rcases otfs_watchSlice_split_last hpre (by omega) with
          ⟨w0, hw0, hflag, _, _, _, _⟩ | ⟨_, w0, cr', hw0, hcr', hflag, _, _, hpre2⟩
        · rw [hp_off1, hcr_ws] at hw0; rw [← Option.some.inj hw0] at hflag
          exact absurd ((bv32_lt_highbit_iff cref).mp (by omega)) hflag
        · rw [hp_off1, hcr_ws] at hcr'; cases Option.some.inj hcr'
          rw [hp_off2] at hw0
          have hp2_64 : (BitVec.ofNat 64 p_nat - (2 : BitVec 64)).toNat = p_nat - 2 := by
            rw [otfs_bv64_sub2_toNat (p := BitVec.ofNat 64 p_nat) (by omega), hp_64]
          have hpre_p : SparseWatchSliceOk F_cur h4 vs4.arena vs4.watch_stk l0.toNat
              (watchOff vs4.watch_vec l0.toNat)
              (p_nat - 2 - watchOff vs4.watch_vec l0.toNat) := by
            rwa [show p_nat - 2 - watchOff vs4.watch_vec l0.toNat = p_nat - off0 - 2 by omega]
          have hflag0 : (w0 &&& 0x80000000#32) = 0#32 := by simpa [pwBinFlag] using hflag
          have hw0'_bin : ((ld_l1 &&& 2147483647#32) &&& pwBinFlag) = 0#32 :=
            bv32_and_litmask_pwBin ld_l1
          obtain ⟨hws', hmw'⟩ := otfs_loop4_hit_watches hwl_le hws_len hw4.watches hl0 hp_ge2
            hp_hi hpre_p hsuf hw0 hflag0 hcr_ws hw0'_bin hld_lt (by omega) hcref4 (fun _ => hslot)
          have hlp' := otfs_loop4_hit_lp hw4.watches hlp4 hl0 hp_ge2 hp_hi hpre_p hsuf hw0 hflag0
            hcr_ws (by simpa [pwBinFlag] using hw0'_bin) hld_lt hcref4 hslot
          fsa { have hws'' : (vs4.watch_stk.set (BitVec.ofNat 64 p_nat - (2 : BitVec 64)).toNat
                    (ld_l1 &&& 2147483647#32)).length = h4.wcap.toNat := by simp [hws_len]
                clear hm_stk
                unfold OtfsLoop4Tail at *
                refine ⟨_, hws'', hp2_64 ▸ hmw', hp2_64 ▸ hlp', ?_⟩
                rename_i hm_s; fold_pk at hm_s; rw [arrSet_unpack_otfsLarge, hp2_64]; fperm hm_s }
      · have hw_ne : vs4.watch_stk[p_nat - 1]?.getD 0#32 ≠ cref := by rwa [← hm_p1]
        let w' := vs4.watch_stk[p_nat - 1]'(by rw [hws_len]; omega)
        have hw_eq' : w' = vs4.watch_stk[(BitVec.ofNat 64 p_nat - (1 : BitVec 64)).toNat]'hp1_lt :=
          (getElem_eq_of_idx hp1_eq).symm
        have hsh_cases := otfs_bv32_lshr31_nat_cases w'
        have hstep_nat : (BitVec.ofNat 64 p_nat - (2 : BitVec 64)).toNat +
            ((w' >>> (31 : BitVec 32)).setWidth 64).toNat =
            p_nat - 2 + (w' >>> (31 : BitVec 32)).toNat := by
          rw [otfs_bv64_sub2_toNat (p := BitVec.ofNat 64 p_nat) (by omega), hp_64,
            bv32_setWidth64_toNat]
        rcases otfs_watchSlice_split_last hpre (by omega) with
          ⟨w0, hw0, hflag, hne, hl_lt, hent, hpre1⟩ |
          ⟨_, w0, cr', hw0, hcr', hflag, hcr'_lt, hcr'_ref, hpre2⟩
        · rw [hp_off1] at hw0; have hw_eq : w' = w0 := by rw [hw_eq', hm_p1, hw0, Option.getD_some]
          have hpn : p_nat - 2 + (w' >>> (31 : BitVec 32)).toNat = p_nat - 1 := by
            rw [hsh_cases.2 (hw_eq ▸ hflag)]; omega
          have hsuf1 : SparseWatchSliceOk F_cur h4 vs4.arena vs4.watch_stk l0.toNat (p_nat - 1)
              (off0 + sz0 - (p_nat - 1)) := by
            rw [show off0 + sz0 - (p_nat - 1) = (off0 + sz0 - p_nat) + 1 by omega]
            refine .bin hw0 hflag hne hl_lt hent (by rwa [show p_nat - 1 + 1 = p_nat by omega])
          sym => fsteps_nogrp; all_goals ftactic => (first
            | (exfalso; first | omega | (simp_all; done))
            | (dsimp only [w'] at hstep_nat hpn; erw [hstep_nat, hpn]; omega)
            | (dsimp only [w'] at hstep_nat hpn; erw [hstep_nat, hpn]; exact ⟨rfl, by omega,
                 by omega, by rwa [show p_nat - 1 - off0 = p_nat - off0 - 1 by omega], hsuf1⟩))
        · rw [hp_off1] at hcr'; rw [hp_off2] at hw0
          have hw_eq : w' = cr' := by rw [hw_eq', hm_p1, hcr', Option.getD_some]
          have hpn : p_nat - 2 + (w' >>> (31 : BitVec 32)).toNat = p_nat - 2 := by
            rw [hsh_cases.1 ((bv32_lt_highbit_iff w').mp (hw_eq ▸ hcr'_lt))]; omega
          have hsuf2 : SparseWatchSliceOk F_cur h4 vs4.arena vs4.watch_stk l0.toNat (p_nat - 2)
              (off0 + sz0 - (p_nat - 2)) := by
            rw [show off0 + sz0 - (p_nat - 2) = (off0 + sz0 - p_nat) + 2 by omega]
            refine .large hw0 (by rwa [show p_nat - 2 + 1 = p_nat - 1 by omega]) hflag
              hcr'_lt hcr'_ref (by rwa [show p_nat - 2 + 2 = p_nat by omega])
          sym => fsteps_nogrp; all_goals ftactic => (first
            | (exfalso; first | omega | (simp_all; done))
            | (dsimp only [w'] at hstep_nat hpn; erw [hstep_nat, hpn]; omega)
            | (dsimp only [w'] at hstep_nat hpn; erw [hstep_nat, hpn]; exact ⟨rfl, by omega,
                 by omega, by rwa [show p_nat - 2 - off0 = p_nat - off0 - 2 by omega], hsuf2⟩))
    · fsa { exact ⟨vs4.watch_stk, hws_len, hw4.watches, hlp4, hm⟩ }
  · intro B L hB hL; have hpre0 : SparseWatchSliceOk F_cur h4 vs4.arena vs4.watch_stk l0.toNat off0
        (off0 + sz0 - off0) := Nat.add_sub_cancel_left _ _ ▸ hw4.watches.slices l0.toNat hl0
    have hsuf0 : SparseWatchSliceOk F_cur h4 vs4.arena vs4.watch_stk l0.toNat (off0 + sz0)
        (off0 + sz0 - (off0 + sz0)) := by rw [Nat.sub_self]; exact .empty
    fs { exact ⟨rfl, by omega, Nat.le_refl _, hpre0, hsuf0⟩ }
public theorem otfs_loop4_wp {Γ : Env} {Q : Post [.bool]} {X : XPost}
    {F0 : CNF Nat} {F_cur : List (List Nat)} {cut : Nat} {hp pArena : BitVec 64} {h4 : FullHdr}
    {vs4 : ArrVals} {R : Mem 64 → Prop} {m : Mem 64} {cref l0 : BitVec 32}
    (hok4 : OtfsLargeOk h4 vs4) (hw4 : DeduceCutCoreInvW F0 F_cur cut h4 vs4)
    (hlp4 : SparseWatchLargePairs0 h4 vs4)
    (hcref4 : cref.toNat ∈ arenaClauseRefs h4 vs4.arena)
    (_hng4 : arenaClauseGarb vs4.arena cref.toNat = false) (hl0 : l0.toNat < 2 * h4.cur_vars.toNat)
    (hl1_bd : (vs4.arena[cref.toNat + 4]?.getD 0#32).toNat < 2 * h4.cur_vars.toNat)
    (hslot : ((vs4.arena[cref.toNat]?.getD 0#32 &&& 0x00080000#32) != 0#32) = false →
      (vs4.arena[cref.toNat + 3]?.getD 0#32).toNat = l0.toNat ∨
      (vs4.arena[cref.toNat + 4]?.getD 0#32).toNat = l0.toNat)
    (hm : (Eq (h4.At hp) ⋆ ArrSet h4 otfsLargeArrs vs4 ⋆ R) m) (har_p : pArena = h4.arena)
    (hPost : ∀ (h5 : FullHdr) (wstk' : List (BitVec 32)) (m' : Mem 64),
      let vs5 := { vs4 with watch_stk := wstk' }
      OtfsLargeHdrPres h4 h5 → OtfsLargeOk h5 vs5 → DeduceCutCoreInvW F0 F_cur cut h5 vs5 →
      SparseWatchLargePairs0 h5 vs5 →
      (Eq (h5.At hp) ⋆ ArrSet h5 otfsLargeArrs vs5 ⋆ R) m' → Q (true, ()) m') :
    wp Γ Q X (otfsLoop4Ast hp pArena (cref.setWidth 64 + 3#64) l0 cref) m := by
  subst har_p; have hac := hok4.arena_cap_lt; have har_len := hok4.arena_len_arr
  have hal := hok4.arena_len_le; have hwv_len := hok4.watch_vec_len
  have hws_len := hok4.watch_stk_len; have hcv_le := hok4.cur_vars_le; have hwc := hok4.wcap_lt
  have hmv := hok4.max_vars_lt; unfold dimacsBound at hac hmv hwc
  have hwf := hw4.arena.refs_wf cref.toNat hcref4
  have hwf1 := hwf.1; have hwf2 := hwf.2.1; have hwf22 := hwf.2.2.1; have hwf3 := hwf.2.2.2.1
  have hcr4_64 := otfs_bv_idx3_64 cref 1 (by omega) (by decide)
  have hcr4_bd : (cref.setWidth 64 + 3#64 + 1#64).toNat < vs4.arena.length := by
    rw [show (1#64 : BitVec 64) = (1#32 : BitVec 32).setWidth 64 from rfl, hcr4_64, har_len]; omega
  have hld_lt : (vs4.arena[cref.toNat + 4]'(by rw [har_len]; omega) &&&
      2147483647#32).toNat < 2 * h4.cur_vars.toNat := by
    have hld_eq : vs4.arena[cref.toNat + 4]'(by rw [har_len]; omega) =
        vs4.arena[cref.toNat + 4]?.getD 0#32 := by
      rw [List.getElem?_eq_getElem (by rw [har_len]; omega), Option.getD_some]
    have hle : (vs4.arena[cref.toNat + 4]?.getD 0#32 &&& 2147483647#32).toNat ≤
        (vs4.arena[cref.toNat + 4]?.getD 0#32).toNat := by
      rw [BitVec.toNat_and, show (2147483647#32 : BitVec 32).toNat = 2 ^ 31 - 1 from rfl,
        Nat.and_two_pow_sub_one_eq_mod]
      exact Nat.mod_le _ _
    rw [hld_eq]; exact Nat.lt_of_le_of_lt hle hl1_bd
  have hcr4_64' : (cref.setWidth 64 + 3#64 + 1#64).toNat = cref.toNat + 4 := by
    rw [show (1#64 : BitVec 64) = (1#32 : BitVec 32).setWidth 64 from rfl, hcr4_64]
  rw [arrSet_unpack_otfsLarge] at hm; unfold otfsLoop4Ast
  fs
    { refine wp_join_state0 (α := List (BitVec 32)) (fun wstk' m' => wstk'.length = h4.wcap.toNat ∧
        SparseWatchesInv F_cur h4 vs4.arena vs4.watch_vec wstk' ∧
        SparseWatchLargePairs0 h4 { vs4 with watch_stk := wstk' } ∧
        (Eq (h4.At hp) ⋆ ArrSet h4 otfsLargeArrs { vs4 with watch_stk := wstk' } ⋆ R) m') ?_ ?_
      · intro _ wstk' m' ⟨hwsl, hmw', hlp', hm'⟩
        rw [Blocks.get_here]; exact otfs_cnt_step_wp hok4 hw4 hwsl hmw' hlp' hm' hPost
      · intro J_cnt hJ_cnt
        have hm_pack : (Eq (h4.At hp) ⋆ ArrSet h4 otfsLargeArrs vs4 ⋆ R) m := by
          rw [arrSet_unpack_otfsLarge]; exact hm
        by_cases hcr_msb : (cref &&& 2147483648#32) = 0#32
        · have h2l_lt : (l0.setWidth 64 <<< (1 : BitVec 64)).toNat < vs4.watch_vec.length := by
            rw [otfs_bv64_zext_shl1 (by omega), hwv_len]; omega
          have h2l1_lt : (l0.setWidth 64 <<< (1 : BitVec 64) + 1#64).toNat <
              vs4.watch_vec.length := by
            rw [show (1#64 : BitVec 64) = 1 from rfl, otfs_bv64_zext_shl1_add1 (by omega), hwv_len]
            omega
          let off0 := watchOff vs4.watch_vec l0.toNat; let sz0 := watchSize vs4.watch_vec l0.toNat
          have h2l_bd : 2 * l0.toNat < vs4.watch_vec.length := by rw [hwv_len]; omega
          have h2l1_bd : 2 * l0.toNat + 1 < vs4.watch_vec.length := by rw [hwv_len]; omega
          have hoff_eq : vs4.watch_vec[2 * l0.toNat]?.getD 0#32 = vs4.watch_vec[2 * l0.toNat]'h2l_bd
            := by rw [List.getElem?_eq_getElem h2l_bd, Option.getD_some]
          have hsz_eq : vs4.watch_vec[2 * l0.toNat + 1]?.getD 0#32 =
              vs4.watch_vec[2 * l0.toNat + 1]'h2l1_bd := by
            rw [List.getElem?_eq_getElem h2l1_bd, Option.getD_some]
          have hbd_end := hw4.watches.bounds l0.toNat hl0; have hwl_le := hok4.wlen_le
          have hoff64 : (vs4.watch_vec[2 * l0.toNat]'h2l_bd).setWidth 64 = BitVec.ofNat 64 off0 :=
            otfs_zext64_ofNat (by unfold off0 watchOff; rw [hoff_eq])
          have hsz64 : (vs4.watch_vec[2 * l0.toNat + 1]'h2l1_bd).setWidth 64 =
              BitVec.ofNat 64 sz0 := otfs_zext64_ofNat (by unfold sz0 watchSize; rw [hsz_eq])
          have hsz_mod : (vs4.watch_vec[2 * l0.toNat + 1]'h2l1_bd).toNat % 2 ^ 64 = sz0 := by
            rw [Nat.mod_eq_of_lt (Nat.lt_trans (vs4.watch_vec[2 * l0.toNat + 1]'h2l1_bd).isLt
              (by decide))]; unfold sz0 watchSize; rw [hsz_eq]
          fsa
            { refine wp_join_state0 (α := List (BitVec 32)) (fun wstk' m' => wstk'.length =
                h4.wcap.toNat ∧ SparseWatchesInv F_cur h4 vs4.arena vs4.watch_vec wstk' ∧
                SparseWatchLargePairs0 h4 { vs4 with watch_stk := wstk' } ∧
                (Eq (h4.At hp) ⋆ ArrSet h4 otfsLargeArrs { vs4 with watch_stk := wstk' } ⋆ R) m')
                ?_ ?_
              · intro _ wstk' m' h; rw [Blocks.get_here]; exact hJ_cnt wstk' m' h
              · intro J_out hJ_out; by_cases hsz2 : 2 ≤ sz0
                · have hend64 := otfs_bv64_add_nat off0 sz0 (by omega)
                  have hoff2_64 : BitVec.ofNat 64 off0 + (2 : BitVec 64) =
                      BitVec.ofNat 64 (off0 + 2) := otfs_bv64_add_nat off0 2 (by omega)
                  sym => fsteps_nogrp; all_goals ftactic => (first
                    | (exfalso; simp only [hsz_mod, show (2 : BitVec 64).toNat = 2 from rfl] at *
                       omega)
                    | (rw [hoff64, hsz64, hend64, hoff2_64]
                       exact otfs_watch_loop4_wp hok4 hw4 hlp4 hcref4 hl0 hld_lt hslot rfl rfl
                         hsz2 hm_pack fun wstk' m' h1 h2 h3 h4' =>
                           hJ_out wstk' m' ⟨h1, h2, h3, h4'⟩))
                · sym => fsteps_nogrp; all_goals ftactic => (first
                    | (exfalso; simp only [hsz_mod, show (2 : BitVec 64).toNat = 2 from rfl] at *
                       omega)
                    | exact hJ_out vs4.watch_stk m ⟨hws_len, hw4.watches, hlp4, hm_pack⟩) }
        · fsa { exact hJ_cnt vs4.watch_stk m ⟨hws_len, hw4.watches, hlp4, hm_pack⟩ } }

end LeanQbe.T.Examples.Kissat.Proofs.Deduce
