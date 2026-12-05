/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Src.Kitten
public import LeanQbe.T.Examples.Kissat.Spec.Kitten.kitten_flip_literal
public import LeanQbe.T.Examples.Kissat.Spec.Kitten.kitten_add_ticks
public import LeanQbe.T.Logic.CanonicalEnv
public import LeanQbe.T.Examples.Kissat.Proofs.Kitten.K1Mem
import LeanQbe.T.Examples.Kissat.Proofs.Kitten.K1Ptrs
public import LeanQbe.T.Examples.Kissat.Proofs.Kitten.K1Watch
import LeanQbe.T.Logic.C0HeadStep
import LeanQbe.T.Logic.ControlComb
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper

/-!
# FrameCalc Helpers for `kitten_flip_literal` (`Proofs.Kitten.K1FlipHelpers`)

Contains `K1FlipMem`, postcondition framing (`k1_flip_post`), break block (`k1_flip_break`),
replacement scan (`k1_flip_scan`), and non-binary watch relocation (`k1_flip_reloc`)
(`0` `Proof.*` imports, `0` `public section`, `set_option framecalc.check true`).
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.Kissat.Proofs.Kitten

open Std.ExtHashMap
open scoped LeanQbe.T.FC
open LeanQbe.T LeanQbe.T.C0HeadStep
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Src.Kitten
open LeanQbe.T.Examples.Kissat.Spec.Kitten

/-! ## 1. `K1FlipMem` View & Pure Helpers -/

@[expose] public def kittenFlipRest (E : KittenSub) (kPtr : BitVec 64) (ks : KittenState) :
    Mem 64 → Prop :=
  array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oRsn)) ks.rsn ⋆
  array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oQPrev)) ks.qprev ⋆
  array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oQNext)) ks.qnext ⋆
  array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oQStamp)) ks.qstampArr ⋆
  array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oTrl)) ks.trl ⋆
  array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oFlags)) ks.flags ⋆
  array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oAna)) ks.ana ⋆
  array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oKl)) ks.kl ⋆
  array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oAssump)) ks.assump ⋆
  array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oUnits)) ks.units

@[expose, reducible] public def K1FlipMem (E : KittenSub) (kPtr : BitVec 64)
    (ks : KittenState) (R : Mem 64 → Prop) : Mem 64 → Prop :=
  array (t := i32) kPtr (kittenHdrWords ks) ⋆
    (array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oLvl)) ks.lvlArr ⋆
      (array (t := i8) (kPtr + BitVec.ofNat 64 (4 * E.oVals)) ks.vals ⋆
        (array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oWHead)) ks.whead ⋆
          (array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oWLink))
            (kittenInterleave ks.wnext ks.wblit) ⋆
            (array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oClOff)) ks.clOff ⋆
              (array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oClSz)) ks.clSz ⋆
                (array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oWTail)) ks.wtail ⋆
                  (array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oArena)) ks.arena ⋆
                    (kittenFlipRest E kPtr ks ⋆ R)))))))))

public theorem k1f_pull1 {A0 A1 R : Mem 64 → Prop} :
    (A0 ⋆ (A1 ⋆ R)) = (A1 ⋆ (A0 ⋆ R)) := by
  rw [← sep_assoc, sep_comm A0 A1, sep_assoc]

public theorem k1f_pull2 {A0 A1 A2 R : Mem 64 → Prop} :
    (A0 ⋆ (A1 ⋆ (A2 ⋆ R))) = (A2 ⋆ (A0 ⋆ (A1 ⋆ R))) := by
  rw [k1f_pull1 (A0 := A1), k1f_pull1]

public theorem k1f_pull3 {A0 A1 A2 A3 R : Mem 64 → Prop} :
    (A0 ⋆ (A1 ⋆ (A2 ⋆ (A3 ⋆ R)))) = (A3 ⋆ (A0 ⋆ (A1 ⋆ (A2 ⋆ R)))) := by
  rw [k1f_pull2 (A0 := A1), k1f_pull1]

public theorem k1f_pull4 {A0 A1 A2 A3 A4 R : Mem 64 → Prop} :
    (A0 ⋆ (A1 ⋆ (A2 ⋆ (A3 ⋆ (A4 ⋆ R))))) = (A4 ⋆ (A0 ⋆ (A1 ⋆ (A2 ⋆ (A3 ⋆ R))))) := by
  rw [k1f_pull2 (A0 := A2), k1f_pull2]

private theorem k1f_pull7 {A0 A1 A2 A3 A4 A5 A6 A7 R : Mem 64 → Prop} :
    (A0 ⋆ (A1 ⋆ (A2 ⋆ (A3 ⋆ (A4 ⋆ (A5 ⋆ (A6 ⋆ (A7 ⋆ R)))))))) =
      (A7 ⋆ (A0 ⋆ (A1 ⋆ (A2 ⋆ (A3 ⋆ (A4 ⋆ (A5 ⋆ (A6 ⋆ R)))))))) := by
  rw [k1f_pull4 (A0 := A3), k1f_pull2 (A0 := A1), k1f_pull1]

private theorem k1f_pull8 {A0 A1 A2 A3 A4 A5 A6 A7 A8 R : Mem 64 → Prop} :
    (A0 ⋆ (A1 ⋆ (A2 ⋆ (A3 ⋆ (A4 ⋆ (A5 ⋆ (A6 ⋆ (A7 ⋆ (A8 ⋆ R))))))))) =
      (A8 ⋆ (A0 ⋆ (A1 ⋆ (A2 ⋆ (A3 ⋆ (A4 ⋆ (A5 ⋆ (A6 ⋆ (A7 ⋆ R))))))))) := by
  rw [k1f_pull7 (A0 := A1), k1f_pull1]

private theorem k1f_pull9 {A0 A1 A2 A3 A4 A5 A6 A7 A8 A9 R : Mem 64 → Prop} :
    (A0 ⋆ (A1 ⋆ (A2 ⋆ (A3 ⋆ (A4 ⋆ (A5 ⋆ (A6 ⋆ (A7 ⋆ (A8 ⋆ (A9 ⋆ R)))))))))) =
      (A9 ⋆ (A0 ⋆ (A1 ⋆ (A2 ⋆ (A3 ⋆ (A4 ⋆ (A5 ⋆ (A6 ⋆ (A7 ⋆ (A8 ⋆ R)))))))))) := by
  rw [k1f_pull4 (A0 := A5), k1f_pull4 (A0 := A1), k1f_pull1]

private theorem k1f_pull10 {A0 A1 A2 A3 A4 A5 A6 A7 A8 A9 A10 R : Mem 64 → Prop} :
    (A0 ⋆ (A1 ⋆ (A2 ⋆ (A3 ⋆ (A4 ⋆ (A5 ⋆ (A6 ⋆ (A7 ⋆ (A8 ⋆ (A9 ⋆ (A10 ⋆ R))))))))))) =
      (A10 ⋆ (A0 ⋆ (A1 ⋆ (A2 ⋆ (A3 ⋆ (A4 ⋆ (A5 ⋆ (A6 ⋆ (A7 ⋆ (A8 ⋆ (A9 ⋆ R))))))))))) := by
  rw [k1f_pull9 (A0 := A1), k1f_pull1]

private theorem k1f_pull5 {A0 A1 A2 A3 A4 A5 R : Mem 64 → Prop} :
    (A0 ⋆ (A1 ⋆ (A2 ⋆ (A3 ⋆ (A4 ⋆ (A5 ⋆ R)))))) =
      (A5 ⋆ (A0 ⋆ (A1 ⋆ (A2 ⋆ (A3 ⋆ (A4 ⋆ R)))))) := by
  rw [k1f_pull4 (A0 := A1), k1f_pull1]

private theorem k1f_pull_wh_wl_wt {A0 A1 A2 A3 A4 A5 A6 A7 R : Mem 64 → Prop} :
    (A0 ⋆ (A1 ⋆ (A2 ⋆ (A3 ⋆ (A4 ⋆ (A5 ⋆ (A6 ⋆ (A7 ⋆ R)))))))) =
      (A3 ⋆ (A4 ⋆ (A7 ⋆ (A0 ⋆ (A1 ⋆ (A2 ⋆ (A5 ⋆ (A6 ⋆ R)))))))) := by
  rw [k1f_pull7, k1f_pull5 (A0 := A7), k1f_pull5 (A0 := A4)]

public theorem kittenMem_eq_flip_fr (E : KittenSub) (kPtr : BitVec 64) (ks : KittenState)
    (R : Mem 64 → Prop) :
    (kittenMem E kPtr ks ⋆ R) = K1FlipMem E kPtr ks R := by
  unfold kittenMem K1FlipMem kittenFlipRest; simp only [sep_assoc]
  congr 1; congr 1
  rw [k1f_pull9]
  congr 1; rw [k1f_pull9]
  congr 1; rw [k1f_pull9]
  congr 1; rw [k1f_pull9]
  congr 1; rw [k1f_pull9]
  congr 1; rw [k1f_pull9]
  congr 1; rw [k1f_pull10]

public theorem k1_flip_post_sep_in (E A K R : Mem 64 → Prop) :
    ((E ⋆ (A ⋆ K)) ⋆ R) = (K ⋆ (A ⋆ (E ⋆ R))) := by
  rw [sep_assoc E (A ⋆ K) R, sep_assoc A K R, k1f_pull1, sep_comm E (K ⋆ R),
    sep_assoc K R E, sep_comm R E, ← sep_assoc A K, sep_comm A K, sep_assoc K]

public theorem k1_flip_post_sep_out (E A K R : Mem 64 → Prop) :
    (K ⋆ (A ⋆ (E ⋆ R))) = ((E ⋆ (A ⋆ K)) ⋆ R) :=
  (k1_flip_post_sep_in E A K R).symm

public theorem k1_flip_post {P : (Nat → Bool) → Prop} {h : FullHdr} {hp : BitVec 64}
    {scr : List (BitVec 32)} {R : Mem 64 → Prop} {Q : Post [.bool]}
    (hscr_ge : kittenMinScr ≤ h.scratch_cap.toNat) (hscr_lt : h.scratch_cap.toNat < dimacsBound)
    (hscr_len : scr.length = h.scratch_cap.toNat)
    (hQ : ∀ (ok : Bool) (scr' : List (BitVec 32)) (m' : Mem 64),
      KittenFlipLiteralPost P h scr scr' →
      (Eq (h.At hp) ⋆ array (t := i32) h.scratch_buf scr' ⋆ R) m' → Q (ok, ()) m') :
    let L := kittenLayoutOfCap h.scratch_cap.toNat
    let ks := kittenStateOfScratch L scr
    let E := kittenSubOf L ks.max_v.toNat
    ∀ (ok : Bool) (ks' : KittenState) (m' : Mem 64),
      KittenInv L P ks' → ks'.max_v = E.mv32 → ks'.nv = ks.nv →
      kittenTailEq L ks ks' → ks'.nassump = ks.nassump → ks'.assump = ks.assump →
      ks'.neq = ks.neq →
      (K1FlipMem E (L.kPtr h.scratch_buf) ks'
        (array (t := i32) h.scratch_buf (scr.take L.k6Base) ⋆ (Eq (h.At hp) ⋆ R))) m' →
      Q (ok, ()) m' := by
  intro L ks E ok ks' m' hinv' hmv' hnv' htail' hna' hass' hneq' hm'
  have hL : L.Valid := kittenLayoutOfCap_valid hscr_ge hscr_lt
  have hE : E.Valid := kittenSubOf_valid hL ks.max_v.toNat
  have hinvE : KittenInv E.cap P ks' := by rwa [kittenSubOf_cap]
  have hsh' : ks'.ShapesOk E := kittenInv_shapes_at hE hinvE hmv'
  have hmK : (kittenMem E (L.kPtr h.scratch_buf) ks' ⋆
      (array (t := i32) h.scratch_buf (scr.take L.k6Base) ⋆ (Eq (h.At hp) ⋆ R))) m' := by
    rwa [kittenMem_eq_flip_fr]
  have hL_scr : L.scrLen = h.scratch_cap.toNat := kittenLayoutOfCap_scrLen hscr_ge
  have hkb_le : L.k6Base ≤ scr.length := by
    rw [hscr_len, ← hL_scr]; unfold KittenLayout.scrLen; omega
  have htk_len : (scr.take L.k6Base).length = L.k6Base := List.length_take_of_le hkb_le
  let scr' := scr.take L.k6Base ++ kittenToSlab ks'
  have hscr'_len : scr'.length = h.scratch_cap.toNat := by
    dsimp only [scr']
    rw [List.length_append, htk_len, kittenToSlab_length hE hsh', kittenSubOf_cap]
    unfold KittenLayout.scrLen at hL_scr; unfold KittenLayout.slabLen; omega
  have hpre : ∀ i < L.k6Base, scr'[i]? = scr[i]? := fun i hi => by
    rw [List.getElem?_append_left (by rw [htk_len]; exact hi), List.getElem?_take_of_lt hi]
  have hof : kittenStateOfScratch L scr' = ks' := by
    unfold kittenStateOfScratch scr'
    have hdrop_eq : (scr.take L.k6Base ++ kittenToSlab ks').drop L.k6Base = kittenToSlab ks' := by
      rw [List.drop_append_of_le_length (by rw [htk_len]; exact Nat.le_refl _)]
      simp
    rw [hdrop_eq, ← kittenSubOf_cap L ks.max_v.toNat]
    exact kittenOfSlab_toSlab hE hsh' hmv'
  have hm_arr : (Eq (h.At hp) ⋆ array (t := i32) h.scratch_buf scr' ⋆ R) m' := by
    rw [k1_flip_post_sep_out] at hmK
    have hEcap : E.cap = L := kittenSubOf_cap L ks.max_v.toNat
    rw [← kitten_append_eq_array_scratch hE (by rw [hEcap]; exact htk_len) hsh', hEcap]
    exact hmK
  exact hQ ok scr' m'
    ⟨hscr'_len, hpre, by rwa [hof], by rw [hof]; exact hnv', by rw [hof]; exact htail',
      by rw [hof]; exact hna',
      by unfold kittenAssumpLits; rw [hof, hna', hass'], by rw [hof]; exact hneq'⟩
    hm_arr

public theorem k1_flip_kPtr_eq (L : KittenLayout) (hL : L.Valid) (pScr : BitVec 64) :
    pScr + BitVec.setWidth 64 (1280#32 + (L.mv32 <<< (1 : BitVec 32))) * 4 = L.kPtr pScr := by
  have := kittenLayout_mv32_toNat hL
  have := hL.2.1; have := kittenLayout_scr_lt hL
  unfold KittenLayout.kPtr
  unfold dimacsBound KittenLayout.scrLen KittenLayout.k6Base KittenLayout.k6Fixed at *
  grind

public theorem k1_flip_kPtr_eq_c0 (L : KittenLayout) (hL : L.Valid) (pScr : BitVec 64) :
    pScr + BitVec.setWidth 64 ((1280 : BitVec 32) + (L.mv32 <<< OfNat.ofNat 1)) * 4 =
      L.kPtr pScr :=
  k1_flip_kPtr_eq L hL pScr

private theorem k1_flip_ticks_inv {L : KittenLayout} {P : (Nat → Bool) → Prop}
    {ks : KittenState} (hinv : KittenInv L P ks) (tk : BitVec 32) :
    KittenInv L P { ks with ticks := tk } :=
  ⟨hinv.heff, { hinv.shapes with }, kittenClausesOk_cast hinv.clauses,
    hinv.watches, kittenBaseAssignOk_cast hinv.assign, hinv.reasons⟩

public theorem k1_flip_u8_of_sw32 {b : BitVec 8} {n : Nat}
    (hn : n < 256) (h : BitVec.setWidth 32 b = BitVec.ofNat 32 n) :
    b = BitVec.ofNat 8 n := by grind

public theorem k1_flip_vals_some {E : KittenSub} {ks : KittenState} (hsh : ks.ShapesOk E)
    {l : Nat} {v : BitVec 8} (hl : l < 2 * E.effV) (hv : ks.vals[l]?.getD 0#8 = v) :
    ks.vals[l]? = some v :=
  k1_vals_some hsh hl hv

private theorem k1_flip_mem_set_ticks {E : KittenSub} {kPtr : BitVec 64} {ks : KittenState}
    {R : Mem 64 → Prop} {m : Mem 64} (tk : BitVec 32)
    (hm : (kittenMem E kPtr { ks with ticks := tk } ⋆ R) m) :
    K1FlipMem E kPtr { ks with ticks := tk } R m := by
  rwa [← kittenMem_eq_flip_fr]

/-! ## 2. Break Block Helper (`kitten_add_ticks` + Finish Flip) -/

public theorem k1_flip_break {Γ : Env} {Q : Post [.bool]} {X : XPost}
    {E : KittenSub} {P : (Nat → Bool) → Prop} {kPtr : BitVec 64} {ks ksB : KittenState}
    {lit : BitVec 32} {delta : BitVec 64} {ok : Bool} {Rfr : Mem 64 → Prop} {m : Mem 64}
    (hAddTicks : Γ.Has "kitten_add_ticks" kittenAddTicksSpec)
    (hE : E.Valid) (hinvB : KittenInv E.cap P ksB)
    (b_mv : ksB.max_v = E.mv32) (b_nv : ksB.nv = ks.nv)
    (b_tl : kittenTailEq E.cap ks ksB) (b_na : ksB.nassump = ks.nassump)
    (b_as : ksB.assump = ks.assump) (b_nq : ksB.neq = ks.neq)
    (hlit : lit.toNat < 2 * ks.nv.toNat)
    (hval1 : ksB.vals[lit.toNat]? = some 1#8)
    (hlvl_nz : ksB.lvlArr[(lit >>> (1 : Nat)).toNat]?.getD 0#32 ≠ 0#32)
    (hm : (K1FlipMem E kPtr ksB Rfr) m)
    (hfinish : ∀ (ok' : Bool) (ks' : KittenState) (m' : Mem 64),
      KittenInv E.cap P ks' → ks'.max_v = E.mv32 → ks'.nv = ks.nv →
      kittenTailEq E.cap ks ks' → ks'.nassump = ks.nassump → ks'.assump = ks.assump →
      ks'.neq = ks.neq → (K1FlipMem E kPtr ks' Rfr) m' → Q (ok', ()) m') :
    wp Γ Q X
      (Expr.call (V := Val) (as := [i64, i64]) (bs := []) "kitten_add_ticks"
        (Arg.var kPtr, Arg.var delta, ()) fun _ =>
        Expr.jnz (Arg.var ok)
          (Expr.let_ { sig := [i32], code := OpCode.zext 32 64, args := (Arg.var lit, ()) }
            fun p_73 =>
            Expr.let_
              { sig := [i64, i64], code := OpCode.add i64,
                args := (Arg.var (kPtr + BitVec.ofNat 64 (4 * E.oVals)), Arg.var p_73.fst, ()) }
              fun p_74 =>
            Expr.let_ { sig := [i32], code := OpCode.trunc 32 8, args := (Arg.imm 2, ()) }
              fun p_75 =>
            Expr.store (Arg.var p_75.fst) (Arg.var p_74.fst)
              (Expr.let_
                { sig := [i32, i32], code := OpCode.xor i32, args := (Arg.var lit, Arg.imm 1, ()) }
                fun p =>
                Expr.let_ { sig := [i32], code := OpCode.zext 32 64, args := (Arg.var p.fst, ()) }
                  fun p =>
                  Expr.let_
                    { sig := [i64, i64], code := OpCode.add i64,
                      args := (Arg.var (kPtr + BitVec.ofNat 64 (4 * E.oVals)),
                        Arg.var p.fst, ()) } fun p =>
                  Expr.let_ { sig := [i32], code := OpCode.trunc 32 8, args := (Arg.imm 1, ()) }
                    fun p_76 =>
                  Expr.store (Arg.var p_76.fst) (Arg.var p.fst)
                    (Expr.ret (Arg.imm true, ()))))
          (Expr.ret (Arg.imm false, ())))
      m := by
  have hev := kittenSub_effV_bounds hE
  have hshB := kittenInv_shapes_at hE hinvB b_mv
  have hnvB : ks.nv.toNat ≤ E.effV := b_nv ▸ (kittenInv_clauses_at hE hinvB b_mv).nv_le
  have hlit_mv2 : lit.toNat < 2 * E.effV := by omega
  obtain ⟨hn_eq, _⟩ := k1_bv32_xor1_lt (b_nv ▸ hlit)
  have hnl_mv2 : (lit ^^^ 1#32).toNat < 2 * E.effV := by
    rw [hn_eq, show litNeg lit.toNat = lit.toNat ^^^ 1 from rfl]
    rcases k1_nat_xor1_cases lit.toNat with ⟨_, _⟩ | ⟨_, _⟩ <;> omega
  sym =>
    fsteps_nogrp
    ftactic =>
      c0_hcall hAddTicks
      refine ⟨E, ksB, Rfr, hE, hshB,
        Eq.mp (congrFun (kittenMem_eq_flip_fr E kPtr ksB Rfr).symm m) hm,
        fun tk' m2 hm2 => ?_⟩
      let ksT : KittenState := { ksB with ticks := tk' }
      have hmAT : K1FlipMem E kPtr ksT Rfr m2 := k1_flip_mem_set_ticks tk' hm2
      have hinvT := k1_flip_ticks_inv hinvB tk'
      have b_mvT : ksT.max_v = E.mv32 := b_mv
      have b_nvT : ksT.nv = ks.nv := b_nv
      have htlT := kittenTailEq_trans b_tl (kittenTailEq_of_ticks ksB tk')
      have hlit_len : lit.toNat < ksT.vals.length := by
        dsimp only [ksT]; rw [hshB.vals_len]; exact hlit_mv2
      have hnl_len : (lit ^^^ 1#32).toNat < (ksT.vals.set lit.toNat 2#8).length := by
        dsimp only [ksT]; rw [List.length_set, hshB.vals_len]; exact hnl_mv2
      sym =>
        fsteps_nogrp
        · ftactic =>
            have hlit_ltT : lit.toNat < 2 * ksT.nv.toNat := by
              dsimp only [ksT]; rw [b_nv]; exact hlit
            have hvalT : ksT.vals[lit.toNat]? = some 1#8 := hval1
            have hlvlT : ksT.lvlArr[(lit >>> (1 : Nat)).toNat]?.getD 0#32 ≠ 0#32 := hlvl_nz
            have hfin := k1FlipFinish_preserves hinvT hE.1 hlit_ltT hvalT hlvlT
            have htlF := kittenTailEq_trans htlT (kittenTailEq_of_flipFinish lit hlit_ltT)
            let ksF : KittenState :=
              { ksT with vals := (ksT.vals.set lit.toNat 2#8).set (lit ^^^ 1#32).toNat 1#8 }
            rename_i _ p1 p1_h _ _ _ p2 p2_h _ hmFin
            rw [p2_h, p1_h] at hmFin
            exact hfinish true ksF _ hfin b_mvT b_nvT htlF b_na b_as b_nq hmFin
        · ftactic =>
            exact hfinish false ksT m2 hinvT b_mvT b_nvT htlT b_na b_as b_nq hmAT

/-! ## 3. Inner Replacement Scan Loop Helper (`k1_flip_scan`) -/

@[expose, reducible] public def k1FlipScanExpr {ts : List Ty} (B2 : Cont [i32, i32, i32])
    (E : KittenSub) (kPtr : BitVec 64) (lit off sz : BitVec 32) :
    Expr Val Cont ts :=
  Expr.group (sig := [[i32]])
    (fun Js_4 => Blocks.cons (fun p_98 =>
      Expr.let_
        { sig := [i32, i32], code := OpCode.cmp CmpOp.ult i32 Ty.bool rfl,
          args := (Arg.var p_98.fst, Arg.var sz, ()) } fun p_99 =>
      Expr.jnz (Arg.var p_99.fst)
        (Expr.let_
          { sig := [i32, i32], code := OpCode.add i32,
            args := (Arg.var off, Arg.var p_98.fst, ()) } fun p_100 =>
          Expr.let_ { sig := [i32], code := OpCode.zext 32 64, args := (Arg.var p_100.fst, ()) }
            fun p_101 =>
          Expr.let_
            { sig := [i64, i64], code := OpCode.mul i64,
              args := (Arg.var p_101.fst, Arg.imm 4, ()) }
            fun p_102 =>
          Expr.let_
            { sig := [i64, i64], code := OpCode.add i64,
              args := (Arg.var (kPtr + BitVec.ofNat 64 (4 * E.oArena)),
                Arg.var p_102.fst, ()) } fun p_103 =>
          Expr.load i32 (Arg.var p_103.fst) fun ld =>
          Expr.group (sig := [[]])
            (fun _Js => Blocks.cons (fun _p =>
              Expr.let_
                { sig := [i32, i32], code := OpCode.add i32,
                  args := (Arg.var p_98.fst, Arg.imm 1, ()) } fun p =>
              Expr.jump Js_4.fst (Arg.var p.fst, ())) Blocks.nil)
            fun Js_5 =>
            Expr.let_
              { sig := [i32, i32], code := OpCode.cmp CmpOp.ne i32 Ty.bool rfl,
                args := (Arg.var ld, Arg.var lit, ()) } fun p =>
            Expr.jnz (Arg.var p.fst)
              (Expr.let_ { sig := [i32], code := OpCode.zext 32 64, args := (Arg.var ld, ()) }
                fun p =>
                Expr.let_
                  { sig := [i64, i64], code := OpCode.add i64,
                    args := (Arg.var (kPtr + BitVec.ofNat 64 (4 * E.oVals)),
                      Arg.var p.fst, ()) } fun p =>
                Expr.load i8 (Arg.var p.fst) fun ld_10 =>
                Expr.let_ { sig := [i32], code := OpCode.trunc 32 8, args := (Arg.imm 1, ()) }
                  fun p =>
                Expr.let_ { sig := [i8], code := OpCode.zext 8 32, args := (Arg.var ld_10, ()) }
                  fun p_104 =>
                Expr.let_ { sig := [i8], code := OpCode.zext 8 32, args := (Arg.var p.fst, ()) }
                  fun p =>
                Expr.let_
                  { sig := [i32, i32], code := OpCode.cmp CmpOp.eq i32 Ty.bool rfl,
                    args := (Arg.var p_104.fst, Arg.var p.fst, ()) } fun p =>
                Expr.jnz (Arg.var p.fst)
                  (Expr.jump B2 (Arg.var p_98.fst, Arg.var p_98.fst, Arg.var ld, ()))
                  (Expr.jump Js_5.fst ()))
              (Expr.jump Js_5.fst ()))
        (Expr.jump B2 (Arg.var p_98.fst, Arg.imm 4294967295, Arg.imm 0, ()))) Blocks.nil)
    fun Js => Expr.jump Js.fst (Arg.imm 2, ())

@[expose, reducible] public def k1FlipTailWalkExpr
    (B : Cont [i32, i32, i64, i64, Ty.bool]) (E : KittenSub) (kPtr : BitVec 64)
    (w prev nxt : BitVec 32) (visits ticks : BitVec 64) : Expr Val Cont [.bool] :=
  Expr.group (sig := [[i64, i32]])
    (fun Js_3 => Blocks.cons (fun p =>
      Expr.let_
        { sig := [i32, i32], code := OpCode.cmp CmpOp.ne i32 Ty.bool rfl,
          args := (Arg.var p.snd.fst, Arg.imm 4294967295, ()) } fun p_91 =>
      Expr.jnz (Arg.var p_91.fst)
        (Expr.let_
           { sig := [i64, i64], code := OpCode.add i64,
             args := (Arg.var p.fst, Arg.imm 1, ()) } fun p_92 =>
        Expr.let_
          { sig := [i32, i32], code := OpCode.shl i32,
            args := (Arg.var p.snd.fst, Arg.imm 1, ()) } fun p =>
        Expr.let_ { sig := [i32], code := OpCode.zext 32 64, args := (Arg.var p.fst, ()) }
          fun p =>
        Expr.let_
          { sig := [i64, i64], code := OpCode.mul i64,
            args := (Arg.var p.fst, Arg.imm 4, ()) } fun p =>
        Expr.let_
          { sig := [i64, i64], code := OpCode.add i64,
            args := (Arg.var (kPtr + BitVec.ofNat 64 (4 * E.oWLink)), Arg.var p.fst, ()) }
          fun p =>
        Expr.load i32 (Arg.var p.fst) fun ld =>
        Expr.jump Js_3.fst (Arg.var p_92.fst, Arg.var ld, ()))
        (Expr.jump B (Arg.var w, Arg.var prev, Arg.var p.fst, Arg.var ticks,
          Arg.imm false, ()))) Blocks.nil)
    fun Js => Expr.jump Js.fst (Arg.var visits, Arg.var nxt, ())

public theorem k1_flip_tail_walk {Γ : Env} {Q : Post [.bool]} {X : XPost}
    {E : KittenSub} {kPtr : BitVec 64} {ksW : KittenState}
    {w prev nxt : BitVec 32} {visits ticks : BitVec 64} {todo' : List Nat}
    {Rfr : Mem 64 → Prop} {m : Mem 64}
    (B : Cont [i32, i32, i64, i64, Ty.bool])
    (hE : E.Valid) (hshW : ksW.ShapesOk E)
    (htail : KittenWChain ksW.wnext nxt todo')
    (hm : K1FlipMem E kPtr ksW Rfr m)
    (hB : ∀ vis' : BitVec 64, B (w, prev, vis', ticks, false, ()) m) :
    wp Γ Q X (k1FlipTailWalkExpr B E kPtr w prev nxt visits ticks) m := by
  have hmc := kittenSub_maxCl_bounds hE
  have hwl_eq : ksW.wnext.length = ksW.wblit.length := hshW.wnext_len.trans hshW.wblit_len.symm
  dsimp only [k1FlipTailWalkExpr]
  refine wp_while_state (ts := [i64, i32]) (α := BitVec 64 × BitVec 32 × List Nat)
    (fun s => (s.1, s.2.1, ())) (fun s => s.2.2.length)
    (fun s m' => m' = m ∧ KittenWChain ksW.wnext s.2.1 s.2.2) ?_ ?_
  · intro L hL
    exact wp_jump_state (proj := fun s : BitVec 64 × BitVec 32 × List Nat => (s.1, s.2.1, ()))
      (visits, nxt, todo') rfl (hL _ m ⟨rfl, htail⟩)
  · rintro L ⟨vis, rw0, rem⟩ m1 ⟨rfl, hwc⟩ ih
    rw [Blocks.get_here]; dsimp only at hwc ⊢
    sym =>
      fstep; fstep
      · ftactic =>
          have hrw_ne : rw0 ≠ 0xFFFFFFFF#32 := by assumption
          obtain ⟨u, rem', hu_len, rfl, rfl, hwc'⟩ := k1_wchain_getElem_of_eq hwc hrw_ne
          have hshl : (BitVec.ofNat 32 u <<< (1 : Nat)).toNat = 2 * u := by
            rw [hshW.wnext_len] at hu_len; grind
          have hwl_lt : (BitVec.ofNat 32 u <<< (1 : Nat)).toNat <
              (kittenInterleave ksW.wnext ksW.wblit).length := by
            rw [kittenInterleave_length hwl_eq, hshl]; omega
          rw [k1f_pull4] at hm
          sym =>
            fsteps_nogrp
            ftactic =>
              have hld : (kittenInterleave ksW.wnext ksW.wblit)[
                  (BitVec.ofNat 32 u <<< (1 : Nat)).toNat]'hwl_lt =
                  ksW.wnext[u]'hu_len := by
                simp only [hshl]; exact kittenInterleave_getElem_even hwl_eq hu_len
              change L (vis + 1#64, (kittenInterleave ksW.wnext ksW.wblit)[
                (BitVec.ofNat 32 u <<< (1 : Nat)).toNat]'hwl_lt, ()) m1
              rw [hld]
              exact ih (vis + 1#64, ksW.wnext[u]'hu_len, rem') m1 (by simp) ⟨rfl, hwc'⟩
      · ftactic => exact hB vis

private theorem k1f_flatten_nodup_disj {α : Type} :
    ∀ {xs : List (List α)}, xs.flatten.Nodup →
      ∀ i j (hi : i < xs.length) (hj : j < xs.length), i ≠ j →
        ∀ a ∈ xs[i]'hi, a ∉ xs[j]'hj
  | [], _, _, _, hi, _, _, _, _ => absurd hi (Nat.not_lt_zero _)
  | c :: cs, hnd, i, j, hi, hj, hne, a, ha => by
    rw [List.flatten_cons, List.nodup_append] at hnd
    cases i with
    | zero =>
      cases j with
      | zero => exact absurd rfl hne
      | succ j' =>
        intro haj
        exact hnd.2.2 a ha a (List.mem_flatten.mpr ⟨cs[j']'(Nat.lt_of_succ_lt_succ hj),
          List.getElem_mem _, haj⟩) rfl
    | succ i' =>
      cases j with
      | zero =>
        intro haj
        exact hnd.2.2 a haj a (List.mem_flatten.mpr ⟨cs[i']'(Nat.lt_of_succ_lt_succ hi),
          List.getElem_mem _, ha⟩) rfl
      | succ j' =>
        exact k1f_flatten_nodup_disj hnd.2.1 i' j' (Nat.lt_of_succ_lt_succ hi)
          (Nat.lt_of_succ_lt_succ hj) (fun h => hne (congrArg Nat.succ h)) a ha

private theorem k1_flip_wtail_ne_of_cursor {E : KittenSub} {ksW : KittenState}
    {lit w prev repl : BitVec 32} {chains : List (List Nat)} {wslot : Nat → Nat}
    {done todo' : List Nat}
    (hE : E.Valid) (hshW : ksW.ShapesOk E)
    (hwc : K1WChainCursor ksW lit.toNat chains wslot done (w.toNat :: todo') prev w)
    (hlit_lt : lit.toNat < 2 * ksW.nv.toNat) (hrepl_lt : repl.toNat < 2 * ksW.nv.toNat)
    (hrepl_ne : repl.toNat ≠ lit.toNat)
    (htl_ne : ksW.wtail[repl.toNat]?.getD 0xFFFFFFFF#32 ≠ 0xFFFFFFFF#32) :
    let tl := ksW.wtail[repl.toNat]?.getD 0xFFFFFFFF#32
    tl.toNat < ksW.wnext.length ∧ tl.toNat ≠ w.toNat := by
  intro tl
  have hmc := kittenSub_maxCl_bounds hE
  have hlast := (hwc.chains_wc repl.toNat hrepl_lt).2
  cases hgl : (chains[repl.toNat]?.getD []).getLast? with
  | none => rw [hgl] at hlast; exact absurd hlast htl_ne
  | some u =>
    have hu_mem : u ∈ chains[repl.toNat]?.getD [] := List.mem_of_getLast? hgl
    have hu_lt : u < ksW.wnext.length :=
      k1_wchain_lt_length (hwc.chains_wc repl.toNat hrepl_lt).1 u hu_mem
    have hwn_32 : ksW.wnext.length < 2 ^ 32 := by rw [hshW.wnext_len]; omega
    have htl_eq : tl = BitVec.ofNat 32 u := by dsimp only [tl]; rw [hlast, hgl]
    have htl_to : tl.toNat = u := by
      rw [htl_eq, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.lt_trans hu_lt hwn_32)]
    refine ⟨htl_to ▸ hu_lt, ?_⟩
    rw [htl_to]
    have hl_ch : lit.toNat < chains.length := by rw [hwc.len_eq]; exact hlit_lt
    have hr_ch : repl.toNat < chains.length := by rw [hwc.len_eq]; exact hrepl_lt
    have hu_in_r : u ∈ chains[repl.toNat]'hr_ch := by
      simpa [List.getElem?_eq_getElem hr_ch] using hu_mem
    have hw_in_l : w.toNat ∈ chains[lit.toNat]'hl_ch := by
      have hc := hwc.chain_l
      rw [List.getElem?_eq_getElem hl_ch, Option.getD_some] at hc
      rw [hc]; exact List.mem_append_right _ List.mem_cons_self
    exact fun h => k1f_flatten_nodup_disj hwc.nodup repl.toNat lit.toNat hr_ch hl_ch hrepl_ne
      u hu_in_r (h ▸ hw_in_l)

private theorem k1_flip_scan {Γ : Env} {Q : Post [.bool]} {X : XPost}
    {E : KittenSub} {P : (Nat → Bool) → Prop} {kPtr : BitVec 64} {ksW : KittenState}
    {lit w off sz : BitVec 32} {Rfr : Mem 64 → Prop} {m : Mem 64}
    (B2 : Cont [i32, i32, i32])
    (hE : E.Valid) (hinvW : KittenInv E.cap P ksW) (w_mv : ksW.max_v = E.mv32)
    (hw0_nc : w.toNat / 2 < ksW.nc.toNat)
    (hoff : off = ksW.clOff[w.toNat / 2]?.getD 0#32)
    (hsz : sz = (ksW.clSz[w.toNat / 2]?.getD 0#32) &&& 0x3FFF#32)
    (hsz_ge : 2 ≤ kittenClauseSize ksW (w.toNat / 2))
    (har_ok : ∀ idx < kittenClauseSize ksW (w.toNat / 2),
      kittenClauseOff ksW (w.toNat / 2) + idx < E.acap ∧
      (ksW.arena[kittenClauseOff ksW (w.toNat / 2) + idx]?.getD 0#32).toNat < 2 * ksW.nv.toNat)
    (hm : K1FlipMem E kPtr ksW Rfr m)
    (hB2 : ∀ b m', (m' = m ∧ (b.2.1 = 0xFFFFFFFF#32 ∨
      (2 ≤ b.2.1.toNat ∧ b.2.1.toNat < kittenClauseSize ksW (w.toNat / 2) ∧
        b.2.2.1 = ksW.arena[(ksW.clOff[w.toNat / 2]?.getD 0#32).toNat + b.2.1.toNat]?.getD 0#32 ∧
        b.2.2.1 ≠ lit ∧ ksW.vals[b.2.2.1.toNat]? = some 1#8))) → B2 b m') :
    wp Γ Q X (k1FlipScanExpr B2 E kPtr lit off sz) m := by
  have hev := kittenSub_effV_bounds hE; have hmc_b := kittenSub_maxCl_bounds hE
  have hac_b := kittenSub_acap_bounds hE
  have hshW := kittenInv_shapes_at hE hinvW w_mv
  have hclW := kittenInv_clauses_at hE hinvW w_mv
  have hnvW := hclW.nv_le; have hncW := hclW.nc_le
  dsimp only [k1FlipScanExpr]
  subst hoff hsz
  let sz := (ksW.clSz[w.toNat / 2]?.getD 0#32) &&& 0x3FFF#32
  let off := ksW.clOff[w.toNat / 2]?.getD 0#32
  have hsz_eq : sz.toNat = kittenClauseSize ksW (w.toNat / 2) := rfl
  refine wp_while_state (ts := [i32]) (α := BitVec 32)
    (fun r => (r, ())) (fun r => sz.toNat - r.toNat)
    (fun r mb => mb = m ∧ r.toNat ≤ sz.toNat ∧ 2 ≤ r.toNat) ?_ ?_
  · intro L2 hL2
    exact wp_jump_state (proj := fun r : BitVec 32 => (r, ())) 2#32 rfl
      (hL2 2#32 m ⟨rfl, hsz_ge, Nat.le_refl _⟩)
  · rintro L2 r m1 ⟨hm_eq, hr_le, hr2⟩ ih
    rw [Blocks.get_here]; dsimp only at hm_eq hr_le hr2 ⊢
    sym =>
      fsteps_nogrp
      · ftactic =>
          have hr_lt : r.toNat < sz.toNat := by assumption
          obtain ⟨hr_cap, hr_lit⟩ := har_ok r.toNat hr_lt
          have hco : (off + r).toNat = off.toNat + r.toNat := by
            have := hclW.alen_le; unfold dimacsBound at hac_b
            change off.toNat + r.toNat < E.acap at hr_cap; grind
          have hr_ar : (off + r).toNat < ksW.arena.length := by
            rw [hshW.arena_len, hco]; exact hr_cap
          have hcand_mv2 : (ksW.arena[(off + r).toNat]'hr_ar).toNat < ksW.vals.length := by
            rw [hshW.vals_len]
            have har_g : ksW.arena[(off + r).toNat]?.getD 0#32 =
                ksW.arena[(off + r).toNat]'hr_ar := by
              rw [List.getElem?_eq_getElem hr_ar, Option.getD_some]
            have : (ksW.arena[(off + r).toNat]'hr_ar).toNat < 2 * ksW.nv.toNat := by
              rw [← har_g, hco]; exact hr_lit
            omega
          have hr1_wrap : (r + 1#32).toNat = r.toNat + 1 := by
            have := (hclW.cl_wf (w.toNat / 2) hw0_nc).1
            have := hclW.alen_le; unfold dimacsBound at hac_b
            have : sz.toNat < 2 ^ 28 := by rw [hsz_eq]; omega
            grind
          let cand := ksW.arena[(off + r).toNat]'hr_ar
          have hcand_get : ksW.arena[off.toNat + r.toNat]?.getD 0#32 = cand := by
            rw [← hco, List.getElem?_eq_getElem hr_ar, Option.getD_some]
          sym =>
            fsteps_nogrp
            ftactic =>
              refine wp_join0 (fun m2 => m2 = m1) ?_ ?_
              · intro Js_5 m2 hm2
                rw [Blocks.get_here]
                have hr1' : (r + (1 : BitVec 32)).toNat = r.toNat + 1 := hr1_wrap
                sym =>
                  fsteps_nogrp
                  · ftactic => rw [hr1']; omega
                  · ftactic =>
                      exact ⟨hm2.trans hm_eq, by rw [hr1']; omega, by rw [hr1']; omega⟩
              · intro Js_5 hJs5
                c0_hsplit
                · have hne : cand ≠ lit := by assumption
                  sym =>
                    fsteps_nogrp
                    · ftactic =>
                        have hsw1 : BitVec.setWidth 32 (ksW.vals[cand.toNat]'hcand_mv2) =
                            BitVec.ofNat 32 1 := by assumption
                        have hc8 := k1_flip_u8_of_sw32 (by decide) hsw1
                        have hc_val1 : ksW.vals[cand.toNat]?.getD 0#8 = 1#8 := by
                          rw [List.getElem?_eq_getElem hcand_mv2, Option.getD_some, hc8]
                        have hc_some := k1_flip_vals_some hshW
                          (by rw [← hshW.vals_len]; exact hcand_mv2) hc_val1
                        exact ⟨hm_eq, Or.inr ⟨hr2, hr_lt, hcand_get.symm, hne, hc_some⟩⟩
                    · ftactic => exact rfl
                · c0_hfast; exact hJs5 _ rfl
      · ftactic => exact ⟨hm_eq, Or.inl rfl⟩

private theorem k1_flip_reloc_stores {Γ : Env} {ts : List Ty} {Q : Post ts} {X : XPost}
    {E : KittenSub} {kPtr : BitVec 64} {clOffVal other repl ri lit : BitVec 32}
    {ar : List (BitVec 32)} {Rtail : Mem 64 → Prop} {m : Mem 64}
    {k : Expr Val Cont ts}
    (h0 : clOffVal.toNat < ar.length)
    (h1 : (clOffVal + 1#32).toNat < (ar.set clOffVal.toNat other).length)
    (h2 : (clOffVal + ri).toNat <
      ((ar.set clOffVal.toNat other).set (clOffVal + 1#32).toNat repl).length)
    (hm : (array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oArena)) ar ⋆ Rtail) m)
    (hk : ∀ m',
      (array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oArena))
        (((ar.set clOffVal.toNat other).set (clOffVal + 1#32).toNat repl).set
          (clOffVal + ri).toNat lit) ⋆ Rtail) m' →
      wp Γ Q X k m') :
    wp Γ Q X
      (Expr.let_ { sig := [i32], code := OpCode.zext 32 64, args := (Arg.var clOffVal, ()) }
        fun p_111 =>
      Expr.let_
        { sig := [i64, i64], code := OpCode.mul i64,
          args := (Arg.var p_111.fst, Arg.imm 4, ()) } fun p_112 =>
      Expr.let_
        { sig := [i64, i64], code := OpCode.add i64,
          args := (Arg.var (kPtr + BitVec.ofNat 64 (4 * E.oArena)), Arg.var p_112.fst, ()) }
        fun p_113 =>
      Expr.store (Arg.var (t := i32) other) (Arg.var p_113.fst)
        (Expr.let_
           { sig := [i32, i32], code := OpCode.add i32,
             args := (Arg.var clOffVal, Arg.imm 1, ()) } fun p_114 =>
        Expr.let_ { sig := [i32], code := OpCode.zext 32 64, args := (Arg.var p_114.fst, ()) }
          fun p_115 =>
        Expr.let_
          { sig := [i64, i64], code := OpCode.mul i64,
            args := (Arg.var p_115.fst, Arg.imm 4, ()) } fun p_116 =>
        Expr.let_
          { sig := [i64, i64], code := OpCode.add i64,
            args := (Arg.var (kPtr + BitVec.ofNat 64 (4 * E.oArena)), Arg.var p_116.fst, ()) }
          fun p_117 =>
        Expr.store (Arg.var (t := i32) repl) (Arg.var p_117.fst)
          (Expr.let_
             { sig := [i32, i32], code := OpCode.add i32,
               args := (Arg.var clOffVal, Arg.var ri, ()) } fun p_118 =>
          Expr.let_ { sig := [i32], code := OpCode.zext 32 64, args := (Arg.var p_118.fst, ()) }
            fun p_119 =>
          Expr.let_
            { sig := [i64, i64], code := OpCode.mul i64,
              args := (Arg.var p_119.fst, Arg.imm 4, ()) } fun p_120 =>
          Expr.let_
            { sig := [i64, i64], code := OpCode.add i64,
              args := (Arg.var (kPtr + BitVec.ofNat 64 (4 * E.oArena)), Arg.var p_120.fst, ()) }
            fun p_121 =>
          Expr.store (Arg.var (t := i32) lit) (Arg.var p_121.fst) k))) m := by
  sym =>
    fsteps_nogrp
    ftactic =>
      rename_i _ p0_h _ _ _ _ p1_h _ _ _ _ p2_h _ hm_out
      rw [p2_h, p1_h, p0_h] at hm_out
      exact hk _ hm_out

private theorem k1_flip_reloc_wsteps {Γ : Env} {ts : List Ty} {Q : Post ts} {X : XPost}
    {E : KittenSub} {kPtr : BitVec 64} {w repl otherVal : BitVec 32}
    {wh wl wt : List (BitVec 32)} {Rtail : Mem 64 → Prop} {m : Mem 64}
    {k : Expr Val Cont ts}
    (hwh : repl.toNat < wh.length)
    (hwt : repl.toNat < wt.length)
    (hev : (w <<< (1 : BitVec 32)).toNat < wl.length)
    (hod : ((w <<< (1 : BitVec 32)) + 1#32).toNat <
      (wl.set (w <<< (1 : BitVec 32)).toNat 0xFFFFFFFF#32).length)
    (htl_ev : wt[repl.toNat]'hwt ≠ 0xFFFFFFFF#32 →
      ((wt[repl.toNat]'hwt) <<< (1 : BitVec 32)).toNat <
        ((wl.set (w <<< (1 : BitVec 32)).toNat 0xFFFFFFFF#32).set
          ((w <<< (1 : BitVec 32)) + 1#32).toNat otherVal).length)
    (hm : (array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oWHead)) wh ⋆
      (array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oWLink)) wl ⋆
        (array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oWTail)) wt ⋆ Rtail))) m)
    (hk : ∀ m',
      let tl := wt[repl.toNat]'hwt
      let wl1 := (wl.set (w <<< (1 : BitVec 32)).toNat 0xFFFFFFFF#32).set
        ((w <<< (1 : BitVec 32)) + 1#32).toNat otherVal
      (array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oWHead))
          (if tl = 0xFFFFFFFF#32 then wh.set repl.toNat w else wh) ⋆
        (array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oWLink))
          (if tl = 0xFFFFFFFF#32 then wl1 else wl1.set (tl <<< (1 : BitVec 32)).toNat w) ⋆
          (array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oWTail)) (wt.set repl.toNat w) ⋆
            Rtail))) m' →
      wp Γ Q X k m') :
    wp Γ Q X
      (Expr.let_
         { sig := [i32], code := OpCode.zext 32 64,
           args := (Arg.var (w <<< (1 : BitVec 32)), ()) } fun p =>
      Expr.let_
        { sig := [i64, i64], code := OpCode.mul i64,
          args := (Arg.var p.fst, Arg.imm 4, ()) } fun p =>
      Expr.let_
        { sig := [i64, i64], code := OpCode.add i64,
          args := (Arg.var (kPtr + BitVec.ofNat 64 (4 * E.oWLink)), Arg.var p.fst, ()) } fun p =>
      Expr.store (Arg.imm (t := i32) 4294967295) (Arg.var p.fst)
        (Expr.let_
           { sig := [i32, i32], code := OpCode.add i32,
             args := (Arg.var (w <<< (1 : BitVec 32)), Arg.imm 1, ()) } fun p =>
        Expr.let_ { sig := [i32], code := OpCode.zext 32 64, args := (Arg.var p.fst, ()) }
          fun p =>
        Expr.let_
          { sig := [i64, i64], code := OpCode.mul i64,
            args := (Arg.var p.fst, Arg.imm 4, ()) } fun p =>
        Expr.let_
          { sig := [i64, i64], code := OpCode.add i64,
            args := (Arg.var (kPtr + BitVec.ofNat 64 (4 * E.oWLink)), Arg.var p.fst, ()) } fun p =>
        Expr.store (Arg.var (t := i32) otherVal) (Arg.var p.fst)
          (Expr.group (sig := [[]])
            (fun _Js => Blocks.cons (fun _p =>
              Expr.let_ { sig := [i32], code := OpCode.zext 32 64, args := (Arg.var repl, ()) }
                fun p =>
              Expr.let_
                { sig := [i64, i64], code := OpCode.mul i64,
                  args := (Arg.var p.fst, Arg.imm 4, ()) } fun p =>
              Expr.let_
                { sig := [i64, i64], code := OpCode.add i64,
                  args := (Arg.var (kPtr + BitVec.ofNat 64 (4 * E.oWTail)), Arg.var p.fst, ()) }
                fun p =>
              Expr.store (Arg.var (t := i32) w) (Arg.var p.fst) k) Blocks.nil)
            fun Js =>
            Expr.let_ { sig := [i32], code := OpCode.zext 32 64, args := (Arg.var repl, ()) }
              fun p =>
            Expr.let_
              { sig := [i64, i64], code := OpCode.mul i64,
                args := (Arg.var p.fst, Arg.imm 4, ()) } fun p =>
            Expr.let_
              { sig := [i64, i64], code := OpCode.add i64,
                args := (Arg.var (kPtr + BitVec.ofNat 64 (4 * E.oWTail)), Arg.var p.fst, ()) }
              fun p =>
            Expr.load i32 (Arg.var p.fst) fun ld =>
            Expr.let_
              { sig := [i32, i32], code := OpCode.cmp CmpOp.eq i32 Ty.bool rfl,
                args := (Arg.var ld, Arg.imm 4294967295, ()) } fun p =>
            Expr.jnz (Arg.var p.fst)
              (Expr.let_ { sig := [i32], code := OpCode.zext 32 64, args := (Arg.var repl, ()) }
                fun p =>
              Expr.let_
                { sig := [i64, i64], code := OpCode.mul i64,
                  args := (Arg.var p.fst, Arg.imm 4, ()) } fun p =>
              Expr.let_
                { sig := [i64, i64], code := OpCode.add i64,
                  args := (Arg.var (kPtr + BitVec.ofNat 64 (4 * E.oWHead)), Arg.var p.fst, ()) }
                fun p =>
              Expr.store (Arg.var (t := i32) w) (Arg.var p.fst) (Expr.jump Js.fst ()))
              (Expr.let_ { sig := [i32], code := OpCode.zext 32 64, args := (Arg.var repl, ()) }
                fun p =>
              Expr.let_
                { sig := [i64, i64], code := OpCode.mul i64,
                  args := (Arg.var p.fst, Arg.imm 4, ()) } fun p =>
              Expr.let_
                { sig := [i64, i64], code := OpCode.add i64,
                  args := (Arg.var (kPtr + BitVec.ofNat 64 (4 * E.oWTail)), Arg.var p.fst, ()) }
                fun p =>
              Expr.load i32 (Arg.var p.fst) fun ld =>
              Expr.let_
                { sig := [i32, i32], code := OpCode.shl i32,
                  args := (Arg.var ld, Arg.imm 1, ()) } fun p =>
              Expr.let_ { sig := [i32], code := OpCode.zext 32 64, args := (Arg.var p.fst, ()) }
                fun p =>
              Expr.let_
                { sig := [i64, i64], code := OpCode.mul i64,
                  args := (Arg.var p.fst, Arg.imm 4, ()) } fun p =>
              Expr.let_
                { sig := [i64, i64], code := OpCode.add i64,
                  args := (Arg.var (kPtr + BitVec.ofNat 64 (4 * E.oWLink)), Arg.var p.fst, ()) }
                fun p =>
              Expr.store (Arg.var (t := i32) w) (Arg.var p.fst) (Expr.jump Js.fst ()))))) m := by
  sym =>
    fsteps_nogrp
    ftactic =>
      rename_i _ pk0_h _ _ _ _ pk1_h _ hm1
      rw [pk1_h, pk0_h] at hm1
      let tl := wt[repl.toNat]'hwt
      let wl1 := (wl.set (w <<< (1 : BitVec 32)).toNat 0xFFFFFFFF#32).set
        ((w <<< (1 : BitVec 32)) + 1#32).toNat otherVal
      refine wp_join0 (fun m2 =>
        (array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oWHead))
            (if tl = 0xFFFFFFFF#32 then wh.set repl.toNat w else wh) ⋆
          (array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oWLink))
            (if tl = 0xFFFFFFFF#32 then wl1 else wl1.set (tl <<< (1 : BitVec 32)).toNat w) ⋆
            (array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oWTail)) wt ⋆ Rtail))) m2) ?_ ?_
      · intro _Js m2 hm2
        rw [Blocks.get_here]
        sym =>
          fsteps_nogrp
          ftactic =>
            subst_vars
            exact hk _ (by assumption)
      · intro _Js hJs
        sym =>
          fsteps_nogrp
          · ftactic =>
              have hteq : tl = 0xFFFFFFFF#32 := by assumption
              sym =>
                fsteps_nogrp
                ftactic =>
                  subst_vars
                  have hte : (tl = 0xFFFFFFFF#32) = True := eq_true hteq
                  simp only [hte, ↓reduceIte]
                  assumption
          · ftactic =>
              have htne : tl ≠ 0xFFFFFFFF#32 := by assumption
              have htl_w := htl_ev htne
              sym =>
                fsteps_nogrp
                ftactic =>
                  subst_vars
                  have htn : (tl = 0xFFFFFFFF#32) = False := eq_false htne
                  simp only [htn, ↓reduceIte]
                  assumption

private theorem k1_flip_reloc_unlink_tail {Γ : Env} {ts : List Ty} {Q : Post ts} {X : XPost}
    {E : KittenSub} {kPtr : BitVec 64} {prev lit nxt : BitVec 32}
    {wt : List (BitVec 32)} {Rtail : Mem 64 → Prop} {m : Mem 64}
    {Js : Cont []}
    (hlit : lit.toNat < wt.length)
    (hm : (array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oWTail)) wt ⋆ Rtail) m)
    (hJs : ∀ m',
      (array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oWTail))
        (if nxt = 0xFFFFFFFF#32 then wt.set lit.toNat prev else wt) ⋆ Rtail) m' → Js () m') :
    wp Γ Q X
      (Expr.let_
         { sig := [i32, i32], code := OpCode.cmp CmpOp.eq i32 Ty.bool rfl,
           args := (Arg.var nxt, Arg.imm 4294967295, ()) } fun p_123 =>
      Expr.jnz (Arg.var p_123.fst)
        (Expr.let_ { sig := [i32], code := OpCode.zext 32 64, args := (Arg.var lit, ()) } fun p =>
        Expr.let_
          { sig := [i64, i64], code := OpCode.mul i64,
            args := (Arg.var p.fst, Arg.imm 4, ()) } fun p =>
        Expr.let_
          { sig := [i64, i64], code := OpCode.add i64,
            args := (Arg.var (kPtr + BitVec.ofNat 64 (4 * E.oWTail)), Arg.var p.fst, ()) } fun p =>
        Expr.store (Arg.var (t := i32) prev) (Arg.var p.fst) (Expr.jump Js ()))
        (Expr.jump Js ())) m := by
  sym =>
    fsteps_nogrp
    · ftactic =>
        have hneq : nxt = 0xFFFFFFFF#32 := by assumption
        sym =>
          fsteps_nogrp
          ftactic =>
            rename_i _ pk_h _ hm_wt
            rw [pk_h] at hm_wt
            have hne : (nxt = 0xFFFFFFFF#32) = True := eq_true hneq
            simp only [hne, ↓reduceIte]
            exact hm_wt
    · ftactic =>
        have hnne : nxt ≠ 0xFFFFFFFF#32 := by assumption
        have hnn : (nxt = 0xFFFFFFFF#32) = False := eq_false hnne
        simp only [hnn, ↓reduceIte]
        exact hm

private theorem k1_flip_reloc_unlink {Γ : Env} {ts : List Ty} {Q : Post ts} {X : XPost}
    {E : KittenSub} {kPtr : BitVec 64} {prev lit nxt : BitVec 32}
    {wh wl : List (BitVec 32)} {Rtail : Mem 64 → Prop} {m : Mem 64}
    {Js : Cont []}
    (hlit : lit.toNat < wh.length)
    (hprv : prev ≠ 0xFFFFFFFF#32 → (prev <<< (1 : BitVec 32)).toNat < wl.length)
    (hm : (array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oWHead)) wh ⋆
      (array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oWLink)) wl ⋆ Rtail)) m)
    (hJs : ∀ m',
      (array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oWHead))
          (if prev = 0xFFFFFFFF#32 then wh.set lit.toNat nxt else wh) ⋆
        (array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oWLink))
          (if prev = 0xFFFFFFFF#32 then wl else wl.set (prev <<< (1 : BitVec 32)).toNat nxt) ⋆
        Rtail)) m' → Js () m') :
    wp Γ Q X
      (Expr.let_
        { sig := [i32, i32], code := OpCode.cmp CmpOp.eq i32 Ty.bool rfl,
          args := (Arg.var prev, Arg.imm 4294967295, ()) } fun p_108 =>
        Expr.jnz (Arg.var p_108.fst)
          (Expr.let_ { sig := [i32], code := OpCode.zext 32 64, args := (Arg.var lit, ()) } fun p =>
          Expr.let_
            { sig := [i64, i64], code := OpCode.mul i64, args := (Arg.var p.fst, Arg.imm 4, ()) }
            fun p =>
          Expr.let_
            { sig := [i64, i64], code := OpCode.add i64,
              args := (Arg.var (kPtr + BitVec.ofNat 64 (4 * E.oWHead)), Arg.var p.fst, ()) }
            fun p =>
          Expr.store (Arg.var (t := i32) nxt) (Arg.var p.fst) (Expr.jump Js ()))
          (Expr.let_
            { sig := [i32, i32], code := OpCode.shl i32, args := (Arg.var prev, Arg.imm 1, ()) }
            fun p =>
          Expr.let_ { sig := [i32], code := OpCode.zext 32 64, args := (Arg.var p.fst, ()) }
            fun p =>
          Expr.let_
            { sig := [i64, i64], code := OpCode.mul i64, args := (Arg.var p.fst, Arg.imm 4, ()) }
            fun p =>
          Expr.let_
            { sig := [i64, i64], code := OpCode.add i64,
              args := (Arg.var (kPtr + BitVec.ofNat 64 (4 * E.oWLink)), Arg.var p.fst, ()) }
            fun p =>
          Expr.store (Arg.var (t := i32) nxt) (Arg.var p.fst) (Expr.jump Js ()))) m := by
  sym =>
    fsteps_nogrp
    · ftactic =>
        have hpeq : prev = 0xFFFFFFFF#32 := by assumption
        sym =>
          fsteps_nogrp
          ftactic =>
            rename_i _ pk_h _ hm_wh
            rw [pk_h] at hm_wh
            have hp_eq : (prev = 0xFFFFFFFF#32) = True := eq_true hpeq
            simp only [hp_eq, ↓reduceIte]
            exact hm_wh
    · ftactic =>
        have hpne : prev ≠ 0xFFFFFFFF#32 := by assumption
        have hp_wl := hprv hpne
        sym =>
          fsteps_nogrp
          ftactic =>
            rename_i _ pk_h _ hm_wn
            rw [pk_h] at hm_wn
            have hp_ne : (prev = 0xFFFFFFFF#32) = False := eq_false hpne
            simp only [hp_ne, ↓reduceIte]
            exact hm_wn

/-! ## 4. Non-Binary Relocation Helper (`k1_flip_reloc`) -/

public structure K1FlipL1St where
  prev : BitVec 32
  w : BitVec 32
  visits : BitVec 64
  ticks : BitVec 64
  done : List Nat
  todo : List Nat
  ks : KittenState
  chains : List (List Nat)
  wslot : Nat → Nat

@[expose] public def k1FlipRelocDoExpr (L1 : Cont [i32, i32, i64, i64])
    (E : KittenSub) (kPtr : BitVec 64)
    (lit prev w nxt : BitVec 32) (visits1 ticks1 : BitVec 64)
    (off other ri repl : BitVec 32) : Expr Val Cont [.bool] :=
  Expr.let_ { sig := [i32], code := OpCode.zext 32 64, args := (Arg.var off, ()) } fun p_111 =>
  Expr.let_
    { sig := [i64, i64], code := OpCode.mul i64,
      args := (Arg.var p_111.fst, Arg.imm 4, ()) } fun p_112 =>
  Expr.let_
    { sig := [i64, i64], code := OpCode.add i64,
      args := (Arg.var (kPtr + BitVec.ofNat 64 (4 * E.oArena)), Arg.var p_112.fst, ()) }
    fun p_113 =>
  Expr.store (Arg.var (t := i32) other) (Arg.var p_113.fst)
    (Expr.let_
       { sig := [i32, i32], code := OpCode.add i32,
         args := (Arg.var off, Arg.imm 1, ()) } fun p_114 =>
    Expr.let_ { sig := [i32], code := OpCode.zext 32 64, args := (Arg.var p_114.fst, ()) }
      fun p_115 =>
    Expr.let_
      { sig := [i64, i64], code := OpCode.mul i64,
        args := (Arg.var p_115.fst, Arg.imm 4, ()) } fun p_116 =>
    Expr.let_
      { sig := [i64, i64], code := OpCode.add i64,
        args := (Arg.var (kPtr + BitVec.ofNat 64 (4 * E.oArena)), Arg.var p_116.fst, ()) }
      fun p_117 =>
    Expr.store (Arg.var (t := i32) repl) (Arg.var p_117.fst)
      (Expr.let_
         { sig := [i32, i32], code := OpCode.add i32,
           args := (Arg.var off, Arg.var ri, ()) } fun p_118 =>
      Expr.let_
        { sig := [i32], code := OpCode.zext 32 64,
          args := (Arg.var p_118.fst, ()) } fun p_119 =>
      Expr.let_
        { sig := [i64, i64], code := OpCode.mul i64,
          args := (Arg.var p_119.fst, Arg.imm 4, ()) } fun p_120 =>
      Expr.let_
        { sig := [i64, i64], code := OpCode.add i64,
          args := (Arg.var (kPtr + BitVec.ofNat 64 (4 * E.oArena)),
            Arg.var p_120.fst, ()) }
        fun p_121 =>
      Expr.store (Arg.var (t := i32) lit) (Arg.var p_121.fst)
        (Expr.group (sig := [[]])
          (fun _Js => Blocks.cons (fun _p_122 =>
            Expr.group (sig := [[]])
              (fun _Js => Blocks.cons (fun _p =>
                Expr.let_
                  { sig := [i32], code := OpCode.zext 32 64,
                    args := (Arg.var (w <<< (1 : BitVec 32)), ()) } fun p =>
                Expr.let_
                  { sig := [i64, i64], code := OpCode.mul i64,
                    args := (Arg.var p.fst, Arg.imm 4, ()) } fun p =>
                Expr.let_
                  { sig := [i64, i64], code := OpCode.add i64,
                    args := (Arg.var (kPtr + BitVec.ofNat 64 (4 * E.oWLink)),
                    Arg.var p.fst, ()) } fun p =>
                Expr.store (Arg.imm (t := i32) 4294967295) (Arg.var p.fst)
                  (Expr.let_
                     { sig := [i32, i32], code := OpCode.add i32,
                       args := (Arg.var (w <<< (1 : BitVec 32)), Arg.imm 1, ()) } fun p =>
                  Expr.let_
                    { sig := [i32], code := OpCode.zext 32 64,
                      args := (Arg.var p.fst, ()) } fun p =>
                  Expr.let_
                    { sig := [i64, i64], code := OpCode.mul i64,
                      args := (Arg.var p.fst, Arg.imm 4, ()) } fun p =>
                  Expr.let_
                    { sig := [i64, i64], code := OpCode.add i64,
                      args := (Arg.var (kPtr + BitVec.ofNat 64 (4 * E.oWLink)),
                      Arg.var p.fst, ()) } fun p =>
                  Expr.store (Arg.var (t := i32) other) (Arg.var p.fst)
                    (Expr.group (sig := [[]])
                      (fun _Js => Blocks.cons (fun _p =>
                        Expr.let_
                          { sig := [i32], code := OpCode.zext 32 64,
                            args := (Arg.var repl, ()) } fun p =>
                        Expr.let_
                          { sig := [i64, i64], code := OpCode.mul i64,
                            args := (Arg.var p.fst, Arg.imm 4, ()) } fun p =>
                        Expr.let_
                          { sig := [i64, i64], code := OpCode.add i64,
                            args := (Arg.var (kPtr + BitVec.ofNat 64 (4 * E.oWTail)),
                            Arg.var p.fst, ()) } fun p =>
                        Expr.store (Arg.var (t := i32) w) (Arg.var p.fst)
                          (Expr.jump L1 (Arg.var nxt, Arg.var prev,
                            Arg.var visits1, Arg.var ticks1, ()))) Blocks.nil)
                      fun Js =>
                      Expr.let_
                        { sig := [i32], code := OpCode.zext 32 64,
                          args := (Arg.var repl, ()) } fun p =>
                      Expr.let_
                        { sig := [i64, i64], code := OpCode.mul i64,
                          args := (Arg.var p.fst, Arg.imm 4, ()) } fun p =>
                      Expr.let_
                        { sig := [i64, i64], code := OpCode.add i64,
                          args := (Arg.var (kPtr + BitVec.ofNat 64 (4 * E.oWTail)),
                          Arg.var p.fst, ()) } fun p =>
                      Expr.load i32 (Arg.var p.fst) fun ld =>
                      Expr.let_
                        { sig := [i32, i32],
                          code := OpCode.cmp CmpOp.eq i32 Ty.bool rfl,
                          args := (Arg.var ld, Arg.imm 4294967295, ()) } fun p =>
                      Expr.jnz (Arg.var p.fst)
                        (Expr.let_
                           { sig := [i32], code := OpCode.zext 32 64,
                             args := (Arg.var repl, ()) } fun p =>
                        Expr.let_
                          { sig := [i64, i64], code := OpCode.mul i64,
                            args := (Arg.var p.fst, Arg.imm 4, ()) } fun p =>
                        Expr.let_
                          { sig := [i64, i64], code := OpCode.add i64,
                            args := (Arg.var (kPtr + BitVec.ofNat 64 (4 * E.oWHead)),
                            Arg.var p.fst, ()) } fun p =>
                        Expr.store (Arg.var (t := i32) w) (Arg.var p.fst)
                          (Expr.jump Js.fst ()))
                        (Expr.let_
                           { sig := [i32], code := OpCode.zext 32 64,
                             args := (Arg.var repl, ()) } fun p =>
                        Expr.let_
                          { sig := [i64, i64], code := OpCode.mul i64,
                            args := (Arg.var p.fst, Arg.imm 4, ()) } fun p =>
                        Expr.let_
                          { sig := [i64, i64], code := OpCode.add i64,
                            args := (Arg.var (kPtr + BitVec.ofNat 64 (4 * E.oWTail)),
                            Arg.var p.fst, ()) } fun p =>
                        Expr.load i32 (Arg.var p.fst) fun ld =>
                        Expr.let_
                          { sig := [i32, i32], code := OpCode.shl i32,
                            args := (Arg.var ld, Arg.imm 1, ()) } fun p =>
                        Expr.let_
                          { sig := [i32], code := OpCode.zext 32 64,
                            args := (Arg.var p.fst, ()) } fun p =>
                        Expr.let_
                          { sig := [i64, i64], code := OpCode.mul i64,
                            args := (Arg.var p.fst, Arg.imm 4, ()) } fun p =>
                        Expr.let_
                          { sig := [i64, i64], code := OpCode.add i64,
                            args := (Arg.var (kPtr + BitVec.ofNat 64 (4 * E.oWLink)),
                            Arg.var p.fst, ()) } fun p =>
                        Expr.store (Arg.var (t := i32) w) (Arg.var p.fst)
                          (Expr.jump Js.fst ()))))) Blocks.nil)
              fun Js =>
              Expr.let_
                { sig := [i32, i32],
                  code := OpCode.cmp CmpOp.eq i32 Ty.bool rfl,
                  args := (Arg.var nxt, Arg.imm 4294967295, ()) } fun p_123 =>
              Expr.jnz (Arg.var p_123.fst)
                (Expr.let_
                   { sig := [i32], code := OpCode.zext 32 64,
                     args := (Arg.var lit, ()) } fun p =>
                Expr.let_
                  { sig := [i64, i64], code := OpCode.mul i64,
                    args := (Arg.var p.fst, Arg.imm 4, ()) } fun p =>
                Expr.let_
                  { sig := [i64, i64], code := OpCode.add i64,
                    args := (Arg.var (kPtr + BitVec.ofNat 64 (4 * E.oWTail)),
                    Arg.var p.fst, ()) } fun p =>
                Expr.store (Arg.var (t := i32) prev) (Arg.var p.fst)
                  (Expr.jump Js.fst ()))
                (Expr.jump Js.fst ())) Blocks.nil)
          fun Js =>
          Expr.let_
            { sig := [i32, i32], code := OpCode.cmp CmpOp.eq i32 Ty.bool rfl,
              args := (Arg.var prev, Arg.imm 4294967295, ()) } fun p_122 =>
          Expr.jnz (Arg.var p_122.fst)
            (Expr.let_
               { sig := [i32], code := OpCode.zext 32 64,
                 args := (Arg.var lit, ()) } fun p =>
            Expr.let_
              { sig := [i64, i64], code := OpCode.mul i64,
                args := (Arg.var p.fst, Arg.imm 4, ()) } fun p =>
            Expr.let_
              { sig := [i64, i64], code := OpCode.add i64,
                args := (Arg.var (kPtr + BitVec.ofNat 64 (4 * E.oWHead)),
                Arg.var p.fst, ()) } fun p =>
            Expr.store (Arg.var (t := i32) nxt) (Arg.var p.fst) (Expr.jump Js.fst ()))
            (Expr.let_
               { sig := [i32, i32], code := OpCode.shl i32,
                 args := (Arg.var prev, Arg.imm 1, ()) } fun p =>
            Expr.let_
              { sig := [i32], code := OpCode.zext 32 64,
                args := (Arg.var p.fst, ()) } fun p =>
            Expr.let_
              { sig := [i64, i64], code := OpCode.mul i64,
                args := (Arg.var p.fst, Arg.imm 4, ()) } fun p =>
            Expr.let_
              { sig := [i64, i64], code := OpCode.add i64,
                args := (Arg.var (kPtr + BitVec.ofNat 64 (4 * E.oWLink)),
                Arg.var p.fst, ()) } fun p =>
            Expr.store (Arg.var (t := i32) nxt) (Arg.var p.fst)
              (Expr.jump Js.fst ())))))

private theorem k1_flip_reloc_do {Γ : Env} {Q : Post [.bool]} {X : XPost}
    {E : KittenSub} {P : (Nat → Bool) → Prop} {kPtr : BitVec 64} {ks ksW : KittenState}
    {lit prev w nxt off other ri repl : BitVec 32} {visits1 ticks1 : BitVec 64}
    {chains : List (List Nat)} {wslot : Nat → Nat} {done todo' : List Nat}
    {Rfr : Mem 64 → Prop} {m : Mem 64}
    (L1 : Cont [i32, i32, i64, i64])
    (hE : E.Valid) (hinvW : KittenInv E.cap P ksW) (w_mv : ksW.max_v = E.mv32)
    (w_nv : ksW.nv = ks.nv) (w_tl : kittenTailEq E.cap ks ksW)
    (w_na : ksW.nassump = ks.nassump) (w_as : ksW.assump = ks.assump)
    (w_va : ksW.vals = ks.vals) (w_la : ksW.lvlArr = ks.lvlArr) (w_nq : ksW.neq = ks.neq)
    (hlit_ltW : lit.toNat < 2 * ksW.nv.toNat)
    (hw_len : w.toNat < ksW.wnext.length)
    (hnxt : nxt = ksW.wnext[w.toNat]?.getD 0#32)
    (hwc : K1WChainCursor ksW lit.toNat chains wslot done (w.toNat :: todo') prev w)
    (hw0_2mc : w.toNat < 2 * E.maxCl)
    (hw_div2_nat : (w >>> (1 : Nat)).toNat = w.toNat / 2)
    (hoff_eq : off = ksW.clOff[w.toNat / 2]?.getD 0#32)
    (hoff_ar0 : off.toNat < ksW.arena.length)
    (hoff_ar1 : (off + 1#32).toNat < ksW.arena.length)
    (hoff1_nat : (off + 1#32).toNat = off.toNat + 1)
    (hoff1_cap : kittenClauseOff ksW (w.toNat / 2) + 1 < E.acap)
    (hother_eq : other =
      ksW.arena[kittenClauseOff ksW (w.toNat / 2) + (wslot w.toNat ^^^ 1)]?.getD 0#32)
    (hri_ge : 2 ≤ ri.toNat) (hri_lt : ri.toNat < kittenClauseSize ksW (w.toNat / 2))
    (hri_cap : kittenClauseOff ksW (w.toNat / 2) + ri.toNat < E.acap)
    (hri_lit : (ksW.arena[kittenClauseOff ksW (w.toNat / 2) + ri.toNat]?.getD 0#32).toNat <
      2 * ksW.nv.toNat)
    (hrepl_eq : repl = ksW.arena[kittenClauseOff ksW (w.toNat / 2) + ri.toNat]?.getD 0#32)
    (hrepl_ne : repl ≠ lit)
    (hm : K1FlipMem E kPtr ksW Rfr m)
    (hL1 : ∀ (st' : K1FlipL1St) m',
      st'.todo.length < (w.toNat :: todo').length →
      (K1WChainCursor st'.ks lit.toNat st'.chains st'.wslot st'.done st'.todo st'.prev st'.w ∧
        KittenInv E.cap P st'.ks ∧ st'.ks.nv = ks.nv ∧
        kittenTailEq E.cap ks st'.ks ∧
        st'.ks.nassump = ks.nassump ∧ st'.ks.assump = ks.assump ∧
        st'.ks.vals = ks.vals ∧ st'.ks.lvlArr = ks.lvlArr ∧
        st'.ks.neq = ks.neq ∧ st'.ks.max_v = E.mv32 ∧
        K1FlipMem E kPtr st'.ks Rfr m') →
      L1 (st'.w, st'.prev, st'.visits, st'.ticks, ()) m') :
    wp Γ Q X (k1FlipRelocDoExpr L1 E kPtr lit prev w nxt visits1 ticks1 off other ri repl) m := by
  have hev := kittenSub_effV_bounds hE; have hmc_b := kittenSub_maxCl_bounds hE
  have hshW := kittenInv_shapes_at hE hinvW w_mv
  have hclW := kittenInv_clauses_at hE hinvW w_mv
  have hnvW := hclW.nv_le
  have hw_bn : BitVec.ofNat 32 w.toNat = w := by simp
  have hlit_bn : BitVec.ofNat 32 lit.toNat = lit := by simp
  have hw_div2 : (BitVec.ofNat 32 w.toNat >>> (1 : Nat)).toNat = w.toNat / 2 := by
    rw [hw_bn]; exact hw_div2_nat
  have hoff_nat : off.toNat = kittenClauseOff ksW (w.toNat / 2) := by rw [hoff_eq]; rfl
  have hshl_w : (w <<< (1 : BitVec 32)).toNat = 2 * w.toNat := by grind
  have hshl_w1 : ((w <<< (1 : BitVec 32)) + 1#32).toNat = 2 * w.toNat + 1 := by grind
  have hwl_eq : ksW.wnext.length = ksW.wblit.length :=
    hshW.wnext_len.trans hshW.wblit_len.symm
  obtain ⟨_, _, hri_off_eq, hri_ar⟩ := k1_reloc_addrs hE hw_div2 hoff1_cap hri_cap
  have hri_ar_nat : (off + ri).toNat < ksW.arena.length := by
    rw [hshW.arena_len, hoff_eq, ← hw_div2, ← hw_bn] at *; exact hri_ar
  have har'_eq :
      (((ksW.arena.set off.toNat other).set (off + 1#32).toNat repl).set
        (off + ri).toNat lit) =
      ((ksW.arena.set (kittenClauseOff ksW (w.toNat / 2)) other).set
        (kittenClauseOff ksW (w.toNat / 2) + 1) repl).set
        (kittenClauseOff ksW (w.toNat / 2) + ri.toNat)
        (BitVec.ofNat 32 lit.toNat) := by
    rw [hoff_nat, hoff1_nat, hoff_nat, hoff_eq, hri_off_eq, hlit_bn]; rfl
  have hrepl_wh : repl.toNat < ksW.whead.length := by
    rw [hshW.whead_len, hrepl_eq]; omega
  have hlit_wh : lit.toNat < ksW.whead.length := by rw [hshW.whead_len]; omega
  have hlit_wt : lit.toNat < ksW.wtail.length := by rw [hshW.wtail_len]; omega
  have hprv_lt : prev ≠ 0xFFFFFFFF#32 → prev.toNat < ksW.wnext.length := fun hp => by
    rcases hwc.prev_rel with ⟨_, hpf, _⟩ | ⟨_, u, _, hp_eq, hu_len, _⟩
    · exact absurd hpf hp
    · rw [hshW.wnext_len] at hu_len ⊢; grind
  dsimp only [k1FlipRelocDoExpr]
  dsimp only [K1FlipMem] at hm
  rw [k1f_pull8] at hm
  refine k1_flip_reloc_stores hoff_ar0 (by rw [List.length_set]; exact hoff_ar1)
    (by rw [List.length_set, List.length_set]; exact hri_ar_nat) hm
    fun m_ar hm_ar => ?_
  rw [har'_eq, ← k1f_pull8] at hm_ar
  let ar' := ((ksW.arena.set (kittenClauseOff ksW (w.toNat / 2)) other).set
    (kittenClauseOff ksW (w.toNat / 2) + 1) repl).set
    (kittenClauseOff ksW (w.toNat / 2) + ri.toNat) (BitVec.ofNat 32 lit.toNat)
  let wh1 :=
    if prev = 0xFFFFFFFF#32 then ksW.whead.set lit.toNat nxt else ksW.whead
  let wn1 :=
    if prev = 0xFFFFFFFF#32 then ksW.wnext else ksW.wnext.set prev.toNat nxt
  let wt1 :=
    if nxt = 0xFFFFFFFF#32 then ksW.wtail.set lit.toNat prev else ksW.wtail
  let ks1u : KittenState :=
    { ksW with arena := ar', whead := wh1, wnext := wn1 }
  let ks1r : KittenState :=
    { ksW with arena := ar', whead := wh1, wnext := wn1, wtail := wt1 }
  refine wp_join0 (fun m1 => K1FlipMem E kPtr ks1u Rfr m1) ?_ ?_
  · intro _Js1 m1 hm1
    rw [Blocks.get_here]
    refine wp_join0 (fun m2 => K1FlipMem E kPtr ks1r Rfr m2) ?_ ?_
    · intro _Js2 m2 hm2
      rw [Blocks.get_here]
      have hwl1_len : ks1r.wnext.length = ks1r.wblit.length := by
        dsimp only [ks1r, wn1]; split <;> simp [hshW.wnext_len, hshW.wblit_len]
      have hrepl_wh1 : repl.toNat < ks1r.whead.length := by
        dsimp only [ks1r, wh1]; split <;> simp [hrepl_wh]
      have hrepl_wt1 : repl.toNat < ks1r.wtail.length := by
        dsimp only [ks1r, wt1]
        split <;> simp [hshW.wtail_len] <;> rw [hshW.whead_len] at hrepl_wh <;> omega
      have hw_wn1 : w.toNat < ks1r.wnext.length := by
        dsimp only [ks1r, wn1]; split <;> simp [hw_len]
      have hw_wl1_ev : (w <<< (1 : BitVec 32)).toNat <
          (kittenInterleave ks1r.wnext ks1r.wblit).length := by
        rw [kittenInterleave_length hwl1_len, hshl_w]
        dsimp only [ks1r, wn1]; split <;> simp [hshW.wnext_len] <;> omega
      have hw_wl1_od : ((w <<< (1 : BitVec 32)) + 1#32).toNat <
          ((kittenInterleave ks1r.wnext ks1r.wblit).set
            (w <<< (1 : BitVec 32)).toNat 0xFFFFFFFF#32).length := by
        rw [List.length_set, kittenInterleave_length hwl1_len, hshl_w1]
        dsimp only [ks1r, wn1]; split <;> simp [hshW.wnext_len] <;> omega
      have hrepl_ne_nat : repl.toNat ≠ lit.toNat :=
        fun h => hrepl_ne (BitVec.eq_of_toNat_eq h)
      have hwt1_repl : ks1r.wtail[repl.toNat]'hrepl_wt1 =
          ksW.wtail[repl.toNat]?.getD 0xFFFFFFFF#32 := by
        have h1 : ks1r.wtail[repl.toNat]? = ksW.wtail[repl.toNat]? := by
          dsimp only [ks1r, wt1]; split
          · exact List.getElem?_set_ne hrepl_ne_nat.symm
          · rfl
        rw [← Option.getD_some (a := ks1r.wtail[repl.toNat]'hrepl_wt1)
          (b := 0xFFFFFFFF#32), ← List.getElem?_eq_getElem hrepl_wt1, h1]
      have htl_info : ks1r.wtail[repl.toNat]'hrepl_wt1 ≠ 0xFFFFFFFF#32 →
          (ks1r.wtail[repl.toNat]'hrepl_wt1).toNat < ksW.wnext.length ∧
          (ks1r.wtail[repl.toNat]'hrepl_wt1).toNat ≠ w.toNat := fun htne => by
        rw [hwt1_repl] at htne ⊢
        exact k1_flip_wtail_ne_of_cursor hE hshW hwc hlit_ltW
          (by rw [hrepl_eq]; exact hri_lit) hrepl_ne_nat htne
      have htl_ev : ks1r.wtail[repl.toNat]'hrepl_wt1 ≠ 0xFFFFFFFF#32 →
          ((ks1r.wtail[repl.toNat]'hrepl_wt1) <<< (1 : BitVec 32)).toNat <
            (((kittenInterleave ks1r.wnext ks1r.wblit).set
              (w <<< (1 : BitVec 32)).toNat 0xFFFFFFFF#32).set
              ((w <<< (1 : BitVec 32)) + 1#32).toNat other).length := fun htne => by
        have hti := (htl_info htne).1
        rw [List.length_set, List.length_set, kittenInterleave_length hwl1_len]
        rw [hshW.wnext_len] at hti
        have hwn1_l : ks1r.wnext.length = 2 * E.maxCl := by
          dsimp only [ks1r, wn1]; split <;> simp [hshW.wnext_len]
        rw [hwn1_l]; grind
      dsimp only [K1FlipMem] at hm2
      rw [k1f_pull_wh_wl_wt] at hm2
      refine k1_flip_reloc_wsteps hrepl_wh1 hrepl_wt1 hw_wl1_ev hw_wl1_od htl_ev hm2
        fun m_final hm_final => ?_
      rw [← k1f_pull_wh_wl_wt] at hm_final
      have htl_get : ks1r.wtail[repl.toNat]'hrepl_wt1 =
          ks1r.wtail[repl.toNat]?.getD 0xFFFFFFFF#32 := by
        rw [List.getElem?_eq_getElem hrepl_wt1, Option.getD_some]
      have hwl_step :
          (if ks1r.wtail[repl.toNat]'hrepl_wt1 = 0xFFFFFFFF#32 then
            ((kittenInterleave ks1r.wnext ks1r.wblit).set
              (w <<< (1 : BitVec 32)).toNat 0xFFFFFFFF#32).set
              ((w <<< (1 : BitVec 32)) + 1#32).toNat other
          else (((kittenInterleave ks1r.wnext ks1r.wblit).set
              (w <<< (1 : BitVec 32)).toNat 0xFFFFFFFF#32).set
              ((w <<< (1 : BitVec 32)) + 1#32).toNat other).set
              ((ks1r.wtail[repl.toNat]'hrepl_wt1) <<< (1 : BitVec 32)).toNat w) =
          kittenInterleave (kittenWatchStep0 ks1r w repl other).wnext
            (kittenWatchStep0 ks1r w repl other).wblit := by
        have hev1 : (kittenInterleave ks1r.wnext ks1r.wblit).set
            (w <<< (1 : BitVec 32)).toNat 0xFFFFFFFF#32 =
            kittenInterleave (ks1r.wnext.set w.toNat 0xFFFFFFFF#32) ks1r.wblit := by
          rw [hshl_w]; exact kittenInterleave_set_even _ hwl1_len hw_wn1
        have hod1 : (kittenInterleave (ks1r.wnext.set w.toNat 0xFFFFFFFF#32)
            ks1r.wblit).set ((w <<< (1 : BitVec 32)) + 1#32).toNat other =
            kittenInterleave (ks1r.wnext.set w.toNat 0xFFFFFFFF#32)
              (ks1r.wblit.set w.toNat other) := by
          rw [hshl_w1]
          exact kittenInterleave_set_odd _ (by simp [hwl1_len]) (by simp [hw_wn1])
        rw [hev1, hod1]
        by_cases hteq : ks1r.wtail[repl.toNat]'hrepl_wt1 = 0xFFFFFFFF#32
        · simp only [hteq, ↓reduceIte, kittenWatchStep0, ← htl_get]
        · simp only [hteq, ↓reduceIte, kittenWatchStep0, ← htl_get]
          obtain ⟨htl_lt, htl_ne_w⟩ := htl_info hteq
          have htl_wn1 : (ks1r.wtail[repl.toNat]'hrepl_wt1).toNat <
              ks1r.wnext.length := by
            dsimp only [ks1r, wn1]; split
            · exact htl_lt
            · rw [List.length_set]; exact htl_lt
          have hshl_tl : ((ks1r.wtail[repl.toNat]'hrepl_wt1) <<<
              (1 : BitVec 32)).toNat =
              2 * (ks1r.wtail[repl.toNat]'hrepl_wt1).toNat := by
            rw [hshW.wnext_len] at htl_lt; grind
          rw [hshl_tl, kittenInterleave_set_even _ (by simp [hwl1_len])
            (by simp [htl_wn1])]
          congr 1
          exact List.set_comm 0xFFFFFFFF#32 w htl_ne_w.symm
      have hm_step : K1FlipMem E kPtr
          (kittenWatchStep0 ks1r w repl other) Rfr m_final := by
        rw [hwl_step] at hm_final
        dsimp only [K1FlipMem, kittenWatchStep0] at hm_final ⊢
        rw [← htl_get] at hm_final ⊢; exact hm_final
      have hwc_bn : K1WChainCursor ksW lit.toNat chains wslot done
          (w.toNat :: todo') prev (BitVec.ofNat 32 w.toNat) := by
        simpa [hw_bn] using hwc
      obtain ⟨hrl_inv, ⟨chW', wsW', hwc'⟩⟩ :=
        k1WatchReloc_preserves hinvW hlit_ltW hwc_bn hri_ge hri_lt
          hE.1 hrepl_ne_nat hother_eq hrepl_eq
      rw [hw_bn, ← hnxt] at hrl_inv hwc'
      have htlR := k1_reloc_tailEq
        (w := w) (repl := repl) (other := other)
        (nxt := nxt) (prev := prev)
        (arOff := kittenClauseOff ksW (w.toNat / 2)) (ri := ri.toNat)
        w_tl hlit_ltW (by rw [hrepl_eq]; exact hri_lit)
      exact hL1 ⟨prev, nxt, visits1, ticks1, done, todo',
        kittenWatchStep0 ks1r w repl other, chW', wsW'⟩ m_final (by simp)
        ⟨hwc', hrl_inv, w_nv, htlR, w_na, w_as, w_va, w_la, w_nq, w_mv, hm_step⟩
    · intro _Js2 hJs2
      dsimp only [K1FlipMem] at hm1
      rw [k1f_pull7] at hm1
      refine k1_flip_reloc_unlink_tail hlit_wt hm1 fun m_wt hm_wt => ?_
      rw [← k1f_pull7] at hm_wt
      exact hJs2 _ hm_wt
  · intro _Js1 hJs1
    have hprv_ev : prev ≠ 0xFFFFFFFF#32 →
        (prev <<< (1 : BitVec 32)).toNat <
          (kittenInterleave ksW.wnext ksW.wblit).length := fun hpne => by
      have := hprv_lt hpne
      rw [kittenInterleave_length hwl_eq, hshW.wnext_len] at *; grind
    rw [k1f_pull_wh_wl_wt] at hm_ar
    refine k1_flip_reloc_unlink hlit_wh hprv_ev hm_ar fun m_un hm_un => ?_
    rw [← k1f_pull_wh_wl_wt] at hm_un
    have hks_eq : K1FlipMem E kPtr ks1u Rfr m_un := by
      by_cases hp : prev = 0xFFFFFFFF#32
      · simp only [hp, ↓reduceIte] at hm_un
        dsimp only [ks1u, ar', wh1, wn1]; simp only [hp, ↓reduceIte]; exact hm_un
      · simp only [hp, ↓reduceIte] at hm_un
        have hprv_wn := hprv_lt hp
        have hshl_p : (prev <<< (1 : BitVec 32)).toNat = 2 * prev.toNat := by
          rw [hshW.wnext_len] at hprv_wn; grind
        have hev_p : (kittenInterleave ksW.wnext ksW.wblit).set
            (prev <<< (1 : BitVec 32)).toNat nxt =
            kittenInterleave (ksW.wnext.set prev.toNat nxt) ksW.wblit := by
          rw [hshl_p]; exact kittenInterleave_set_even _ hwl_eq hprv_wn
        rw [hev_p] at hm_un
        dsimp only [ks1u, ar', wh1, wn1]; simp only [hp, ↓reduceIte]; exact hm_un
    exact hJs1 _ hks_eq

@[expose] public def k1FlipRelocExpr
    (L1 : Cont [i32, i32, i64, i64]) (B : Cont [i32, i32, i64, i64, Ty.bool])
    (E : KittenSub) (kPtr : BitVec 64) (lit prev w nxt : BitVec 32)
    (visits1 ticks1 : BitVec 64) : Expr Val Cont [.bool] :=
  Expr.let_ { sig := [i32, i32], code := OpCode.lshr i32, args := (Arg.var w, Arg.imm 1, ()) }
    fun p_91 =>
  Expr.let_ { sig := [i32], code := OpCode.zext 32 64, args := (Arg.var p_91.fst, ()) } fun p_92 =>
  Expr.let_
    { sig := [i64, i64], code := OpCode.mul i64,
      args := (Arg.var p_92.fst, Arg.imm 4, ()) } fun p_93 =>
  Expr.let_
    { sig := [i64, i64], code := OpCode.add i64,
      args := (Arg.var (kPtr + BitVec.ofNat 64 (4 * E.oClOff)), Arg.var p_93.fst, ()) } fun p_94 =>
  Expr.load i32 (Arg.var p_94.fst) fun ld_7 =>
  Expr.let_ { sig := [i32], code := OpCode.zext 32 64, args := (Arg.var p_91.fst, ()) } fun p_95 =>
  Expr.let_
    { sig := [i64, i64], code := OpCode.mul i64,
      args := (Arg.var p_95.fst, Arg.imm 4, ()) } fun p_96 =>
  Expr.let_
    { sig := [i64, i64], code := OpCode.add i64,
      args := (Arg.var (kPtr + BitVec.ofNat 64 (4 * E.oClSz)), Arg.var p_96.fst, ()) } fun p_97 =>
  Expr.load i32 (Arg.var p_97.fst) fun ld_8 =>
  Expr.let_
    { sig := [i32, i32], code := OpCode.and i32,
      args := (Arg.var ld_8, Arg.imm 16383, ()) } fun p_98 =>
  Expr.let_ { sig := [i32], code := OpCode.zext 32 64, args := (Arg.var ld_7, ()) } fun p_99 =>
  Expr.let_
    { sig := [i64, i64], code := OpCode.mul i64,
      args := (Arg.var p_99.fst, Arg.imm 4, ()) } fun p_100 =>
  Expr.let_
    { sig := [i64, i64], code := OpCode.add i64,
      args := (Arg.var (kPtr + BitVec.ofNat 64 (4 * E.oArena)), Arg.var p_100.fst, ()) }
    fun p_101 =>
  Expr.load i32 (Arg.var p_101.fst) fun ld_9 =>
  Expr.let_
    { sig := [i32, i32], code := OpCode.add i32,
      args := (Arg.var ld_7, Arg.imm 1, ()) } fun p_102 =>
  Expr.let_ { sig := [i32], code := OpCode.zext 32 64, args := (Arg.var p_102.fst, ()) }
    fun p_103 =>
  Expr.let_
    { sig := [i64, i64], code := OpCode.mul i64,
      args := (Arg.var p_103.fst, Arg.imm 4, ()) } fun p_104 =>
  Expr.let_
    { sig := [i64, i64], code := OpCode.add i64,
      args := (Arg.var (kPtr + BitVec.ofNat 64 (4 * E.oArena)), Arg.var p_104.fst, ()) }
    fun p_105 =>
  Expr.load i32 (Arg.var p_105.fst) fun ld_10 =>
  Expr.let_
    { sig := [i32, i32], code := OpCode.xor i32,
      args := (Arg.var ld_9, Arg.var ld_10, ()) } fun p_106 =>
  Expr.let_
    { sig := [i32, i32], code := OpCode.xor i32,
      args := (Arg.var p_106.fst, Arg.var lit, ()) } fun p_107 =>
  Expr.group (sig := [[]])
    (fun _Js_3 => Blocks.cons (fun _p_108 =>
      Expr.group (sig := [[i32, i32, i32]])
        (fun _Js_4 => Blocks.cons (fun p_109 =>
          Expr.let_
            { sig := [i32, i32], code := OpCode.cmp CmpOp.eq i32 Ty.bool rfl,
              args := (Arg.var p_109.snd.fst, Arg.imm 4294967295, ()) } fun p_110 =>
          Expr.jnz (Arg.var p_110.fst)
            (k1FlipTailWalkExpr B E kPtr w prev nxt visits1 ticks1)
            (k1FlipRelocDoExpr L1 E kPtr lit prev w nxt visits1 ticks1
              ld_7 p_107.fst p_109.snd.fst p_109.snd.snd.fst)) Blocks.nil)
        fun Js => k1FlipScanExpr Js.fst E kPtr lit ld_7 p_98.fst) Blocks.nil)
    fun Js =>
    Expr.let_
      { sig := [i32, i32], code := OpCode.cmp CmpOp.ne i32 Ty.bool rfl,
        args := (Arg.var p_107.fst, Arg.var lit, ()) } fun p =>
    Expr.jnz (Arg.var p.fst)
      (Expr.let_ { sig := [i32], code := OpCode.zext 32 64, args := (Arg.var p_107.fst, ()) }
        fun p =>
      Expr.let_
        { sig := [i64, i64], code := OpCode.add i64,
          args := (Arg.var (kPtr + BitVec.ofNat 64 (4 * E.oVals)), Arg.var p.fst, ()) } fun p =>
      Expr.load i8 (Arg.var p.fst) fun ld_11 =>
      Expr.let_ { sig := [i32], code := OpCode.trunc 32 8, args := (Arg.imm 1, ()) } fun p =>
      Expr.let_ { sig := [i8], code := OpCode.zext 8 32, args := (Arg.var ld_11, ()) } fun p_108 =>
      Expr.let_ { sig := [i8], code := OpCode.zext 8 32, args := (Arg.var p.fst, ()) } fun p =>
      Expr.let_
        { sig := [i32, i32], code := OpCode.cmp CmpOp.eq i32 Ty.bool rfl,
          args := (Arg.var p_108.fst, Arg.var p.fst, ()) } fun p =>
      Expr.jnz (Arg.var p.fst)
        (Expr.jump L1 (Arg.var nxt, Arg.var w, Arg.var visits1, Arg.var ticks1, ()))
        (Expr.jump Js.fst ()))
      (Expr.jump Js.fst ())

public theorem k1_flip_reloc {Γ : Env} {Q : Post [.bool]} {X : XPost}
    {E : KittenSub} {P : (Nat → Bool) → Prop} {kPtr : BitVec 64} {ks ksW : KittenState}
    {lit prev w nxt : BitVec 32} {visits1 ticks1 : BitVec 64}
    {chains : List (List Nat)} {wslot : Nat → Nat} {done todo' : List Nat}
    {Rfr : Mem 64 → Prop} {m : Mem 64}
    (L1 : Cont [i32, i32, i64, i64])
    (B : Cont [i32, i32, i64, i64, Ty.bool])
    (hE : E.Valid) (hinvW : KittenInv E.cap P ksW) (w_mv : ksW.max_v = E.mv32)
    (w_nv : ksW.nv = ks.nv) (w_tl : kittenTailEq E.cap ks ksW)
    (w_na : ksW.nassump = ks.nassump) (w_as : ksW.assump = ks.assump)
    (w_va : ksW.vals = ks.vals) (w_la : ksW.lvlArr = ks.lvlArr) (w_nq : ksW.neq = ks.neq)
    (hlit_ltW : lit.toNat < 2 * ksW.nv.toNat)
    (_hw_ne : w ≠ 0xFFFFFFFF#32) (hw_len : w.toNat < ksW.wnext.length)
    (hnxt : nxt = ksW.wnext[w.toNat]?.getD 0#32)
    (htail_wc : KittenWChain ksW.wnext nxt todo')
    (hwc : K1WChainCursor ksW lit.toNat chains wslot done (w.toNat :: todo') prev w)
    (hwc_unfold : w.toNat < 2 * ksW.nc.toNat ∧ w.toNat < 2 * E.maxCl ∧
      (w >>> (1 : Nat)).toNat = w.toNat / 2 ∧ wslot w.toNat < 2 ∧
      2 ≤ kittenClauseSize ksW (w.toNat / 2) ∧
      (ksW.arena[kittenClauseOff ksW (w.toNat / 2) + wslot w.toNat]?.getD 0#32).toNat = lit.toNat)
    (hm : K1FlipMem E kPtr ksW Rfr m)
    (hB : ∀ (bst : BitVec 32 × BitVec 32 × BitVec 64 × BitVec 64 × Bool × KittenState) m',
      (KittenInv E.cap P bst.2.2.2.2.2 ∧
      bst.2.2.2.2.2.nv = ks.nv ∧ kittenTailEq E.cap ks bst.2.2.2.2.2 ∧
      bst.2.2.2.2.2.nassump = ks.nassump ∧ bst.2.2.2.2.2.assump = ks.assump ∧
      bst.2.2.2.2.2.vals = ks.vals ∧ bst.2.2.2.2.2.lvlArr = ks.lvlArr ∧
      bst.2.2.2.2.2.neq = ks.neq ∧ bst.2.2.2.2.2.max_v = E.mv32 ∧
      K1FlipMem E kPtr bst.2.2.2.2.2 Rfr m') →
      B (bst.2.1, bst.1, bst.2.2.1, bst.2.2.2.1, bst.2.2.2.2.1, ()) m')
    (hL1 : ∀ (st' : K1FlipL1St) m',
      st'.todo.length < (w.toNat :: todo').length →
      (K1WChainCursor st'.ks lit.toNat st'.chains st'.wslot st'.done st'.todo st'.prev st'.w ∧
        KittenInv E.cap P st'.ks ∧ st'.ks.nv = ks.nv ∧
        kittenTailEq E.cap ks st'.ks ∧
        st'.ks.nassump = ks.nassump ∧ st'.ks.assump = ks.assump ∧
        st'.ks.vals = ks.vals ∧ st'.ks.lvlArr = ks.lvlArr ∧
        st'.ks.neq = ks.neq ∧ st'.ks.max_v = E.mv32 ∧
        K1FlipMem E kPtr st'.ks Rfr m') →
      L1 (st'.w, st'.prev, st'.visits, st'.ticks, ()) m') :
    wp Γ Q X (k1FlipRelocExpr L1 B E kPtr lit prev w nxt visits1 ticks1) m := by
  have hev := kittenSub_effV_bounds hE; have hmc_b := kittenSub_maxCl_bounds hE
  have hac_b := kittenSub_acap_bounds hE
  have hshW := kittenInv_shapes_at hE hinvW w_mv
  have hclW := kittenInv_clauses_at hE hinvW w_mv
  have hnvW := hclW.nv_le; have hncW := hclW.nc_le
  rcases hwc_unfold with ⟨hw0_2nc, hw0_2mc, hw_div2_nat, hws_lt, hsz_ge, har_slot⟩
  have hw_bn : BitVec.ofNat 32 w.toNat = w := by simp
  have hlit_bn : BitVec.ofNat 32 lit.toNat = lit := by simp
  have hw_div2 : (BitVec.ofNat 32 w.toNat >>> (1 : Nat)).toNat = w.toNat / 2 := by
    rw [hw_bn]; exact hw_div2_nat
  have hcid_lt : w.toNat / 2 < ksW.nc.toNat := by omega
  have hcid_co : (w >>> (1 : Nat)).toNat < ksW.clOff.length := by
    rw [hshW.clOff_len, hw_div2_nat]; omega
  have hcid_co_bv : (w >>> (1 : BitVec 32)).toNat < ksW.clOff.length := hcid_co
  have hcid_cs : (w >>> (1 : Nat)).toNat < ksW.clSz.length := by
    rw [hshW.clSz_len, hw_div2_nat]; omega
  have hcid_cs_bv : (w >>> (1 : BitVec 32)).toNat < ksW.clSz.length := hcid_cs
  obtain ⟨har_ok, hother_nv, _, hother_mv2, hoff0_cap, hoff1_cap, hxor_other⟩ :=
    k1_nonbin_setup hE hinvW w_mv hcid_lt hsz_ge hws_lt hlit_ltW har_slot
  let off := ksW.clOff[(w >>> (1 : Nat)).toNat]'hcid_co
  have hoff_eq : off = ksW.clOff[w.toNat / 2]?.getD 0#32 := by
    dsimp only [off]; rw [← hw_div2_nat, List.getElem?_eq_getElem hcid_co, Option.getD_some]
  have hoff_nat : off.toNat = kittenClauseOff ksW (w.toNat / 2) := by
    rw [hoff_eq]; rfl
  have hoff_ar0 : off.toNat < ksW.arena.length := by
    rw [hshW.arena_len, hoff_nat]; exact hoff0_cap
  have hoff1_nat : (off + 1#32).toNat = off.toNat + 1 := by
    unfold dimacsBound at hac_b; rw [← hoff_nat] at hoff1_cap; grind
  have hoff_ar1 : (off + 1#32).toNat < ksW.arena.length := by
    rw [hshW.arena_len, hoff1_nat, hoff_nat]; exact hoff1_cap
  let other := ksW.arena[kittenClauseOff ksW (w.toNat / 2) + (wslot w.toNat ^^^ 1)]?.getD 0#32
  have hxor_eq : ((ksW.arena[off.toNat]'hoff_ar0) ^^^ (ksW.arena[(off + 1#32).toNat]'hoff_ar1) ^^^
      lit) = other := by
    have ha0 : ksW.arena[off.toNat]'hoff_ar0 =
        ksW.arena[kittenClauseOff ksW (w.toNat / 2)]?.getD 0#32 := by
      rw [← hoff_nat, List.getElem?_eq_getElem hoff_ar0, Option.getD_some]
    have ha1 : ksW.arena[(off + 1#32).toNat]'hoff_ar1 =
        ksW.arena[kittenClauseOff ksW (w.toNat / 2) + 1]?.getD 0#32 := by
      rw [← hoff_nat, ← hoff1_nat, List.getElem?_eq_getElem hoff_ar1, Option.getD_some]
    rw [ha0, ha1, ← hlit_bn]; exact hxor_other
  have hshl_w : (w <<< (1 : BitVec 32)).toNat = 2 * w.toNat := by grind
  have hshl_w1 : ((w <<< (1 : BitVec 32)) + 1#32).toNat = 2 * w.toNat + 1 := by grind
  have hwl_eq : ksW.wnext.length = ksW.wblit.length :=
    hshW.wnext_len.trans hshW.wblit_len.symm
  dsimp only [K1FlipMem] at hm
  dsimp only [k1FlipRelocExpr]
  sym =>
    fsteps_nogrp
    ftactic =>
      have hoth_cast : (ksW.arena[(ksW.clOff[(w >>> (1 : Nat)).toNat]'hcid_co).toNat]'hoff_ar0 ^^^
          ksW.arena[(ksW.clOff[(w >>> (1 : Nat)).toNat]'hcid_co + 1#32).toNat]'hoff_ar1 ^^^
          lit) = other := hxor_eq
      rw [hoth_cast]
      refine wp_join0 (fun m2 => m2 = m) ?_ ?_
      · intro _Js3 m2 hm2
        rw [hm2, Blocks.get_here]
        refine wp_join_group (ts := [i32, i32, i32])
          (fun (b : Tup Val [i32, i32, i32]) mb => mb = m ∧ (b.2.1 = 0xFFFFFFFF#32 ∨
            (2 ≤ b.2.1.toNat ∧ b.2.1.toNat < kittenClauseSize ksW (w.toNat / 2) ∧
              b.2.2.1 = ksW.arena[(ksW.clOff[w.toNat / 2]?.getD 0#32).toNat + b.2.1.toNat]?.getD
                0#32 ∧
              b.2.2.1 ≠ lit ∧ ksW.vals[b.2.2.1.toNat]? = some 1#8)))
          ?_ ?_
        · rintro B2 ⟨_, ri, repl, ⟨⟩⟩ mb ⟨hmb, hbrk⟩
          subst mb
          dsimp only at hbrk ⊢
          rw [Blocks.get_here]
          sym =>
            fsteps_nogrp
            · ftactic =>
                exact k1_flip_tail_walk B hE hshW htail_wc hm fun vis' =>
                  hB (prev, w, vis', ticks1, false, ksW) m
                    ⟨hinvW, w_nv, w_tl, w_na, w_as, w_va, w_la, w_nq, w_mv, hm⟩
            · ftactic =>
                have hri_ne : ri ≠ 0xFFFFFFFF#32 := by assumption
                obtain ⟨hri_ge, hri_lt, hrepl_eq, hrepl_ne, _⟩ := hbrk.resolve_left hri_ne
                obtain ⟨hri_cap, hri_lit⟩ := har_ok ri.toNat hri_lt
                exact k1_flip_reloc_do L1 hE hinvW w_mv w_nv w_tl w_na w_as w_va w_la w_nq
                  hlit_ltW hw_len hnxt hwc hw0_2mc hw_div2_nat hoff_eq hoff_ar0 hoff_ar1
                  hoff1_nat hoff1_cap rfl hri_ge hri_lt hri_cap hri_lit hrepl_eq hrepl_ne hm hL1
        · exact fun Js4 hB2 => k1_flip_scan Js4 hE hinvW w_mv hcid_lt
            (by rw [← hw_div2_nat, List.getElem?_eq_getElem hcid_co, Option.getD_some])
            (by rw [← hw_div2_nat, List.getElem?_eq_getElem hcid_cs, Option.getD_some]; rfl)
            hsz_ge har_ok hm hB2
      · intro _Js3 hJs3
        have hoth_vals : other.toNat < ksW.vals.length := by rw [hshW.vals_len]; exact hother_mv2
        have hm_v := hm
        rw [k1f_pull2] at hm_v
        clear hm
        sym =>
          fsteps_nogrp
          · ftactic =>
              have hsk : K1WChainCursor ksW lit.toNat chains wslot (done ++ [w.toNat]) todo' w
                  nxt := by
                rw [hnxt]
                simpa only [hw_bn] using k1WatchSkip_cursor hE hshW
                  (by simpa only [hw_bn] using hwc) hw_len
              rw [← k1f_pull2] at hm_v
              exact hL1 ⟨w, nxt, visits1, ticks1, done ++ [w.toNat], todo', ksW, chains, wslot⟩
                m (by simp) ⟨hsk, hinvW, w_nv, w_tl, w_na, w_as, w_va, w_la, w_nq, w_mv, hm_v⟩
          · ftactic => exact rfl
          · ftactic => exact rfl

end LeanQbe.T.Examples.Kissat.Proofs.Kitten
