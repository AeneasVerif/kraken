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
  array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oAssump)) ks.assump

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
                (array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oArena)) ks.arena ⋆
                  (kittenFlipRest E kPtr ks ⋆ R))))))))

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

private theorem k1f_pull_wh_wl {A0 A1 A2 A3 A4 R : Mem 64 → Prop} :
    (A0 ⋆ (A1 ⋆ (A2 ⋆ (A3 ⋆ (A4 ⋆ R))))) = (A3 ⋆ (A4 ⋆ (A0 ⋆ (A1 ⋆ (A2 ⋆ R))))) := by
  rw [k1f_pull4, k1f_pull4 (A0 := A4)]

private theorem k1f_pull_v_wl {A0 A1 A2 A3 A4 R : Mem 64 → Prop} :
    (A0 ⋆ (A1 ⋆ (A2 ⋆ (A3 ⋆ (A4 ⋆ R))))) = (A2 ⋆ (A4 ⋆ (A0 ⋆ (A1 ⋆ (A3 ⋆ R))))) := by
  rw [k1f_pull4, k1f_pull3 (A0 := A4)]

private theorem k1f_pull7 {A0 A1 A2 A3 A4 A5 A6 A7 R : Mem 64 → Prop} :
    (A0 ⋆ (A1 ⋆ (A2 ⋆ (A3 ⋆ (A4 ⋆ (A5 ⋆ (A6 ⋆ (A7 ⋆ R)))))))) =
      (A7 ⋆ (A0 ⋆ (A1 ⋆ (A2 ⋆ (A3 ⋆ (A4 ⋆ (A5 ⋆ (A6 ⋆ R)))))))) := by
  rw [k1f_pull4 (A0 := A3), k1f_pull2 (A0 := A1), k1f_pull1]

private theorem k1f_pull9 {A0 A1 A2 A3 A4 A5 A6 A7 A8 A9 R : Mem 64 → Prop} :
    (A0 ⋆ (A1 ⋆ (A2 ⋆ (A3 ⋆ (A4 ⋆ (A5 ⋆ (A6 ⋆ (A7 ⋆ (A8 ⋆ (A9 ⋆ R)))))))))) =
      (A9 ⋆ (A0 ⋆ (A1 ⋆ (A2 ⋆ (A3 ⋆ (A4 ⋆ (A5 ⋆ (A6 ⋆ (A7 ⋆ (A8 ⋆ R)))))))))) := by
  rw [k1f_pull4 (A0 := A5), k1f_pull4 (A0 := A1), k1f_pull1]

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

public theorem k1_flip_post_sep_in (E A K R : Mem 64 → Prop) :
    ((E ⋆ (A ⋆ K)) ⋆ R) = (K ⋆ (A ⋆ (E ⋆ R))) := by
  rw [sep_assoc E (A ⋆ K) R, sep_assoc A K R, k1f_pull1, sep_comm E (K ⋆ R),
    sep_assoc K R E, sep_comm R E, ← sep_assoc A K, sep_comm A K, sep_assoc K]

public theorem k1_flip_post_sep_out (E A K R : Mem 64 → Prop) :
    (K ⋆ (A ⋆ (E ⋆ R))) = ((E ⋆ (A ⋆ K)) ⋆ R) :=
  (k1_flip_post_sep_in E A K R).symm

public theorem k1_flip_post {P : (Nat → Bool) → Prop} {h : FullHdr} {hp : BitVec 64}
    {avail maxV : Nat} {scr : List (BitVec 32)} {R : Mem 64 → Prop} {Q : Post [.bool]}
    (hhdr : KittenHdrOk h hp avail maxV) (hscr_len : scr.length = h.scratch_cap.toNat)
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
  have hL : L.Valid := kittenLayoutOfCap_valid hhdr.scr_ge hhdr.scratch_cap_lt
  have hE : E.Valid := kittenSubOf_valid hL ks.max_v.toNat
  have hinvE : KittenInv E.cap P ks' := by rwa [kittenSubOf_cap]
  have hsh' : ks'.ShapesOk E := kittenInv_shapes_at hE hinvE hmv'
  have hmK : (kittenMem E (L.kPtr h.scratch_buf) ks' ⋆
      (array (t := i32) h.scratch_buf (scr.take L.k6Base) ⋆ (Eq (h.At hp) ⋆ R))) m' := by
    rwa [kittenMem_eq_flip_fr]
  have hL_scr : L.scrLen = h.scratch_cap.toNat := kittenLayoutOfCap_scrLen hhdr.scr_ge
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
  have hm := kittenLayout_mv32_toNat hL
  have hmv_b := hL.2.1; have hscr_lt := kittenLayout_scr_lt hL
  unfold dimacsBound KittenLayout.scrLen KittenLayout.k6Base KittenLayout.k6Fixed at *
  have hsl : (L.mv32 <<< (1 : BitVec 32)).toNat = 2 * L.maxV := by
    simp [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, hm]; omega
  unfold KittenLayout.kPtr KittenLayout.k6Base; congr 1
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_mul, BitVec.toNat_setWidth, BitVec.toNat_add, BitVec.toNat_ofNat, hsl]
  rw [Nat.mod_eq_of_lt (by omega : 1280 < 2 ^ 32),
    Nat.mod_eq_of_lt (by omega : 1280 + 2 * L.maxV < 2 ^ 32),
    Nat.mod_eq_of_lt (by omega : 1280 + 2 * L.maxV < 2 ^ 64),
    show (4 : BitVec 64).toNat = 4 from rfl,
    Nat.mod_eq_of_lt (by omega : (1280 + 2 * L.maxV) * 4 < 2 ^ 64),
    Nat.mod_eq_of_lt (by omega : 4 * (1280 + 2 * L.maxV) < 2 ^ 64)]
  omega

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
    b = BitVec.ofNat 8 n := by
  have h1 := congrArg BitVec.toNat h
  have hlt := b.isLt
  rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
    Nat.mod_eq_of_lt (by omega)] at h1
  exact BitVec.eq_of_toNat_eq (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn]; exact h1)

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

private theorem k1_flip_scan {Γ : Env} {Q : Post [.bool]} {X : XPost}
    {E : KittenSub} {P : (Nat → Bool) → Prop} {kPtr : BitVec 64} {ksW : KittenState}
    {lit w off sz : BitVec 32} {Rfr : Mem 64 → Prop} {m : Mem 64}
    (B2 : Cont [i32, i32, i32])
    (hE : E.Valid) (hinvW : KittenInv E.cap P ksW) (w_mv : ksW.max_v = E.mv32)
    (hw0_nc : w.toNat / 2 < ksW.nc.toNat)
    (hoff : off = ksW.clOff[w.toNat / 2]?.getD 0#32)
    (hsz : sz = ksW.clSz[w.toNat / 2]?.getD 0#32)
    (hsz_ge : 2 ≤ kittenClauseSize ksW (w.toNat / 2))
    (har_ok : ∀ idx < kittenClauseSize ksW (w.toNat / 2),
      kittenClauseOff ksW (w.toNat / 2) + idx < E.acap ∧
      (ksW.arena[kittenClauseOff ksW (w.toNat / 2) + idx]?.getD 0#32).toNat < 2 * ksW.nv.toNat)
    (hm : K1FlipMem E kPtr ksW Rfr m)
    (hB2 : ∀ b m', (m' = m ∧ (b.2.1 = 0xFFFFFFFF#32 ∨
      (2 ≤ b.2.1.toNat ∧ b.2.1.toNat < (ksW.clSz[w.toNat / 2]?.getD 0#32).toNat ∧
        b.2.2.1 = ksW.arena[(ksW.clOff[w.toNat / 2]?.getD 0#32).toNat + b.2.1.toNat]?.getD 0#32 ∧
        b.2.2.1 ≠ lit ∧ ksW.vals[b.2.2.1.toNat]? = some 1#8))) → B2 b m') :
    wp Γ Q X (k1FlipScanExpr B2 E kPtr lit off sz) m := by
  have hev := kittenSub_effV_bounds hE; have hmc_b := kittenSub_maxCl_bounds hE
  have hac_b := kittenSub_acap_bounds hE
  have hshW := kittenInv_shapes_at hE hinvW w_mv
  have hclW := kittenInv_clauses_at hE hinvW w_mv
  have hnvW := hclW.nv_le; have hncW := hclW.nc_le
  have hcid_co : w.toNat / 2 < ksW.clOff.length := by rw [hshW.clOff_len]; omega
  have hcid_cs : w.toNat / 2 < ksW.clSz.length := by rw [hshW.clSz_len]; omega
  dsimp only [k1FlipScanExpr]
  subst hoff hsz
  let sz := ksW.clSz[w.toNat / 2]?.getD 0#32
  let off := ksW.clOff[w.toNat / 2]?.getD 0#32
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
            have hco_eq : off.toNat = kittenClauseOff ksW (w.toNat / 2) := rfl
            change off.toNat + r.toNat < E.acap at hr_cap
            rw [BitVec.toNat_add, Nat.mod_eq_of_lt (by omega)]
          have hr_ar : (off + r).toNat < ksW.arena.length := by
            rw [hshW.arena_len, hco]; exact hr_cap
          have hcand_mv2 : (ksW.arena[(off + r).toNat]'hr_ar).toNat < ksW.vals.length := by
            rw [hshW.vals_len]; have := har_ok r.toNat hr_lt
            have har_g : ksW.arena[(off + r).toNat]?.getD 0#32 =
                ksW.arena[(off + r).toNat]'hr_ar := by
              rw [List.getElem?_eq_getElem hr_ar, Option.getD_some]
            have : (ksW.arena[(off + r).toNat]'hr_ar).toNat < 2 * ksW.nv.toNat := by
              rw [← har_g, hco]; exact hr_lit
            omega
          have hr1_wrap : (r + 1#32).toNat = r.toNat + 1 := by
            have := (hclW.cl_wf (w.toNat / 2) hw0_nc).2.1
            have := hclW.alen_le; unfold dimacsBound at hac_b
            have : sz.toNat < 2 ^ 28 := by change kittenClauseSize ksW (w.toNat / 2) < 2 ^ 28; omega
            rw [BitVec.toNat_add, show (1#32 : BitVec 32).toNat = 1 from rfl,
              Nat.mod_eq_of_lt (by omega)]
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

private theorem k1_flip_reloc_stores {Γ : Env} {Q : Post [.bool]} {X : XPost}
    {E : KittenSub} {kPtr : BitVec 64} {clOffVal wSlot ri repl lit : BitVec 32}
    {ar : List (BitVec 32)} {Rtail : Mem 64 → Prop} {m : Mem 64}
    {k : Expr Val Cont [.bool]}
    (h1 : (clOffVal + wSlot).toNat < ar.length)
    (h2 : (clOffVal + ri).toNat < (ar.set (clOffVal + wSlot).toNat repl).length)
    (hm : (array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oArena)) ar ⋆ Rtail) m)
    (hk : ∀ m',
      (array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oArena))
        ((ar.set (clOffVal + wSlot).toNat repl).set (clOffVal + ri).toNat lit) ⋆ Rtail) m' →
      wp Γ Q X k m') :
    wp Γ Q X
      (Expr.store (Arg.var (t := i32) repl)
        (Arg.var (kPtr + BitVec.ofNat 64 (4 * E.oArena) +
          BitVec.setWidth 64 (clOffVal + wSlot) * 4))
        (Expr.let_
          { sig := [i32, i32], code := OpCode.add i32,
            args := (Arg.var clOffVal, Arg.var ri, ()) } fun p_104 =>
          Expr.let_
            { sig := [i32], code := OpCode.zext 32 64, args := (Arg.var p_104.fst, ()) }
            fun p_105 =>
          Expr.let_
            { sig := [i64, i64], code := OpCode.mul i64,
              args := (Arg.var p_105.fst, Arg.imm 4, ()) } fun p_106 =>
          Expr.let_
            { sig := [i64, i64], code := OpCode.add i64,
              args := (Arg.var (kPtr + BitVec.ofNat 64 (4 * E.oArena)), Arg.var p_106.fst, ()) }
            fun p_107 =>
          Expr.store (Arg.var (t := i32) lit) (Arg.var p_107.fst) k)) m := by
  sym =>
    fsteps_nogrp
    ftactic =>
      rename_i p1_h _ _ _ _ p2_h _ hm_out
      rw [p2_h, p1_h] at hm_out
      exact hk _ hm_out

private theorem k1_flip_reloc_wsteps {Γ : Env} {Q : Post [.bool]} {X : XPost}
    {E : KittenSub} {kPtr : BitVec 64} {w repl otherVal : BitVec 32}
    {wh wl : List (BitVec 32)} {Rtail : Mem 64 → Prop} {m : Mem 64}
    {k : Expr Val Cont [.bool]}
    (hwh : repl.toNat < wh.length)
    (hev : (w <<< (1 : BitVec 32)).toNat < wl.length)
    (hod : ((w <<< (1 : BitVec 32)) + 1#32).toNat <
      (wl.set (w <<< (1 : BitVec 32)).toNat (wh[repl.toNat]'hwh)).length)
    (hm : (array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oWHead)) wh ⋆
      (array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oWLink)) wl ⋆ Rtail)) m)
    (hk : ∀ m',
      (array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oWHead)) (wh.set repl.toNat w) ⋆
        (array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oWLink))
          ((wl.set (w <<< (1 : BitVec 32)).toNat (wh[repl.toNat]'hwh)).set
            ((w <<< (1 : BitVec 32)) + 1#32).toNat otherVal) ⋆ Rtail)) m' →
      wp Γ Q X k m') :
    wp Γ Q X
      (Expr.let_
        { sig := [i32], code := OpCode.zext 32 64, args := (Arg.var (w <<< (1 : BitVec 32)), ()) }
        fun p =>
        Expr.let_
          { sig := [i64, i64], code := OpCode.mul i64, args := (Arg.var p.fst, Arg.imm 4, ()) }
          fun p =>
        Expr.let_
          { sig := [i64, i64], code := OpCode.add i64,
            args := (Arg.var (kPtr + BitVec.ofNat 64 (4 * E.oWLink)), Arg.var p.fst, ()) } fun p =>
        Expr.let_ { sig := [i32], code := OpCode.zext 32 64, args := (Arg.var repl, ()) }
          fun p_108 =>
        Expr.let_
          { sig := [i64, i64], code := OpCode.mul i64, args := (Arg.var p_108.fst, Arg.imm 4, ()) }
          fun p_109 =>
        Expr.let_
          { sig := [i64, i64], code := OpCode.add i64,
            args := (Arg.var (kPtr + BitVec.ofNat 64 (4 * E.oWHead)), Arg.var p_109.fst, ()) }
          fun p_110 =>
        Expr.load i32 (Arg.var p_110.fst) fun ld_10 =>
        Expr.store (Arg.var ld_10) (Arg.var p.fst)
          (Expr.let_
            { sig := [i32, i32], code := OpCode.add i32,
              args := (Arg.var (w <<< (1 : BitVec 32)), Arg.imm 1, ()) } fun p =>
          Expr.let_ { sig := [i32], code := OpCode.zext 32 64, args := (Arg.var p.fst, ()) }
            fun p =>
          Expr.let_
            { sig := [i64, i64], code := OpCode.mul i64, args := (Arg.var p.fst, Arg.imm 4, ()) }
            fun p =>
          Expr.let_
            { sig := [i64, i64], code := OpCode.add i64,
              args := (Arg.var (kPtr + BitVec.ofNat 64 (4 * E.oWLink)), Arg.var p.fst, ()) }
            fun p =>
          Expr.store (Arg.var (t := i32) otherVal) (Arg.var p.fst)
            (Expr.let_
              { sig := [i32], code := OpCode.zext 32 64, args := (Arg.var repl, ()) } fun p =>
            Expr.let_
              { sig := [i64, i64], code := OpCode.mul i64, args := (Arg.var p.fst, Arg.imm 4, ()) }
              fun p =>
            Expr.let_
              { sig := [i64, i64], code := OpCode.add i64,
                args := (Arg.var (kPtr + BitVec.ofNat 64 (4 * E.oWHead)), Arg.var p.fst, ()) }
              fun p =>
            Expr.store (Arg.var (t := i32) w) (Arg.var p.fst) k))) m := by
  sym =>
    fsteps_nogrp
    ftactic =>
      sym =>
        fsteps_nogrp
        ftactic =>
          rename_i pk2_h _ _ _ _ pk1_h _ _ _ _ pk0_h _ hm_out
          rw [pk0_h, pk1_h, pk2_h] at hm_out
          exact hk _ hm_out

private theorem k1_flip_reloc_unlink {Γ : Env} {Q : Post [.bool]} {X : XPost}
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

private theorem k1_flip_reloc_keep_steps {Γ : Env} {Q : Post [.bool]} {X : XPost}
    {E : KittenSub} {kPtr : BitVec 64} {w lit otherVal : BitVec 32}
    {vals : List (BitVec 8)} {wl : List (BitVec 32)} {Rtail : Mem 64 → Prop} {m : Mem 64}
    {Js3 : Cont []} {k : Expr Val Cont [.bool]}
    (hoth_vals : otherVal.toNat < vals.length)
    (hw_wl_odd : ((w <<< (1 : BitVec 32)) + 1#32).toNat < wl.length)
    (hm : (array (t := i8) (kPtr + BitVec.ofNat 64 (4 * E.oVals)) vals ⋆
      (array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oWLink)) wl ⋆ Rtail)) m)
    (hJs3 : Js3 () m)
    (hk : ∀ m',
      (array (t := i8) (kPtr + BitVec.ofNat 64 (4 * E.oVals)) vals ⋆
        (array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oWLink))
          (wl.set ((w <<< (1 : BitVec 32)) + 1#32).toNat otherVal) ⋆ Rtail)) m' →
      wp Γ Q X k m') :
    wp Γ Q X
      (Expr.let_
        { sig := [i32, i32], code := OpCode.cmp CmpOp.ne i32 Ty.bool rfl,
          args := (Arg.var otherVal, Arg.var lit, ()) } fun p =>
        Expr.jnz (Arg.var p.fst)
          (Expr.let_ { sig := [i32], code := OpCode.zext 32 64, args := (Arg.var otherVal, ()) }
            fun p =>
            Expr.let_
              { sig := [i64, i64], code := OpCode.add i64,
                args := (Arg.var (kPtr + BitVec.ofNat 64 (4 * E.oVals)), Arg.var p.fst, ()) }
              fun p =>
            Expr.load i8 (Arg.var p.fst) fun ld_10 =>
            Expr.let_ { sig := [i32], code := OpCode.trunc 32 8, args := (Arg.imm 1, ()) } fun p =>
            Expr.let_ { sig := [i8], code := OpCode.zext 8 32, args := (Arg.var ld_10, ()) }
              fun p_97 =>
            Expr.let_ { sig := [i8], code := OpCode.zext 8 32, args := (Arg.var p.fst, ()) }
              fun p =>
            Expr.let_
              { sig := [i32, i32], code := OpCode.cmp CmpOp.eq i32 Ty.bool rfl,
                args := (Arg.var p_97.fst, Arg.var p.fst, ()) } fun p =>
            Expr.jnz (Arg.var p.fst)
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
                  args := (Arg.var (kPtr + BitVec.ofNat 64 (4 * E.oWLink)), Arg.var p.fst, ()) }
                fun p =>
              Expr.store (Arg.var (t := i32) otherVal) (Arg.var p.fst) k)
              (Expr.jump Js3 ()))
          (Expr.jump Js3 ())) m := by
  sym =>
    fsteps_nogrp
    · ftactic =>
        sym =>
          fsteps_nogrp
          · ftactic =>
              rw [k1f_pull1] at hm
              sym =>
                fsteps_nogrp
                ftactic =>
                  rename_i _ pk_h _ hm_k
                  rw [pk_h, show (w <<< 1#32) = w <<< (1 : Nat) from rfl] at hm_k
                  exact hk _ hm_k

/-! ## 4. Non-Binary Relocation Helper (`k1_flip_reloc`) -/

@[expose] public def k1FlipRelocExpr
    (L1 : Cont [i32, i32, i64, i64]) (B : Cont [i32, i32, i64, i64, Ty.bool])
    (E : KittenSub) (kPtr : BitVec 64) (lit prev w nxt : BitVec 32)
    (visits ticks : BitVec 64) : Expr Val Cont [.bool] :=
  (Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var ticks, Arg.imm 1, ()) }
    fun p_83 =>
    Expr.let_ { sig := [i32, i32], code := OpCode.lshr i32, args := (Arg.var w, Arg.imm 1, ()) }
      fun p_84 =>
    Expr.let_ { sig := [i32, i32], code := OpCode.and i32, args := (Arg.var w, Arg.imm 1, ()) }
      fun p_85 =>
    Expr.let_ { sig := [i32], code := OpCode.zext 32 64, args := (Arg.var p_84.fst, ()) }
      fun p_86 =>
    Expr.let_
      { sig := [i64, i64], code := OpCode.mul i64, args := (Arg.var p_86.fst, Arg.imm 4, ()) }
      fun p_87 =>
    Expr.let_
      { sig := [i64, i64], code := OpCode.add i64,
        args := (Arg.var (kPtr + BitVec.ofNat 64 (4 * E.oClOff)), Arg.var p_87.fst, ()) }
      fun p_88 =>
    Expr.load i32 (Arg.var p_88.fst) fun ld_7 =>
    Expr.let_ { sig := [i32], code := OpCode.zext 32 64, args := (Arg.var p_84.fst, ()) }
      fun p_89 =>
    Expr.let_
      { sig := [i64, i64], code := OpCode.mul i64, args := (Arg.var p_89.fst, Arg.imm 4, ()) }
      fun p_90 =>
    Expr.let_
      { sig := [i64, i64], code := OpCode.add i64,
        args := (Arg.var (kPtr + BitVec.ofNat 64 (4 * E.oClSz)), Arg.var p_90.fst, ()) } fun p_91 =>
    Expr.load i32 (Arg.var p_91.fst) fun _ld_8 =>
    Expr.let_
      { sig := [i32, i32], code := OpCode.xor i32, args := (Arg.var p_85.fst, Arg.imm 1, ()) }
      fun p_92 =>
    Expr.let_
      { sig := [i32, i32], code := OpCode.add i32, args := (Arg.var ld_7, Arg.var p_92.fst, ()) }
      fun p_93 =>
    Expr.let_ { sig := [i32], code := OpCode.zext 32 64, args := (Arg.var p_93.fst, ()) }
      fun p_94 =>
    Expr.let_
      { sig := [i64, i64], code := OpCode.mul i64, args := (Arg.var p_94.fst, Arg.imm 4, ()) }
      fun p_95 =>
    Expr.let_
      { sig := [i64, i64], code := OpCode.add i64,
        args := (Arg.var (kPtr + BitVec.ofNat 64 (4 * E.oArena)), Arg.var p_95.fst, ()) }
      fun p_96 =>
    Expr.load i32 (Arg.var p_96.fst) fun ld_9 =>
    Expr.group (sig := [[]])
      (fun _Js_3 => Blocks.cons (fun _p_97 =>
        Expr.group (sig := [[i32, i32, i32]])
          (fun _Js_4 => Blocks.cons (fun p_98 =>
            Expr.let_
              { sig := [i32, i32], code := OpCode.cmp CmpOp.eq i32 Ty.bool rfl,
                args := (Arg.var p_98.snd.fst, Arg.imm 4294967295, ()) } fun p_99 =>
            Expr.jnz (Arg.var p_99.fst)
              (Expr.jump B (Arg.var w, Arg.var prev, Arg.var (visits + 1#64),
                Arg.var p_83.fst, Arg.imm false, ()))
              (Expr.let_
                { sig := [i32, i32], code := OpCode.add i32,
                  args := (Arg.var ld_7, Arg.var p_85.fst, ()) } fun p_100 =>
              Expr.let_
                { sig := [i32], code := OpCode.zext 32 64, args := (Arg.var p_100.fst, ()) }
                fun p_101 =>
              Expr.let_
                { sig := [i64, i64], code := OpCode.mul i64,
                  args := (Arg.var p_101.fst, Arg.imm 4, ()) } fun p_102 =>
              Expr.let_
                { sig := [i64, i64], code := OpCode.add i64,
                  args := (Arg.var (kPtr + BitVec.ofNat 64 (4 * E.oArena)),
                    Arg.var p_102.fst, ()) } fun p_103 =>
              Expr.store (Arg.var p_98.snd.snd.fst) (Arg.var p_103.fst)
                (Expr.let_
                  { sig := [i32, i32], code := OpCode.add i32,
                    args := (Arg.var ld_7, Arg.var p_98.snd.fst, ()) } fun p_104 =>
                Expr.let_
                  { sig := [i32], code := OpCode.zext 32 64, args := (Arg.var p_104.fst, ()) }
                  fun p_105 =>
                Expr.let_
                  { sig := [i64, i64], code := OpCode.mul i64,
                    args := (Arg.var p_105.fst, Arg.imm 4, ()) } fun p_106 =>
                Expr.let_
                  { sig := [i64, i64], code := OpCode.add i64,
                    args := (Arg.var (kPtr + BitVec.ofNat 64 (4 * E.oArena)),
                      Arg.var p_106.fst, ()) } fun p_107 =>
                Expr.store (Arg.var (t := i32) lit) (Arg.var p_107.fst)
                  (Expr.group (sig := [[]])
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
                      Expr.let_
                        { sig := [i32], code := OpCode.zext 32 64,
                          args := (Arg.var p_98.snd.snd.fst, ()) } fun p_108 =>
                      Expr.let_
                        { sig := [i64, i64], code := OpCode.mul i64,
                          args := (Arg.var p_108.fst, Arg.imm 4, ()) } fun p_109 =>
                      Expr.let_
                        { sig := [i64, i64], code := OpCode.add i64,
                          args := (Arg.var (kPtr + BitVec.ofNat 64 (4 * E.oWHead)),
                            Arg.var p_109.fst, ()) } fun p_110 =>
                      Expr.load i32 (Arg.var p_110.fst) fun ld_10 =>
                      Expr.store (Arg.var ld_10) (Arg.var p.fst)
                        (Expr.let_
                          { sig := [i32, i32], code := OpCode.add i32,
                            args := (Arg.var (w <<< (1 : BitVec 32)), Arg.imm 1, ()) } fun p =>
                        Expr.let_
                          { sig := [i32], code := OpCode.zext 32 64, args := (Arg.var p.fst, ()) }
                          fun p =>
                        Expr.let_
                          { sig := [i64, i64], code := OpCode.mul i64,
                            args := (Arg.var p.fst, Arg.imm 4, ()) } fun p =>
                        Expr.let_
                          { sig := [i64, i64], code := OpCode.add i64,
                            args := (Arg.var (kPtr + BitVec.ofNat 64 (4 * E.oWLink)),
                              Arg.var p.fst, ()) } fun p =>
                        Expr.store (Arg.var ld_9) (Arg.var p.fst)
                          (Expr.let_
                            { sig := [i32], code := OpCode.zext 32 64,
                              args := (Arg.var p_98.snd.snd.fst, ()) } fun p =>
                          Expr.let_
                            { sig := [i64, i64], code := OpCode.mul i64,
                              args := (Arg.var p.fst, Arg.imm 4, ()) } fun p =>
                            Expr.let_
                              { sig := [i64, i64], code := OpCode.add i64,
                                args := (Arg.var (kPtr + BitVec.ofNat 64 (4 * E.oWHead)),
                                  Arg.var p.fst, ()) } fun p =>
                            Expr.store (Arg.var (t := i32) w) (Arg.var p.fst)
                              (Expr.jump L1 (Arg.var nxt, Arg.var prev,
                                Arg.var (visits + 1#64), Arg.var p_83.fst, ()))))) Blocks.nil)
                    fun Js =>
                    Expr.let_
                      { sig := [i32, i32], code := OpCode.cmp CmpOp.eq i32 Ty.bool rfl,
                        args := (Arg.var prev, Arg.imm 4294967295, ()) } fun p_108 =>
                    Expr.jnz (Arg.var p_108.fst)
                      (Expr.let_
                        { sig := [i32], code := OpCode.zext 32 64, args := (Arg.var lit, ()) }
                        fun p =>
                      Expr.let_
                        { sig := [i64, i64], code := OpCode.mul i64,
                          args := (Arg.var p.fst, Arg.imm 4, ()) } fun p =>
                      Expr.let_
                        { sig := [i64, i64], code := OpCode.add i64,
                          args := (Arg.var (kPtr + BitVec.ofNat 64 (4 * E.oWHead)),
                            Arg.var p.fst, ()) } fun p =>
                      Expr.store (Arg.var (t := i32) nxt)
                        (Arg.var p.fst)
                        (Expr.jump Js.fst ()))
                      (Expr.let_
                        { sig := [i32, i32], code := OpCode.shl i32,
                          args := (Arg.var prev, Arg.imm 1, ()) } fun p =>
                      Expr.let_
                        { sig := [i32], code := OpCode.zext 32 64, args := (Arg.var p.fst, ()) }
                        fun p =>
                      Expr.let_
                        { sig := [i64, i64], code := OpCode.mul i64,
                          args := (Arg.var p.fst, Arg.imm 4, ()) } fun p =>
                      Expr.let_
                        { sig := [i64, i64], code := OpCode.add i64,
                          args := (Arg.var (kPtr + BitVec.ofNat 64 (4 * E.oWLink)),
                            Arg.var p.fst, ()) } fun p =>
                      Expr.store (Arg.var (t := i32) nxt)
                        (Arg.var p.fst)
                        (Expr.jump Js.fst ())))))) Blocks.nil)
          fun Js =>
          k1FlipScanExpr Js.fst E kPtr lit ld_7 _ld_8) Blocks.nil)
      fun Js =>
      Expr.let_
        { sig := [i32, i32], code := OpCode.cmp CmpOp.ne i32 Ty.bool rfl,
          args := (Arg.var ld_9, Arg.var lit, ()) } fun p =>
      Expr.jnz (Arg.var p.fst)
        (Expr.let_ { sig := [i32], code := OpCode.zext 32 64, args := (Arg.var ld_9, ()) } fun p =>
          Expr.let_
            { sig := [i64, i64], code := OpCode.add i64,
              args := (Arg.var (kPtr + BitVec.ofNat 64 (4 * E.oVals)), Arg.var p.fst, ()) } fun p =>
          Expr.load i8 (Arg.var p.fst) fun ld_10 =>
          Expr.let_ { sig := [i32], code := OpCode.trunc 32 8, args := (Arg.imm 1, ()) } fun p =>
          Expr.let_ { sig := [i8], code := OpCode.zext 8 32, args := (Arg.var ld_10, ()) }
            fun p_97 =>
          Expr.let_ { sig := [i8], code := OpCode.zext 8 32, args := (Arg.var p.fst, ()) } fun p =>
          Expr.let_
            { sig := [i32, i32], code := OpCode.cmp CmpOp.eq i32 Ty.bool rfl,
              args := (Arg.var p_97.fst, Arg.var p.fst, ()) } fun p =>
          Expr.jnz (Arg.var p.fst)
            (Expr.let_
              { sig := [i32, i32], code := OpCode.add i32,
                args := (Arg.var (w <<< (1 : BitVec 32)), Arg.imm 1, ()) } fun p =>
            Expr.let_ { sig := [i32], code := OpCode.zext 32 64, args := (Arg.var p.fst, ()) }
              fun p =>
            Expr.let_
              { sig := [i64, i64], code := OpCode.mul i64,
                args := (Arg.var p.fst, Arg.imm 4, ()) }
              fun p =>
            Expr.let_
              { sig := [i64, i64], code := OpCode.add i64,
                args := (Arg.var (kPtr + BitVec.ofNat 64 (4 * E.oWLink)), Arg.var p.fst, ()) }
              fun p =>
            Expr.store (Arg.var ld_9) (Arg.var p.fst)
              (Expr.jump L1 (Arg.var nxt, Arg.var w,
                Arg.var (visits + 1#64), Arg.var p_83.fst, ())))
            (Expr.jump Js.fst ()))
        (Expr.jump Js.fst ()))

public theorem k1_flip_reloc {Γ : Env} {Q : Post [.bool]} {X : XPost}
    {E : KittenSub} {P : (Nat → Bool) → Prop} {kPtr : BitVec 64} {ks ksW : KittenState}
    {lit prev w nxt : BitVec 32} {visits ticks : BitVec 64}
    {chains : List (List Nat)} {done todo' : List Nat}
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
    (hwc : K1WChainCursor ksW lit.toNat chains done (w.toNat :: todo') prev w)
    (hwc_unfold : w.toNat < 2 * ksW.nc.toNat ∧ w.toNat < 2 * E.maxCl ∧
      (w >>> (1 : Nat)).toNat = w.toNat / 2 ∧ (w &&& 1#32).toNat = w.toNat % 2 ∧
      2 ≤ kittenClauseSize ksW (w.toNat / 2))
    (hnonbin : kittenClauseSize ksW (w.toNat / 2) ≠ 2)
    (hm : K1FlipMem E kPtr ksW Rfr m)
    (hB : ∀ (bst : BitVec 32 × BitVec 32 × BitVec 64 × BitVec 64 × Bool × KittenState) m',
      (KittenInv E.cap P bst.2.2.2.2.2 ∧
      bst.2.2.2.2.2.nv = ks.nv ∧ kittenTailEq E.cap ks bst.2.2.2.2.2 ∧
      bst.2.2.2.2.2.nassump = ks.nassump ∧ bst.2.2.2.2.2.assump = ks.assump ∧
      bst.2.2.2.2.2.vals = ks.vals ∧ bst.2.2.2.2.2.lvlArr = ks.lvlArr ∧
      bst.2.2.2.2.2.neq = ks.neq ∧ bst.2.2.2.2.2.max_v = E.mv32 ∧
      K1FlipMem E kPtr bst.2.2.2.2.2 Rfr m') →
      B (bst.2.1, bst.1, bst.2.2.1, bst.2.2.2.1, bst.2.2.2.2.1, ()) m')
    (hL1 : ∀ (st' : BitVec 32 × BitVec 32 × BitVec 64 × BitVec 64 ×
      List Nat × List Nat × KittenState × List (List Nat)) m',
      st'.2.2.2.2.2.1.length < (w.toNat :: todo').length →
      (K1WChainCursor st'.2.2.2.2.2.2.1 lit.toNat st'.2.2.2.2.2.2.2
          st'.2.2.2.2.1 st'.2.2.2.2.2.1 st'.1 st'.2.1 ∧
        KittenInv E.cap P st'.2.2.2.2.2.2.1 ∧ st'.2.2.2.2.2.2.1.nv = ks.nv ∧
        kittenTailEq E.cap ks st'.2.2.2.2.2.2.1 ∧
        st'.2.2.2.2.2.2.1.nassump = ks.nassump ∧ st'.2.2.2.2.2.2.1.assump = ks.assump ∧
        st'.2.2.2.2.2.2.1.vals = ks.vals ∧ st'.2.2.2.2.2.2.1.lvlArr = ks.lvlArr ∧
        st'.2.2.2.2.2.2.1.neq = ks.neq ∧ st'.2.2.2.2.2.2.1.max_v = E.mv32 ∧
        K1FlipMem E kPtr st'.2.2.2.2.2.2.1 Rfr m') →
      L1 (st'.2.1, st'.1, st'.2.2.1, st'.2.2.2.1, ()) m') :
    wp Γ Q X (k1FlipRelocExpr L1 B E kPtr lit prev w nxt visits ticks) m := by
  have hev := kittenSub_effV_bounds hE; have hmc_b := kittenSub_maxCl_bounds hE
  have hac_b := kittenSub_acap_bounds hE
  have hshW := kittenInv_shapes_at hE hinvW w_mv
  have hclW := kittenInv_clauses_at hE hinvW w_mv
  have hnvW := hclW.nv_le; have hncW := hclW.nc_le
  rcases hwc_unfold with ⟨hw0_2nc, hw0_2mc, hw_div2_nat, hw_mod2_nat, hsz_ge⟩
  have hw_bn : BitVec.ofNat 32 w.toNat = w := by simp
  have hw_div2 : (BitVec.ofNat 32 w.toNat >>> (1 : Nat)).toNat = w.toNat / 2 := by
    rw [hw_bn]; exact hw_div2_nat
  have hw_mod2 : (BitVec.ofNat 32 w.toNat &&& 1#32).toNat = w.toNat % 2 := by
    rw [hw_bn]; exact hw_mod2_nat
  have hcid_lt : w.toNat / 2 < ksW.nc.toNat := by omega
  have hcid_co : (w >>> (1 : BitVec 32)).toNat < ksW.clOff.length := by
    rw [hshW.clOff_len]; change (w >>> (1 : Nat)).toNat < E.maxCl; rw [hw_div2_nat]; omega
  have hcid_co_n : (w >>> (1 : Nat)).toNat < ksW.clOff.length := hcid_co
  have hcid_cs : (w >>> (1 : BitVec 32)).toNat < ksW.clSz.length := by
    rw [hshW.clSz_len]; change (w >>> (1 : Nat)).toNat < E.maxCl; rw [hw_div2_nat]; omega
  have hcid_cs_n : (w >>> (1 : Nat)).toNat < ksW.clSz.length := hcid_cs
  have hw_sh1 : (w >>> (1 : BitVec 32)).toNat = w.toNat / 2 := hw_div2_nat
  have hw_and1 : (w &&& 1#32) = (BitVec.ofNat 32 w.toNat &&& (1 : BitVec 32)) := by
    rw [hw_bn]; rfl
  obtain ⟨har_ok, hother_nv, hot_mem, hslot_bv, hslot_other_bv, hcl_off_add, hcl_off_ar,
    hother_mv2, har_other_eq⟩ :=
    k1_nonbin_setup hE hinvW w_mv hcid_lt hw_div2 hw_mod2
  have hshl_w : (w <<< (1 : BitVec 32)).toNat = 2 * w.toNat := by
    rw [show (w <<< (1 : BitVec 32)) = w <<< (1 : Nat) from rfl, BitVec.toNat_shiftLeft,
      Nat.shiftLeft_eq, Nat.pow_one, Nat.mod_eq_of_lt (by omega)]
    omega
  have hshl_w1 : ((w <<< (1 : BitVec 32)) + 1#32).toNat = 2 * w.toNat + 1 := by
    rw [BitVec.toNat_add, hshl_w, show (1#32 : BitVec 32).toNat = 1 from rfl,
      Nat.mod_eq_of_lt (by omega)]
  have hw_other_ar : (ksW.clOff[(w >>> (1 : BitVec 32)).toNat]?.getD 0#32 +
      ((w &&& 1#32) ^^^ 1#32)).toNat < ksW.arena.length := by
    rw [hshW.arena_len, hw_sh1, ← hw_bn]; exact hcl_off_ar
  have hw_other_ar_n : (ksW.clOff[(w >>> (1 : Nat)).toNat]?.getD 0#32 +
      ((w &&& 1#32) ^^^ 1#32)).toNat < ksW.arena.length := hw_other_ar
  have hw_other_ar_get :
      (ksW.clOff[(w >>> (1 : BitVec 32)).toNat]'hcid_co +
        ((w &&& 1#32) ^^^ 1#32)).toNat < ksW.arena.length := by
    rwa [List.getElem?_eq_getElem hcid_co, Option.getD_some] at hw_other_ar
  have hw_other_ar_get_n :
      (ksW.clOff[(w >>> (1 : Nat)).toNat]'hcid_co_n +
        ((w &&& (1 : BitVec 32)) ^^^ (1 : BitVec 32))).toNat < ksW.arena.length :=
    hw_other_ar_get
  have hwl_eq : ksW.wnext.length = ksW.wblit.length :=
    hshW.wnext_len.trans hshW.wblit_len.symm
  have hw_wl_odd : ((w <<< (1 : BitVec 32)) + 1#32).toNat <
      (kittenInterleave ksW.wnext ksW.wblit).length := by
    rw [kittenInterleave_length hwl_eq, hshW.wnext_len, hshl_w1]; omega
  let other := ksW.arena[kittenClauseOff ksW (w.toNat / 2) + (w.toNat % 2 ^^^ 1)]?.getD 0#32
  have hother_get : ksW.arena[(ksW.clOff[(w >>> (1 : BitVec 32)).toNat]?.getD 0#32 +
      ((w &&& 1#32) ^^^ 1#32)).toNat]?.getD 0#32 = other := by
    have h1 : (w >>> (1 : BitVec 32)).toNat = w.toNat / 2 := hw_sh1
    have h2 : ((w &&& 1#32) ^^^ 1#32) = BitVec.ofNat 32 (w.toNat % 2 ^^^ 1) := by
      conv => lhs; rw [← hw_bn]
      exact hslot_other_bv
    have hcap := (har_ok (w.toNat % 2 ^^^ 1) (by
      have := Nat.mod_lt w.toNat (by decide : 0 < 2)
      rcases Nat.mod_two_eq_zero_or_one w.toNat with h | h <;> simp [h] at * <;> omega)).1
    unfold kittenClauseOff at hcap
    have hm2_xor_lt : w.toNat % 2 ^^^ 1 < 2 ^ 32 := by
      rcases Nat.mod_two_eq_zero_or_one w.toNat with h | h <;> simp [h]
    dsimp only [other, kittenClauseOff]
    rw [h1, h2, BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hm2_xor_lt,
      Nat.mod_eq_of_lt (by unfold dimacsBound at hac_b; omega)]
  dsimp only [K1FlipMem] at hm
  dsimp only [k1FlipRelocExpr]
  rw [hnxt]
  sym =>
    fsteps_nogrp
    ftactic =>
      refine wp_join0 (fun m2 => m2 = m) ?_ ?_
      · intro _Js3 m2 hm2
        rw [hm2]
        rw [Blocks.get_here]
        refine wp_join_group (ts := [i32, i32, i32])
          (fun (b : Tup Val [i32, i32, i32]) mb => mb = m ∧ (b.2.1 = 0xFFFFFFFF#32 ∨
            (2 ≤ b.2.1.toNat ∧ b.2.1.toNat < (ksW.clSz[w.toNat / 2]?.getD 0#32).toNat ∧
              b.2.2.1 = ksW.arena[(ksW.clOff[w.toNat / 2]?.getD 0#32).toNat + b.2.1.toNat]?.getD
                0#32 ∧
              b.2.2.1 ≠ lit ∧ ksW.vals[b.2.2.1.toNat]? = some 1#8)))
          ?_ ?_
        { rintro B2 ⟨_, ri, repl, ⟨⟩⟩ mb ⟨rfl, hbrk⟩
          dsimp only at hbrk ⊢
          rw [Blocks.get_here]
          sym =>
            fsteps_nogrp
            · ftactic =>
                exact hB (prev, w, visits + 1#64, ticks + 1, false, ksW) mb
                  ⟨hinvW, w_nv, w_tl, w_na, w_as, w_va, w_la, w_nq, w_mv, hm⟩
            · ftactic =>
                have hri_ne : ri ≠ 0xFFFFFFFF#32 := by assumption
                obtain ⟨hri_ge, hri_lt, hrepl_eq, hrepl_ne, _⟩ := hbrk.resolve_left hri_ne
                obtain ⟨hri_cap, hri_lit⟩ := har_ok ri.toNat hri_lt
                obtain ⟨hslot_cap, _⟩ :=
                  har_ok (w.toNat % 2) (by have := Nat.mod_lt w.toNat (by decide : 0 < 2); omega)
                obtain ⟨hslot_off_eq, hslot_ar, hri_off_eq, hri_ar⟩ :=
                  k1_reloc_addrs hE hw_div2 hslot_bv hslot_cap hri_cap
                have hslot_ar_len : (ksW.clOff[(w >>> (1 : BitVec 32)).toNat]?.getD 0#32 +
                    (w &&& 1#32)).toNat < ksW.arena.length := by
                  rw [hshW.arena_len, hw_sh1, ← hw_bn]; exact hslot_ar
                have hslot_ar_get : (ksW.clOff[(w >>> (1 : Nat)).toNat]'hcid_co_n +
                    (w &&& (1 : BitVec 32))).toNat < ksW.arena.length := by
                  rwa [List.getElem?_eq_getElem hcid_co, Option.getD_some] at hslot_ar_len
                have hri_ar_len : (ksW.clOff[(w >>> (1 : BitVec 32)).toNat]?.getD 0#32 +
                    ri).toNat < (ksW.arena.set ((ksW.clOff[(w >>> (1 : BitVec 32)).toNat]?.getD
                    0#32 + (w &&& 1#32)).toNat) repl).length := by
                  rw [List.length_set, hshW.arena_len, hw_sh1, ← hw_bn]; exact hri_ar
                have hri_ar_get : (ksW.clOff[(w >>> (1 : Nat)).toNat]'hcid_co_n + ri).toNat <
                    (ksW.arena.set ((ksW.clOff[(w >>> (1 : Nat)).toNat]'hcid_co_n +
                      (w &&& (1 : BitVec 32))).toNat) repl).length := by
                  rwa [List.getElem?_eq_getElem hcid_co, Option.getD_some] at hri_ar_len
                have hlit_bn : BitVec.ofNat 32 lit.toNat = lit := by simp
                have hw1_bv : (w >>> (1 : BitVec 32)).toNat = w.toNat / 2 := hw_sh1
                have hwa_bv : (w &&& 1#32) = BitVec.ofNat 32 (w.toNat % 2) := by
                  rw [show (1#32 : BitVec 32) = 1 from rfl]
                  simpa only [hw_bn] using hslot_bv
                have har'_eq :
                    ((ksW.arena.set ((ksW.clOff[(w >>> (1 : BitVec 32)).toNat]?.getD 0#32 +
                      (w &&& 1#32)).toNat) repl).set
                      ((ksW.clOff[(w >>> (1 : BitVec 32)).toNat]?.getD 0#32 + ri).toNat) lit) =
                      (ksW.arena.set (kittenClauseOff ksW (w.toNat / 2) + w.toNat % 2) repl).set
                        (kittenClauseOff ksW (w.toNat / 2) + ri.toNat)
                        (BitVec.ofNat 32 lit.toNat) := by
                  rw [hw1_bv, hwa_bv, hlit_bn]
                  exact k1_reloc_arena_slot (w0 := w.toNat) hE rfl rfl rfl
                    rfl hslot_cap hri_cap
                have har'_eq_get :
                    ((ksW.arena.set ((ksW.clOff[(w >>> (1 : Nat)).toNat]'hcid_co_n +
                      (w &&& (1 : BitVec 32))).toNat) repl).set
                      ((ksW.clOff[(w >>> (1 : Nat)).toNat]'hcid_co_n + ri).toNat) lit) =
                      (ksW.arena.set (kittenClauseOff ksW (w.toNat / 2) + w.toNat % 2) repl).set
                        (kittenClauseOff ksW (w.toNat / 2) + ri.toNat)
                        (BitVec.ofNat 32 lit.toNat) := by
                  have h := har'_eq
                  rw [List.getElem?_eq_getElem hcid_co, Option.getD_some] at h
                  simpa only [show (w >>> (1 : BitVec 32)) = (w >>> (1 : Nat)) from rfl,
                    show (1#32 : BitVec 32) = 1 from rfl] using h
                have hrepl_lt : repl.toNat < ksW.whead.length := by
                  rw [hshW.whead_len]; change repl =
                    ksW.arena[kittenClauseOff ksW (w.toNat / 2) + ri.toNat]?.getD 0#32 at hrepl_eq
                  rw [hrepl_eq]; omega
                have hlit_wh : lit.toNat < ksW.whead.length := by
                  rw [hshW.whead_len]; omega
                have hprv_lt : prev ≠ 0xFFFFFFFF#32 → prev.toNat < ksW.wnext.length := fun hp => by
                  rcases hwc.prev_rel with ⟨_, hpf, _⟩ | ⟨_, u, _, hp_eq, hu_len, _⟩
                  · exact absurd hpf hp
                  · rw [hshW.wnext_len] at hu_len ⊢
                    have hu32 : u < 2 ^ 32 := by omega
                    rw [hp_eq, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hu32]; exact hu_len
                rw [k1f_pull7] at hm
                refine k1_flip_reloc_stores hslot_ar_get hri_ar_get hm fun m_ar hm_ar => ?_
                clear hm
                rw [← k1f_pull7] at hm_ar
                let ar' := (ksW.arena.set (kittenClauseOff ksW (w.toNat / 2) +
                  w.toNat % 2) repl).set (kittenClauseOff ksW (w.toNat / 2) + ri.toNat)
                  (BitVec.ofNat 32 lit.toNat)
                let nxt := ksW.wnext[w.toNat]?.getD 0#32
                let wh1 :=
                  if prev = 0xFFFFFFFF#32 then ksW.whead.set lit.toNat nxt else ksW.whead
                let wn1 :=
                  if prev = 0xFFFFFFFF#32 then ksW.wnext else ksW.wnext.set prev.toNat nxt
                let ks1r : KittenState :=
                  { ksW with arena := ar', whead := wh1, wnext := wn1 }
                refine wp_join0 (fun m1 => K1FlipMem E kPtr ks1r Rfr m1) ?_ ?_
                · intro _Js m1 hm1
                  rw [Blocks.get_here]
                  have hwl1_len : ks1r.wnext.length = ks1r.wblit.length := by
                    dsimp only [ks1r, wn1]; split <;> simp [hshW.wnext_len, hshW.wblit_len]
                  have hw_wl1_even : (w <<< (1 : BitVec 32)).toNat <
                      (kittenInterleave ks1r.wnext ks1r.wblit).length := by
                    rw [kittenInterleave_length hwl1_len, hshl_w]
                    dsimp only [ks1r, wn1]
                    split <;> simp [hshW.wnext_len] <;> omega
                  have hrepl_wh1 : repl.toNat < ks1r.whead.length := by
                    dsimp only [ks1r, wh1]; split <;> simp [hrepl_lt]
                  have hw_wl1_odd : ((w <<< (1 : BitVec 32)) + 1#32).toNat <
                      ((kittenInterleave ks1r.wnext ks1r.wblit).set
                        (w <<< (1 : BitVec 32)).toNat
                        (ks1r.whead[repl.toNat]'hrepl_wh1)).length := by
                    rw [List.length_set, kittenInterleave_length hwl1_len, hshl_w1]
                    dsimp only [ks1r, wn1]
                    split <;> simp [hshW.wnext_len] <;> omega
                  have hw_wn1 : w.toNat < ks1r.wnext.length := by
                    dsimp only [ks1r, wn1]; split <;> simp [hw_len]
                  dsimp only [K1FlipMem] at hm1
                  rw [k1f_pull_wh_wl] at hm1
                  refine k1_flip_reloc_wsteps hrepl_wh1 hw_wl1_even hw_wl1_odd hm1
                    fun m_final hm_final => ?_
                  clear hm1
                  dsimp only at hm_final
                  rw [← k1f_pull_wh_wl] at hm_final
                  have hev_wl : (kittenInterleave ks1r.wnext ks1r.wblit).set
                      (w <<< (1 : BitVec 32)).toNat
                      (ks1r.whead[repl.toNat]'hrepl_wh1) =
                      kittenInterleave (ks1r.wnext.set w.toNat
                        (ks1r.whead[repl.toNat]'hrepl_wh1)) ks1r.wblit := by
                    rw [hshl_w]
                    exact kittenInterleave_set_even _ hwl1_len hw_wn1
                  rw [hev_wl] at hm_final
                  have hother_get_ar : ∀ (h1 : (w >>> (1 : Nat)).toNat < ksW.clOff.length)
                      (h2 : (ksW.clOff[(w >>> (1 : Nat)).toNat]'h1 +
                        ((w &&& 1#32) ^^^ 1#32)).toNat < ksW.arena.length),
                      ksW.arena[(ksW.clOff[(w >>> (1 : Nat)).toNat]'h1 +
                        ((w &&& 1#32) ^^^ 1#32)).toNat]'h2 = other := fun h1 h2 => by
                    have h := hother_get
                    rw [show (w >>> (1 : BitVec 32)) = w >>> (1 : Nat) from rfl,
                      List.getElem?_eq_getElem h1, Option.getD_some,
                      List.getElem?_eq_getElem h2, Option.getD_some] at h
                    exact h
                  simp only [hother_get_ar] at hm_final
                  have hodd_wl : (kittenInterleave (ks1r.wnext.set w.toNat
                      (ks1r.whead[repl.toNat]'hrepl_wh1)) ks1r.wblit).set
                      ((w <<< (1 : BitVec 32)) + 1#32).toNat other =
                      kittenInterleave (ks1r.wnext.set w.toNat
                        (ks1r.whead[repl.toNat]'hrepl_wh1))
                        (ks1r.wblit.set w.toNat other) := by
                    rw [hshl_w1]
                    exact kittenInterleave_set_odd _
                      (by simp [hwl1_len]) (by simp [hw_wn1])
                  rw [hodd_wl] at hm_final
                  have hwn_get_eq : ks1r.whead[repl.toNat]'hrepl_wh1 =
                      ks1r.whead[repl.toNat]?.getD 0#32 := by
                    rw [List.getElem?_eq_getElem hrepl_wh1, Option.getD_some]
                  have hm_step : K1FlipMem E kPtr
                      (kittenWatchStep0 ks1r w repl other) Rfr m_final := by
                    dsimp only [K1FlipMem, kittenWatchStep0]
                    rw [← hwn_get_eq]
                    exact hm_final
                  have hwc_bn : K1WChainCursor ksW lit.toNat chains done
                      (w.toNat :: todo') prev (BitVec.ofNat 32 w.toNat) := by
                    simpa [hw_bn] using hwc
                  obtain ⟨hrl_inv, ⟨chW', hwc'⟩⟩ :=
                    k1WatchReloc_preserves hinvW hlit_ltW hwc_bn hri_ge hri_lt
                      hE.1 (fun h => hrepl_ne (BitVec.eq_of_toNat_eq h)) rfl hrepl_eq
                  rw [hw_bn] at hrl_inv hwc'
                  have htlR := k1_reloc_tailEq
                    (w := w) (repl := repl) (other := other)
                    (nxt := ksW.wnext[w.toNat]?.getD 0#32) (prev := prev)
                    (arOff := kittenClauseOff ksW (w.toNat / 2))
                    (slot := w.toNat % 2) (ri := ri.toNat)
                    w_tl hlit_ltW (by rw [hrepl_eq]; exact hri_lit)
                  sym =>
                    fsteps_nogrp
                    ftactic =>
                      exact hL1 (prev, nxt, visits + 1#64, ticks + 1#64,
                        done, todo', kittenWatchStep0 ks1r w repl other, chW') _
                        (by simp) ⟨hwc', hrl_inv, w_nv, htlR, w_na, w_as, w_va, w_la, w_nq,
                          w_mv, hm_step⟩
                · intro _Js hJs
                  have hprv_ev : prev ≠ 0xFFFFFFFF#32 →
                      (prev <<< (1 : BitVec 32)).toNat <
                        (kittenInterleave ksW.wnext ksW.wblit).length := fun hpne => by
                    have hprv_wn := hprv_lt hpne
                    rw [kittenInterleave_length hwl_eq,
                      show (prev <<< (1 : BitVec 32)) = prev <<< (1 : Nat) from rfl,
                      BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.pow_one]
                    have hwn := hshW.wnext_len
                    rw [hwn] at hprv_wn
                    rw [Nat.mod_eq_of_lt (by omega)]; omega
                  rw [k1f_pull_wh_wl] at hm_ar
                  refine k1_flip_reloc_unlink hlit_wh hprv_ev hm_ar fun m_un hm_un => ?_
                  clear hm_ar
                  rw [← k1f_pull_wh_wl] at hm_un
                  have hks_eq : K1FlipMem E kPtr ks1r Rfr m_un := by
                    by_cases hp : prev = 0xFFFFFFFF#32
                    · simp only [hp, ↓reduceIte] at hm_un
                      dsimp only [ks1r, ar', wh1, wn1, nxt]
                      simp only [hp, ↓reduceIte, ← har'_eq_get]
                      exact hm_un
                    · simp only [hp, ↓reduceIte] at hm_un
                      have hprv_wn := hprv_lt hp
                      have hshl_p : (prev <<< (1 : BitVec 32)).toNat = 2 * prev.toNat := by
                        rw [show (prev <<< (1 : BitVec 32)) = prev <<< (1 : Nat) from rfl,
                          BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.pow_one]
                        rw [hshW.wnext_len] at hprv_wn
                        rw [Nat.mod_eq_of_lt (by omega)]; omega
                      have hev_p : (kittenInterleave ksW.wnext ksW.wblit).set
                          (prev <<< (1 : BitVec 32)).toNat nxt =
                          kittenInterleave (ksW.wnext.set prev.toNat nxt) ksW.wblit := by
                        rw [hshl_p]
                        exact kittenInterleave_set_even _ hwl_eq hprv_wn
                      rw [hev_p] at hm_un
                      dsimp only [ks1r, ar', wh1, wn1, nxt]
                      simp only [hp, ↓reduceIte, ← har'_eq_get]
                      exact hm_un
                  exact hJs _ hks_eq }
        { exact fun Js4 hB2 => k1_flip_scan Js4 hE hinvW w_mv hcid_lt
            (by rw [← hw_sh1, List.getElem?_eq_getElem hcid_co, Option.getD_some]; rfl)
            (by rw [← hw_sh1, List.getElem?_eq_getElem hcid_cs, Option.getD_some]; rfl)
            hsz_ge har_ok hm hB2 }
      · intro _Js3 hJs3
        have hoth_ar : ∀ (h1 : (w >>> (1 : Nat)).toNat < ksW.clOff.length)
            (h2 : (ksW.clOff[(w >>> (1 : Nat)).toNat]'h1 +
              ((w &&& 1#32) ^^^ 1#32)).toNat < ksW.arena.length),
            ksW.arena[(ksW.clOff[(w >>> (1 : Nat)).toNat]'h1 +
              ((w &&& 1#32) ^^^ 1#32)).toNat]'h2 = other := fun h1 h2 => by
          have h := hother_get
          rw [show (w >>> (1 : BitVec 32)) = w >>> (1 : Nat) from rfl,
            List.getElem?_eq_getElem h1, Option.getD_some,
            List.getElem?_eq_getElem h2, Option.getD_some] at h
          exact h
        have hoth_vals : other.toNat < ksW.vals.length := by
          rw [hshW.vals_len]; exact hother_mv2
        simp only [hoth_ar]
        rw [k1f_pull_v_wl] at hm
        refine k1_flip_reloc_keep_steps hoth_vals hw_wl_odd hm (hJs3 _ rfl)
          fun m_k hm_k => ?_
        rw [← k1f_pull_v_wl] at hm_k
        let ksKeep : KittenState := { ksW with wblit := ksW.wblit.set w.toNat other }
        have hwc_bn : K1WChainCursor ksW lit.toNat chains done (w.toNat :: todo') prev
            (BitVec.ofNat 32 w.toNat) := by simpa [hw_bn] using hwc
        have hkp : KittenInv E.cap P ksKeep ∧
            K1WChainCursor ksKeep lit.toNat chains (done ++ [w.toNat]) todo' w
              (ksW.wnext[w.toNat]?.getD 0#32) := by
          have hres := k1WatchKeep_preserves hinvW hlit_ltW hwc_bn
            hE.1 hother_nv hot_mem hnonbin
          rw [hw_bn] at hres; exact hres
        have htlK := kittenTailEq_trans w_tl ⟨rfl, rfl, fun _ _ _ =>
          ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩⟩
        have hodd_k : (kittenInterleave ksW.wnext ksW.wblit).set
            ((w <<< (1 : BitVec 32)) + 1#32).toNat other =
            kittenInterleave ksW.wnext (ksW.wblit.set w.toNat other) := by
          rw [hshl_w1]
          exact kittenInterleave_set_odd _ hwl_eq hw_len
        rw [hodd_k] at hm_k
        sym =>
          fsteps_nogrp
          ftactic =>
            exact hL1 (w, ksW.wnext[w.toNat]?.getD 0#32, visits + 1#64, ticks + 1#64,
              done ++ [w.toNat], todo', ksKeep, chains) _ (by simp) ⟨hkp.2, hkp.1, w_nv, htlK,
              w_na, w_as, w_va, w_la, w_nq, w_mv, hm_k⟩

end LeanQbe.T.Examples.Kissat.Proofs.Kitten
