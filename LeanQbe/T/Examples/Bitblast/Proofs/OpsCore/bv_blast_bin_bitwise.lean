/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Bitblast.Spec.OpsCore.bv_blast_bin_bitwise
public import LeanQbe.T.Examples.Bitblast.Spec.OpsCore.bv_slice_ok
public import LeanQbe.T.Examples.Bitblast.Spec.Aig.bv_lits_alloc
public import LeanQbe.T.Examples.Bitblast.Spec.Aig.bv_mk_and
public import LeanQbe.T.Examples.Bitblast.Spec.Aig.bv_aig_or
public import LeanQbe.T.Examples.Bitblast.Spec.Aig.bv_aig_xor
public import LeanQbe.T.Examples.Bitblast.Src.OpsCore
import LeanQbe.T.Examples.Bitblast.Proofs.OpsCore.Basic
import LeanQbe.T.Examples.Bitblast.Proofs.Lib.OpsCoreHelpers
import LeanQbe.T.Examples.Bitblast.Proofs.Lib.TacticsPrelude

/-!
# WP Soundness Proof for `bv_blast_bin_bitwise` (`Proofs.OpsCore.bv_blast_bin_bitwise`)
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.foldPk true
set_option framecalc.canonAddr true

namespace LeanQbe.T.Examples.Bitblast.Proofs.OpsCore

open LeanQbe.T LeanQbe.T.FC
open scoped LeanQbe.T.FC LeanQbe.T.FC.Wnf LeanQbe.T.Examples.Bitblast.Proofs.Lib
open LeanQbe.T.Examples.Bitblast.Ref
open LeanQbe.T.Examples.Bitblast.Spec
open LeanQbe.T.Examples.Bitblast.Spec.Aig
open LeanQbe.T.Examples.Bitblast.Spec.OpsCore
open LeanQbe.T.Examples.Bitblast.Proofs.Lib
open LeanQbe.T.Examples.Bitblast.Src.OpsCore

open scoped LeanQbe.T.C0Grind

private structure BitwiseSt where
  j : BitVec 32
  hdr : BVHdrState
  g : Ref.Aig
  aigW : List (BitVec 64)
  htS : List (BitVec 32)
  xs : List (BitVec 32)

private def BitwiseInv (a_off b_off w op : BitVec 32) (hdr0 : BVHdrState) (g0 : Ref.Aig)
    (lits0 : List (BitVec 32)) (st : BitwiseSt) : Prop :=
  st.j.toNat ≤ w.toNat ∧
  hdr0.BlastFrame st.hdr ∧
  st.hdr.lits_len = hdr0.lits_len + w ∧
  st.hdr.oom = 0#32 ∧
  g0 ≤ st.g ∧
  st.g.nodes.size ≤ g0.nodes.size + bitwiseUnitGates op * st.j.toNat ∧
  AigInv st.hdr st.g st.aigW st.htS ∧
  st.xs.length = lits0.length ∧
  (∀ i < hdr0.lits_len.toNat, st.xs.getD i 0#32 = lits0.getD i 0#32) ∧
  SliceAigWf st.hdr.aig_len.toNat st.xs hdr0.lits_len.toNat st.j.toNat ∧
  ∀ i < st.j.toNat, ∀ ρ : Nat → Bool,
    st.g.evalLit ρ (UInt32.ofBitVec (st.xs.getD (hdr0.lits_len.toNat + i) 0#32)) =
      bitwiseOpFn op
        (g0.evalLit ρ (UInt32.ofBitVec (lits0.getD (a_off.toNat + i) 0#32)))
        (g0.evalLit ρ (UInt32.ofBitVec (lits0.getD (b_off.toNat + i) 0#32)))

private def BitwiseGateJoin (h : BitVec 64) (a_off b_off op : BitVec 32)
    (hdr0 : BVHdrState) (st : BitwiseSt)
    (R : Mem 64 → Prop) : Tup Val [i32] → Mem 64 → Prop :=
  fun (ret, ⟨⟩) ml =>
    ∃ hdr' g' aig' ht',
      hdr0.BlastFrame hdr' ∧
      hdr'.lits_len = st.hdr.lits_len ∧
      st.g ≤ g' ∧
      g'.nodes.size ≤ st.g.nodes.size + bitwiseUnitGates op ∧
      AigInv hdr' g' aig' ht' ∧
      (st.hdr.oom ≠ 0#32 → hdr'.oom ≠ 0#32) ∧
      (st.hdr.oom = 0#32 →
        st.g.A + 1 + st.g.nodes.size + bitwiseUnitGates op ≤ st.hdr.aig_cap.toNat →
        st.g.nodes.size + bitwiseUnitGates op ≤ bvMaxGates → hdr'.oom = 0#32) ∧
      (hdr'.oom = 0#32 → (ret >>> 1).toNat < hdr'.aig_len.toNat ∧
        ∀ ρ : Nat → Bool,
          g'.evalLit ρ (UInt32.ofBitVec ret) =
            bitwiseOpFn op
              (st.g.evalLit ρ (UInt32.ofBitVec (st.xs.getD (a_off.toNat + st.j.toNat) 0#32)))
              (st.g.evalLit ρ
                (UInt32.ofBitVec (st.xs.getD (b_off.toNat + st.j.toNat) 0#32)))) ∧
      (bvHdrMem h hdr' ⋆ array64 hdr'.aig_ptr aig' ⋆
        array (t := i32) hdr'.ht_ptr ht' ⋆ array (t := i32) hdr'.lits_ptr st.xs ⋆ R) ml

private theorem bitwise_gate_branch {Γ : Env} {Q : Post [i32]} {X : XPost} {J : Cont [i32]}
    {nm : Sym} {opFn : Bool → Bool → Bool} {ug : Nat}
    {h : BitVec 64} {a_off b_off w op : BitVec 32} {hdr0 : BVHdrState} {g0 : Ref.Aig}
    {lits0 : List (BitVec 32)} {st : BitwiseSt} {R : Mem 64 → Prop} {m : Mem 64}
    (hFn : ∀ xs m Q X, bvAigBinSpec opFn ug xs m Q X →
      Γ nm [i64, i32, i32] [i32] xs m Q X)
    (hsA : a_off.toNat + w.toNat ≤ hdr0.lits_len.toNat)
    (hsB : b_off.toNat + w.toNat ≤ hdr0.lits_len.toNat)
    (hwfA : SliceAigWf hdr0.aig_len.toNat lits0 a_off.toNat w.toNat)
    (hwfB : SliceAigWf hdr0.aig_len.toNat lits0 b_off.toNat w.toNat)
    (hlen0 : hdr0.aig_len.toNat ≤ st.hdr.aig_len.toNat)
    (hinv : BitwiseInv a_off b_off w op hdr0 g0 lits0 st)
    (hlt : st.j.toNat < w.toNat)
    (hop_fn : opFn = bitwiseOpFn op)
    (hug_le : ug ≤ bitwiseUnitGates op)
    (hm : (bvHdrMem h st.hdr ⋆ array64 st.hdr.aig_ptr st.aigW ⋆
      array (t := i32) st.hdr.ht_ptr st.htS ⋆ array (t := i32) st.hdr.lits_ptr st.xs ⋆ R) m)
    (hJ : ∀ xs ml, BitwiseGateJoin h a_off b_off op hdr0 st R xs ml → J xs ml) :
    wp Γ Q X (.call (as := [i64, i32, i32]) (bs := [i32]) nm
      (Arg.var h, Arg.var (st.xs.getD (a_off.toNat + st.j.toNat) 0#32),
        Arg.var (st.xs.getD (b_off.toNat + st.j.toNat) 0#32), ())
      fun (p : BitVec 32 × Unit) => .jump J (Arg.var p.fst, ())) m := by
  let la := st.xs.getD (a_off.toNat + st.j.toNat) 0#32
  let lb := st.xs.getD (b_off.toNat + st.j.toNat) 0#32
  have hbnd : st.hdr.oom = 0#32 →
      (la >>> 1).toNat < st.hdr.aig_len.toNat ∧ (lb >>> 1).toNat < st.hdr.aig_len.toNat := by
    intro _
    have hpa : la = lits0.getD (a_off.toNat + st.j.toNat) 0#32 :=
      hinv.2.2.2.2.2.2.2.2.1 _ (by c0_grind)
    have hpb : lb = lits0.getD (b_off.toNat + st.j.toNat) 0#32 :=
      hinv.2.2.2.2.2.2.2.2.1 _ (by c0_grind)
    rw [hpa, hpb]
    exact ⟨Nat.lt_of_lt_of_le (hwfA _ hlt) hlen0, Nat.lt_of_lt_of_le (hwfB _ hlt) hlen0⟩
  refine wp_call_of_spec _ _ (hFn _ _ _ _ ?_)
  dsimp only [vals_cons, vals_nil, Arg.val_var, Arg.val_imm]
  refine ⟨st.hdr, st.g, st.aigW, st.htS, array (t := i32) st.hdr.lits_ptr st.xs ⋆ R,
    hinv.2.2.2.2.2.2.1, hbnd, by framecalc, ?_⟩
  intro ret hdr' g' aigW' htS' m' hfr hgg' hsz' hinv' hoom' hok' hpost' hm'; dsimp only
  sym =>
    fsteps
    · ftactic =>
        have _ := hfr.lits_ptr
        refine ⟨hdr', g', aigW', htS', hinv.2.1.trans hfr.mono,
          hfr.lits_len.trans rfl, hgg', by c0_grind, hinv', hoom', ?_, ?_, ?_⟩
        · intro ho hcap hgmax; exact hok' ho (by c0_grind) (by c0_grind)
        · intro ho0
          obtain ⟨hrb, hev⟩ := hpost' ho0
          exact ⟨hrb, fun ρ => by rw [← hop_fn]; exact hev ρ⟩
      fframe

private theorem bitwiseInv_step {a_off b_off w op : BitVec 32}
    {hdr0 : BVHdrState} {g0 : Ref.Aig} {aig0 : List (BitVec 64)} {ht0 : List (BitVec 32)}
    {lits0 : List (BitVec 32)} {st : BitwiseSt} {hdr' : BVHdrState} {g' : Ref.Aig}
    {aigW' : List (BitVec 64)} {htS' : List (BitVec 32)} {ret : BitVec 32}
    (hsA : a_off.toNat + w.toNat ≤ hdr0.lits_len.toNat)
    (hsB : b_off.toNat + w.toNat ≤ hdr0.lits_len.toNat)
    (hwfA : SliceAigWf hdr0.aig_len.toNat lits0 a_off.toNat w.toNat)
    (hwfB : SliceAigWf hdr0.aig_len.toNat lits0 b_off.toNat w.toNat)
    (hinv0 : AigInv hdr0 g0 aig0 ht0)
    (hinv : BitwiseInv a_off b_off w op hdr0 g0 lits0 st)
    (hlt : st.j.toNat < w.toNat)
    (hfr0' : hdr0.BlastFrame hdr') (hlen' : hdr'.lits_len = st.hdr.lits_len)
    (ho0' : hdr'.oom = 0#32) (hgg' : st.g ≤ g')
    (hsz' : g'.nodes.size ≤ st.g.nodes.size + bitwiseUnitGates op)
    (hinv' : AigInv hdr' g' aigW' htS')
    (hrb : (ret >>> 1).toNat < hdr'.aig_len.toNat)
    (hev : ∀ ρ : Nat → Bool, g'.evalLit ρ (UInt32.ofBitVec ret) = bitwiseOpFn op
      (st.g.evalLit ρ (UInt32.ofBitVec (st.xs.getD (a_off.toNat + st.j.toNat) 0#32)))
      (st.g.evalLit ρ (UInt32.ofBitVec (st.xs.getD (b_off.toNat + st.j.toNat) 0#32))))
    (hi_out : hdr0.lits_len.toNat + st.j.toNat < st.xs.length) :
    (st.j + 1#32).toNat = st.j.toNat + 1 ∧
      BitwiseInv a_off b_off w op hdr0 g0 lits0
        { j := st.j + 1#32, hdr := hdr', g := g', aigW := aigW', htS := htS',
          xs := st.xs.set (hdr0.lits_len.toNat + st.j.toNat) ret } := by
  have hj1 : (st.j + 1#32).toNat = st.j.toNat + 1 := by
    have := w.isLt
    rw [BitVec.toNat_add, show (1#32 : BitVec 32).toNat = 1 from rfl, Nat.mod_eq_of_lt (by
      c0_grind)]
  have hlen_mono : st.hdr.aig_len.toNat ≤ hdr'.aig_len.toNat :=
    aigInv_aigLen_mono hinv.2.2.2.2.2.2.1 hinv' hgg'
  refine ⟨hj1, by dsimp only; c0_grind, hfr0', hlen'.trans hinv.2.2.1, ho0',
    Ref.Aig.extends_trans hinv.2.2.2.2.1 hgg',
    by dsimp only; have := hinv.2.2.2.2.2.1; rw [hj1, Nat.mul_succ]; c0_grind, hinv',
    by simp [hinv.2.2.2.2.2.2.2.1], ?_, ?_, ?_⟩
  · intro i hi; rw [list_getD_set_ne (by c0_grind)]; exact hinv.2.2.2.2.2.2.2.2.1 i hi
  · intro i hi
    by_cases hie : i = st.j.toNat
    · subst hie; rw [list_getD_set_self st.xs 0#32 _ hi_out]; exact hrb
    · rw [list_getD_set_ne (by c0_grind)]
      exact Nat.lt_of_lt_of_le (hinv.2.2.2.2.2.2.2.2.2.1 i (by dsimp only at hi; c0_grind))
        hlen_mono
  · intro i hi ρ
    by_cases hie : i = st.j.toNat
    · subst hie
      rw [list_getD_set_self st.xs 0#32 _ hi_out, hev ρ]
      have hpa : st.xs.getD (a_off.toNat + st.j.toNat) 0#32 =
          lits0.getD (a_off.toNat + st.j.toNat) 0#32 :=
        hinv.2.2.2.2.2.2.2.2.1 _ (by c0_grind)
      have hpb : st.xs.getD (b_off.toNat + st.j.toNat) 0#32 =
          lits0.getD (b_off.toNat + st.j.toNat) 0#32 :=
        hinv.2.2.2.2.2.2.2.2.1 _ (by c0_grind)
      have heva0 := sliceAigWf_evalLit_extend hinv0 hinv.2.2.2.2.1 hwfA ρ hlt
      have hevb0 := sliceAigWf_evalLit_extend hinv0 hinv.2.2.2.2.1 hwfB ρ hlt
      rw [hpa, hpb, heva0, hevb0]
    · rw [list_getD_set_ne (by c0_grind)]
      have hlt_i : i < st.j.toNat := by dsimp only at hi; c0_grind
      have hext := sliceAigWf_evalLit_extend hinv.2.2.2.2.2.2.1 hgg'
        hinv.2.2.2.2.2.2.2.2.2.1 (off := hdr0.lits_len.toNat) ρ hlt_i
      rw [hext]
      exact hinv.2.2.2.2.2.2.2.2.2.2 i hlt_i ρ

/-- WP soundness proof for `bv_blast_bin_bitwise` against `bvBlastBinBitwiseSpec`. -/
public theorem bv_blast_bin_bitwise_wp (Γ : Env)
    (hSliceOk : Γ.Has "bv_slice_ok" bvSliceOkSpec)
    (hLitsAlloc : Γ.Has "bv_lits_alloc" bvLitsAllocSpec)
    (hMkAnd : Γ.Has "bv_mk_and" bvMkAndSpec)
    (hAigOr : Γ.Has "bv_aig_or" bvAigOrSpec)
    (hAigXor : Γ.Has "bv_aig_xor" bvAigXorSpec) :
    ∀ xs m Q X, bvBlastBinBitwiseSpec xs m Q X →
      Func.wp Γ bv_blast_bin_bitwise_body xs m Q X := by
  rintro ⟨h, a_off, b_off, w, op, ⟨⟩⟩ m Q X
    ⟨hdr, g, aigW, htS, lits0, R, hinv0, hlits_cap, hwf, hm, hQ⟩
  refine wp_join_group (ts := []) (fun _ ml => ml = m ∧ bitwiseOpValid op = true)
    (fun _ _ ml ⟨hml, hop⟩ => by
      subst hml
      refine wp_join_group (ts := [])
        (fun _ ml2 => ml2 = ml ∧ ¬ (hdr.oom = 0#32 ∧
          sliceBoundsOk hdr a_off w = true ∧ sliceBoundsOk hdr b_off w = true))
        (fun _ _ ml2 ⟨hml2, hfail⟩ => by
          subst hml2
          sym =>
            fsteps
            ftactic =>
              let hdr' : BVHdrState := { hdr with oom := (1 : BitVec 32) }
              have hfr : hdr.BlastFrame hdr' := Modifies.set_oom _ hdr 1#32
              refine hQ 0xFFFFFFFF#32 hdr' g aigW htS lits0 _ hfr (aig_le_refl g)
                (Nat.le_add_right _ _) (aigInv_set_oom (1 : BitVec 32) hinv0) rfl
                (fun _ _ => rfl) (Nat.le_refl _) (Nat.le_add_right _ _)
                (fun _ => by simp [hdr'])
                (fun h0 _ h1 h2 _ _ _ => False.elim (hfail ⟨h0, h1, h2⟩))
                (fun h0 => False.elim (by simp [hdr'] at h0)) (fun _ => rfl) ?_
            fframe)
        (fun J2 hJ2 => by
          sym =>
            fsteps
            · tactic => exact ⟨rfl, fun ⟨h0, _⟩ => hc h0⟩
            · ftactic =>
                have h0 : hdr.oom = 0#32 := hc; clear hc
                fcall
              fsteps
              · ftactic =>
                  have hsA : sliceBoundsOk hdr a_off w = true := hc; clear hc
                  obtain ⟨hsA_cap, _, hsA_sum⟩ := sliceBoundsOk_sum hsA
                  fcall
                fsteps
                · ftactic =>
                    have hsB : sliceBoundsOk hdr b_off w = true := hc; clear hc
                    obtain ⟨_, _, hsB_sum⟩ := sliceBoundsOk_sum hsB
                    obtain ⟨hwfA, hwfB⟩ := hwf h0 hop hsA hsB
                    fcall
                    split
                    · next hroom =>
                      intro m1 hm1
                      obtain ⟨_, _, hroom'⟩ := hroom
                      let hdr1 : BVHdrState := { hdr with lits_len := hdr.lits_len + w }
                      have hm1' : (bvHdrMem h hdr1 ⋆ array64 hdr1.aig_ptr aigW ⋆
                          array (t := i32) hdr1.ht_ptr htS ⋆
                          array (t := i32) hdr1.lits_ptr lits0 ⋆ R) m1 := by framecalc
                      clear hm1
                      have hfr1 : hdr.BlastFrame hdr1 := Modifies.set_lits_len _ hdr _
                      have hinv1 := aigInv_set_litsLen (hdr.lits_len + w) hinv0
                      sym =>
                        fsteps_nogrp
                        tactic =>
                          refine wp_while_record
                            (proj := fun st : BitwiseSt => (st.j, ⟨⟩))
                            (μ := fun st => w.toNat - st.j.toNat)
                            (Inv := BitwiseInv a_off b_off w op hdr g lits0)
                            (MemPred := fun st => bvHdrMem h st.hdr ⋆
                              array64 st.hdr.aig_ptr st.aigW ⋆
                              array (t := i32) st.hdr.ht_ptr st.htS ⋆
                              array (t := i32) st.hdr.lits_ptr st.xs)
                            (R := R)
                            (fun Jw hJw => by
                              sym =>
                                fsteps
                                tactic =>
                                  have hz : (0#32 : BitVec 32).toNat = 0 := rfl
                                  exact hJw ⟨0#32, hdr1, g, aigW, htS, lits0⟩ m1
                                    ⟨by dsimp only; rw [hz]; c0_grind, hfr1, rfl, h0,
                                      aig_le_refl g, by dsimp only; rw [hz]; c0_grind, hinv1, rfl,
                                      fun _ _ => rfl,
                                      fun i hi => by dsimp only at hi; rw [hz] at hi; c0_grind,
                                      fun i hi => by dsimp only at hi; rw [hz] at hi; c0_grind⟩
                                        hm1')
                            (fun Jw st ml3 hinv hml3 hrec => by
                              sym =>
                                fsteps
                                · ftactic =>
                                    have hlt : st.j.toNat < w.toNat := hc; clear hc
                                    have hwa : a_off.toNat + st.j.toNat < 2 ^ 32 := by
                                      have := hdr.lits_len.isLt; c0_grind
                                    have hia : a_off.toNat + st.j.toNat < st.xs.length := by
                                      have := hinv.2.2.2.2.2.2.2.1; c0_grind
                                    have hwb : b_off.toNat + st.j.toNat < 2 ^ 32 := by
                                      have := hdr.lits_len.isLt; c0_grind
                                    have hib : b_off.toNat + st.j.toNat < st.xs.length := by
                                      have := hinv.2.2.2.2.2.2.2.1; c0_grind
                                    have hwo : hdr.lits_len.toNat + st.j.toNat < 2 ^ 32 := by
                                      have := hdr.lits_cap.isLt; c0_grind
                                    have hio : hdr.lits_len.toNat + st.j.toNat < st.xs.length := by
                                      have := hinv.2.2.2.2.2.2.2.1; c0_grind
                                    have _ := hinv.2.1.lits_ptr
                                  fsteps_nogrp
                                  ftactic =>
                                    rw [ops_list_getElem_eq_getD st.xs 0#32 hia rfl,
                                      ops_list_getElem_eq_getD st.xs 0#32 hib rfl]
                                    refine wp_join_group
                                      (BitwiseGateJoin h a_off b_off op hdr st R)
                                      (fun Jg ⟨g_res, ⟨⟩⟩ ml4 ⟨hdr4, g4, aig4, ht4, hfr04, hlen4,
                                          hgg4, hsz4, hinv4, _, hok4, hpost4, hml4⟩ => by
                                        sym =>
                                          fsteps_nogrp
                                          · tactic =>
                                              have hne4 : hdr4.oom ≠ 0#32 := hc
                                              have hlen_le :
                                                  hdr.lits_len.toNat ≤ hdr4.lits_len.toNat := by
                                                have := hdr.lits_cap.isLt
                                                rw [hlen4, hinv.2.2.1, BitVec.toNat_add,
                                                  Nat.mod_eq_of_lt (by c0_grind)]
                                                c0_grind
                                              have hlen_sum :
                                                  hdr4.lits_len.toNat ≤
                                                    hdr.lits_len.toNat + w.toNat := by
                                                rw [hlen4, hinv.2.2.1, BitVec.toNat_add]
                                                exact Nat.mod_le _ _
                                              have hmul_le :
                                                  bitwiseUnitGates op * (st.j.toNat + 1) ≤
                                                    bitwiseUnitGates op * w.toNat :=
                                                Nat.mul_le_mul_left _ (by c0_grind)
                                              rw [Nat.mul_succ] at hmul_le
                                              refine hQ 0xFFFFFFFF#32 hdr4 g4 aig4 ht4
                                                st.xs ml4 hfr04
                                                (Ref.Aig.extends_trans hinv.2.2.2.2.1 hgg4)
                                                (by have := hinv.2.2.2.2.2.1; c0_grind) hinv4
                                                hinv.2.2.2.2.2.2.2.1 hinv.2.2.2.2.2.2.2.2.1 hlen_le
                                                hlen_sum (fun _ => hne4) ?_
                                                (fun h0' => absurd h0' hne4) (fun _ => rfl) hml4
                                              intro _ _ _ _ _ haig_cap hmaxg
                                              apply hok4 hinv.2.2.2.1
                                              · rw [← hinv.2.2.2.2.1.1, hinv.2.1.aig_cap]
                                                have := hinv.2.2.2.2.2.1; c0_grind
                                              · have := hinv.2.2.2.2.2.1; c0_grind
                                          · ftactic =>
                                              have hoom04 : hdr4.oom = 0#32 := hc; clear hc
                                              have _ := hfr04.lits_ptr
                                            fsteps
                                            ftactic =>
                                              obtain ⟨hrb4, hev4⟩ := hpost4 hoom04
                                              obtain ⟨hj1, hinv'⟩ := bitwiseInv_step hsA_sum hsB_sum
                                                hwfA hwfB hinv0 hinv hlt hfr04 hlen4 hoom04 hgg4
                                                hsz4 hinv4 hrb4 hev4 hio
                                              refine hrec ⟨st.j + 1#32, hdr4, g4, aig4, ht4,
                                                  st.xs.set (hdr.lits_len.toNat + st.j.toNat) g_res⟩
                                                _ (by dsimp only; c0_grind) hinv' ?_
                                            fframe)
                                      (fun Jg hJg => by
                                        have hlen0 := aigInv_aigLen_mono hinv0
                                          hinv.2.2.2.2.2.2.1 hinv.2.2.2.2.1
                                        sym =>
                                          fsteps_nogrp
                                          · tactic =>
                                              exact bitwise_gate_branch hMkAnd hsA_sum hsB_sum
                                                hwfA hwfB hlen0 hinv hlt (by rw [hc]; rfl)
                                                (by rw [hc]; simp [bitwiseUnitGates]) hml3 hJg
                                          · ftactic =>
                                              have hne3 : op ≠ 3#32 := hc; clear hc
                                              refine wp_join_group
                                                (BitwiseGateJoin h a_off b_off op hdr st R)
                                                (fun Jg2 ⟨g_r2, ⟨⟩⟩ ml4 h4 => by
                                                  sym =>
                                                    fsteps
                                                    tactic => exact h4)
                                                (fun Jg2 hJg2 => by
                                                  sym =>
                                                    fsteps
                                                    · tactic =>
                                                        exact bitwise_gate_branch hAigOr hsA_sum
                                                          hsB_sum hwfA hwfB hlen0 hinv hlt
                                                          (by rw [hc]; rfl)
                                                          (by rw [hc]; simp [bitwiseUnitGates])
                                                          hml3 hJg2
                                                    · tactic =>
                                                        have hne4 : op ≠ 4#32 := hc
                                                        have hop5 : op = 5#32 := by
                                                          have := hop
                                                          simp only [bitwiseOpValid,
                                                            decide_eq_true_eq] at this
                                                          rcases this with rfl | rfl | rfl
                                                          · exact absurd rfl hne3
                                                          · exact absurd rfl hne4
                                                          · rfl
                                                        exact bitwise_gate_branch hAigXor hsA_sum
                                                          hsB_sum hwfA hwfB hlen0 hinv hlt
                                                          (by rw [hop5]; rfl)
                                                          (by rw [hop5]; simp [bitwiseUnitGates])
                                                          hml3 hJg2))
                                · tactic =>
                                    have hge : w.toNat ≤ st.j.toNat := Nat.le_of_not_lt hc
                                    have heq : st.j.toNat = w.toNat := by have := hinv.1; c0_grind
                                    have hlen_le : hdr.lits_len.toNat ≤ st.hdr.lits_len.toNat := by
                                      have := hdr.lits_cap.isLt
                                      rw [hinv.2.2.1, BitVec.toNat_add, Nat.mod_eq_of_lt (by
                                        c0_grind)]
                                      c0_grind
                                    have hlen_sum :
                                        st.hdr.lits_len.toNat ≤ hdr.lits_len.toNat + w.toNat := by
                                      rw [hinv.2.2.1, BitVec.toNat_add]; exact Nat.mod_le _ _
                                    refine hQ hdr.lits_len st.hdr st.g st.aigW st.htS st.xs ml3
                                      hinv.2.1 hinv.2.2.2.2.1 (heq ▸ hinv.2.2.2.2.2.1)
                                      hinv.2.2.2.2.2.2.1 hinv.2.2.2.2.2.2.2.1
                                      hinv.2.2.2.2.2.2.2.2.1 hlen_le hlen_sum
                                      (fun hne => absurd h0 hne) (fun _ _ _ _ _ _ _ => hinv.2.2.2.1)
                                      ?_ (fun hne => absurd hinv.2.2.2.1 hne) hml3
                                    intro _
                                    exact ⟨h0, hop, hsA, hsB, hroom', rfl, hinv.2.2.1,
                                      heq ▸ hinv.2.2.2.2.2.2.2.2.2.1,
                                      fun i hi => hinv.2.2.2.2.2.2.2.2.2.2 i (heq ▸ hi)⟩)
                    · next hnroom =>
                      intro m1 hm1
                      let hdr1 : BVHdrState :=
                        { hdr with oom := if hdr.oom ≠ 0#32 then hdr.oom else 1#32 }
                      have hoom1 : hdr1.oom = 1#32 := by simp [hdr1, h0]
                      have hfr1 : hdr.BlastFrame hdr1 := Modifies.set_oom _ hdr _
                      sym =>
                        fsteps
                        · ftactic =>
                            refine hQ 0xFFFFFFFF#32 hdr1 g aigW htS lits0 m1 hfr1
                              (aig_le_refl g) (Nat.le_add_right _ _)
                              (aigInv_set_oom _ hinv0) rfl (fun _ _ => rfl) (Nat.le_refl _)
                              (Nat.le_add_right _ _) (fun hne => absurd h0 hne)
                              (fun _ _ _ _ hr _ _ => False.elim (hnroom ⟨h0, hsA_cap, hr⟩))
                              (fun h0' => absurd h0' (by rw [hoom1]; decide)) (fun _ => rfl) ?_
                          fframe
                · tactic => refine ⟨rfl, fun ⟨_, _, hs⟩ => by simp [hs] at hc⟩
              · tactic => refine ⟨rfl, fun ⟨_, hs, _⟩ => by simp [hs] at hc⟩))
    (fun J1 hJ1 => by
      sym =>
        fsteps
        · ftactic =>
            let hdr' : BVHdrState := { hdr with oom := (1 : BitVec 32) }
            have hfr : hdr.BlastFrame hdr' := Modifies.set_oom _ hdr 1#32
            have hinv_bad : bitwiseOpValid op = false := by
              simp only [bitwiseOpValid, decide_eq_false_iff_not]
              rintro (rfl | rfl | rfl) <;> contradiction
            refine hQ 0xFFFFFFFF#32 hdr' g aigW htS lits0 _ hfr (aig_le_refl g)
              (Nat.le_add_right _ _) (aigInv_set_oom (1 : BitVec 32) hinv0) rfl
              (fun _ _ => rfl) (Nat.le_refl _) (Nat.le_add_right _ _)
              (fun _ => by simp [hdr']) (fun _ hv => by rw [hinv_bad] at hv; cases hv)
              (fun h0 => False.elim (by simp [hdr'] at h0)) (fun _ => rfl) ?_
          fframe
        · tactic => simp [bitwiseOpValid, hc]
        · tactic => simp [bitwiseOpValid, hc]
        · tactic => simp [bitwiseOpValid, hc])

end LeanQbe.T.Examples.Bitblast.Proofs.OpsCore
