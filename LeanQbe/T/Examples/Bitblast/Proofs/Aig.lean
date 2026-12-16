/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Bitblast.Src.Aig
public import LeanQbe.T.Examples.Bitblast.Spec.Aig
public import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.Examples.Bitblast.Proofs.Lib.Arena
import LeanQbe.T.Examples.Bitblast.Proofs.Lib.SpecsLemmas
import LeanQbe.T.Examples.Bitblast.Proofs.Lib.TacticsPrelude
import LeanQbe.T.Logic.FrameCalc.Std.Join
import LeanQbe.T.Logic.FrameCalc.Std.Loop
import LeanQbe.T.Logic.MemLemmas

/-!
# Segment Certificate & WP Soundness Proofs for `Bitblast.Src.Aig` (`Proofs.Aig`)

Coalesced upward-only module establishing all `11` AIG/literal-arena C0 WP proofs,
`specs_sigs`, and `cert : SegCert [] Src.Aig.fns Spec.Aig.specs` (`0` `public section`,
`framecalc.check = true`).
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.canonAddr true

namespace LeanQbe.T.Examples.Bitblast.Spec.Aig

open LeanQbe.T

public theorem specs_nodup : (specs.map SpecEntry.name).Nodup := by decide

public theorem specs_noExit : specs.all SpecEntry.noExit = true := rfl

public theorem specs_xfree : ∀ e ∈ specs, Spec.XFree e.spec := by
  intro e he
  simp only [specs, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    exact fun _ _ _ _ _ h => h

public theorem own_has {Γ : Env} (hOwn : Γ.Sat specs) (i : Nat)
    {e : SpecEntry} (he : specs[i]? = some e) : Γ.Has e.name e.spec :=
  Env.Sat.has hOwn (List.mem_of_getElem? he) (specs_xfree e (List.mem_of_getElem? he))

end LeanQbe.T.Examples.Bitblast.Spec.Aig

namespace LeanQbe.T.Examples.Bitblast.Proofs.Aig

open LeanQbe.T LeanQbe.T.FC LeanQbe.T.FC.Ext LeanQbe.T.ProofUtil
open scoped LeanQbe.T.FC LeanQbe.T.FC.Wnf LeanQbe.T.Examples.Bitblast.Proofs.Lib
open scoped LeanQbe.T.C0Grind
open LeanQbe.T.Examples.Bitblast.Ref LeanQbe.T.Examples.Bitblast.Spec
open LeanQbe.T.Examples.Bitblast.Spec.Aig LeanQbe.T.Examples.Bitblast.Src
open LeanQbe.T.Examples.Bitblast.Src.Aig LeanQbe.T.Examples.Bitblast.Proofs.Lib

/-! ### Shared AIG Bitvector & Step Helpers -/

private theorem bv32_xor1_shr1_toNat (l : BitVec 32) :
    ((l ^^^ 1#32) >>> 1).toNat = (l >>> 1).toNat :=
  congrArg BitVec.toNat (by c0_bv_bit_grind : (l ^^^ 1#32) >>> 1 = l >>> 1)

private theorem oom_zero_of_imp {o1 o2 : BitVec 32}
    (h : o1 ≠ 0#32 → o2 ≠ 0#32) (h2 : o2 = 0#32) : o1 = 0#32 :=
  Classical.byContradiction (h · h2)

private theorem aig_len_le_of_ext {h1 h2 : BVHdrState} {g1 g2 : Aig}
    {aw1 aw2 : List (BitVec 64)} {ht1 ht2 : List (BitVec 32)}
    (hi1 : AigInv h1 g1 aw1 ht1) (hi2 : AigInv h2 g2 aw2 ht2) (he : g1 ≤ g2) :
    h1.aig_len.toNat ≤ h2.aig_len.toNat := by
  rw [hi1.aig_len_eq, hi2.aig_len_eq, he.1]
  exact Nat.add_le_add_left he.2.1 _

private theorem bv_mk_and_step {Γ : Env} (hMkAnd : Γ.Has "bv_mk_and" bvMkAndSpec)
    {rs : List Ty} {Q : Post rs} {X : XPost} {h : Val i64} (lhs rhs : Val i32)
    {hdr : BVHdrState} {g : Aig} {aw : List (BitVec 64)} {ht : List (BitVec 32)}
    {R : Mem 64 → Prop} {m : Mem 64} {k : Tup Val [i32] → Expr Val Cont rs}
    (hinv : AigInv hdr g aw ht)
    (hbd : hdr.oom = 0#32 → (lhs >>> 1).toNat < hdr.aig_len.toNat ∧
      (rhs >>> 1).toNat < hdr.aig_len.toNat)
    (hm : (bvHdrMem h hdr ⋆ array64 hdr.aig_ptr aw ⋆ array (t := i32) hdr.ht_ptr ht ⋆ R) m)
    (hk : ∀ (ret : BitVec 32) (hdr' : BVHdrState) (g' : Aig)
      (aw' : List (BitVec 64)) (ht' : List (BitVec 32)) (m' : Mem 64),
      hdr.AigFrame hdr' → g ≤ g' →
      g'.nodes.size ≤ g.nodes.size + 1 → AigInv hdr' g' aw' ht' →
      (hdr.oom ≠ 0#32 → hdr'.oom ≠ 0#32) →
      (hdr.oom = 0#32 → g.A + 1 + g.nodes.size + 1 ≤ hdr.aig_cap.toNat →
        g.nodes.size + 1 ≤ bvMaxGates → hdr'.oom = 0#32) →
      (hdr'.oom = 0#32 → (ret >>> 1).toNat < hdr'.aig_len.toNat ∧ ∀ ρ,
        g'.evalLit ρ (UInt32.ofBitVec ret) =
          (g.evalLit ρ (UInt32.ofBitVec lhs) && g.evalLit ρ (UInt32.ofBitVec rhs))) →
      (bvHdrMem h hdr' ⋆ array64 hdr'.aig_ptr aw' ⋆ array (t := i32) hdr'.ht_ptr ht' ⋆ R) m' →
      wp Γ Q X (k (ret, ())) m') :
    wp Γ Q X (.call "bv_mk_and" (as := [i64, i32, i32]) (bs := [i32])
      (Arg.var h, Arg.var lhs, Arg.var rhs, ()) k) m :=
  wp_call_of_spec _ _ (hMkAnd _ _ _ _ ⟨hdr, g, aw, ht, R, hinv, hbd, hm, hk⟩)

/-! ### `bv_hash_pair` -/

private theorem bv_hash_pair_wp (Γ : Env) :
    ∀ xs m Q X, bvHashPairSpec xs m Q X → Func.wp Γ bv_hash_pair_body xs m Q X := by
  rintro ⟨lhs, rhs, ⟨⟩⟩ m Q X hQ
  rw [Func.wp]; delta bv_hash_pair_body
  sym => fsteps

/-! ### `bv_aig_init` -/

private theorem list_eq_replicate_of_getD {xs : List (BitVec 32)} {n : Nat}
    (hlen : xs.length = n) (hz : ∀ k < n, xs.getD k 1#32 = 0#32) :
    xs = List.replicate n 0#32 := by
  apply List.ext_getElem
  · simpa using hlen
  · intro i hi1 _
    have hget := hz i (hlen ▸ hi1)
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi1, Option.getD_some] at hget
    simpa [List.getElem_replicate] using hget

private theorem bv_aig_init_wp (Γ : Env) :
    ∀ xs m Q X, bvAigInitSpec xs m Q X → Func.wp Γ bv_aig_init_body xs m Q X := by
  rintro ⟨h, aigPtr, aigCap, htPtr, htMask, numAtoms, ⟨⟩⟩ m Q X
    ⟨hdr, htSlots, R, hlen, hbd, hna, hm, hQ⟩
  let hdr' : BVHdrState :=
    { hdr with
      aig_ptr := aigPtr, aig_cap := aigCap, ht_ptr := htPtr,
      ht_mask := htMask, num_atoms := numAtoms,
      aig_len := numAtoms + 1#32, oom := 0#32 }
  have hna_eq : numAtoms + 1#32 = BitVec.ofNat 32 (numAtoms.toNat + 1) := by
    apply BitVec.eq_of_toNat_eq; wnf_omega
  sym =>
    fsteps_nogrp
    ftactic =>
      refine wp_while_record
        (proj := fun st : BitVec 64 × List (BitVec 32) => (st.1, ()))
        (μ := fun st => htSlots.length - st.1.toNat)
        (Inv := fun st => st.1.toNat ≤ htSlots.length ∧
          st.2.length = htSlots.length ∧
          ∀ k < st.1.toNat, st.2.getD k 1#32 = 0#32)
        (MemPred := fun st => bvHdrMem h hdr' ⋆ array (t := i32) htPtr st.2)
        (R := R) ?_ ?_
      · intro Jw hJw
        sym =>
          fsteps
          ftactic =>
            refine hJw (0#64, htSlots) _ ⟨Nat.zero_le _, rfl, fun _ hk => by simp at hk⟩
              (by fperm [BVHdrState.set_aig_ptr, BVHdrState.set_aig_cap, BVHdrState.set_ht_ptr,
                BVHdrState.set_ht_mask, BVHdrState.set_num_atoms, BVHdrState.set_aig_len,
                BVHdrState.set_oom])
      · rintro Jw ⟨i, cur⟩ ml ⟨hi_le, hcur_len, hzero⟩ hml ih
        dsimp only at hi_le hcur_len hzero hml
        have hns : (htMask.setWidth 64 + 1#64).toNat = htSlots.length := by wnf_omega
        sym =>
          fsteps_nogrp
          · ftactic =>
              have hi_raw : i.toNat < (htMask.setWidth 64 + 1#64).toNat := by c0_grind
              have hi_lt : i.toNat < cur.length := by c0_grind
            fsteps
            ftactic =>
              have hi_lt_s : i.toNat < htSlots.length := by c0_grind
              have hi1 : (i + 1#64).toNat = i.toNat + 1 := by
                have := htMask.isLt
                rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl,
                  Nat.mod_eq_of_lt (by c0_grind)]
              refine ih (i + 1#64, cur.set i.toNat 0#32) _ (by dsimp only; c0_grind)
                ⟨by dsimp only; c0_grind, by simpa using hcur_len, fun k hk => ?_⟩
                (by rename_i m' pk hpk _ hm'; rw [hpk] at hm'; fperm hm')
              dsimp only at hk ⊢
              by_cases hki : k = i.toNat
              · subst hki; simp [List.getD_eq_getElem?_getD, hi_lt]
              · rw [List.getD_eq_getElem?_getD, List.getElem?_set_ne (by c0_grind)]
                exact hzero k (by c0_grind)
          · ftactic =>
              have hi_ge : (htMask.setWidth 64 + 1#64).toNat ≤ i.toNat := by c0_grind
              have hi_eq : i.toNat = htSlots.length := by c0_grind
              have hrep := list_eq_replicate_of_getD hcur_len (by simpa [hi_eq] using hzero)
              dsimp only [hdr'] at hml
              rw [hrep, hlen, hna_eq] at hml
              exact hml

/-! ### `bv_mk_and` -/

private theorem packAigGate_zext_shl32 (l r : BitVec 32) :
    l.setWidth 64 ||| (r.setWidth 64 <<< 32) =
      packAigGate (UInt32.ofBitVec l) (UInt32.ofBitVec r) := rfl

private theorem bv32_shl1_shr1_toNat {x : BitVec 32} (hx : x.toNat < 2 ^ 31) :
    ((x <<< 1) >>> 1).toNat = x.toNat := by wnf_omega

private theorem u32_ofBv_shl1 {x : BitVec 32} (hx : x.toNat < 2 ^ 31) :
    UInt32.ofBitVec (x <<< 1) = UInt32.ofNat (2 * x.toNat) := by
  apply UInt32.toBitVec_inj.mp; apply BitVec.eq_of_toNat_eq
  change (x <<< 1).toNat = (BitVec.ofNat 32 (2 * x.toNat)).toNat
  wnf_omega

private theorem evalLit_two_mul_node (g : Aig) (ρ : Nat → Bool) {idx : BitVec 32}
    (hidx : idx.toNat < 2 ^ 31) :
    g.evalLit ρ (UInt32.ofBitVec (idx <<< 1)) = g.evalNode ρ idx.toNat := by
  unfold Aig.evalLit
  have hlsr : ((UInt32.ofBitVec (idx <<< 1)) >>> 1).toNat = idx.toNat := by
    rw [u32_ofBv_shr1_toNat, bv32_shl1_shr1_toNat hidx]
  have hand : (UInt32.ofBitVec (idx <<< 1) &&& 1) = 0 := by
    apply UInt32.toBitVec_inj.mp; apply BitVec.eq_of_toNat_eq
    change ((idx <<< 1) &&& 1#32).toNat = 0
    rw [bv32_and1_toNat]; wnf_omega
  rw [hlsr, hand]; simp

private theorem evalLit_hit_gate {g : Aig} (hwf : g.Wf) (ρ : Nat → Bool) {idx l r : BitVec 32}
    {i : Nat} (hi : i < g.nodes.size) (hidx : idx.toNat = g.A + 1 + i)
    (hbd : idx.toNat < 2 ^ 31)
    (hl : g.nodes[i].1 = UInt32.ofBitVec l) (hr : g.nodes[i].2 = UInt32.ofBitVec r) :
    g.evalLit ρ (UInt32.ofBitVec (idx <<< 1)) =
      (g.evalLit ρ (UInt32.ofBitVec l) && g.evalLit ρ (UInt32.ofBitVec r)) := by
  rw [evalLit_two_mul_node g ρ hbd, hidx, Aig.evalNode_gate hwf ρ hi, hl, hr]

private theorem aigInv_pushNode {hdr : BVHdrState} {g : Aig} {aigWords : List (BitVec 64)}
    {htSlots : List (BitVec 32)} (hinv : AigInv hdr g aigWords htSlots)
    {l r : BitVec 32} (wslot : BitVec 32)
    (hl : (l >>> 1).toNat < hdr.aig_len.toNat) (hr : (r >>> 1).toNat < hdr.aig_len.toNat)
    (hcap : hdr.aig_len.toNat < hdr.aig_cap.toNat)
    (hmax : g.nodes.size < bvMaxGates) :
    let len := hdr.aig_len
    let key := packAigGate (UInt32.ofBitVec l) (UInt32.ofBitVec r)
    let res := g.pushNode (UInt32.ofBitVec l) (UInt32.ofBitVec r)
    AigInv { hdr with aig_len := len + 1#32 } res.1 (aigWords.set len.toNat key)
      (htSlots.set wslot.toNat len) := by
  intro len key res
  have hlen_eq : len.toNat = g.A + 1 + g.nodes.size := hinv.aig_len_eq
  have hcap_lt : aigWords.length < bvDimacsBound := hinv.aig_cap_lt
  have hl' : ((UInt32.ofBitVec l) >>> 1).toNat < g.A + 1 + g.nodes.size := by
    rw [u32_ofBv_shr1_toNat, ← hlen_eq]; exact hl
  have hr' : ((UInt32.ofBitVec r) >>> 1).toNat < g.A + 1 + g.nodes.size := by
    rw [u32_ofBv_shr1_toNat, ← hlen_eq]; exact hr
  have hlen_lt_cap : len.toNat < aigWords.length := hinv.aig_cap_eq ▸ hcap
  have hdim : bvDimacsBound = 268435456 := rfl
  have hlen_plus1_lt32 : len.toNat + 1 < 2 ^ 32 := by c0_grind
  refine ⟨Aig.pushNode_wf hinv.wf hl' hr', hinv.num_atoms_eq, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_⟩
  · simp [res, Aig.pushNode, hlen_eq, BitVec.toNat_add]; c0_grind
  · simp [res, Aig.pushNode, List.length_set]; c0_grind
  · simpa [List.length_set] using hinv.aig_cap_eq
  · simpa [List.length_set] using hinv.aig_cap_lt
  · simp [res, Aig.pushNode]; c0_grind
  · refine ⟨by simp [res, Aig.pushNode, List.length_set]; c0_grind, fun i hi => ?_⟩
    simp only [res, Aig.pushNode, Array.size_push] at hi
    simp only [res, Aig.pushNode, Array.getElem_push]
    by_cases hlt : i < g.nodes.size
    · have hne : len.toNat ≠ g.A + 1 + i := by c0_grind
      simp only [hlt, ↓reduceDIte]
      rw [List.getElem_set_ne hne]
      exact hinv.words_match.gate_eq i hlt
    · have heq : i = g.nodes.size := by c0_grind
      subst heq
      simp only [Nat.lt_irrefl, ↓reduceDIte, ← hlen_eq]
      rw [List.getElem_set_self (by simpa [List.length_set] using hlen_lt_cap)]
  · simpa [List.length_set] using hinv.ht_len
  · simpa [List.length_set] using hinv.ht_mask_lt
  · simpa [List.length_set] using hinv.ht_pos
  · simpa [List.length_set] using hinv.ht_bound

private theorem bv_mk_and_const_post {Q : Post [i32]} {h : Val i64} {lhs rhs ret : BitVec 32}
    {hdr : BVHdrState} {g : Aig} {aigWords : List (BitVec 64)} {htSlots : List (BitVec 32)}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hinv : AigInv hdr g aigWords htSlots) (hoom0 : hdr.oom = 0#32)
    (hret : (ret >>> 1).toNat < hdr.aig_len.toNat)
    (hev : ∀ ρ, g.evalLit ρ (UInt32.ofBitVec ret) =
      (g.evalLit ρ (UInt32.ofBitVec lhs) && g.evalLit ρ (UInt32.ofBitVec rhs)))
    (hm : (bvHdrMem h hdr ⋆ array64 hdr.aig_ptr aigWords ⋆
      array (t := i32) hdr.ht_ptr htSlots ⋆ R) m)
    (hQ : ∀ (ret : BitVec 32) (hdr' : BVHdrState) (g' : Aig)
      (aigWords' : List (BitVec 64)) (htSlots' : List (BitVec 32)) (m' : Mem 64),
      hdr.AigFrame hdr' → g ≤ g' → g'.nodes.size ≤ g.nodes.size + 1 →
      AigInv hdr' g' aigWords' htSlots' → (hdr.oom ≠ 0#32 → hdr'.oom ≠ 0#32) →
      (hdr.oom = 0#32 → g.A + 1 + g.nodes.size + 1 ≤ hdr.aig_cap.toNat →
        g.nodes.size + 1 ≤ bvMaxGates → hdr'.oom = 0#32) →
      (hdr'.oom = 0#32 → (ret >>> 1).toNat < hdr'.aig_len.toNat ∧ ∀ ρ : Nat → Bool,
        g'.evalLit ρ (UInt32.ofBitVec ret) =
          (g.evalLit ρ (UInt32.ofBitVec lhs) && g.evalLit ρ (UInt32.ofBitVec rhs))) →
      (bvHdrMem h hdr' ⋆ array64 hdr'.aig_ptr aigWords' ⋆
        array (t := i32) hdr'.ht_ptr htSlots' ⋆ R) m' →
      Q (ret, ()) m') :
    Q (ret, ()) m :=
  hQ ret hdr g aigWords htSlots m (Modifies.refl _ hdr) (Aig.extends_rfl g) (Nat.le_succ _)
    hinv (fun h => absurd hoom0 h) (fun _ _ _ => hoom0) (fun _ => ⟨hret, hev⟩) hm

private theorem bv_mk_and_push_post {Q : Post [i32]} {h : Val i64} {lhs rhs l r wslot : BitVec 32}
    {hdr : BVHdrState} {g : Aig} {aigWords : List (BitVec 64)} {htSlots : List (BitVec 32)}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hinv : AigInv hdr g aigWords htSlots)
    (hl_lt : (l >>> 1).toNat < hdr.aig_len.toNat)
    (hr_lt : (r >>> 1).toNat < hdr.aig_len.toNat)
    (heval_lr : ∀ ρ : Nat → Bool,
      (g.evalLit ρ (UInt32.ofBitVec l) && g.evalLit ρ (UInt32.ofBitVec r)) =
        (g.evalLit ρ (UInt32.ofBitVec lhs) && g.evalLit ρ (UInt32.ofBitVec rhs)))
    (hoom0 : hdr.oom = 0#32) (hcap_ok : hdr.aig_len.toNat < hdr.aig_cap.toNat)
    (hlen_dim : hdr.aig_len.toNat < bvDimacsBound) (hng_max : g.nodes.size < bvMaxGates)
    (hm : (bvHdrMem h { hdr with aig_len := hdr.aig_len + 1#32 } ⋆
      array64 hdr.aig_ptr (aigWords.set hdr.aig_len.toNat
        (packAigGate (UInt32.ofBitVec l) (UInt32.ofBitVec r))) ⋆
      array (t := i32) hdr.ht_ptr (htSlots.set wslot.toNat hdr.aig_len) ⋆ R) m)
    (hQ : ∀ (ret : BitVec 32) (hdr' : BVHdrState) (g' : Aig)
      (aigWords' : List (BitVec 64)) (htSlots' : List (BitVec 32)) (m' : Mem 64),
      hdr.AigFrame hdr' → g ≤ g' → g'.nodes.size ≤ g.nodes.size + 1 →
      AigInv hdr' g' aigWords' htSlots' → (hdr.oom ≠ 0#32 → hdr'.oom ≠ 0#32) →
      (hdr.oom = 0#32 → g.A + 1 + g.nodes.size + 1 ≤ hdr.aig_cap.toNat →
        g.nodes.size + 1 ≤ bvMaxGates → hdr'.oom = 0#32) →
      (hdr'.oom = 0#32 → (ret >>> 1).toNat < hdr'.aig_len.toNat ∧ ∀ ρ : Nat → Bool,
        g'.evalLit ρ (UInt32.ofBitVec ret) =
          (g.evalLit ρ (UInt32.ofBitVec lhs) && g.evalLit ρ (UInt32.ofBitVec rhs))) →
      (bvHdrMem h hdr' ⋆ array64 hdr'.aig_ptr aigWords' ⋆
        array (t := i32) hdr'.ht_ptr htSlots' ⋆ R) m' →
      Q (ret, ()) m') :
    Q (hdr.aig_len <<< 1, ()) m := by
  have hdim_val : bvDimacsBound = 268435456 := rfl
  have hlen_plus1_lt32 : hdr.aig_len.toNat + 1 < 2 ^ 32 := by rw [hdim_val] at hlen_dim; c0_grind
  have hlen_lt_31 : hdr.aig_len.toNat < 2 ^ 31 := by rw [hdim_val] at hlen_dim; c0_grind
  let key := packAigGate (UInt32.ofBitVec l) (UInt32.ofBitVec r)
  let res := g.pushNode (UInt32.ofBitVec l) (UInt32.ofBitVec r)
  have hinv' := aigInv_pushNode hinv wslot hl_lt hr_lt hcap_ok hng_max
  refine hQ (hdr.aig_len <<< 1) { hdr with aig_len := hdr.aig_len + 1#32 } res.1
    (aigWords.set hdr.aig_len.toNat key) (htSlots.set wslot.toNat hdr.aig_len) m
    (Modifies.set_aig_len _ hdr _)
    (Aig.pushNode_extends g (UInt32.ofBitVec l) (UInt32.ofBitVec r))
    (by simp [res, Aig.pushNode]) hinv' (fun h => absurd hoom0 h)
    (fun _ _ _ => hoom0) (fun _ => ⟨?_, fun ρ => ?_⟩) hm
  · have := bv32_shl1_shr1_toNat hlen_lt_31
    dsimp only
    have h1 : (hdr.aig_len + 1#32).toNat = hdr.aig_len.toNat + 1 := by c0_grind
    c0_grind
  · have hres_eq : UInt32.ofBitVec (hdr.aig_len <<< 1) = res.2 := by
      rw [u32_ofBv_shl1 hlen_lt_31, hinv.aig_len_eq]; rfl
    have hbound : 2 * (g.A + 1 + g.nodes.size) < 4294967296 := by rw [← hinv.aig_len_eq]; c0_grind
    have hl' : ((UInt32.ofBitVec l) >>> 1).toNat < g.A + 1 + g.nodes.size := by
      rw [u32_ofBv_shr1_toNat, ← hinv.aig_len_eq]; exact hl_lt
    have hr' : ((UInt32.ofBitVec r) >>> 1).toNat < g.A + 1 + g.nodes.size := by
      rw [u32_ofBv_shr1_toNat, ← hinv.aig_len_eq]; exact hr_lt
    rw [hres_eq, Aig.pushNode_evalLit hinv.wf ρ hl' hr' hbound, heval_lr]

private theorem bv_mk_and_oom_post {Q : Post [i32]} {h : Val i64} {lhs rhs : BitVec 32}
    {hdr : BVHdrState} {g : Aig} {aigWords : List (BitVec 64)} {htSlots : List (BitVec 32)}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hinv : AigInv hdr g aigWords htSlots) (hoom0 : hdr.oom = 0#32)
    (hfail : ¬(hdr.aig_len.toNat < hdr.aig_cap.toNat ∧ g.nodes.size < bvMaxGates))
    (hm : (bvHdrMem h { hdr with oom := 1#32 } ⋆
      (array64 hdr.aig_ptr aigWords ⋆ (array (t := i32) hdr.ht_ptr htSlots ⋆ R))) m)
    (hQ : ∀ (ret : BitVec 32) (hdr' : BVHdrState) (g' : Aig)
      (aigWords' : List (BitVec 64)) (htSlots' : List (BitVec 32)) (m' : Mem 64),
      hdr.AigFrame hdr' → g ≤ g' → g'.nodes.size ≤ g.nodes.size + 1 →
      AigInv hdr' g' aigWords' htSlots' → (hdr.oom ≠ 0#32 → hdr'.oom ≠ 0#32) →
      (hdr.oom = 0#32 → g.A + 1 + g.nodes.size + 1 ≤ hdr.aig_cap.toNat →
        g.nodes.size + 1 ≤ bvMaxGates → hdr'.oom = 0#32) →
      (hdr'.oom = 0#32 → (ret >>> 1).toNat < hdr'.aig_len.toNat ∧ ∀ ρ : Nat → Bool,
        g'.evalLit ρ (UInt32.ofBitVec ret) =
          (g.evalLit ρ (UInt32.ofBitVec lhs) && g.evalLit ρ (UInt32.ofBitVec rhs))) →
      (bvHdrMem h hdr' ⋆ array64 hdr'.aig_ptr aigWords' ⋆
        array (t := i32) hdr'.ht_ptr htSlots' ⋆ R) m' →
      Q (ret, ()) m') :
    Q (0#32, ()) m := by
  refine hQ 0#32 { hdr with oom := 1#32 } g aigWords htSlots m
    (Modifies.set_oom _ hdr 1#32)
    (Aig.extends_rfl g) (Nat.le_succ _) { hinv with } (fun h => absurd hoom0 h) ?_
    (fun h => by cases h) (by fperm hm)
  intro _ hcap_ok hmax_ok
  exfalso; apply hfail
  have := hinv.aig_len_eq
  exact ⟨by c0_grind, by c0_grind⟩

private theorem bv_mk_and_hit_post {Q : Post [i32]} {h : Val i64} {lhs rhs l r idx : BitVec 32}
    {hdr : BVHdrState} {g : Aig} {aigWords : List (BitVec 64)} {htSlots : List (BitVec 32)}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hinv : AigInv hdr g aigWords htSlots)
    (heval_lr : ∀ ρ : Nat → Bool,
      (g.evalLit ρ (UInt32.ofBitVec l) && g.evalLit ρ (UInt32.ofBitVec r)) =
        (g.evalLit ρ (UInt32.ofBitVec lhs) && g.evalLit ρ (UInt32.ofBitVec rhs)))
    (hoom0 : hdr.oom = 0#32)
    (hidx_gt : hdr.num_atoms.toNat < idx.toNat) (hidx_lt : idx.toNat < hdr.aig_len.toNat)
    (hidx_lt_aw : idx.toNat < aigWords.length)
    (hkey_eq : aigWords[idx.toNat]'hidx_lt_aw =
      packAigGate (UInt32.ofBitVec l) (UInt32.ofBitVec r))
    (hm : (bvHdrMem h hdr ⋆ array64 hdr.aig_ptr aigWords ⋆
      array (t := i32) hdr.ht_ptr htSlots ⋆ R) m)
    (hQ : ∀ (ret : BitVec 32) (hdr' : BVHdrState) (g' : Aig)
      (aigWords' : List (BitVec 64)) (htSlots' : List (BitVec 32)) (m' : Mem 64),
      hdr.AigFrame hdr' → g ≤ g' → g'.nodes.size ≤ g.nodes.size + 1 →
      AigInv hdr' g' aigWords' htSlots' → (hdr.oom ≠ 0#32 → hdr'.oom ≠ 0#32) →
      (hdr.oom = 0#32 → g.A + 1 + g.nodes.size + 1 ≤ hdr.aig_cap.toNat →
        g.nodes.size + 1 ≤ bvMaxGates → hdr'.oom = 0#32) →
      (hdr'.oom = 0#32 → (ret >>> 1).toNat < hdr'.aig_len.toNat ∧ ∀ ρ : Nat → Bool,
        g'.evalLit ρ (UInt32.ofBitVec ret) =
          (g.evalLit ρ (UInt32.ofBitVec lhs) && g.evalLit ρ (UInt32.ofBitVec rhs))) →
      (bvHdrMem h hdr' ⋆ array64 hdr'.aig_ptr aigWords' ⋆
        array (t := i32) hdr'.ht_ptr htSlots' ⋆ R) m' →
      Q (ret, ()) m') :
    Q (idx <<< 1, ()) m := by
  have hi_lt : idx.toNat - (g.A + 1) < g.nodes.size := by
    have := hinv.num_atoms_eq; have := hinv.aig_len_eq; c0_grind
  have hidx_eq : idx.toNat = g.A + 1 + (idx.toNat - (g.A + 1)) := by
    have := hinv.num_atoms_eq; c0_grind
  have hgate := hinv.words_match.gate_eq _ hi_lt
  simp only [← hidx_eq] at hgate
  rw [hgate] at hkey_eq
  have ⟨hl_eq, hr_eq⟩ := packAigGate_inj hkey_eq
  have hidx_31 : idx.toNat < 2 ^ 31 := by
    have := hinv.aig_cap_lt; unfold bvDimacsBound at this; c0_grind
  refine bv_mk_and_const_post hinv hoom0 ?_ (fun ρ => ?_) hm hQ
  · have := bv32_shl1_shr1_toNat hidx_31; c0_grind
  · rw [evalLit_hit_gate hinv.wf ρ hi_lt hidx_eq hidx_31 hl_eq hr_eq, heval_lr]

private theorem bv_mk_and_wp (Γ : Env) (hHash : Γ.Has "bv_hash_pair" bvHashPairSpec) :
    ∀ xs m Q X, bvMkAndSpec xs m Q X → Func.wp Γ bv_mk_and_body xs m Q X := by
  rintro ⟨h, lhs, rhs, ⟨⟩⟩ m Q X
    ⟨hdr, g, aigWords, htSlots, R, hinv, hbd_in, hm, hQ⟩
  have haig_cap_eq := hinv.aig_cap_eq
  have haig_len_le_cap := hinv.aig_len_le_cap
  have hlen_pos : (0#32 >>> 1).toNat < hdr.aig_len.toNat := by have := hinv.aig_len_eq; simp; omega
  sym =>
    fsteps_nogrp
    · ftactic =>
        have hoom_ne : hdr.oom ≠ 0#32 := by c0_grind
        exact hQ 0#32 hdr g aigWords htSlots m (Modifies.refl _ hdr) (Aig.extends_rfl g)
          (Nat.le_succ _) hinv (fun _ => hoom_ne)
          (fun h0 => absurd h0 hoom_ne) (fun h0 => absurd h0 hoom_ne) hm
    · ftactic =>
        have hoom0 : hdr.oom = 0#32 := by c0_grind
        have hl0 : lhs = 0#32 := by c0_grind
        subst hl0
        exact bv_mk_and_const_post hinv hoom0 hlen_pos (fun _ => by simp) hm hQ
    · ftactic =>
        have hoom0 : hdr.oom = 0#32 := by c0_grind
        have hr0 : rhs = 0#32 := by c0_grind
        subst hr0
        exact bv_mk_and_const_post hinv hoom0 hlen_pos (fun _ => by simp) hm hQ
    · ftactic =>
        have hoom0 : hdr.oom = 0#32 := by c0_grind
        have hl1 : lhs = 1#32 := by c0_grind
        subst hl1
        exact bv_mk_and_const_post hinv hoom0 (hbd_in hoom0).2 (fun _ => by simp) hm hQ
    · ftactic =>
        have hoom0 : hdr.oom = 0#32 := by c0_grind
        have hr1 : rhs = 1#32 := by c0_grind
        subst hr1
        exact bv_mk_and_const_post hinv hoom0 (hbd_in hoom0).1 (fun _ => by simp) hm hQ
    · ftactic =>
        have hoom0 : hdr.oom = 0#32 := by c0_grind
        have hlr : lhs = rhs := by c0_grind
        subst hlr
        exact bv_mk_and_const_post hinv hoom0 (hbd_in hoom0).1 (fun _ => by simp) hm hQ
    · ftactic =>
        have hoom0 : hdr.oom = 0#32 := by c0_grind
        have hcomp : lhs = rhs ^^^ 1#32 := by c0_grind
        subst hcomp
        exact bv_mk_and_const_post hinv hoom0 hlen_pos
          (fun ρ => by rw [evalLit_ofBv_xor1]; simp) hm hQ
    · ftactic =>
        have hoom0 : hdr.oom = 0#32 := by c0_grind
        have ⟨hl_bd, hr_bd⟩ := hbd_in hoom0
        refine wp_join_state_pure (α := BitVec 32 × BitVec 32)
          (fun lr => (lr.1, lr.2, ()))
          (fun lr => (lr.1 >>> 1).toNat < hdr.aig_len.toNat ∧
            (lr.2 >>> 1).toNat < hdr.aig_len.toNat ∧
            ∀ ρ, (g.evalLit ρ (UInt32.ofBitVec lr.1) && g.evalLit ρ (UInt32.ofBitVec lr.2)) =
              (g.evalLit ρ (UInt32.ofBitVec lhs) && g.evalLit ρ (UInt32.ofBitVec rhs)))
          ?_ ?_
        · intro J ⟨l, r⟩ ⟨hl_lt, hr_lt, heval_lr⟩
          sym =>
            fsteps_nogrp
            · ftactic =>
                have ha_lt_len : ¬ hdr.aig_len.toNat ≤ hdr.num_atoms.toNat := by
                  have h1 := hinv.num_atoms_eq; have h2 := hinv.aig_len_eq; c0_grind
                refine wp_join0 (fun _ => False) (fun _ _ h => h.elim) (fun J' hJ' => ?_)
                sym =>
                  fsteps_nogrp
                  fcall hHash
                  fsteps_nogrp
                  ftactic =>
                    clear hJ'
                    rename_i h0_hash
                    have hmask_h0 : (h0_hash &&& hdr.ht_mask).toNat < htSlots.length :=
                      hinv.ht_mask_lt h0_hash
                    refine wp_while_break_state
                      (β := BitVec 32 × BitVec 32 × BitVec 32)
                      (α := BitVec 32 × BitVec 32)
                      (fun b => (b.1, b.2.1, b.2.2, ()))
                      (fun b ml => ml = m ∧ b.2.1.toNat < htSlots.length)
                      (fun s => (s.1, s.2, ()))
                      (fun s => 64 - s.2.toNat)
                      (fun s ml => ml = m ∧ s.1.toNat < htSlots.length ∧ s.2.toNat ≤ 64)
                      ?_ ?_ ?_
                    · intro B ⟨slot, wslot, probe⟩ m_after ⟨hm_after, hwslot⟩
                      dsimp only at hwslot
                      subst m_after
                      sym =>
                        fsteps_nogrp
                        ftactic =>
                          have hlen_gt : hdr.num_atoms.toNat + 1 ≤ hdr.aig_len.toNat := by
                            have := hinv.num_atoms_eq; have := hinv.aig_len_eq; c0_grind
                          have hcap_lt_dim : hdr.aig_cap.toNat < bvDimacsBound :=
                            hinv.aig_cap_eq ▸ hinv.aig_cap_lt
                          have hdim_val : bvDimacsBound = 268435456 := rfl
                          refine wp_join0 (fun m_oom => m_oom = m ∧
                            ¬(hdr.aig_len.toNat < hdr.aig_cap.toNat ∧
                              g.nodes.size < bvMaxGates)) ?_ ?_
                          · intro _ m_oom ⟨hm_oom, hfail⟩
                            subst hm_oom
                            sym =>
                              fsteps
                              ftactic =>
                                exact bv_mk_and_oom_post hinv hoom0 hfail
                                  (by fperm [BVHdrState.set_oom]) hQ
                          · intro Joom hJoom
                            have hsub_eq :
                                (2 ^ 32 - (hdr.num_atoms.toNat + 1) % 2 ^ 32 +
                                  hdr.aig_len.toNat) % 2 ^ 32 = g.nodes.size := by
                              have h1 : hdr.num_atoms.toNat = g.A := hinv.num_atoms_eq
                              have h2 : hdr.aig_len.toNat = g.A + 1 + g.nodes.size :=
                                hinv.aig_len_eq
                              have hlt : hdr.aig_len.toNat < 2 ^ 32 := hdr.aig_len.isLt
                              rw [h2] at hlt
                              rw [h1, h2, Nat.mod_eq_of_lt (by c0_grind : g.A + 1 < 2 ^ 32)]
                              have he : 2 ^ 32 - (g.A + 1) + (g.A + 1 + g.nodes.size) =
                                  g.nodes.size + 2 ^ 32 := by c0_grind
                              rw [he, Nat.add_mod_right, Nat.mod_eq_of_lt (by c0_grind)]
                            sym =>
                              fsteps_nogrp
                              · ftactic =>
                                  have hge : ¬ hdr.aig_len.toNat < hdr.aig_cap.toNat := by c0_grind
                                  exact ⟨rfl, fun ⟨h1, _⟩ => hge h1⟩
                              · ftactic =>
                                  have hng_lt : ¬ g.nodes.size < bvMaxGates := by
                                    simp only [BitVec.reduceToNat] at *
                                    rw [hsub_eq] at *
                                    unfold bvMaxGates; c0_grind
                                  exact ⟨rfl, fun ⟨_, h2⟩ => hng_lt h2⟩
                              · ftactic =>
                                  have hcap_ok : hdr.aig_len.toNat < hdr.aig_cap.toNat := by
                                    c0_grind
                                  have hlen_dim : hdr.aig_len.toNat < bvDimacsBound := by
                                    unfold bvDimacsBound; c0_grind
                                  have hng_max : g.nodes.size < bvMaxGates := by
                                    simp only [BitVec.reduceToNat] at *
                                    rw [hsub_eq] at *
                                    unfold bvMaxGates; c0_grind
                                  clear hJoom
                                  have hlen_lt_aw : hdr.aig_len.toNat < aigWords.length :=
                                    hinv.aig_cap_eq ▸ hcap_ok
                                  exact bv_mk_and_push_post (wslot := wslot) hinv hl_lt hr_lt
                                    heval_lr hoom0 hcap_ok hlen_dim hng_max
                                    (by
                                      rename_i m1 pk1 hpk1 _ hm1 m2 hm2 m3 pk2 hpk2 _ hm3
                                      rw [hpk2, hpk1, packAigGate_zext_shl32] at hm3
                                      fperm [BVHdrState.set_aig_len] hm3) hQ
                    · intro B L ⟨slot, probe⟩ ml hB hL ⟨hm_eq, hslot_lt, hprobe_le⟩
                      subst ml
                      sym =>
                        fsteps_nogrp
                        · ftactic =>
                            exact hB (slot, slot, probe) m ⟨rfl, hslot_lt⟩
                        · ftactic =>
                            have hprobe_lt : probe.toNat < 64 := by c0_grind
                            refine wp_join0 (fun ml' => ml' = m) ?_ ?_
                            · intro _ ml' hml'
                              subst ml'; rw [Blocks.get_here]
                              sym =>
                                fsteps
                                ftactic =>
                                  have hslot'_lt := hinv.ht_mask_lt (slot + (probe + 1#32))
                                  exact hL
                                    ((slot + (probe + 1#32)) &&& hdr.ht_mask, probe + 1#32)
                                    m (by c0_grind) ⟨rfl, hslot'_lt, by c0_grind⟩
                            · intro Jmiss hJmiss
                              have haig_len_aw : hdr.aig_len.toNat ≤ aigWords.length := by
                                have := hinv.aig_len_eq; c0_grind
                              sym =>
                                fsteps_nogrp
                                · ftactic =>
                                    have hidx_gt :
                                        hdr.num_atoms.toNat < (htSlots[slot.toNat]).toNat := by
                                      assumption
                                    have hidx_lt :
                                        (htSlots[slot.toNat]).toNat < hdr.aig_len.toNat := by
                                      assumption
                                    have hidx_lt_aw :
                                        (htSlots[slot.toNat]).toNat < aigWords.length := by
                                      c0_grind
                                    have hkey_raw :
                                        aigWords[(htSlots[slot.toNat]).toNat]'hidx_lt_aw =
                                          BitVec.setWidth 64 l |||
                                            BitVec.setWidth 64 r <<< OfNat.ofNat 32 := by
                                      assumption
                                    exact bv_mk_and_hit_post hinv heval_lr hoom0 hidx_gt hidx_lt
                                      hidx_lt_aw (hkey_raw.trans (packAigGate_zext_shl32 l r)) hm hQ
                                · ftactic => exact rfl
                                · ftactic => exact rfl
                                · ftactic => exact rfl
                        · ftactic =>
                            exact hB (slot, h0_hash &&& hdr.ht_mask, probe) m ⟨rfl, hmask_h0⟩
                    · intro B L hB hL
                      sym =>
                        fsteps
                        ftactic =>
                          exact hL (h0_hash &&& hdr.ht_mask, 0#32) m
                            ⟨rfl, hmask_h0, by dsimp only; decide⟩
        · intro J hJ
          sym =>
            fsteps
            · ftactic => exact hJ (rhs, lhs) ⟨hr_bd, hl_bd, fun _ => Bool.and_comm _ _⟩
            · ftactic => exact hJ (lhs, rhs) ⟨hl_bd, hr_bd, fun _ => rfl⟩

/-! ### `bv_aig_not`, `bv_aig_or`, `bv_aig_xor`, `bv_aig_beq`, `bv_aig_ite` -/

private theorem bv_aig_not_wp (Γ : Env) :
    ∀ xs m Q X, bvAigNotSpec xs m Q X → Func.wp Γ bv_aig_not_body xs m Q X := by
  rintro ⟨l, ⟨⟩⟩ m Q X hQ
  rw [Func.wp]
  sym => fsteps; ftactic => exact hQ

private theorem bv_aig_or_wp (Γ : Env) (hMkAnd : Γ.Has "bv_mk_and" bvMkAndSpec) :
    ∀ xs m Q X, bvAigOrSpec xs m Q X → Func.wp Γ bv_aig_or_body xs m Q X := by
  rintro ⟨h, a, b, ⟨⟩⟩ m Q X ⟨hdr, g, aw, ht, R, hinv, hbd, hm, hQ⟩
  sym =>
    fsteps
    ftactic =>
      refine bv_mk_and_step hMkAnd (a ^^^ 1#32) (b ^^^ 1#32) hinv (fun h0 => by
        have ⟨ha, hb⟩ := hbd h0
        rw [bv32_xor1_shr1_toNat, bv32_xor1_shr1_toNat]
        exact ⟨ha, hb⟩) hm
        (fun ret hdr' g' aw' ht' m' hfr hext hsz hinv' hoom1 hoom0 heval hm' => ?_)
      sym =>
        fsteps
        ftactic =>
          refine hQ (ret ^^^ 1#32) hdr' g' aw' ht' m' hfr hext hsz hinv' hoom1 hoom0
            (fun h0' => ?_) hm'
          have ⟨hret, hev⟩ := heval h0'
          rw [bv32_xor1_shr1_toNat]
          refine ⟨hret, fun ρ => ?_⟩
          rw [evalLit_ofBv_xor1, hev ρ, evalLit_ofBv_xor1, evalLit_ofBv_xor1]
          cases g.evalLit ρ (UInt32.ofBitVec a) <;> cases g.evalLit ρ (UInt32.ofBitVec b) <;> rfl

private theorem bv_aig_xor_wp (Γ : Env) (hMkAnd : Γ.Has "bv_mk_and" bvMkAndSpec) :
    ∀ xs m Q X, bvAigXorSpec xs m Q X → Func.wp Γ bv_aig_xor_body xs m Q X := by
  rintro ⟨h, a, b, ⟨⟩⟩ m Q X ⟨hdr, g, aw, ht, R, hinv, hbd, hm, hQ⟩
  sym =>
    fsteps
    ftactic =>
      refine bv_mk_and_step hMkAnd a b hinv hbd hm
        (fun r1 hdr1 g1 aw1 ht1 m1 hfr1 hext1 hsz1 hinv1 hoom1_1 hoom0_1 heval1 hm1 => ?_)
      sym =>
        fsteps
        ftactic =>
          refine bv_mk_and_step hMkAnd (a ^^^ 1#32) (b ^^^ 1#32) hinv1 (fun h1 => by
            have ⟨ha, hb⟩ := hbd (oom_zero_of_imp hoom1_1 h1)
            have hle := aig_len_le_of_ext hinv hinv1 hext1
            rw [bv32_xor1_shr1_toNat, bv32_xor1_shr1_toNat]
            exact ⟨Nat.lt_of_lt_of_le ha hle, Nat.lt_of_lt_of_le hb hle⟩) hm1
            (fun r2 hdr2 g2 aw2 ht2 m2 hfr2 hext2 hsz2 hinv2 hoom1_2 hoom0_2 heval2 hm2 => ?_)
          sym =>
            fsteps
            ftactic =>
              refine bv_mk_and_step hMkAnd (r1 ^^^ 1#32) (r2 ^^^ 1#32) hinv2 (fun h2 => by
                have h1 := oom_zero_of_imp hoom1_2 h2
                have hle := aig_len_le_of_ext hinv1 hinv2 hext2
                rw [bv32_xor1_shr1_toNat, bv32_xor1_shr1_toNat]
                exact ⟨Nat.lt_of_lt_of_le (heval1 h1).1 hle, (heval2 h2).1⟩) hm2
                (fun r3 hdr3 g3 aw3 ht3 m3 hfr3 hext3 hsz3 hinv3 hoom1_3 hoom0_3 heval3 hm3 => ?_)
              sym =>
                fsteps
                ftactic =>
                  refine hQ r3 hdr3 g3 aw3 ht3 m3 ((hfr1.trans hfr2).trans hfr3)
                    (Aig.extends_trans (Aig.extends_trans hext1 hext2) hext3)
                    (by omega) hinv3 (fun hne => hoom1_3 (hoom1_2 (hoom1_1 hne))) ?_
                    (fun h3 => ?_) hm3
                  · intro h0 hcap hmax
                    have h1 := hoom0_1 h0 (by omega) (by omega)
                    have h2 := hoom0_2 h1 (by rw [hfr1.aig_cap, ← hext1.1]; omega) (by omega)
                    exact hoom0_3 h2
                      (by rw [hfr2.aig_cap, hfr1.aig_cap, ← hext2.1, ← hext1.1]; omega) (by omega)
                  · have h2 := oom_zero_of_imp hoom1_3 h3
                    have h1 := oom_zero_of_imp hoom1_2 h2
                    have ⟨ha, hb⟩ := hbd (oom_zero_of_imp hoom1_1 h1)
                    have ha' : ((UInt32.ofBitVec a) >>> 1).toNat < g.A + 1 + g.nodes.size := by
                      rwa [u32_ofBv_shr1_toNat, ← hinv.aig_len_eq]
                    have hb' : ((UInt32.ofBitVec b) >>> 1).toNat < g.A + 1 + g.nodes.size := by
                      rwa [u32_ofBv_shr1_toNat, ← hinv.aig_len_eq]
                    have hr1' : ((UInt32.ofBitVec r1) >>> 1).toNat < g1.A + 1 + g1.nodes.size := by
                      rw [u32_ofBv_shr1_toNat, ← hinv1.aig_len_eq]; exact (heval1 h1).1
                    refine ⟨(heval3 h3).1, fun ρ => ?_⟩
                    rw [(heval3 h3).2 ρ, evalLit_ofBv_xor1, evalLit_ofBv_xor1,
                      Aig.evalLit_extend_node hext2 hr1', (heval1 h1).2 ρ, (heval2 h2).2 ρ,
                      evalLit_ofBv_xor1, evalLit_ofBv_xor1,
                      Aig.evalLit_extend_node hext1 ha', Aig.evalLit_extend_node hext1 hb']
                    cases g.evalLit ρ (UInt32.ofBitVec a) <;>
                      cases g.evalLit ρ (UInt32.ofBitVec b) <;> rfl

private theorem bv_aig_beq_wp (Γ : Env) (hXor : Γ.Has "bv_aig_xor" bvAigXorSpec) :
    ∀ xs m Q X, bvAigBeqSpec xs m Q X → Func.wp Γ bv_aig_beq_body xs m Q X := by
  rintro ⟨h, a, b, ⟨⟩⟩ m Q X ⟨hdr, g, aw, ht, R, hinv, hbd, hm, hQ⟩
  rw [Func.wp]; delta bv_aig_beq_body
  sym =>
    fsteps
    fcall hXor
    fsteps
    ftactic =>
      rename_i _hmOld ret hdr' g' aw' ht' m' hfr hext hsz hinv' hoom1 hoom0 heval
      refine hQ (ret ^^^ 1#32) hdr' g' aw' ht' m' hfr hext hsz hinv' hoom1 hoom0 (fun h0' => ?_)
        (by fperm)
      have ⟨hret, hev⟩ := heval h0'
      rw [bv32_xor1_shr1_toNat]
      refine ⟨hret, fun ρ => ?_⟩
      rw [evalLit_ofBv_xor1, hev ρ]
      cases g.evalLit ρ (UInt32.ofBitVec a) <;> cases g.evalLit ρ (UInt32.ofBitVec b) <;> rfl

private theorem bv_aig_ite_wp (Γ : Env) (hMkAnd : Γ.Has "bv_mk_and" bvMkAndSpec) :
    ∀ xs m Q X, bvAigIteSpec xs m Q X → Func.wp Γ bv_aig_ite_body xs m Q X := by
  rintro ⟨h, c, t, f, ⟨⟩⟩ m Q X ⟨hdr, g, aw, ht, R, hinv, hbd, hm, hQ⟩
  sym =>
    fsteps
    · ftactic =>
        have hc1 : c = 1#32 := by c0_grind
        subst hc1
        exact hQ t hdr g aw ht m (Modifies.refl _ hdr) (Aig.extends_rfl g) (Nat.le_add_right _ _)
          hinv id (fun h0 _ _ => h0) (fun h0 => ⟨(hbd h0).2.1, fun _ => by simp⟩) hm
    · ftactic =>
        have hc0 : c = 0#32 := by c0_grind
        subst hc0
        exact hQ f hdr g aw ht m (Modifies.refl _ hdr) (Aig.extends_rfl g) (Nat.le_add_right _ _)
          hinv id (fun h0 _ _ => h0) (fun h0 => ⟨(hbd h0).2.2, fun _ => by simp⟩) hm
    · ftactic =>
        have htf : t = f := by c0_grind
        subst htf
        refine hQ t hdr g aw ht m (Modifies.refl _ hdr) (Aig.extends_rfl g) (Nat.le_add_right _ _)
          hinv id (fun h0 _ _ => h0) (fun h0 => ⟨(hbd h0).2.1, fun ρ => ?_⟩) hm
        cases g.evalLit ρ (UInt32.ofBitVec c) <;> rfl
    · ftactic =>
        refine bv_mk_and_step hMkAnd c t hinv (fun h0 => ⟨(hbd h0).1, (hbd h0).2.1⟩) hm
          (fun r1 hdr1 g1 aw1 ht1 m1 hfr1 hext1 hsz1 hinv1 hoom1_1 hoom0_1 heval1 hm1 => ?_)
        sym =>
          fsteps
          ftactic =>
            refine bv_mk_and_step hMkAnd (c ^^^ 1#32) f hinv1 (fun h1 => by
              have ⟨hc_bd, _, hf_bd⟩ := hbd (oom_zero_of_imp hoom1_1 h1)
              have hle := aig_len_le_of_ext hinv hinv1 hext1
              rw [bv32_xor1_shr1_toNat]
              exact ⟨Nat.lt_of_lt_of_le hc_bd hle, Nat.lt_of_lt_of_le hf_bd hle⟩) hm1
              (fun r2 hdr2 g2 aw2 ht2 m2 hfr2 hext2 hsz2 hinv2 hoom1_2 hoom0_2 heval2 hm2 => ?_)
            sym =>
              fsteps
              ftactic =>
                refine bv_mk_and_step hMkAnd (r1 ^^^ 1#32) (r2 ^^^ 1#32) hinv2 (fun h2 => by
                  have h1 := oom_zero_of_imp hoom1_2 h2
                  have hle := aig_len_le_of_ext hinv1 hinv2 hext2
                  rw [bv32_xor1_shr1_toNat, bv32_xor1_shr1_toNat]
                  exact ⟨Nat.lt_of_lt_of_le (heval1 h1).1 hle, (heval2 h2).1⟩) hm2
                  (fun r3 hdr3 g3 aw3 ht3 m3 hfr3 hext3 hsz3 hinv3 hoom1_3 hoom0_3 heval3 hm3 =>
                    ?_)
                sym =>
                  fsteps
                  ftactic =>
                    refine hQ (r3 ^^^ 1#32) hdr3 g3 aw3 ht3 m3 ((hfr1.trans hfr2).trans hfr3)
                      (Aig.extends_trans (Aig.extends_trans hext1 hext2) hext3)
                      (by omega) hinv3 (fun hne => hoom1_3 (hoom1_2 (hoom1_1 hne))) ?_
                      (fun h3 => ?_) hm3
                    · intro h0 hcap hmax
                      have h1 := hoom0_1 h0 (by omega) (by omega)
                      have h2 := hoom0_2 h1 (by rw [hfr1.aig_cap, ← hext1.1]; omega) (by omega)
                      exact hoom0_3 h2
                        (by rw [hfr2.aig_cap, hfr1.aig_cap, ← hext2.1, ← hext1.1]; omega) (by omega)
                    · have h2 := oom_zero_of_imp hoom1_3 h3
                      have h1 := oom_zero_of_imp hoom1_2 h2
                      have ⟨hc_bd, _, hf_bd⟩ := hbd (oom_zero_of_imp hoom1_1 h1)
                      have hc' : ((UInt32.ofBitVec c) >>> 1).toNat < g.A + 1 + g.nodes.size := by
                        rwa [u32_ofBv_shr1_toNat, ← hinv.aig_len_eq]
                      have hf' : ((UInt32.ofBitVec f) >>> 1).toNat < g.A + 1 + g.nodes.size := by
                        rwa [u32_ofBv_shr1_toNat, ← hinv.aig_len_eq]
                      have hr1' :
                          ((UInt32.ofBitVec r1) >>> 1).toNat < g1.A + 1 + g1.nodes.size := by
                        rw [u32_ofBv_shr1_toNat, ← hinv1.aig_len_eq]; exact (heval1 h1).1
                      rw [bv32_xor1_shr1_toNat]
                      refine ⟨(heval3 h3).1, fun ρ => ?_⟩
                      rw [evalLit_ofBv_xor1, (heval3 h3).2 ρ, evalLit_ofBv_xor1, evalLit_ofBv_xor1,
                        Aig.evalLit_extend_node hext2 hr1', (heval1 h1).2 ρ, (heval2 h2).2 ρ,
                        evalLit_ofBv_xor1, Aig.evalLit_extend_node hext1 hc',
                        Aig.evalLit_extend_node hext1 hf']
                      cases g.evalLit ρ (UInt32.ofBitVec c) <;>
                        cases g.evalLit ρ (UInt32.ofBitVec t) <;>
                        cases g.evalLit ρ (UInt32.ofBitVec f) <;> rfl

/-! ### `bv_lits_mark`, `bv_lits_release`, `bv_lits_alloc` -/

private theorem bv_lits_mark_wp (Γ : Env) :
    ∀ xs m Q X, bvLitsMarkSpec xs m Q X → Func.wp Γ bv_lits_mark_body xs m Q X := by
  rintro ⟨h, ⟨⟩⟩ m Q X ⟨hdr, R, hm, hQ⟩
  rw [Func.wp]; delta bv_lits_mark_body
  sym => fsteps

private theorem bv_lits_release_wp (Γ : Env) :
    ∀ xs m Q X, bvLitsReleaseSpec xs m Q X → Func.wp Γ bv_lits_release_body xs m Q X := by
  rintro ⟨h, mark, ⟨⟩⟩ m Q X ⟨hdr, R, hm, hQ⟩
  have hhdr : { hdr with lits_len := hdr.lits_len } = hdr := by cases hdr; rfl
  sym =>
    fsteps
    · ftactic =>
        split
        · fperm [BVHdrState.set_lits_len]
        · exfalso; c0_grind
    · ftactic =>
        split
        · exfalso; c0_grind
        · rw [hhdr]; exact hm

private theorem bv_lits_alloc_wp (Γ : Env) :
    ∀ xs m Q X, bvLitsAllocSpec xs m Q X → Func.wp Γ bv_lits_alloc_body xs m Q X := by
  rintro ⟨h, count, ⟨⟩⟩ m Q X ⟨hdr, R, hm, hQ⟩
  have hhdr : { hdr with oom := hdr.oom } = hdr := by cases hdr; rfl
  sym =>
    fsteps
    · ftactic =>
        split at hQ
        · exfalso; c0_grind
        · dsimp only at hQ; split at hQ
          · rw [hhdr] at hQ; exact hQ m hm
          · exfalso; c0_grind
    · ftactic =>
        split at hQ
        · exfalso; c0_grind
        · dsimp only at hQ; split at hQ
          · exfalso; c0_grind
          · apply hQ; fperm [BVHdrState.set_oom]
    · ftactic =>
        split at hQ
        · exfalso; c0_grind
        · dsimp only at hQ; split at hQ
          · exfalso; c0_grind
          · apply hQ; fperm [BVHdrState.set_oom]
    · ftactic =>
        split at hQ
        · rw [show (hdr.lits_len.setWidth 64).setWidth 32 = hdr.lits_len by wnf_omega]
          apply hQ; rename_i hm' _
          rw [show BitVec.setWidth 32
            (BitVec.setWidth 64 hdr.lits_len + BitVec.setWidth 64 count) =
            hdr.lits_len + count by wnf_omega] at hm'
          fperm [BVHdrState.set_lits_len] hm'
        · exfalso; c0_grind

/-! ### Segment Certificate -/

/-- Signature list of `Spec.Aig.specs` matches `Src.Aig.fns` 1-to-1. -/
public theorem specs_sigs :
    Spec.Aig.specs.map SpecEntry.sig = Src.Aig.fns.map Fn.sig := rfl

/-- Canonical segment certificate for `Bitblast.Src.Aig` (`11` functions, `deps = []`). -/
public theorem cert :
    SegCert ([] : List SpecEntry) Src.Aig.fns Spec.Aig.specs := fun Γ _ hSat => by
  have hHash := own_has hSat 0 rfl
  have hMkAnd := own_has hSat 2 rfl
  have hXor := own_has hSat 5 rfl
  simp only [Src.Aig.fns, Src.Aig.aig_fns, Spec.Aig.specs]
  refine ⟨⟨⟨rfl, rfl, rfl⟩, bv_hash_pair_wp Γ⟩,
    ⟨⟨rfl, rfl, rfl⟩, bv_aig_init_wp Γ⟩,
    ⟨⟨rfl, rfl, rfl⟩, bv_mk_and_wp Γ hHash⟩,
    ⟨⟨rfl, rfl, rfl⟩, bv_aig_not_wp Γ⟩,
    ⟨⟨rfl, rfl, rfl⟩, bv_aig_or_wp Γ hMkAnd⟩,
    ⟨⟨rfl, rfl, rfl⟩, bv_aig_xor_wp Γ hMkAnd⟩,
    ⟨⟨rfl, rfl, rfl⟩, bv_aig_beq_wp Γ hXor⟩,
    ⟨⟨rfl, rfl, rfl⟩, bv_aig_ite_wp Γ hMkAnd⟩,
    ⟨⟨rfl, rfl, rfl⟩, bv_lits_mark_wp Γ⟩,
    ⟨⟨rfl, rfl, rfl⟩, bv_lits_release_wp Γ⟩,
    ⟨⟨rfl, rfl, rfl⟩, bv_lits_alloc_wp Γ⟩, trivial⟩

end LeanQbe.T.Examples.Bitblast.Proofs.Aig
