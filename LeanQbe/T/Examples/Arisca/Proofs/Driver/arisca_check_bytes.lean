/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Arisca.Src.Driver
public import LeanQbe.T.Examples.Arisca.Spec.Driver.ar_check_main
public import LeanQbe.T.Examples.Arisca.Spec.Driver.arisca_check_bytes
import LeanQbe.T.Examples.Arisca.Proofs.Lib.ProofPrelude
import LeanQbe.T.Examples.Arisca.Proofs.Driver.D2Arena
import LeanQbe.T.Examples.Arisca.Proofs.Poly.Poly1Helpers
meta import LeanQbe.T.Examples.Arisca.Proofs.Poly.ApplyPhases

/-!
# WP Soundness Proof for `arisca_check_bytes` (`Arisca.Proofs.Driver.arisca_check_bytes`)
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.foldPk true
set_option framecalc.canonAddr true

namespace LeanQbe.T.Examples.Arisca.Proofs.Driver

open Std Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.Examples.Arisca.Proofs.Lib
open scoped LeanQbe.T.FC LeanQbe.T.FC.Wnf LeanQbe.T.FC.Ext
open scoped LeanQbe.T.C0Grind LeanQbe.T.Examples.Arisca.Proofs.Lib
open LeanQbe.T.Examples.Arisca
open LeanQbe.T.Examples.Arisca.Src.Driver
open LeanQbe.T.Examples.Arisca.Spec
open LeanQbe.T.Examples.Arisca.Spec.Driver
open LeanQbe.T.Examples.Arisca.Proofs.Poly

private theorem bv64_pad_eq (p : BitVec 64) :
    (((8 : BitVec 64) - (p &&& (7 : BitVec 64)) &&& (7 : BitVec 64))).toNat =
      (8 - p.toNat % 8) % 8 := by
  have h1 : (p &&& (7 : BitVec 64)).toNat = p.toNat % 8 := by
    rw [BitVec.toNat_and, show ((7 : BitVec 64)).toNat = 7 from rfl]
    simpa using Nat.and_two_pow_sub_one_eq_mod p.toNat 3
  have hsub : ((8 : BitVec 64) - (p &&& (7 : BitVec 64))).toNat = 8 - p.toNat % 8 := by
    rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by
      rw [show ((8 : BitVec 64)).toNat = 8 from rfl]; omega)),
      show ((8 : BitVec 64)).toNat = 8 from rfl, h1]
  rw [BitVec.toNat_and, show ((7 : BitVec 64)).toNat = 7 from rfl, hsub]
  simpa using Nat.and_two_pow_sub_one_eq_mod (8 - p.toNat % 8) 3

private theorem bv64_ult_sub_max_toNat {p cap : BitVec 64} {len : Nat} (hlen : cap.toNat = len)
    (h : ¬ ((18446744073709551615 : BitVec 64) - p).toNat < cap.toNat) :
    p.toNat + len < 2 ^ 64 := by
  have := p.isLt
  have hmax : ((18446744073709551615 : BitVec 64)).toNat = 2 ^ 64 - 1 := by
    rw [BitVec.ofNat_eq_ofNat, BitVec.toNat_ofNat]
  rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by omega)), hmax, hlen] at h
  omega

private theorem pad_ge_of_not_lt_mod {workPtr workLen : BitVec 64}
    (h : ¬ workLen.toNat <
      ((((8 : BitVec 64) - (workPtr &&& (7 : BitVec 64)) &&& (7 : BitVec 64))).toNat +
        BitVec.toNat (776 : BitVec 64)) % 2 ^ 64) :
    (8 - workPtr.toNat % 8) % 8 + 776 ≤ workLen.toNat := by
  have hpad := bv64_pad_eq workPtr
  have hlt : (8 - workPtr.toNat % 8) % 8 < 8 := Nat.mod_lt _ (by decide)
  have h776 : BitVec.toNat (776 : BitVec 64) = 776 := by
    rw [BitVec.ofNat_eq_ofNat, BitVec.toNat_ofNat]
  rw [hpad, h776, Nat.mod_eq_of_lt (by omega)] at h
  omega

private theorem bv64_pad_bv_eq (workPtr : BitVec 64) :
    (((8 : BitVec 64) - (workPtr &&& (7 : BitVec 64)) &&& (7 : BitVec 64))) =
      BitVec.ofNat 64 ((8 - workPtr.toNat % 8) % 8) := by
  have hlt : (8 - workPtr.toNat % 8) % 8 < 8 := Nat.mod_lt _ (by decide)
  apply BitVec.eq_of_toNat_eq
  rw [bv64_pad_eq, BitVec.toNat_ofNat]
  exact (Nat.mod_eq_of_lt (by omega)).symm

private theorem bv64_avail_sub_eq {workLen : BitVec 64} {padNat : Nat}
    (hpad : padNat < 8) (hlen : padNat + 776 ≤ workLen.toNat) :
    workLen - BitVec.ofNat 64 padNat = BitVec.ofNat 64 (workLen.toNat - padNat) := by
  have := workLen.isLt
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega)),
    BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]

@[irreducible] private def hiddenZeroState : ArCtxState := zeroArCtxState

private theorem zeroArCtxState_lengths : ArCtxLengthsOk zeroArCtxState := by
  simp [arCtxLengthsOk_iff, zeroArCtxState]

private theorem hiddenZeroState_lengths : ArCtxLengthsOk hiddenZeroState := by
  unfold hiddenZeroState; exact zeroArCtxState_lengths

private theorem bytes_to_arCtxMem_of_eq {cx : BitVec 64} {r : ArCtx} {s : ArCtxState}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (bytes cx r.toBytes ⋆ R) m) (hr : r = s.toArCtx) (hl : ArCtxLengthsOk s) :
    (arCtxMem cx s ⋆ R) m := by
  rw [hr] at hm
  exact sep_mono (fun m0 h0 => arCtxMem_of_bytes_rule cx s hl m0 h0) hm

c0_subexpr! checkBytesLoopExpr from arisca_check_bytes_body at
  [letSkip, jnzF, letSkip, jnzF, letSkip, jnzF, letSkip 2, jnzF,
   letSkip 2, jnzF, letSkip 2, jnzF, letSkip 5, jnzF, letSkip 2]

section
set_option allowUnsafeReducibility true
attribute [local semireducible] checkBytesLoopExpr
end

private theorem check_bytes_ult64_branch {Γ : LeanQbe.T.Env} {rs : List Ty} {Q : Post rs}
    {X : XPost} {a b : Arg Val i64} {va vb : BitVec 64} {t f : Expr Val Cont rs} {m : Mem 64}
    (ha : a.val = va) (hb : b.val = vb)
    (ht : va.toNat < vb.toNat → wp Γ Q X t m)
    (hf : ¬ va.toNat < vb.toNat → wp Γ Q X f m) :
    wp Γ Q X (.let_ (Op.mk (.cmp .ult i64 .bool rfl) (a, b, ()))
      fun p => .jnz (Arg.var p.1) t f) m := by
  apply FC.Head.head_wp_cmp_bits ha hb
  by_cases h : va.toNat < vb.toNat
  · refine FC.Head.head_wp_jnz rfl (fun _ => ht h) (fun hfl => ?_)
    exfalso; simp [Arg.val, CmpOp.evalBits, BitVec.ult, h] at hfl
  · refine FC.Head.head_wp_jnz rfl (fun htr => ?_) (fun _ => hf h)
    exfalso; simp [Arg.val, CmpOp.evalBits, BitVec.ult, h] at htr

private theorem check_bytes_ugt64_ret {Γ : LeanQbe.T.Env} {Q : Post [i64]}
    {X : XPost} {a b : Arg Val i64} {va vb : BitVec 64} {f : Expr Val Cont [i64]} {m : Mem 64}
    (ha : a.val = va) (hb : b.val = vb) (hFail : Q (0#64, ⟨⟩) m)
    (hf : ¬ vb.toNat < va.toNat → wp Γ Q X f m) :
    wp Γ Q X (.let_ (Op.mk (.cmp .ugt i64 .bool rfl) (a, b, ()))
      fun p => .jnz (Arg.var p.1) (.ret (Arg.imm 0, ())) f) m := by
  apply FC.Head.head_wp_cmp_bits ha hb
  by_cases h : vb.toNat < va.toNat
  · refine FC.Head.head_wp_jnz rfl (fun _ => FC.Head.head_wp_ret rfl hFail) (fun hfl => ?_)
    exfalso; simp [Arg.val, CmpOp.evalBits, BitVec.ult, h] at hfl
  · refine FC.Head.head_wp_jnz rfl (fun htr => ?_) (fun _ => hf h)
    exfalso; simp [Arg.val, CmpOp.evalBits, BitVec.ult, h] at htr

private theorem check_bytes_loop_wp {P : BitVec 32 → Aig → Prop} (Γ : LeanQbe.T.Env)
    (hMain : ∀ (cx aig aigLen art artLen : BitVec 64) (m : Mem 64) (Q : Post [.bool]) (X : XPost)
        (s : ArCtxState) (aigBytes artBytes : List UInt8) (R : Mem 64 → Prop),
      0 < s.w.toNat → s.top = 776#64 → 776 ≤ s.wlen.toNat →
      s.w.toNat + s.wlen.toNat < 2 ^ 64 →
      aigLen.toNat = aigBytes.length → artLen.toNat = artBytes.length →
      art.toNat + artBytes.length < 2 ^ 64 →
      s.rs_n = 0#32 → s.rs_ptop = 0#64 → s.rs_cap = 0#32 → s.rs_pcap = 0#64 →
      s.ptop = 0#64 → s.tn = 0#32 → s.qn = 0#32 → s.pc = 0#32 → s.tc = 0#32 →
      s.cur_nr = 0#32 →
      (arCtxMem cx s ⋆ region (s.w + 776#64) (s.wlen.toNat - 776) ⋆
        bytes aig aigBytes ⋆ bytes art artBytes ⋆ R) m →
      (∀ (ok : Bool) (m' : Mem 64),
        (ok = true → ∃ g : Aig, parseAig (toNatBytes aigBytes) = some g ∧
          P (BitVec.ofNat 32 (Header.wordAt artBytes 2)) g) →
        (∃ s' : ArCtxState,
          (arCtxMem cx s' ⋆ region (s.w + 776#64) (s.wlen.toNat - 776) ⋆
            bytes aig aigBytes ⋆ bytes art artBytes ⋆ R) m') →
        Q (ok, ⟨⟩) m') →
      Γ "ar_check_main" [i64, i64, i64, i64, i64] [.bool]
        (cx, aig, aigLen, art, artLen, ⟨⟩) m Q X)
    {aigPtr aigLen artPtr artLen workPtr workLen : BitVec 64}
    {m : Mem 64} {Q : Post [i64]} {X : XPost}
    {aigBytes artBytes : List UInt8} {R : Mem 64 → Prop}
    (haigLen : aigLen.toNat = aigBytes.length)
    (hartLen : artLen.toNat = artBytes.length)
    (hw_pos : 0 < workPtr.toNat)
    (hartFit : artPtr.toNat + artBytes.length < 2 ^ 64)
    (hw_fit : workPtr.toNat + workLen.toNat < 2 ^ 64)
    (hlen_ge : (8 - workPtr.toNat % 8) % 8 + 776 ≤ workLen.toNat)
    (hm : (bytes aigPtr aigBytes ⋆ bytes artPtr artBytes ⋆
      region workPtr workLen.toNat ⋆ R) m)
    (hQ : ∀ (ret : BitVec 64) (m' : Mem 64),
      (ret = 0#64 ∨ ret = 20#64) →
      (ret = 20#64 → ∃ g : Aig,
        parseAig (toNatBytes aigBytes) = some g ∧
        P (BitVec.ofNat 32 (Header.wordAt artBytes 2)) g) →
      (bytes aigPtr aigBytes ⋆ bytes artPtr artBytes ⋆
        region workPtr workLen.toNat ⋆ R) m' →
      Q (ret, ⟨⟩) m') :
    wp Γ Q X (checkBytesLoopExpr aigPtr aigLen artPtr artLen workPtr workLen
      (workPtr + BitVec.ofNat 64 ((8 - workPtr.toNat % 8) % 8))
      (BitVec.ofNat 64 (workLen.toNat - (8 - workPtr.toNat % 8) % 8))) m := by
  let padNat := (8 - workPtr.toNat % 8) % 8
  have hpad_lt8 : padNat < 8 := Nat.mod_lt _ (by decide)
  let workBase := workPtr + BitVec.ofNat 64 padNat
  let avail := workLen.toNat - padNat
  let padR := region workPtr padNat ⋆ R
  have hm_sp2 : (region workBase 776 ⋆ (region (workBase + 776#64) (avail - 776) ⋆
      bytes aigPtr aigBytes ⋆ bytes artPtr artBytes ⋆ padR)) m := by
    have : workLen.toNat ≤ 2 ^ 64 := by omega
    have : padNat + (776 + (avail - 776)) = workLen.toNat := by omega
    dsimp only [workBase, padR]; framecalc using hm
  obtain ⟨zs0, hzs0, hm_arr⟩ := region776_to_array_u8 (a := workBase)
    (R := region (workBase + 776#64) (avail - 776) ⋆
      bytes aigPtr aigBytes ⋆ bytes artPtr artBytes ⋆ padR)
    (m := m) hm_sp2
  generalize hRloop : (region (workBase + 776#64) (avail - 776) ⋆
    bytes aigPtr aigBytes ⋆ bytes artPtr artBytes ⋆ padR) = Rloop at hm_arr
  delta checkBytesLoopExpr
  refine wp_loop_group (fun (rem : Nat) (args : Tup Val [i64]) (mL : Mem 64) =>
      let ⟨zi, ⟨⟩⟩ := args
      zi.toNat ≤ 776 ∧ rem = 776 - zi.toNat ∧
      ∃ zs : List (BitVec 8), zs.length = 776 ∧
        (∀ k < zi.toNat, zs.getD k 0#8 = 0#8) ∧
        (array (t := i8) workBase zs ⋆ Rloop) mL) ?_ ?_
  · intro J rem ⟨zi, ⟨⟩⟩ mL hrec ⟨hzi_le, _, zs, hzs_len, hzs0_k, hmL⟩
    dsimp only [Blocks.get]
    apply check_bytes_ult64_branch (va := zi) (vb := 776#64) rfl rfl
    · intro hc
      rw [show (776#64 : BitVec 64).toNat = 776 from rfl] at hc
      have hzi_lt : zi.toNat < zs.length := by rw [hzs_len]; exact hc
      have hzi1 : (zi + 1#64).toNat = zi.toNat + 1 := by
        rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl,
          Nat.mod_eq_of_lt (by omega)]
      sym =>
        fsteps
        ftactic =>
          exact hrec (776 - (zi + 1#64).toNat) (zi + 1#64, ⟨⟩) _ (by omega)
            ⟨by omega, by rw [hzi1], zs.set zi.toNat 0#8, by simp [hzs_len],
             fun k hk => by
               rw [hzi1] at hk
               rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hk) with hlt | rfl
               · rw [getD_eq_getElem (zs.set zi.toNat 0#8) 0#8
                   (by rw [List.length_set, hzs_len]; omega),
                   List.getElem_set_ne (by omega)]
                 have hk0 := hzs0_k k hlt
                 rwa [getD_eq_getElem zs 0#8 (by omega)] at hk0
               · rw [getD_eq_getElem (zs.set zi.toNat 0#8) 0#8
                   (by rw [List.length_set, hzs_len]; omega),
                   List.getElem_set_self (by rw [List.length_set, hzs_len]; exact hc)],
             by dsimp only [workBase] at *; framecalc⟩
    · intro hc_nlt
      rw [show (776#64 : BitVec 64).toNat = 776 from rfl] at hc_nlt
      have hzi_eq : zi.toNat = 776 := by omega
      have hmL_ctx : (arCtxMem (workPtr + BitVec.ofNat 64 padNat) hiddenZeroState ⋆
          Rloop) mL := by
        have hzs_rep : zs = List.replicate 776 0#8 := by
          refine List.ext_getElem (by rw [hzs_len, List.length_replicate])
            (fun k hk1 hk2 => ?_)
          simp only [List.getElem_replicate]
          have hk' := hzs0_k k (by omega)
          rwa [getD_eq_getElem zs 0#8 (by omega)] at hk'
        rw [hzs_rep] at hmL
        dsimp only [workBase] at hmL
        unfold hiddenZeroState
        exact array_zero776_to_arCtxMem hmL
      clear hmL hzs0_k hzs_len zs hrec
      have hlen_z : ArCtxLengthsOk hiddenZeroState := hiddenZeroState_lengths
      have hwb_toNat : workBase.toNat = workPtr.toNat + padNat := by
        dsimp only [workBase]
        rw [BitVec.toNat_add, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt (by omega : padNat < 2 ^ 64),
          Nat.mod_eq_of_lt (by omega : workPtr.toNat + padNat < 2 ^ 64)]
      have hwb_pos : 0 < workBase.toNat := by omega
      have hav64 : (BitVec.ofNat 64 avail).toNat = avail := by
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : avail < 2 ^ 64)]
      sym =>
        fsteps
        ftactic =>
          let s0 : ArCtxState :=
            { zeroArCtxState with
              w := workBase, wlen := BitVec.ofNat 64 avail, top := 776#64 }
          have hlen_s0 : ArCtxLengthsOk s0 := by
            rcases zeroArCtxState_lengths with
              ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13⟩
            exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13⟩
          apply wp_call_of_spec
          refine hMain _ _ _ _ _ _ _ _ s0 aigBytes artBytes padR
            hwb_pos rfl (by rw [hav64]; omega)
            (by dsimp only [s0]; rw [hav64, hwb_toNat]; omega)
            haigLen hartLen hartFit
            rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
            (by
              rename_i m_post hm_post
              have hm_ctx2 :
                  (arCtxMem (workPtr + BitVec.ofNat 64 padNat) s0 ⋆ Rloop) m_post :=
                bytes_to_arCtxMem_of_eq hm_post
                  (by unfold hiddenZeroState
                      rw [toArCtx_set_w, toArCtx_set_wlen, toArCtx_set_top])
                  hlen_s0
              rw [← hRloop] at hm_ctx2
              have hs0_w : s0.w = workBase := rfl
              have hs0_wl : s0.wlen.toNat = avail := hav64
              rw [hs0_w, hs0_wl]
              dsimp only [Arg.val, workBase] at hm_ctx2 ⊢
              framecalc using hm_ctx2
                [-fc_arCtxMem_fwd, -fc_arCtxMem_bwd, -fc_arCtxMem_to_region,
                 -FC.region_open])
            (fun ok m' hok ⟨s', hm'⟩ => ?_)
          have hm'_reg : (bytes aigPtr aigBytes ⋆ bytes artPtr artBytes ⋆
              region workPtr workLen.toNat ⋆ R) m' := by
            have hs0_w : s0.w = workBase := rfl
            have hs0_wl : s0.wlen.toNat = avail := hav64
            rw [hs0_w, hs0_wl] at hm'
            dsimp only [Arg.val, padR, workBase] at hm' ⊢
            have : workLen.toNat ≤ 2 ^ 64 := by omega
            have : padNat + (776 + (avail - 776)) = workLen.toNat := by omega
            framecalc using hm' [-fc_arCtxMem_fwd, -fc_arCtxMem_bwd]
          cases ok
          · refine FC.Head.head_wp_jnz rfl (fun h => by cases h) (fun _ => ?_)
            exact FC.Head.head_wp_ret rfl
              (hQ 0#64 m' (Or.inl rfl) (fun h => absurd h (by decide)) hm'_reg)
          · refine FC.Head.head_wp_jnz rfl (fun _ => ?_) (fun h => by cases h)
            exact FC.Head.head_wp_ret rfl
              (hQ 20#64 m' (Or.inr rfl) (fun _ => hok rfl) hm'_reg)
  · intro J hJ
    exact FC.Head.head_wp_jump rfl rfl
      (hJ 776 (0#64, ⟨⟩) m ⟨Nat.zero_le _, Nat.sub_zero _, zs0, hzs0,
        fun k hk => absurd hk (Nat.not_lt_zero k), by framecalc using hm_arr⟩)

/-- Circuit-predicate-polymorphic WP soundness for `arisca_check_bytes`, additionally proving
`ret = 0#64 ∨ ret = 20#64`. -/
public theorem arisca_check_bytes_gen_wp {P : BitVec 32 → Aig → Prop} (Γ : LeanQbe.T.Env)
    (hMain : ∀ (cx aig aigLen art artLen : BitVec 64) (m : Mem 64) (Q : Post [.bool]) (X : XPost)
        (s : ArCtxState) (aigBytes artBytes : List UInt8) (R : Mem 64 → Prop),
      0 < s.w.toNat → s.top = 776#64 → 776 ≤ s.wlen.toNat →
      s.w.toNat + s.wlen.toNat < 2 ^ 64 →
      aigLen.toNat = aigBytes.length → artLen.toNat = artBytes.length →
      art.toNat + artBytes.length < 2 ^ 64 →
      s.rs_n = 0#32 → s.rs_ptop = 0#64 → s.rs_cap = 0#32 → s.rs_pcap = 0#64 →
      s.ptop = 0#64 → s.tn = 0#32 → s.qn = 0#32 → s.pc = 0#32 → s.tc = 0#32 →
      s.cur_nr = 0#32 →
      (arCtxMem cx s ⋆ region (s.w + 776#64) (s.wlen.toNat - 776) ⋆
        bytes aig aigBytes ⋆ bytes art artBytes ⋆ R) m →
      (∀ (ok : Bool) (m' : Mem 64),
        (ok = true → ∃ g : Aig, parseAig (toNatBytes aigBytes) = some g ∧
          P (BitVec.ofNat 32 (Header.wordAt artBytes 2)) g) →
        (∃ s' : ArCtxState,
          (arCtxMem cx s' ⋆ region (s.w + 776#64) (s.wlen.toNat - 776) ⋆
            bytes aig aigBytes ⋆ bytes art artBytes ⋆ R) m') →
        Q (ok, ⟨⟩) m') →
      Γ "ar_check_main" [i64, i64, i64, i64, i64] [.bool]
        (cx, aig, aigLen, art, artLen, ⟨⟩) m Q X)
    {aigPtr aigLen artPtr artLen workPtr workLen : BitVec 64}
    {m : Mem 64} {Q : Post [i64]} {X : XPost}
    {aigBytes artBytes : List UInt8} {R : Mem 64 → Prop}
    (haigLen : aigLen.toNat = aigBytes.length)
    (hartLen : artLen.toNat = artBytes.length)
    (hm : (bytes aigPtr aigBytes ⋆ bytes artPtr artBytes ⋆
      region workPtr workLen.toNat ⋆ R) m)
    (hQ : ∀ (ret : BitVec 64) (m' : Mem 64),
      (ret = 0#64 ∨ ret = 20#64) →
      (ret = 20#64 → ∃ g : Aig,
        parseAig (toNatBytes aigBytes) = some g ∧
        P (BitVec.ofNat 32 (Header.wordAt artBytes 2)) g) →
      (bytes aigPtr aigBytes ⋆ bytes artPtr artBytes ⋆
        region workPtr workLen.toNat ⋆ R) m' →
      Q (ret, ⟨⟩) m') :
    Func.wp Γ arisca_check_bytes_body
      (aigPtr, aigLen, artPtr, artLen, workPtr, workLen, ⟨⟩) m Q X := by
  have hFail0 : Q (0#64, ⟨⟩) m :=
    hQ 0#64 m (Or.inl rfl) (fun h => absurd h (by decide)) hm
  change wp Γ Q X (arisca_check_bytes_body Val Cont
    (aigPtr, aigLen, artPtr, artLen, workPtr, workLen, ⟨⟩)) m
  cut_wp_jnzf_groups 1
  sym =>
    fstep; fstep
    · fstep; ftactic => exact hFail0
    · fstep; fstep
      · fstep; ftactic => exact hFail0
      · fstep; fstep
        · fstep; ftactic => exact hFail0
        · ftactic =>
            have hw_ne0 : workPtr ≠ 0#64 := by
              simpa [BitVec.ofNat_eq_ofNat] using (by assumption : ¬ workPtr = _)
            have hw_pos : 0 < workPtr.toNat :=
              Nat.pos_of_ne_zero fun h0 => hw_ne0 (BitVec.eq_of_toNat_eq (by simp [h0]))
            apply FC.Head.head_wp_sub rfl rfl
            refine check_bytes_ugt64_ret rfl rfl hFail0 fun _ => ?_
            apply FC.Head.head_wp_sub rfl rfl
            refine check_bytes_ugt64_ret rfl rfl hFail0 fun hc_art => ?_
            apply FC.Head.head_wp_sub rfl rfl
            refine check_bytes_ugt64_ret rfl rfl hFail0 fun hc_w => ?_
            have hartFit : artPtr.toNat + artBytes.length < 2 ^ 64 :=
              bv64_ult_sub_max_toNat hartLen hc_art
            have hw_fit : workPtr.toNat + workLen.toNat < 2 ^ 64 :=
              bv64_ult_sub_max_toNat rfl hc_w
            clear hc_art hc_w
            sym =>
              fsteps_nogrp
              · ftactic => exact hFail0
              · ftactic =>
                  have hpad_lt8 : (8 - workPtr.toNat % 8) % 8 < 8 :=
                    Nat.mod_lt _ (by decide)
                  have hlen_ge : (8 - workPtr.toNat % 8) % 8 + 776 ≤ workLen.toNat :=
                    pad_ge_of_not_lt_mod (by assumption)
                  rw [bv64_pad_bv_eq workPtr, bv64_avail_sub_eq hpad_lt8 hlen_ge]
                  apply_kernel_wp_change
                    (checkBytesLoopExpr aigPtr aigLen artPtr artLen workPtr workLen
                      (workPtr + BitVec.ofNat 64 ((8 - workPtr.toNat % 8) % 8))
                      (BitVec.ofNat 64 (workLen.toNat - (8 - workPtr.toNat % 8) % 8)))
                  exact check_bytes_loop_wp Γ hMain haigLen hartLen hw_pos hartFit hw_fit
                    hlen_ge hm hQ

/-- Stronger WP soundness for `arisca_check_bytes`, additionally proving
`ret = 0#64 ∨ ret = 20#64`. -/
public theorem arisca_check_bytes_rc_wp (Γ : LeanQbe.T.Env)
    (hMain : ∀ xs m Q X, arCheckMainSpec xs m Q X →
      Γ "ar_check_main" [i64, i64, i64, i64, i64] [.bool] xs m Q X)
    {aigPtr aigLen artPtr artLen workPtr workLen : BitVec 64}
    {m : Mem 64} {Q : Post [i64]} {X : XPost}
    {aigBytes artBytes : List UInt8} {R : Mem 64 → Prop}
    (haigLen : aigLen.toNat = aigBytes.length)
    (hartLen : artLen.toNat = artBytes.length)
    (hm : (bytes aigPtr aigBytes ⋆ bytes artPtr artBytes ⋆
      region workPtr workLen.toNat ⋆ R) m)
    (hQ : ∀ (ret : BitVec 64) (m' : Mem 64),
      (ret = 0#64 ∨ ret = 20#64) →
      (ret = 20#64 → ∃ g : Aig,
        parseAig (toNatBytes aigBytes) = some g ∧
        ariscaCircuitProp (BitVec.ofNat 32 (Header.wordAt artBytes 2)) g) →
      (bytes aigPtr aigBytes ⋆ bytes artPtr artBytes ⋆
        region workPtr workLen.toNat ⋆ R) m' →
      Q (ret, ⟨⟩) m') :
    Func.wp Γ arisca_check_bytes_body
      (aigPtr, aigLen, artPtr, artLen, workPtr, workLen, ⟨⟩) m Q X :=
  arisca_check_bytes_gen_wp Γ
    (fun _ _ _ _ _ _ _ _ s aigB artB Rf h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16
      h17 hmF hQF =>
      hMain _ _ _ _ ⟨s, aigB, artB, Rf, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13,
        h14, h15, h16, h17, hmF, hQF⟩)
    haigLen hartLen hm hQ

/-- WP soundness for `arisca_check_bytes(aig_ptr, aig_len, art_ptr, art_len, work_ptr,
work_len)`. -/
public theorem arisca_check_bytes_wp (Γ : LeanQbe.T.Env)
    (hMain : ∀ xs m Q X, arCheckMainSpec xs m Q X →
      Γ "ar_check_main" [i64, i64, i64, i64, i64] [.bool] xs m Q X) :
    ∀ xs m Q X, ariscaCheckBytesSpec xs m Q X →
      Func.wp Γ arisca_check_bytes_body xs m Q X := by
  rintro ⟨aigPtr, aigLen, artPtr, artLen, workPtr, workLen, ⟨⟩⟩ m Q X
    ⟨aigBytes, artBytes, R, haigLen, hartLen, hm, hQ⟩
  exact arisca_check_bytes_rc_wp Γ hMain haigLen hartLen hm
    (fun ret m' _ h20 hm' => hQ ret m' h20 hm')

end LeanQbe.T.Examples.Arisca.Proofs.Driver
