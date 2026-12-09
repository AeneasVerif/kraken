/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Arisca.Proofs.Driver.GateBase
public import LeanQbe.T.Examples.Arisca.Proofs.Driver.GateDense
import LeanQbe.T.Examples.Arisca.Proofs.Lib.ProofPrelude

/-!
# Staged Input / Variable-Set / Truth-Table Phases (`Arisca.Proofs.Driver.GatePhases`)

Proves `ar_do_gate_vso_wp`, `ar_do_gate_tail_wp`, `ar_do_gate_lmask_wp`,
`ar_do_gate_nl_wp`, and `ar_do_gate_in_wp` for `ar_do_gate`.
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.foldPk false
set_option framecalc.canonAddr true

namespace LeanQbe.T.Examples.Arisca.Proofs.Driver

open LeanQbe.T
open LeanQbe.T.Examples.Arisca.Proofs.Lib
open scoped LeanQbe.T.FC LeanQbe.T.FC.Wnf LeanQbe.T.FC.Ext
open scoped LeanQbe.T.C0Grind LeanQbe.T.Examples.Arisca.Proofs.Lib
open LeanQbe.T.Examples.Arisca (Aig xmask)
open LeanQbe.T.Examples.Arisca.Spec
open LeanQbe.T.Examples.Arisca.Spec.Header
open LeanQbe.T.Examples.Arisca.Spec.Poly
open LeanQbe.T.Examples.Arisca.Spec.Driver
open LeanQbe.T.Examples.Arisca.Proofs.Poly
open LeanQbe.T.Examples.Arisca.Src
open LeanQbe.T.Examples.Arisca.Src.Driver

local macro "c0_omega" : tactic =>
  `(tactic| c0_grind [FC.C0Stepper.normIdx_toNat_OfNat])

private theorem gate_wp_jnz_true {Γ : LeanQbe.T.Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {c : Arg Val .bool} {t f : Expr Val Cont rs} {m : Mem 64}
    (hc : c.val = true) (ht : wp Γ Q X t m) :
    wp Γ Q X (.jnz c t f) m :=
  ⟨fun _ => ht, fun hf => (by cases hc.symm.trans hf)⟩

private theorem gate_wp_jnz_false {Γ : LeanQbe.T.Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {c : Arg Val .bool} {t f : Expr Val Cont rs} {m : Mem 64}
    (hc : c.val = false) (hf : wp Γ Q X f m) :
    wp Γ Q X (.jnz c t f) m :=
  ⟨fun ht => (by cases hc.symm.trans ht), fun _ => hf⟩

private theorem gate_wp_ult_branch {Γ : LeanQbe.T.Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {a b : Arg Val i32} {va vb : BitVec 32} {t f : Expr Val Cont rs} {m : Mem 64}
    (ha : a.val = va) (hb : b.val = vb)
    (ht : va.toNat < vb.toNat → wp Γ Q X t m)
    (hf : ¬ va.toNat < vb.toNat → wp Γ Q X f m) :
    wp Γ Q X (.let_ (Op.mk (.cmp .ult i32 .bool rfl) (a, b, ()))
      fun p => .jnz (Arg.var p.1) t f) m := by
  apply FC.Head.head_wp_cmp_bits ha hb
  by_cases h : va.toNat < vb.toNat
  · exact gate_wp_jnz_true (by
      dsimp only [Arg.val]; rw [evalBits_ult_eq_decide]; exact decide_eq_true h) (ht h)
  · exact gate_wp_jnz_false (by
      dsimp only [Arg.val]; rw [evalBits_ult_eq_decide]; exact decide_eq_false h) (hf h)

private theorem arCtxLengthsOk_set_g_tto {s : ArCtxState} (i : Nat) (v : BitVec 64)
    (h : ArCtxLengthsOk s) : ArCtxLengthsOk { s with g_tto := s.g_tto.set i v } := by
  simp only [arCtxLengthsOk_iff, List.length_set] at h ⊢; exact h

private theorem arCtxLengthsOk_set_g_vs {s : ArCtxState} {vs : List (BitVec 32)}
    (h : ArCtxLengthsOk s) (hv : vs.length = s.g_vs.length) :
    ArCtxLengthsOk { s with g_vs := vs } := by
  simp only [arCtxLengthsOk_iff] at h ⊢; rw [hv]; exact h

private theorem arCtxLengthsOk_set_g_tin {s : ArCtxState} (i : Nat) (v : BitVec 64)
    (h : ArCtxLengthsOk s) : ArCtxLengthsOk { s with g_tin := s.g_tin.set i v } := by
  simp only [arCtxLengthsOk_iff, List.length_set] at h ⊢; exact h

private theorem arCtxLengthsOk_set_g_lnode {s : ArCtxState} (i : Nat) (v : BitVec 32)
    (h : ArCtxLengthsOk s) : ArCtxLengthsOk { s with g_lnode := s.g_lnode.set i v } := by
  simp only [arCtxLengthsOk_iff, List.length_set] at h ⊢; exact h

private theorem arCtxLengthsOk_set_g_lmask {s : ArCtxState} (i : Nat) (v : BitVec 64)
    (h : ArCtxLengthsOk s) : ArCtxLengthsOk { s with g_lmask := s.g_lmask.set i v } := by
  simp only [arCtxLengthsOk_iff, List.length_set] at h ⊢; exact h

private theorem arCtxLengthsOk_set_g_in {s : ArCtxState} (h : ArCtxLengthsOk s)
    (i : Nat) (v1 v2 : BitVec 32) {vs : List (BitVec 32)}
    (hvs : vs.length = s.g_vs.length) :
    ArCtxLengthsOk { s with
      g_innet := s.g_innet.set i v1, g_inneg := s.g_inneg.set i v2, g_vs := vs } := by
  simp only [arCtxLengthsOk_iff, List.length_set] at h ⊢; rw [hvs]; exact h

private theorem gate_expl_eq_zero {kraw : BitVec 32}
    (h : ((kraw >>> (8 : BitVec 32).toNat) &&& BitVec.ofNat 32 1) = BitVec.ofNat 32 0) :
    (kraw >>> 8#32) &&& 1#32 = 0#32 := by
  simpa only [BitVec.ofNat_eq_ofNat, BitVec.ushiftRight_eq'] using h

private theorem gate_expl_ne_zero {kraw : BitVec 32}
    (h : ¬ ((kraw >>> (8 : BitVec 32).toNat) &&& BitVec.ofNat 32 1) = BitVec.ofNat 32 0) :
    (kraw >>> 8#32) &&& 1#32 ≠ 0#32 := by
  simpa only [BitVec.ofNat_eq_ofNat, BitVec.ushiftRight_eq'] using h

private theorem gate_bit1_ne_zero {b : BitVec 32}
    (h : ¬ (b &&& BitVec.ofNat 32 1) = BitVec.ofNat 32 0) : b &&& 1#32 ≠ 0#32 := by
  simpa only [BitVec.ofNat_eq_ofNat] using h

private theorem gate_bit1_eq_zero {b : BitVec 32}
    (h : (b &&& BitVec.ofNat 32 1) = BitVec.ofNat 32 0) : ¬ b &&& 1#32 ≠ 0#32 :=
  fun hne => hne (by simpa only [BitVec.ofNat_eq_ofNat] using h)

private theorem gate_shr1_eq (x : BitVec 32) : x >>> (1 : Nat) = x >>> 1#32 := by
  have h : x >>> (1#32 : BitVec 32).toNat = x >>> 1#32 := by simp only [BitVec.ushiftRight_eq']
  exact h

private theorem gate_bv32_add1_lt6 {x : BitVec 32} (hx : x.toNat < 6) :
    (x + 1).toNat = x.toNat + 1 :=
  bv32_add1_toNat (Nat.lt_trans (Nat.add_lt_add_right hx 1) (by decide : 7 < 2 ^ 32))

private theorem gate_rem_lt {rem : Nat} {tot j : BitVec 32}
    (hrem : rem = tot.toNat - j.toNat) (hj : j.toNat < tot.toNat)
    (hjp1 : (j + 1).toNat = j.toNat + 1) :
    tot.toNat - (j + 1).toNat < rem := by omega

private theorem gate_j_le_of_lt {j n : BitVec 32}
    (hj : j.toNat < n.toNat) (hjp1 : (j + 1).toNat = j.toNat + 1) :
    (j + 1).toNat ≤ n.toNat := by omega

private theorem gate_lt_eq_of_nlt {j n : BitVec 32}
    (hle : j.toNat ≤ n.toNat) (hnlt : ¬ j.toNat < n.toNat) : j.toNat = n.toNat :=
  Nat.le_antisymm hle (Nat.not_lt.mp hnlt)

private theorem arCtxMem_iff_gate_upd {cx : BitVec 64} (s : ArCtxState) {s' : ArCtxState}
    {R : Mem 64 → Prop} {m : Mem 64} (hl : ArCtxLengthsOk s')
    (hm : (array64 cx s.blk0 ⋆ array (t := i32) (cx + 616#64) s.u32Blk ⋆
      arCtxGateMem cx s' ⋆ arCtxNonGateEval cx s ⋆ R) m)
    (hblk0 : s'.blk0 = s.blk0 := by rfl)
    (hu32 : s'.u32Blk = s.u32Blk := by rfl)
    (hnon : arCtxNonGateEval cx s' = arCtxNonGateEval cx s := by rfl) :
    (arCtxMem cx s' ⋆ R) m := by
  rw [← hblk0, ← hu32, ← hnon] at hm
  exact arCtxMem_iff_gate.mpr ⟨hl, hm⟩

private theorem arCtxMem_of_gate {cx : BitVec 64} (s : ArCtxState) {s' : ArCtxState}
    {R1 R2 : Mem 64 → Prop} {m : Mem 64} (hl : ArCtxLengthsOk s')
    (hm : (array64 cx s.blk0 ⋆ array (t := i32) (cx + 616#64) s.u32Blk ⋆
      arCtxGateMem cx s' ⋆ arCtxNonGateEval cx s ⋆ (R1 ⋆ R2)) m)
    (hblk0 : s'.blk0 = s.blk0 := by rfl)
    (hu32 : s'.u32Blk = s.u32Blk := by rfl)
    (hnon : arCtxNonGateEval cx s' = arCtxNonGateEval cx s := by rfl) :
    (arCtxMem cx s' ⋆ R1 ⋆ R2) m :=
  sep_cast (arCtxMem_iff_gate_upd s hl hm hblk0 hu32 hnon) (by ac_rfl)

private theorem gate_repack_tt {cx : BitVec 64} {s : ArCtxState} (s0 : ArCtxState) {s' : ArCtxState}
    {artBytes : List UInt8} {aig : List (BitVec 64)}
    {olit bindArr ruleOff ruleN partnerArr : List (BitVec 32)}
    {flippedArr : List (BitVec 8)} {inNetArr outRefArr sN sP mN : List (BitVec 32)}
    {mV dense : List (BitVec 64)} {gsy rsM rsPool : List (BitVec 32)}
    {gcl gch rsL rsH : List (BitVec 64)} {R Rtt : Mem 64 → Prop} {m : Mem 64}
    (hg : GateSame s s0) (hl : ArCtxLengthsOk s')
    (hRtt : (aigArraysMem s0 aig olit ⋆ gateScratchMem s0 sN sP mN mV dense gsy gcl gch ⋆
      (array (t := i32) s0.bind bindArr ⋆ (bytes s.art artBytes ⋆
        u32PadTail s.bind bindArr.length ⋆ array (t := i32) s.rule_off ruleOff ⋆
        u32PadTail s.rule_off ruleOff.length ⋆ array (t := i32) s.rule_n ruleN ⋆
        u32PadTail s.rule_n ruleN.length ⋆ array (t := i32) s.partner partnerArr ⋆
        u32PadTail s.partner partnerArr.length ⋆ arrayPad i8 s.flipped flippedArr ⋆
        arrayPad i32 s.in_net inNetArr ⋆ arrayPad i32 s.out_ref outRefArr ⋆
        rsMem s rsM rsL rsH rsPool ⋆ R))) = Rtt)
    (hm : (array64 cx s0.blk0 ⋆ array (t := i32) (cx + 616#64) s0.u32Blk ⋆
      arCtxGateMem cx s' ⋆ arCtxNonGateEval cx s0 ⋆ Rtt) m)
    (hblk0 : s'.blk0 = s0.blk0 := by rfl)
    (hu32 : s'.u32Blk = s0.u32Blk := by rfl)
    (hnon : arCtxNonGateEval cx s' = arCtxNonGateEval cx s0 := by rfl) :
    (arCtxMem cx s' ⋆ bytes s.art artBytes ⋆ gateBodyMem s aig olit bindArr ruleOff ruleN
      partnerArr flippedArr inNetArr outRefArr sN sP mN mV dense gsy gcl gch
      rsM rsL rsH rsPool R) m := by
  have hp := arCtxMem_iff_gate_upd s0 hl hm hblk0 hu32 hnon
  rw [← hRtt, gate_aig_eq hg, gate_scratch_eq hg, show s0.bind = s.bind by rw [hg]] at hp
  dsimp only [gateBodyMem]; rw [netTablesMem_unpack]
  dsimp (config := { failIfUnchanged := false }) only [i8, i32] at hp ⊢
  exact sep_cast hp (by ac_rfl)

private theorem gateBodyMem_unpack_tt {cx : BitVec 64} {s s0 : ArCtxState}
    {artBytes : List UInt8} {aig : List (BitVec 64)}
    {olit bindArr ruleOff ruleN partnerArr : List (BitVec 32)}
    {flippedArr : List (BitVec 8)} {inNetArr outRefArr sN sP mN : List (BitVec 32)}
    {mV dense : List (BitVec 64)} {gsy rsM rsPool : List (BitVec 32)}
    {gcl gch rsL rsH : List (BitVec 64)} {R : Mem 64 → Prop} {m : Mem 64}
    (hg : GateSame s s0)
    (hm : (arCtxMem cx s0 ⋆ bytes s.art artBytes ⋆ gateBodyMem s aig olit bindArr ruleOff ruleN
      partnerArr flippedArr inNetArr outRefArr sN sP mN mV dense gsy gcl gch
      rsM rsL rsH rsPool R) m) :
    (arCtxMem cx s0 ⋆ aigArraysMem s0 aig olit ⋆
      gateScratchMem s0 sN sP mN mV dense gsy gcl gch ⋆
      (array (t := i32) s0.bind bindArr ⋆ (bytes s.art artBytes ⋆
        u32PadTail s.bind bindArr.length ⋆ array (t := i32) s.rule_off ruleOff ⋆
        u32PadTail s.rule_off ruleOff.length ⋆ array (t := i32) s.rule_n ruleN ⋆
        u32PadTail s.rule_n ruleN.length ⋆ array (t := i32) s.partner partnerArr ⋆
        u32PadTail s.partner partnerArr.length ⋆ arrayPad i8 s.flipped flippedArr ⋆
        arrayPad i32 s.in_net inNetArr ⋆ arrayPad i32 s.out_ref outRefArr ⋆
        rsMem s rsM rsL rsH rsPool ⋆ R))) m := by
  dsimp only [gateBodyMem] at hm; rw [netTablesMem_unpack] at hm
  rw [gate_aig_eq hg, gate_scratch_eq hg, show s0.bind = s.bind by rw [hg]]
  dsimp (config := { failIfUnchanged := false }) only [i8, i32] at hm ⊢
  exact sep_cast hm (by ac_rfl)

private theorem gateBodyMem_pack_tt {cx : BitVec 64} {s s0 : ArCtxState}
    {artBytes : List UInt8} {aig : List (BitVec 64)}
    {olit bindArr ruleOff ruleN partnerArr : List (BitVec 32)}
    {flippedArr : List (BitVec 8)} {inNetArr outRefArr sN sP mN : List (BitVec 32)}
    {mV dense : List (BitVec 64)} {gsy rsM rsPool : List (BitVec 32)}
    {gcl gch rsL rsH : List (BitVec 64)} {R : Mem 64 → Prop} {m : Mem 64}
    (hg : GateSame s s0)
    (hm : (arCtxMem cx s0 ⋆ aigArraysMem s0 aig olit ⋆
      gateScratchMem s0 sN sP mN mV dense gsy gcl gch ⋆
      (array (t := i32) s0.bind bindArr ⋆ (bytes s.art artBytes ⋆
        u32PadTail s.bind bindArr.length ⋆ array (t := i32) s.rule_off ruleOff ⋆
        u32PadTail s.rule_off ruleOff.length ⋆ array (t := i32) s.rule_n ruleN ⋆
        u32PadTail s.rule_n ruleN.length ⋆ array (t := i32) s.partner partnerArr ⋆
        u32PadTail s.partner partnerArr.length ⋆ arrayPad i8 s.flipped flippedArr ⋆
        arrayPad i32 s.in_net inNetArr ⋆ arrayPad i32 s.out_ref outRefArr ⋆
        rsMem s rsM rsL rsH rsPool ⋆ R))) m) :
    (arCtxMem cx s0 ⋆ bytes s.art artBytes ⋆ gateBodyMem s aig olit bindArr ruleOff ruleN
      partnerArr flippedArr inNetArr outRefArr sN sP mN mV dense gsy gcl gch
      rsM rsL rsH rsPool R) m := by
  rw [gate_aig_eq hg, gate_scratch_eq hg, show s0.bind = s.bind by rw [hg]] at hm
  dsimp only [gateBodyMem]; rw [netTablesMem_unpack]
  dsimp (config := { failIfUnchanged := false }) only [i8, i32] at hm ⊢
  exact sep_cast hm (by ac_rfl)

private theorem gateBodyMem_to_dense8 {cx : BitVec 64} {s sTo : ArCtxState}
    {artBytes : List UInt8} {aig : List (BitVec 64)}
    {olit bindArr ruleOff ruleN partnerArr : List (BitVec 32)}
    {flippedArr : List (BitVec 8)} {inNetArr outRefArr sN sP mN : List (BitVec 32)}
    {mV dense : List (BitVec 64)} {gsy rsM rsPool : List (BitVec 32)}
    {gcl gch rsL rsH : List (BitVec 64)} {R R_d : Mem 64 → Prop} {mTo : Mem 64}
    (hg : GateSame s sTo)
    (hds : array64 s.dense dense = (array64 s.dense (dense.take 16) ⋆
      array64 (s.dense + 128#64) ((dense.drop 16).take 16) ⋆
      array64 (s.dense + 256#64) ((dense.drop 32).take 16) ⋆
      array64 (s.dense + 384#64) ((dense.drop 48).take 16) ⋆
      array64 (s.dense + 512#64) ((dense.drop 64).take 16) ⋆
      array64 (s.dense + 640#64) ((dense.drop 80).take 16) ⋆
      array64 (s.dense + 768#64) ((dense.drop 96).take 16) ⋆
      array64 (s.dense + 896#64) ((dense.drop 112).take 16) ⋆
      array64 (s.dense + 1024#64) (dense.drop 128)))
    (hRd : (bytes s.art artBytes ⋆ aigArraysMem s aig olit ⋆
      array (t := i32) s.bind bindArr ⋆ u32PadTail s.bind bindArr.length ⋆
      u32PadTail s.rule_off ruleOff.length ⋆ u32PadTail s.rule_n ruleN.length ⋆
      u32PadTail s.partner partnerArr.length ⋆ arrayPad i8 s.flipped flippedArr ⋆
      arrayPad i32 s.in_net inNetArr ⋆ arrayPad i32 s.out_ref outRefArr ⋆
      arrayPad i32 s.stk_n sN ⋆ arrayPad i32 s.stk_p sP ⋆
      arrayPad i32 s.memo_n mN ⋆ array64 s.memo_v mV ⋆ R) = R_d)
    (hmTo : (arCtxMem cx sTo ⋆ bytes s.art artBytes ⋆ gateBodyMem s aig olit bindArr ruleOff ruleN
      partnerArr flippedArr inNetArr outRefArr sN sP mN mV dense gsy gcl gch
      rsM rsL rsH rsPool R) mTo) :
    Dense8 cx sTo (DenseRest sTo bindArr ruleOff ruleN partnerArr
        (dense.drop 128) gsy gcl gch rsM rsL rsH rsPool R_d)
      (dense.take 16) ((dense.drop 16).take 16) ((dense.drop 32).take 16)
      ((dense.drop 48).take 16) ((dense.drop 64).take 16) ((dense.drop 80).take 16)
      ((dense.drop 96).take 16) ((dense.drop 112).take 16) mTo := by
  dsimp only [gateBodyMem, Dense8, DenseRest] at hmTo ⊢
  rw [netTablesMem_unpack, gateScratchMem_unpack, hds] at hmTo
  rw [← hRd, arrayPad_u32_unfold,
    show sTo.dense = s.dense by rw [hg], show sTo.gsy = s.gsy by rw [hg],
    show sTo.gcl = s.gcl by rw [hg], show sTo.gch = s.gch by rw [hg],
    show sTo.rule_off = s.rule_off by rw [hg], show sTo.rule_n = s.rule_n by rw [hg],
    show sTo.partner = s.partner by rw [hg],
    show rsMem sTo rsM rsL rsH rsPool = rsMem s rsM rsL rsH rsPool by
      simp only [rsMem, show sTo.rs_m = s.rs_m by rw [hg],
        show sTo.rs_l = s.rs_l by rw [hg], show sTo.rs_h = s.rs_h by rw [hg],
        show sTo.rs_pool = s.rs_pool by rw [hg]]]
  dsimp (config := { failIfUnchanged := false }) only [i8, i32] at hmTo ⊢
  exact sep_cast hmTo (by ac_rfl)

private theorem dense8_to_gateBodyMem {cx : BitVec 64} {s sTo sF : ArCtxState}
    {artBytes : List UInt8} {aig : List (BitVec 64)}
    {olit bindArr ruleOff ruleN partnerArr roF rnF paF : List (BitVec 32)}
    {flippedArr : List (BitVec 8)} {inNetArr outRefArr sN sP mN : List (BitVec 32)}
    {mV denseF : List (BitVec 64)} {gsyF rsM rsPool : List (BitVec 32)}
    {gclF gchF rsL rsH : List (BitVec 64)} {R R_d : Mem 64 → Prop} {mF : Mem 64}
    (hgTo : GateSame s sTo) (hgF : GateSame s sF)
    (hrO : roF.length = ruleOff.length) (hrN : rnF.length = ruleN.length)
    (hpa : paF.length = partnerArr.length)
    (hRd : (bytes s.art artBytes ⋆ aigArraysMem s aig olit ⋆
      array (t := i32) s.bind bindArr ⋆ u32PadTail s.bind bindArr.length ⋆
      u32PadTail s.rule_off ruleOff.length ⋆ u32PadTail s.rule_n ruleN.length ⋆
      u32PadTail s.partner partnerArr.length ⋆ arrayPad i8 s.flipped flippedArr ⋆
      arrayPad i32 s.in_net inNetArr ⋆ arrayPad i32 s.out_ref outRefArr ⋆
      arrayPad i32 s.stk_n sN ⋆ arrayPad i32 s.stk_p sP ⋆
      arrayPad i32 s.memo_n mN ⋆ array64 s.memo_v mV ⋆ R) = R_d)
    (hmF : (arCtxMem cx sF ⋆ array64 sTo.dense denseF ⋆ arrayPad i32 sTo.gsy gsyF ⋆
      array64 sTo.gcl gclF ⋆ array64 sTo.gch gchF ⋆ array (t := i32) sTo.rule_off roF ⋆
      array (t := i32) sTo.rule_n rnF ⋆ array (t := i32) sTo.partner paF ⋆
      rsMem sF rsM rsL rsH rsPool ⋆ R_d) mF) :
    (arCtxMem cx sF ⋆ bytes sF.art artBytes ⋆ gateBodyMem sF aig olit bindArr roF rnF
      paF flippedArr inNetArr outRefArr sN sP mN mV denseF gsyF gclF gchF
      rsM rsL rsH rsPool R) mF := by
  dsimp only [gateBodyMem]
  simp only [← Std.ExtHashMap.sep_assoc]
  rw [gate_mem_same_rw hgF]
  rw [show sTo.dense = s.dense by rw [hgTo], show sTo.gsy = s.gsy by rw [hgTo],
    show sTo.gcl = s.gcl by rw [hgTo], show sTo.gch = s.gch by rw [hgTo],
    show sTo.rule_off = s.rule_off by rw [hgTo], show sTo.rule_n = s.rule_n by rw [hgTo],
    show sTo.partner = s.partner by rw [hgTo],
    show rsMem sF rsM rsL rsH rsPool = rsMem s rsM rsL rsH rsPool by
      simp only [rsMem, show sF.rs_m = s.rs_m by rw [hgF],
        show sF.rs_l = s.rs_l by rw [hgF], show sF.rs_h = s.rs_h by rw [hgF],
        show sF.rs_pool = s.rs_pool by rw [hgF]],
    ← hRd, arrayPad_u32_unfold s.gsy gsyF] at hmF
  rw [netTablesMem_unpack, gateScratchMem_unpack, hrO, hrN, hpa]
  dsimp (config := { failIfUnchanged := false }) only [i8, i32] at hmF ⊢
  exact sep_cast hmF (by ac_rfl)

private theorem ar_do_gate_vso_wp {Γ : LeanQbe.T.Env}
    {cx : BitVec 64} {ok_ti : Bool} {kraw nout nin nl : BitVec 32} {all : BitVec 64}
    {s sO sI sL sTi : ArCtxState} {g : Aig} {artBytes : List UInt8}
    {aig : List (BitVec 64)} {olit bindArr ruleOff ruleN partnerArr : List (BitVec 32)}
    {flippedArr : List (BitVec 8)} {inNetArr outRefArr bs stkN stkP memoN sN' : List (BitVec 32)}
    {sP' mN' gsy rsM rsPool : List (BitVec 32)}
    {memoV mV' dense gcl gch rsL rsH : List (BitVec 64)} {R : Mem 64 → Prop} {mTi : Mem 64}
    (hc : GateCommon Γ s g artBytes aig olit bindArr ruleOff ruleN partnerArr flippedArr
      inNetArr outRefArr stkN stkP memoN memoV dense gsy gcl gch rsM rsL rsH rsPool)
    {Q : Post [.bool]} {X : XPost} (hsn' : sN'.length = stkN.length)
    (hsp' : sP'.length = stkP.length) (hmn' : mN'.length = memoN.length)
    (hmv' : mV'.length = memoV.length) (hkraw : (kraw &&& 255#32) = 6#32 → nout = 2#32)
    (hnout : nout = 1#32 ∨ nout = 2#32) (hnin : nin = 2#32 ∨ nin = 3#32)
    (hnl1 : 1 ≤ nl.toNat) (hnl6 : nl.toNat ≤ 6)
    (hnl_e0 : ((kraw >>> 8#32) &&& 1#32) = 0#32 → nl = nin)
    (hall : ∀ t < 2 ^ nl.toNat, all.toNat.testBit t = true)
    (houts : ∀ q < nout.toNat, (sO.g_outs.getD q 0#32).toNat < s.n_nets.toNat)
    (hneU : nout.toNat = 2 → sO.g_outs.getD 0 0#32 ≠ sO.g_outs.getD 1 0#32)
    (hins : ∀ q < nin.toNat, (sI.g_innet.getD q 0#32).toNat < s.n_nets.toNat)
    (hVsIn : ∀ q < nin.toNat, (sI.g_vs.getD q 0#32).toNat / 2 < s.n_nets.toNat)
    (hposL : s.pos.toNat ≤ s.nw.toNat → sL.pos.toNat ≤ s.nw.toNat)
    (hsTi_eq : sTi = { s with
      pos := sL.pos, g_outs := sO.g_outs, g_innet := sI.g_innet,
      g_inneg := sI.g_inneg, g_vs := sI.g_vs, g_lnode := sL.g_lnode, g_lmask := sL.g_lmask,
      g_tin := sTi.g_tin })
    (hbs0 : ((kraw >>> 8#32) &&& 1#32) = 0#32 → ∀ q < nin.toNat,
      bs.getD q 0#32 = bindArr.getD (sI.g_innet.getD q 0#32).toNat 0#32)
    (hLnode : ∀ q < nl.toNat, sL.g_lnode.getD q 0#32 = bs.getD q 0#32 >>> 1#32 ∧
      sL.g_lmask.getD q 0#64 = (BitVec.ofNat 64 (xmask q) &&& all) ^^^
        (if bs.getD q 0#32 &&& 1#32 ≠ 0#32 then all else 0#64))
    (hTin0 : ((kraw >>> 8#32) &&& 1#32) = 0#32 → ∀ q < nin.toNat,
      sTi.g_tin.getD q 0#64 = BitVec.ofNat 64 (xmask q) &&& all)
    (hTin1 : ((kraw >>> 8#32) &&& 1#32) ≠ 0#32 → ∀ ρ : Nat → Bool, ∀ q < nin.toNat, ∀ t < 64,
      all.toNat.testBit t = true →
      (∀ r < nl.toNat, (sL.g_lmask.getD r 0#64).toNat.testBit t =
        g.nodeVal ρ (sL.g_lnode.getD r 0#32).toNat) →
      (sTi.g_tin.getD q 0#64).toNat.testBit t =
        g.litVal ρ (bindArr.getD (sI.g_innet.getD q 0#32).toNat 0#32).toNat)
    (hmTi : (arCtxMem cx sTi ⋆ bytes s.art artBytes ⋆ gateBodyMem s aig olit bindArr ruleOff
      ruleN partnerArr flippedArr inNetArr outRefArr sN' sP' mN' mV' dense gsy gcl gch
      rsM rsL rsH rsPool R) mTi)
    (hFail : GateFailScratch cx s artBytes aig olit bindArr ruleOff ruleN partnerArr
      flippedArr inNetArr outRefArr stkN stkP memoN memoV dense gsy gcl gch rsM rsL rsH rsPool R Q)
    (hQ : GatePostQ cx s g artBytes aig olit bindArr ruleOff ruleN partnerArr flippedArr
      inNetArr outRefArr stkN stkP memoN memoV dense gsy gcl gch rsM rsL rsH rsPool R Q) :
    wp Γ Q X (gateTtoExpr cx ok_ti kraw nout nin nl all) mTi := by
  obtain ⟨_, _, hTtsim, hDzero, hDlit, hDmul, hDaxpy, hDcanon, hCadd, hInstall, hsI, hsM, hnn30,
    hrcap30, hrpcap32, _, _, hsn, hsp, hmn, hmv, hdense, hgsy, hgcl, hgch, hmasks, hAig, hBind,
    hnout1, hrsn, hrspt, hTot, hRsOk, hRsSorted, hAllRep⟩ := hc
  let expl := (kraw >>> 8#32) &&& 1#32
  have ho2 : nout.toNat ≤ 2 := by rcases hnout with rfl | rfl <;> decide
  have hn2 : nin.toNat ≤ 3 := by rcases hnin with rfl | rfl <;> decide
  have hbind_len : s.n_nets.toNat ≤ bindArr.length := hBind.bind_len
  have hsTi_ok : ArCtxLengthsOk sTi := by ar_ctx_lengths
  have hmTi_a : (arCtxMem cx sTi ⋆ (bytes s.art artBytes ⋆ gateBodyMem s aig olit
      bindArr ruleOff ruleN partnerArr flippedArr inNetArr outRefArr sN' sP' mN' mV' dense gsy
      gcl gch rsM rsL rsH rsPool R)) mTi := sep_cast hmTi (by simp only [Std.ExtHashMap.sep_assoc])
  have ⟨_, hmTi_g⟩ := arCtxMem_iff_gate.mp hmTi_a
  dsimp only [arCtxGateMem] at hmTi_g
  have hgo0_lt : 0 < sTi.g_outs.length := hsTi_ok.g_outs ▸ (by decide : 0 < 2)
  have hgvs3_lt : 3 < sTi.g_vs.length := hsTi_ok.g_vs ▸ (by decide : 3 < 4)
  clear hmTi hmTi_a
  apply FC.Head.head_wp_add rfl rfl
  sym => fsteps_nogrp; ftactic =>
    refine wp_join_group (fun _ mV =>
        ∃ sV, sV = { s with
          pos := sL.pos, g_outs := sO.g_outs, g_innet := sI.g_innet, g_inneg := sI.g_inneg,
          g_vs := sV.g_vs, g_lnode := sL.g_lnode, g_lmask := sL.g_lmask, g_tin := sTi.g_tin } ∧
        (∀ j < 4, (sV.g_vs.getD j 0#32).toNat / 2 < s.n_nets.toNat) ∧
        (arCtxMem cx sV ⋆ bytes s.art artBytes ⋆ gateBodyMem s aig olit
          bindArr ruleOff ruleN partnerArr flippedArr inNetArr outRefArr sN' sP' mN' mV' dense gsy
          gcl gch rsM rsL rsH rsPool R) mV) ?_ ?_
    · rintro _ _ mV ⟨sV, hsV_eq, hVs, hmV⟩
      clear hmTi_g
      refine wp_loop_group (ts := [.bool, i32]) (fun kto ⟨_, j, _⟩ mTo =>
        j.toNat ≤ nout.toNat ∧ kto = nout.toNat - j.toNat ∧ ∃ sTo sN'' sP'' mN'' mV'',
          sN''.length = stkN.length ∧ sP''.length = stkP.length ∧ mN''.length = memoN.length ∧
          mV''.length = memoV.length ∧ sTo = { s with
            pos := sL.pos, g_outs := sO.g_outs, g_innet := sI.g_innet, g_inneg := sI.g_inneg,
            g_vs := sV.g_vs, g_lnode := sL.g_lnode, g_lmask := sL.g_lmask,
            g_tin := sTi.g_tin, g_tto := sTo.g_tto } ∧
          (∀ ρ : Nat → Bool, ∀ q < j.toNat, ∀ t < 64, all.toNat.testBit t = true →
            (∀ r < nl.toNat, (sL.g_lmask.getD r 0#64).toNat.testBit t =
              g.nodeVal ρ (sL.g_lnode.getD r 0#32).toNat) →
            (sTo.g_tto.getD q 0#64).toNat.testBit t =
              g.litVal ρ (bindArr.getD (sO.g_outs.getD q 0#32).toNat 0#32).toNat) ∧
          (arCtxMem cx sTo ⋆ bytes s.art artBytes ⋆ gateBodyMem s aig olit bindArr ruleOff
            ruleN partnerArr flippedArr inNetArr outRefArr sN'' sP'' mN'' mV'' dense gsy gcl gch
            rsM rsL rsH rsPool R) mTo)
        (fun Jto kto ⟨_, j, _⟩ mTo hrecTo ⟨hj_le, hk_to, sTo, sN'', sP'',
          mN'', mV'', hsN'', hsP'', hmN'', hmV'', hsTo_eq, hTto, hmTo⟩ => by
          dsimp (config := { failIfUnchanged := false }) only
            at hj_le hsN'' hsP'' hmN'' hmV'' hTto hmTo ⊢
          apply gate_wp_ult_branch (va := j) (vb := nout) rfl rfl
          · intro hj_lt
            have hsTo_ok : ArCtxLengthsOk sTo := by ar_ctx_lengths
            have hgo_j' : j.toNat < sTo.g_outs.length :=
              hsTo_ok.g_outs ▸ Nat.lt_of_lt_of_le hj_lt ho2
            have hto_g : GateSame s sTo := by rw [hsTo_eq]; rfl
            have hbo_j'' : (sTo.g_outs[j.toNat]'hgo_j').toNat < bindArr.length := by
              rw [← d_getD_eq_getElem _ 0#32 hgo_j',
                show sTo.g_outs = sO.g_outs by rw [hsTo_eq]]
              exact Nat.lt_of_lt_of_le (houts j.toNat hj_lt) hbind_len
            let F_tt := array (t := i32) sTo.bind bindArr ⋆ (bytes s.art artBytes ⋆
              u32PadTail s.bind bindArr.length ⋆ array (t := i32) s.rule_off ruleOff ⋆
              u32PadTail s.rule_off ruleOff.length ⋆ array (t := i32) s.rule_n ruleN ⋆
              u32PadTail s.rule_n ruleN.length ⋆ array (t := i32) s.partner partnerArr ⋆
              u32PadTail s.partner partnerArr.length ⋆ arrayPad i8 s.flipped flippedArr ⋆
              arrayPad i32 s.in_net inNetArr ⋆ arrayPad i32 s.out_ref outRefArr ⋆
              rsMem s rsM rsL rsH rsPool ⋆ R)
            have hmTo_tt : (arCtxMem cx sTo ⋆ aigArraysMem sTo aig olit ⋆
                gateScratchMem sTo sN'' sP'' mN'' mV'' dense gsy gcl gch ⋆ F_tt) mTo :=
              gateBodyMem_unpack_tt hto_g hmTo
            have hmTo_a : (arCtxMem cx sTo ⋆ (aigArraysMem sTo aig olit ⋆
                gateScratchMem sTo sN'' sP'' mN'' mV'' dense gsy gcl gch ⋆ F_tt)) mTo :=
              sep_cast hmTo_tt (by simp only [Std.ExtHashMap.sep_assoc])
            have ⟨_, hmTo_g⟩ := arCtxMem_iff_gate.mp hmTo_a
            dsimp only [arCtxGateMem, F_tt] at hmTo_g
            have hblk0_l : sTo.blk0.length = 26 := rfl
            have hblk0_bind : sTo.blk0[11]'(hblk0_l ▸ (by decide : 11 < 26)) = sTo.bind := rfl
            have hmTo_tt_s : Unit → _ := fun _ => hmTo_tt
            clear hmTo hmTo_a hmTo_tt
            sym => fsteps_nogrp; ftactic =>
              have hmTo_tt := hmTo_tt_s (); clear hmTo_tt_s hmTo_g
              refine gate_ttsim_step hTtsim (cx := cx) (s := sTo)
                (lit := bindArr[(sTo.g_outs[j.toNat]'hgo_j').toNat]'hbo_j'') (all := all)
                (stkN := sN'') (stkP := sP'') (memoN := mN'') (memoV := mV'') (dense := dense)
                (gsy := gsy) (gcl := gcl) (gch := gch) (F := F_tt) rfl rfl rfl rfl
                (by rw [hsTo_eq]; exact hsI) (by rw [hsTo_eq]; exact hsM) hAig hnl6
                (by rw [hsN'']; exact hsn) (by rw [hsP'']; exact hsp)
                (by rw [hmN'']; exact hmn) (by rw [hmV'']; exact hmv) hmTo_tt
                (fun okT tv sN3 sP3 mN3 mV3 mT3 hsN3 hsP3 hmN3 hmV3 hokT hmT3 => by
                  clear hmTo_tt
                  dsimp only [F_tt] at hmT3
                  cases hokT_b : okT
                  · apply gate_wp_jnz_false rfl
                    refine hFail sTo sN3 sP3 mN3 mV3 mT3
                      (by rw [hsTo_eq]; exact hrsn) (by rw [hsTo_eq]; exact hrspt)
                      (by rw [hsTo_eq]; exact hposL) hto_g
                      (hsN3.trans hsN'') (hsP3.trans hsP'') (hmN3.trans hmN'') (hmV3.trans hmV'')
                      (gateBodyMem_pack_tt hto_g hmT3)
                  · apply gate_wp_jnz_true rfl
                    have hgt_j : j.toNat < sTo.g_tto.length :=
                      hsTo_ok.g_tto ▸ Nat.lt_of_lt_of_le hj_lt ho2
                    have hmT3_a : (arCtxMem cx sTo ⋆ (aigArraysMem sTo aig olit ⋆
                        gateScratchMem sTo sN3 sP3 mN3 mV3 dense gsy gcl gch ⋆ F_tt)) mT3 := by
                      dsimp only [F_tt]
                      exact sep_cast hmT3 (by simp only [Std.ExtHashMap.sep_assoc])
                    generalize hRtt3 : (aigArraysMem sTo aig olit ⋆
                      gateScratchMem sTo sN3 sP3 mN3 mV3 dense gsy gcl gch ⋆ F_tt) = Rtt3 at hmT3_a
                    have hmT3_g : (array64 cx sTo.blk0 ⋆ array (t := i32) (cx + 616#64) sTo.u32Blk ⋆
                        arCtxGateMem cx sTo ⋆ arCtxNonGateEval cx sTo ⋆ Rtt3) mT3 :=
                      (arCtxMem_iff_gate.mp hmT3_a).2
                    dsimp only [arCtxGateMem] at hmT3_g
                    clear hmT3 hmT3_a
                    sym => fsteps; ftactic =>
                      rename_i pk_h _ hmT3'
                      rw [pk_h] at hmT3'
                      let sTo' := { sTo with g_tto := sTo.g_tto.set j.toNat tv }
                      have hsTo'_ok := arCtxLengthsOk_set_g_tto j.toNat tv hsTo_ok
                      have hjp1 := gate_bv32_add1_lt6
                        (Nat.lt_trans (Nat.lt_of_lt_of_le hj_lt ho2) (by decide : 2 < 6))
                      refine hrecTo (nout.toNat - (j + 1).toNat) (true, j + 1, ()) _
                        (gate_rem_lt (by assumption) hj_lt hjp1)
                        ⟨gate_j_le_of_lt hj_lt hjp1, rfl, sTo', sN3, sP3, mN3, mV3,
                         hsN3.trans hsN'', hsP3.trans hsP'', hmN3.trans hmN'', hmV3.trans hmV'',
                         by dsimp only [sTo']; rw [hsTo_eq], fun ρ q hq t ht64 hallt hlmask => ?_,
                         gate_repack_tt sTo hto_g hsTo'_ok hRtt3
                           (by dsimp only [arCtxGateMem, sTo']; exact sep_cast hmT3' (by ac_rfl))⟩
                      rw [hjp1] at hq
                      rcases Nat.eq_or_lt_of_le (Nat.lt_succ_iff.mp hq) with rfl | hqlt
                      · rw [show sTo'.g_tto = sTo.g_tto.set j.toNat tv from rfl,
                          d_getD_set_eq _ 0#64 tv hgt_j]
                        rw [← d_getD_eq_getElem bindArr 0#32 hbo_j'',
                          ← d_getD_eq_getElem sTo.g_outs 0#32 hgo_j',
                          show sTo.g_outs = sO.g_outs by rw [hsTo_eq]] at hokT
                        exact hokT hokT_b t ρ ht64 hallt (fun r hr => by
                          rw [show sTo.g_lmask = sL.g_lmask by rw [hsTo_eq],
                            show sTo.g_lnode = sL.g_lnode by rw [hsTo_eq]]
                          exact hlmask r hr)
                      · rw [show sTo'.g_tto = sTo.g_tto.set j.toNat tv from rfl,
                          getD_set_ne _ 0#64 tv (Nat.ne_of_lt hqlt)]
                        exact hTto ρ q hqlt t ht64 hallt hlmask)
          · intro hj_nlt
            have hsTo_g : GateSame s sTo := by rw [hsTo_eq]; rfl
            have hds := dense_split8 s.dense dense hdense
            let R_d := bytes s.art artBytes ⋆ aigArraysMem s aig olit ⋆
              array (t := i32) s.bind bindArr ⋆ u32PadTail s.bind bindArr.length ⋆
              u32PadTail s.rule_off ruleOff.length ⋆ u32PadTail s.rule_n ruleN.length ⋆
              u32PadTail s.partner partnerArr.length ⋆ arrayPad i8 s.flipped flippedArr ⋆
              arrayPad i32 s.in_net inNetArr ⋆ arrayPad i32 s.out_ref outRefArr ⋆
              arrayPad i32 s.stk_n sN'' ⋆ arrayPad i32 s.stk_p sP'' ⋆
              arrayPad i32 s.memo_n mN'' ⋆ array64 s.memo_v mV'' ⋆ R
            have hmD_sp : Dense8 cx sTo (DenseRest sTo bindArr ruleOff ruleN partnerArr
                (dense.drop 128) gsy gcl gch rsM rsL rsH rsPool R_d)
                (dense.take 16) ((dense.drop 16).take 16) ((dense.drop 32).take 16)
                ((dense.drop 48).take 16) ((dense.drop 64).take 16) ((dense.drop 80).take 16)
                ((dense.drop 96).take 16) ((dense.drop 112).take 16) mTo :=
              gateBodyMem_to_dense8 hsTo_g hds.2.2.2.2.2.2.2.2 (rfl : _ = R_d) hmTo
            refine FC.Ext.wp_congr_expr (rfl : _ = gateDenseExpr cx kraw nout nin nl j) ?_
            refine ar_do_gate_dense_wp hDzero hDlit hDmul hDaxpy hDcanon hCadd hInstall
              hkraw hnout hnin hnl1 hnl6 (by rw [hsTo_eq]; exact hnn30)
              (by rw [hsTo_eq]; exact hrcap30) (by rw [hsTo_eq]; exact hrpcap32)
              (by rw [hsTo_eq]; exact hmasks) (by rw [hsTo_eq]; exact hnout1)
              hds.1 hds.2.1 hds.2.2.1 hds.2.2.2.1 hds.2.2.2.2.1 hds.2.2.2.2.2.1
              hds.2.2.2.2.2.2.1 hds.2.2.2.2.2.2.2.1 hgsy hgcl hgch
              (fun q hq => by rw [hsTo_eq]; exact houts q hq) (by rw [hsTo_eq]; exact hneU)
              (fun q hq => by rw [hsTo_eq]; exact hins q hq) (fun ρ =>
                gate_row_of_tOf g ρ hnl1 hnl6 expl (nin := nin.toNat) (nout := nout.toNat)
                  (fun he => by rw [hnl_e0 he]; exact Nat.le_refl _) all bindArr
                  sTo.g_innet sTo.g_outs sTo.g_lnode bs sTo.g_lmask sTo.g_tin sTo.g_tto hall
                  (fun q hq => by
                    rw [show sTo.g_lnode = sL.g_lnode by rw [hsTo_eq]]; exact (hLnode q hq).1)
                  (fun q hq => by
                    rw [show sTo.g_lmask = sL.g_lmask by rw [hsTo_eq]]; exact (hLnode q hq).2)
                  (by rw [show sTo.g_innet = sI.g_innet by rw [hsTo_eq]]; exact hbs0)
                  (by rw [show sTo.g_tin = sTi.g_tin by rw [hsTo_eq]]; exact hTin0)
                  (by rw [show sTo.g_tin = sTi.g_tin by rw [hsTo_eq],
                        show sTo.g_innet = sI.g_innet by rw [hsTo_eq], show sTo.g_lmask = sL.g_lmask
                        by rw [hsTo_eq], show sTo.g_lnode = sL.g_lnode by rw [hsTo_eq]]
                      exact fun he => hTin1 he ρ)
                  (fun o ho t ht64 hallt hlmask => by
                    rw [show sTo.g_outs = sO.g_outs by rw [hsTo_eq],
                      show sTo.g_lmask = sL.g_lmask by rw [hsTo_eq],
                      show sTo.g_lnode = sL.g_lnode by rw [hsTo_eq]] at *
                    exact hTto ρ o
                      (Nat.lt_of_lt_of_le ho (gate_lt_eq_of_nlt hj_le hj_nlt ▸ Nat.le_refl _))
                      t ht64 hallt hlmask))
              (by rw [hsTo_eq]; exact hVs)
              (by rw [hsTo_eq]; exact hrsn) (by rw [hsTo_eq]; exact hrspt)
              (by rw [hsTo_eq]; exact hTot) (by rw [hsTo_eq]; exact hRsOk)
              (by rw [hsTo_eq]; exact hRsSorted)
              (fun ρ => ⟨by rw [hsTo_eq]; exact (hAllRep ρ).1, by
                have hR := (hAllRep ρ).2
                refine ⟨by rw [hsTo_eq]; exact hR.1, by rw [hsTo_eq]; exact hR.2.1,
                  by rw [hsTo_eq]; exact hR.2.2.1, by rw [hsTo_eq]; exact hR.2.2.2.1,
                  by rw [hsTo_eq]; exact hR.2.2.2.2.1, by rw [hsTo_eq]; exact hR.2.2.2.2.2.1,
                  by rw [hsTo_eq]; exact hR.2.2.2.2.2.2.1,
                  by rw [hsTo_eq]; exact hR.2.2.2.2.2.2.2.1,
                  by rw [hsTo_eq]; exact hR.2.2.2.2.2.2.2.2.1,
                  fun v hv hne => by rw [hsTo_eq] at hv ⊢; exact hR.2.2.2.2.2.2.2.2.2 v hv hne⟩⟩)
              hmD_sp ?_
            intro ok sF roF rnF paF denseF gsyF gclF gchF rmF rlF rhF rpF mF hsnF hsptF hsF_eq hrOF
              hrNF hpaF hdenseF hgsyF hgclF hgchF hrmF hrlF hrhF hrpF hokF hmF
            have hsF_base : GateSame s sF := by rw [hsF_eq, hsTo_eq]; rfl
            have hdense_len : denseF.length = dense.length := by
              rw [hdenseF, List.length_drop]; exact Nat.add_sub_of_le hdense
            refine hQ ok sF roF rnF paF sN'' sP'' mN'' mV'' denseF gsyF gclF gchF
              rmF rlF rhF rpF mF (by rw [hsTo_eq] at hsnF; exact hsnF)
              (by rw [hsTo_eq] at hsptF; exact hsptF)
              (fun _ => by rw [hsF_eq, hsTo_eq]; exact hposL ‹_›) hsF_base hrOF hrNF hpaF
              hsN'' hsP'' hmN'' hmV'' hdense_len hgsyF hgclF hgchF hrmF hrlF hrhF hrpF
              (fun hokT => ⟨(hokF hokT).1,
                (by have h := (hokF hokT).2.1; rwa [hsTo_eq] at h),
                (hokF hokT).2.2.1, (hokF hokT).2.2.2.1, fun ρ =>
                ⟨by rw [hsTo_eq] at *; exact ((hokF hokT).2.2.2.2 ρ).1,
                  ((hokF hokT).2.2.2.2 ρ).2⟩⟩)
              (dense8_to_gateBodyMem hsTo_g hsF_base hrOF hrNF hpaF (rfl : _ = R_d) hmF))
        (fun Jto hJto => by
          have hmV_s : Unit → _ := fun _ => hmV; clear hmV; sym => fsteps; ftactic =>
            have hmV := hmV_s (); clear hmV_s
            exact hJto nout.toNat (ok_ti, 0#32, ()) mV ⟨Nat.zero_le _, Nat.sub_zero _,
              sV, sN', sP', mN', mV', hsn', hsp', hmn', hmv', (by rw [hsV_eq]),
              fun _ _ hq => absurd hq (Nat.not_lt_zero _), hmV⟩)
    · intro Jv hJv
      have hsTi_len : sTi.g_vs.length = 4 := hsTi_ok.g_vs
      have hgvs2_lt : 2 < (sTi.g_vs.set 3 (2 * sTi.g_outs[0]'hgo0_lt)).length := by
        rw [List.length_set, hsTi_len]; decide
      have hsTi_mk : ∀ v : List (BitVec 32), { sTi with g_vs := v } =
          { s with
            pos := sL.pos, g_outs := sO.g_outs, g_innet := sI.g_innet,
            g_inneg := sI.g_inneg, g_vs := v, g_lnode := sL.g_lnode,
            g_lmask := sL.g_lmask, g_tin := sTi.g_tin } := fun v =>
        congrArg (fun x => { x with g_vs := v }) hsTi_eq
      have hVsOut : ((2#32 * (sTi.g_outs[0]'hgo0_lt)).toNat / 2) < s.n_nets.toNat := by
        have hnout_pos : 0 < nout.toNat := by rcases hnout with rfl | rfl <;> decide
        have hout0 : (sTi.g_outs.getD 0 0#32).toNat < s.n_nets.toNat := by
          rw [show sTi.g_outs = sO.g_outs by rw [hsTi_eq]]; exact houts 0 hnout_pos
        rw [d_getD_eq_getElem _ _ hgo0_lt] at hout0
        rw [BitVec.toNat_mul, show (2#32 : BitVec 32).toNat = 2 from rfl,
          Nat.mod_eq_of_lt (by wnf_omega)]
        wnf_omega
      have hVs01 : ∀ q < 2, (sTi.g_vs.getD q 0#32).toNat / 2 < s.n_nets.toNat := fun q hq => by
        rw [show sTi.g_vs = sI.g_vs by rw [hsTi_eq]]
        exact hVsIn q (by rcases hnin with rfl | rfl <;> exact Nat.lt_of_lt_of_le hq (by decide))
      sym =>
        fsteps_nogrp
        · ftactic =>
            rename_i pk_h1 _ _ _ _ pk_h _ hmV1
            rw [pk_h, pk_h1] at hmV1
            let vs1 := (sTi.g_vs.set 3 (2#32 * (sTi.g_outs[0]'hgo0_lt))).set 2 0#32
            have hsV_ok := arCtxLengthsOk_set_g_vs hsTi_ok
              (vs := vs1) (by rw [List.length_set, List.length_set])
            refine ⟨{ sTi with g_vs := vs1 }, hsTi_mk _, ?_,
              arCtxMem_of_gate sTi hsV_ok
                (by dsimp only [arCtxGateMem, vs1]; exact sep_cast hmV1 (by ac_rfl))⟩
            intro j hj
            rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3) with rfl | rfl | rfl | rfl
            · dsimp only [vs1]
              rw [getD_set_ne _ 0#32 _ (by decide), getD_set_ne _ 0#32 _ (by decide)]
              exact hVs01 0 (by decide)
            · dsimp only [vs1]
              rw [getD_set_ne _ 0#32 _ (by decide), getD_set_ne _ 0#32 _ (by decide)]
              exact hVs01 1 (by decide)
            · dsimp only [vs1]
              rw [d_getD_set_eq _ 0#32 _ (by rw [List.length_set, hsTi_len]; decide),
                show (0#32 : BitVec 32).toNat = 0 from rfl, Nat.zero_div]
              exact Nat.zero_lt_of_lt hVsOut
            · dsimp only [vs1]
              rw [getD_set_ne _ 0#32 _ (by decide),
                d_getD_set_eq _ 0#32 _ (by rw [hsTi_len]; decide)]
              exact hVsOut
        · ftactic =>
            rename_i pk_h _ hmV2
            rw [pk_h] at hmV2
            let vs2 := sTi.g_vs.set 3 (2#32 * (sTi.g_outs[0]'hgo0_lt))
            have hsV_ok := arCtxLengthsOk_set_g_vs hsTi_ok (vs := vs2) List.length_set
            refine ⟨{ sTi with g_vs := vs2 }, hsTi_mk _, ?_,
              arCtxMem_of_gate sTi hsV_ok
                (by dsimp only [arCtxGateMem, vs2]; exact sep_cast hmV2 (by ac_rfl))⟩
            intro j hj
            have hnin3 : nin = 3#32 := hnin.resolve_left fun h => by
              subst h; c0_omega
            rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3) with rfl | rfl | rfl | rfl
            · dsimp only [vs2]; rw [getD_set_ne _ 0#32 _ (by decide)]; exact hVs01 0 (by decide)
            · dsimp only [vs2]; rw [getD_set_ne _ 0#32 _ (by decide)]; exact hVs01 1 (by decide)
            · dsimp only [vs2]
              rw [getD_set_ne _ 0#32 _ (by decide), show sTi.g_vs = sI.g_vs by rw [hsTi_eq]]
              exact hVsIn 2 (by rw [hnin3]; decide)
            · dsimp only [vs2]; rw [d_getD_set_eq _ 0#32 _ (by rw [hsTi_len]; decide)]; exact hVsOut

private theorem ar_do_gate_tail_wp {Γ : LeanQbe.T.Env}
    {cx : BitVec 64} {ok_l : Bool} {kraw nout nin nl : BitVec 32} {all : BitVec 64}
    {s sO sI sL : ArCtxState} {g : Aig} {artBytes : List UInt8}
    {aig : List (BitVec 64)} {olit bindArr ruleOff ruleN partnerArr : List (BitVec 32)}
    {flippedArr : List (BitVec 8)} {inNetArr outRefArr bs stkN stkP memoN : List (BitVec 32)}
    {memoV dense : List (BitVec 64)} {gsy rsM rsPool : List (BitVec 32)}
    {gcl gch rsL rsH : List (BitVec 64)} {R : Mem 64 → Prop} {mL : Mem 64}
    {Q : Post [.bool]} {X : XPost}
    (hcm : GateCommon Γ s g artBytes aig olit bindArr ruleOff ruleN partnerArr flippedArr
      inNetArr outRefArr stkN stkP memoN memoV dense gsy gcl gch rsM rsL rsH rsPool)
    (hkraw : (kraw &&& 255#32) = 6#32 → nout = 2#32)
    (hnout : nout = 1#32 ∨ nout = 2#32) (hnin : nin = 2#32 ∨ nin = 3#32)
    (hnl1 : 1 ≤ nl.toNat) (hnl6 : nl.toNat ≤ 6)
    (hnl_e0 : ((kraw >>> 8#32) &&& 1#32) = 0#32 → nl = nin)
    (hall : ∀ t < 2 ^ nl.toNat, all.toNat.testBit t = true)
    (houts : ∀ q < nout.toNat, (sO.g_outs.getD q 0#32).toNat < s.n_nets.toNat)
    (hneU : nout.toNat = 2 → sO.g_outs.getD 0 0#32 ≠ sO.g_outs.getD 1 0#32)
    (hins : ∀ q < nin.toNat, (sI.g_innet.getD q 0#32).toNat < s.n_nets.toNat)
    (hVsIn : ∀ q < nin.toNat, (sI.g_vs.getD q 0#32).toNat / 2 < s.n_nets.toNat)
    (hposL : s.pos.toNat ≤ s.nw.toNat → sL.pos.toNat ≤ s.nw.toNat)
    (hsL_eq : sL = { s with
      pos := sL.pos, g_outs := sO.g_outs, g_innet := sI.g_innet,
      g_inneg := sI.g_inneg, g_vs := sI.g_vs, g_lnode := sL.g_lnode, g_lmask := sL.g_lmask })
    (hbs0 : ((kraw >>> 8#32) &&& 1#32) = 0#32 → ∀ q < nin.toNat,
      bs.getD q 0#32 = bindArr.getD (sI.g_innet.getD q 0#32).toNat 0#32)
    (hLnode : ∀ q < nl.toNat, sL.g_lnode.getD q 0#32 = bs.getD q 0#32 >>> 1#32 ∧
      sL.g_lmask.getD q 0#64 = (BitVec.ofNat 64 (xmask q) &&& all) ^^^
        (if bs.getD q 0#32 &&& 1#32 ≠ 0#32 then all else 0#64))
    (hmL : (arCtxMem cx sL ⋆ bytes s.art artBytes ⋆ gateBodyMem s aig olit bindArr ruleOff
      ruleN partnerArr flippedArr inNetArr outRefArr stkN stkP memoN memoV dense gsy gcl gch
      rsM rsL rsH rsPool R) mL)
    (hFail : GateFailScratch cx s artBytes aig olit bindArr ruleOff ruleN partnerArr
      flippedArr inNetArr outRefArr stkN stkP memoN memoV dense gsy gcl gch rsM rsL rsH rsPool R Q)
    (hQ : GatePostQ cx s g artBytes aig olit bindArr ruleOff ruleN partnerArr flippedArr
      inNetArr outRefArr stkN stkP memoN memoV dense gsy gcl gch rsM rsL rsH rsPool R Q) :
    wp Γ Q X (gateTailExpr cx ok_l kraw nout nin nl all) mL := by
  have hMask6 := hcm.mask6; have hTtsim := hcm.ttsim; have hsI := hcm.sI; have hsM := hcm.sM
  have hsn := hcm.sn; have hsp := hcm.sp; have hmn := hcm.mn; have hmv := hcm.mv
  have hAig := hcm.aig; have hBind := hcm.bind; have hrsn := hcm.rsn; have hrspt := hcm.rspt
  let expl := (kraw >>> 8#32) &&& 1#32
  have hn2 : nin.toNat ≤ 3 := by rcases hnin with rfl | rfl <;> decide
  have hbind_len : s.n_nets.toNat ≤ bindArr.length := hBind.bind_len
  refine wp_loop_group (ts := [.bool, i32]) (fun kti ⟨_, j, _⟩ mTi =>
    j.toNat ≤ nin.toNat ∧ kti = nin.toNat - j.toNat ∧ ∃ sTi sN' sP' mN' mV',
      sN'.length = stkN.length ∧ sP'.length = stkP.length ∧ mN'.length = memoN.length ∧
      mV'.length = memoV.length ∧ sTi = { s with
        pos := sL.pos, g_outs := sO.g_outs, g_innet := sI.g_innet, g_inneg := sI.g_inneg,
        g_vs := sI.g_vs, g_lnode := sL.g_lnode, g_lmask := sL.g_lmask, g_tin := sTi.g_tin } ∧
      (expl = 0#32 → ∀ q < j.toNat, sTi.g_tin.getD q 0#64 = BitVec.ofNat 64 (xmask q) &&& all) ∧
      (expl ≠ 0#32 → ∀ ρ : Nat → Bool, ∀ q < j.toNat, ∀ t < 64, all.toNat.testBit t = true →
        (∀ r < nl.toNat, (sL.g_lmask.getD r 0#64).toNat.testBit t =
          g.nodeVal ρ (sL.g_lnode.getD r 0#32).toNat) →
        (sTi.g_tin.getD q 0#64).toNat.testBit t =
          g.litVal ρ (bindArr.getD (sI.g_innet.getD q 0#32).toNat 0#32).toNat) ∧
      (arCtxMem cx sTi ⋆ bytes s.art artBytes ⋆ gateBodyMem s aig olit bindArr ruleOff
        ruleN partnerArr flippedArr inNetArr outRefArr sN' sP' mN' mV' dense gsy gcl gch
        rsM rsL rsH rsPool R) mTi)
    (fun Jti kti ⟨ok_ti, j, _⟩ mTi hrecTi ⟨hj_le, hk_ti, sTi, sN', sP', mN', mV',
      hsN', hsP', hmN', hmV'', hsTi_eq, hTin0, hTin1, hmTi⟩ => by
      dsimp (config := { failIfUnchanged := false }) only
        at hj_le hsN' hsP' hmN' hmV'' hTin0 hTin1 hmTi ⊢
      have hsTi_len : ArCtxLengthsOk sTi := by ar_ctx_lengths
      apply gate_wp_ult_branch (va := j) (vb := nin) rfl rfl
      · intro hj_lt
        refine wp_join_group (ts := [.bool]) (fun _ mT2 => ∃ sT2 sN'' sP'' mN'' mV'',
            sN''.length = stkN.length ∧ sP''.length = stkP.length ∧ mN''.length = memoN.length ∧
            mV''.length = memoV.length ∧ sT2 = { s with
              pos := sL.pos, g_outs := sO.g_outs, g_innet := sI.g_innet, g_inneg := sI.g_inneg,
              g_vs := sI.g_vs, g_lnode := sL.g_lnode, g_lmask := sL.g_lmask,
              g_tin := sT2.g_tin } ∧
            (expl = 0#32 → ∀ q < j.toNat + 1,
              sT2.g_tin.getD q 0#64 = BitVec.ofNat 64 (xmask q) &&& all) ∧
            (expl ≠ 0#32 → ∀ ρ : Nat → Bool, ∀ q < j.toNat + 1, ∀ t < 64,
              all.toNat.testBit t = true →
              (∀ r < nl.toNat, (sL.g_lmask.getD r 0#64).toNat.testBit t =
                g.nodeVal ρ (sL.g_lnode.getD r 0#32).toNat) →
              (sT2.g_tin.getD q 0#64).toNat.testBit t =
                g.litVal ρ (bindArr.getD (sI.g_innet.getD q 0#32).toNat 0#32).toNat) ∧
            (arCtxMem cx sT2 ⋆ bytes s.art artBytes ⋆ gateBodyMem s aig olit bindArr ruleOff
              ruleN partnerArr flippedArr inNetArr outRefArr sN'' sP'' mN'' mV'' dense gsy gcl gch
              rsM rsL rsH rsPool R) mT2)
          (fun _ ⟨okT, _⟩ mT2 ⟨sT2, sN'', sP'', mN'', mV'', hsN'', hsP'', hmN'', hmV2'',
            hsT2_eq, hTin0', hTin1', hmT2⟩ => by
            have hmT2_s : Unit → _ := fun _ => hmT2; clear hmT2; sym => fsteps; ftactic =>
              have hmT2 := hmT2_s (); clear hmT2_s
              have hjp1 := gate_bv32_add1_lt6
                (Nat.lt_trans (Nat.lt_of_lt_of_le hj_lt hn2) (by decide : 3 < 6))
              refine hrecTi (nin.toNat - (j + 1).toNat) (okT, j + 1, ()) mT2
                (gate_rem_lt (by assumption) hj_lt hjp1) ⟨gate_j_le_of_lt hj_lt hjp1, rfl,
                 sT2, sN'', sP'', mN'', mV'', hsN'', hsP'', hmN'', hmV2'', hsT2_eq,
                 fun he q hq => hTin0' he q (by rw [hjp1] at hq; exact hq),
                 fun he ρ q hq => hTin1' he ρ q (by rw [hjp1] at hq; exact hq),
                 hmT2⟩)
          (fun Jm hJm => by
            have hmTi_s : Unit → _ := fun _ => hmTi; clear hmTi
            sym =>
              fsteps_nogrp
              · ftactic =>
                  have hmTi := hmTi_s (); clear hmTi_s
                  have hexp : expl ≠ 0#32 := gate_expl_ne_zero (by assumption)
                  have hj_in' : j.toNat < sTi.g_innet.length :=
                    hsTi_len.g_innet ▸ Nat.lt_of_lt_of_le hj_lt hn2
                  have hti_g : GateSame s sTi := by rw [hsTi_eq]; rfl
                  have hbi_in'' : (sTi.g_innet[j.toNat]'hj_in').toNat < bindArr.length := by
                    rw [← d_getD_eq_getElem _ 0#32 hj_in',
                      show sTi.g_innet = sI.g_innet by rw [hsTi_eq]]
                    exact Nat.lt_of_lt_of_le (hins j.toNat hj_lt) hbind_len
                  let F_tt := array (t := i32) sTi.bind bindArr ⋆ (bytes s.art artBytes ⋆
                    u32PadTail s.bind bindArr.length ⋆ array (t := i32) s.rule_off ruleOff ⋆
                    u32PadTail s.rule_off ruleOff.length ⋆ array (t := i32) s.rule_n ruleN ⋆
                    u32PadTail s.rule_n ruleN.length ⋆ array (t := i32) s.partner partnerArr ⋆
                    u32PadTail s.partner partnerArr.length ⋆ arrayPad i8 s.flipped flippedArr ⋆
                    arrayPad i32 s.in_net inNetArr ⋆ arrayPad i32 s.out_ref outRefArr ⋆
                    rsMem s rsM rsL rsH rsPool ⋆ R)
                  have hmTt : (arCtxMem cx sTi ⋆ aigArraysMem sTi aig olit ⋆
                      gateScratchMem sTi sN' sP' mN' mV' dense gsy gcl gch ⋆ F_tt) mTi :=
                    gateBodyMem_unpack_tt hti_g hmTi
                  have hmTt_a : (arCtxMem cx sTi ⋆ (aigArraysMem sTi aig olit ⋆
                      gateScratchMem sTi sN' sP' mN' mV' dense gsy gcl gch ⋆ F_tt)) mTi :=
                    sep_cast hmTt (by simp only [Std.ExtHashMap.sep_assoc])
                  have ⟨_, hmTt_g⟩ := arCtxMem_iff_gate.mp hmTt_a
                  dsimp only [arCtxGateMem, F_tt] at hmTt_g
                  have hblk0_l : sTi.blk0.length = 26 := rfl
                  have hblk0_bind : sTi.blk0[11]'(hblk0_l ▸ (by decide : 11 < 26)) = sTi.bind := rfl
                  have hmTt_s : Unit → _ := fun _ => hmTt
                  clear hmTi hmTt_a hmTt
                  sym => fsteps_nogrp; ftactic =>
                    have hmTt := hmTt_s (); clear hmTt_s hmTt_g
                    refine gate_ttsim_step hTtsim (cx := cx) (s := sTi)
                      (lit := bindArr[(sTi.g_innet[j.toNat]'hj_in').toNat]'hbi_in'') (all := all)
                      (stkN := sN') (stkP := sP') (memoN := mN') (memoV := mV') (dense := dense)
                      (gsy := gsy) (gcl := gcl) (gch := gch) (F := F_tt) rfl rfl rfl rfl
                      (by rw [hsTi_eq]; exact hsI) (by rw [hsTi_eq]; exact hsM) hAig hnl6
                      (by rw [hsN']; exact hsn) (by rw [hsP']; exact hsp)
                      (by rw [hmN']; exact hmn) (by rw [hmV'']; exact hmv) hmTt
                      (fun okT tv sN'' sP'' mN'' mV'' mT2 hsN'' hsP'' hmN'' hmV2''
                        hokT hmT2 => by
                        clear hmTt
                        dsimp only [F_tt] at hmT2
                        cases hokT_b : okT
                        · apply gate_wp_jnz_false rfl
                          refine hFail sTi sN'' sP'' mN'' mV'' mT2 (by rw [hsTi_eq]; exact hrsn)
                            (by rw [hsTi_eq]; exact hrspt) (by rw [hsTi_eq]; exact hposL) hti_g
                            (hsN''.trans hsN') (hsP''.trans hsP')
                            (hmN''.trans hmN') (hmV2''.trans hmV'')
                            (gateBodyMem_pack_tt hti_g hmT2)
                        · apply gate_wp_jnz_true rfl
                          have hg_len : j.toNat < sTi.g_tin.length :=
                            hsTi_len.g_tin ▸ Nat.lt_of_lt_of_le hj_lt hn2
                          have hmT2_a : (arCtxMem cx sTi ⋆ (aigArraysMem sTi aig olit ⋆
                              gateScratchMem sTi sN'' sP'' mN'' mV''
                                dense gsy gcl gch ⋆ F_tt)) mT2 := by
                            dsimp only [F_tt]
                            exact sep_cast hmT2 (by simp only [Std.ExtHashMap.sep_assoc])
                          generalize hRtt2 : (aigArraysMem sTi aig olit ⋆
                            gateScratchMem sTi sN'' sP'' mN'' mV'' dense gsy gcl gch ⋆ F_tt) =
                              Rtt2 at hmT2_a
                          have ⟨_, hmT2_g⟩ := arCtxMem_iff_gate.mp hmT2_a
                          dsimp only [arCtxGateMem] at hmT2_g
                          clear hmT2 hmT2_a
                          sym => fsteps; ftactic =>
                            rename_i pk_h _ hmT2'
                            rw [pk_h] at hmT2'
                            let sTi' := { sTi with g_tin := sTi.g_tin.set j.toNat tv }
                            have hsTi'_ok := arCtxLengthsOk_set_g_tin j.toNat tv hsTi_len
                            refine ⟨sTi', sN'', sP'', mN'', mV'', hsN''.trans hsN',
                              hsP''.trans hsP', hmN''.trans hmN', hmV2''.trans hmV'',
                              by dsimp only [sTi']; rw [hsTi_eq],
                              fun he => absurd he hexp, fun _ ρ q hq t ht64 hallt hlmask => ?_,
                              gate_repack_tt sTi hti_g hsTi'_ok hRtt2
                                (by dsimp only [arCtxGateMem, sTi']
                                    exact sep_cast hmT2' (by ac_rfl))⟩
                            rcases Nat.eq_or_lt_of_le (Nat.lt_succ_iff.mp hq) with rfl | hqlt
                            · dsimp only [sTi']; rw [d_getD_set_eq _ 0#64 tv hg_len]
                              rw [← d_getD_eq_getElem bindArr 0#32 hbi_in'',
                                ← d_getD_eq_getElem sTi.g_innet 0#32 hj_in',
                                show sTi.g_innet = sI.g_innet by rw [hsTi_eq]] at hokT
                              exact hokT hokT_b t ρ ht64 hallt (fun r hr => by
                                rw [show sTi.g_lmask = sL.g_lmask by rw [hsTi_eq],
                                  show sTi.g_lnode = sL.g_lnode by rw [hsTi_eq]]; exact hlmask r hr)
                            · dsimp only [sTi']; rw [getD_set_ne _ 0#64 tv (Nat.ne_of_lt hqlt)]
                              exact hTin1 hexp ρ q hqlt t ht64 hallt hlmask)
              · ftactic =>
                  have hmTi := hmTi_s (); clear hmTi_s
                  have he0 : expl = 0#32 := gate_expl_eq_zero (by assumption)
                  apply gate_wp_call; dsimp only [vals, Arg.val]
                  refine hMask6 (j, ()) _ _ _
                    ⟨Nat.lt_trans (Nat.lt_of_lt_of_le hj_lt hn2) (by decide : 3 < 6), ?_⟩
                  have hg_len : j.toNat < sTi.g_tin.length :=
                    hsTi_len.g_tin ▸ Nat.lt_of_lt_of_le hj_lt hn2
                  have hmTi_a : (arCtxMem cx sTi ⋆ (bytes s.art artBytes ⋆ gateBodyMem s aig olit
                      bindArr ruleOff ruleN partnerArr flippedArr inNetArr outRefArr
                      sN' sP' mN' mV' dense gsy gcl gch rsM rsL rsH rsPool R)) mTi :=
                    sep_cast hmTi (by simp only [Std.ExtHashMap.sep_assoc])
                  have ⟨_, hmTi_g⟩ := arCtxMem_iff_gate.mp hmTi_a
                  dsimp only [arCtxGateMem] at hmTi_g
                  clear hmTi hmTi_a
                  sym => fsteps; ftactic =>
                    rename_i pk_h _ hmTi'
                    rw [pk_h] at hmTi'
                    let vMask := BitVec.ofNat 64 (xmask j.toNat) &&& all
                    let sTi' := { sTi with g_tin := sTi.g_tin.set j.toNat vMask }
                    have hsTi'_ok := arCtxLengthsOk_set_g_tin j.toNat vMask hsTi_len
                    refine ⟨sTi', sN', sP', mN', mV', hsN', hsP', hmN', hmV'',
                      by dsimp only [sTi']; rw [hsTi_eq],
                      fun _ q hq => ?_, fun hne => absurd he0 hne,
                      arCtxMem_of_gate sTi hsTi'_ok
                        (by dsimp only [arCtxGateMem, sTi', vMask]
                            exact sep_cast hmTi' (by ac_rfl))⟩
                    rcases Nat.eq_or_lt_of_le (Nat.lt_succ_iff.mp hq) with rfl | hqlt
                    · dsimp only [sTi', vMask]; rw [d_getD_set_eq sTi.g_tin 0#64 _ hg_len]
                    · dsimp only [sTi']; rw [getD_set_ne sTi.g_tin 0#64 _ (Nat.ne_of_lt hqlt)]
                      exact hTin0 he0 q hqlt)
      · intro hj_nlt
        have hj_eq := gate_lt_eq_of_nlt hj_le hj_nlt
        rw [hj_eq] at hTin0 hTin1
        refine FC.Ext.wp_congr_expr (rfl : _ = gateTtoExpr cx ok_ti kraw nout nin nl all) ?_
        exact ar_do_gate_vso_wp hcm hsN' hsP' hmN' hmV'' hkraw hnout hnin hnl1 hnl6 hnl_e0 hall
          houts hneU hins hVsIn hposL hsTi_eq (fun he => hbs0 he) hLnode (fun he => hTin0 he)
          (fun he => hTin1 he) hmTi hFail hQ)
    (fun Jti hJti => by
      have hmL_s : Unit → _ := fun _ => hmL; clear hmL; sym => fsteps; ftactic =>
        have hmL := hmL_s (); clear hmL_s
        exact hJti nin.toNat (ok_l, 0#32, ()) mL
          ⟨Nat.zero_le _, Nat.sub_zero _, sL, stkN, stkP, memoN, memoV,
           rfl, rfl, rfl, rfl, (by rw [hsL_eq]),
           fun _ _ hq => absurd hq (Nat.not_lt_zero _),
           fun _ _ _ hq => absurd hq (Nat.not_lt_zero _), hmL⟩)

private theorem ar_do_gate_lmask_wp {Γ : LeanQbe.T.Env}
    {cx : BitVec 64} {ok_nl : Bool} {kraw nout nin nl : BitVec 32} {s sO sI sN : ArCtxState}
    {g : Aig} {artBytes : List UInt8}
    {aig : List (BitVec 64)} {olit bindArr ruleOff ruleN partnerArr : List (BitVec 32)}
    {flippedArr : List (BitVec 8)} {inNetArr outRefArr stkN stkP memoN : List (BitVec 32)}
    {memoV dense : List (BitVec 64)} {gsy rsM rsPool : List (BitVec 32)}
    {gcl gch rsL rsH : List (BitVec 64)} {R : Mem 64 → Prop} {mNl : Mem 64}
    {Q : Post [.bool]} {X : XPost}
    (hcm : GateCommon Γ s g artBytes aig olit bindArr ruleOff ruleN partnerArr flippedArr
      inNetArr outRefArr stkN stkP memoN memoV dense gsy gcl gch rsM rsL rsH rsPool)
    (hnin : nin = 2#32 ∨ nin = 3#32)
    (hnl1 : 1 ≤ nl.toNat) (hnl6 : nl.toNat ≤ 6)
    (hnl_e0 : ((kraw >>> 8#32) &&& 1#32) = 0#32 → nl = nin)
    (hins : ∀ q < nin.toNat, (sI.g_innet.getD q 0#32).toNat < s.n_nets.toNat)
    (hposN : s.pos.toNat ≤ s.nw.toNat → sN.pos.toNat ≤ s.nw.toNat)
    (hsN_eq : sN = { s with
      pos := sN.pos, g_outs := sO.g_outs, g_innet := sI.g_innet,
      g_inneg := sI.g_inneg, g_vs := sI.g_vs })
    (hmN : (arCtxMem cx sN ⋆ bytes s.art artBytes ⋆ gateBodyMem s aig olit bindArr ruleOff
      ruleN partnerArr flippedArr inNetArr outRefArr stkN stkP memoN memoV dense gsy gcl gch
      rsM rsL rsH rsPool R) mNl)
    (hFailPre : GateFailPre cx s artBytes aig olit bindArr ruleOff ruleN partnerArr flippedArr
      inNetArr outRefArr stkN stkP memoN memoV dense gsy gcl gch rsM rsL rsH rsPool R Q)
    (hTail : ∀ sL (ok_l : Bool) (bs : List (BitVec 32)) (all : BitVec 64) mL,
      (∀ t < 2 ^ nl.toNat, all.toNat.testBit t = true) →
      (s.pos.toNat ≤ s.nw.toNat → sL.pos.toNat ≤ s.nw.toNat) →
      sL = { s with
        pos := sL.pos, g_outs := sO.g_outs, g_innet := sI.g_innet, g_inneg := sI.g_inneg,
        g_vs := sI.g_vs, g_lnode := sL.g_lnode, g_lmask := sL.g_lmask } →
      (((kraw >>> 8#32) &&& 1#32) = 0#32 → ∀ q < nin.toNat,
        bs.getD q 0#32 = bindArr.getD (sI.g_innet.getD q 0#32).toNat 0#32) →
      (∀ q < nl.toNat, sL.g_lnode.getD q 0#32 = bs.getD q 0#32 >>> 1#32 ∧
        sL.g_lmask.getD q 0#64 = (BitVec.ofNat 64 (xmask q) &&& all) ^^^
          (if bs.getD q 0#32 &&& 1#32 ≠ 0#32 then all else 0#64)) →
      (arCtxMem cx sL ⋆ bytes s.art artBytes ⋆ gateBodyMem s aig olit bindArr ruleOff ruleN
        partnerArr flippedArr inNetArr outRefArr stkN stkP memoN memoV dense gsy gcl gch
        rsM rsL rsH rsPool R) mL →
      wp Γ Q X (gateTailExpr cx ok_l kraw nout nin nl all) mL) :
    wp Γ Q X (gateLmaskExpr cx ok_nl kraw nout nin nl) mNl := by
  have hNW := hcm.nw; have hMask6 := hcm.mask6; have hart64 := hcm.art64; have hnw4 := hcm.nw4
  have hBind := hcm.bind; have hrsn := hcm.rsn; have hrspt := hcm.rspt
  let expl := (kraw >>> 8#32) &&& 1#32
  dsimp only [GateFailPre] at hFailPre
  generalize hFrest : gateBodyMem s aig olit bindArr ruleOff ruleN partnerArr flippedArr
    inNetArr outRefArr stkN stkP memoN memoV dense gsy gcl gch rsM rsL rsH rsPool R = Frest
    at hmN hFailPre hTail
  refine wp_join_group (ts := [i64]) (fun ⟨all, _⟩ mAll =>
    mAll = mNl ∧ ∀ t < 2 ^ nl.toNat, all.toNat.testBit t = true)
    (fun _ ⟨all, _⟩ mAll ⟨hm_all, hall⟩ => by
      rw [hm_all]
      refine wp_loop_group (ts := [.bool, i32]) (fun kl ⟨_, j, _⟩ mL =>
        j.toNat ≤ nl.toNat ∧ kl = nl.toNat - j.toNat ∧
        ∃ (sL : ArCtxState) (bs : List (BitVec 32)), bs.length = 6 ∧
          (s.pos.toNat ≤ s.nw.toNat → sL.pos.toNat ≤ s.nw.toNat) ∧
          sL = { s with
            pos := sL.pos, g_outs := sO.g_outs, g_innet := sI.g_innet,
            g_inneg := sI.g_inneg, g_vs := sI.g_vs, g_lnode := sL.g_lnode,
            g_lmask := sL.g_lmask } ∧
          (expl = 0#32 → ∀ q < j.toNat, bs.getD q 0#32 =
            bindArr.getD (sI.g_innet.getD q 0#32).toNat 0#32) ∧
          (∀ q < j.toNat,
            sL.g_lnode.getD q 0#32 = bs.getD q 0#32 >>> 1#32 ∧
            sL.g_lmask.getD q 0#64 = (BitVec.ofNat 64 (xmask q) &&& all) ^^^
              (if bs.getD q 0#32 &&& 1#32 ≠ 0#32 then all else 0#64)) ∧
          (arCtxMem cx sL ⋆ bytes s.art artBytes ⋆ Frest) mL)
        (fun Jl kl ⟨ok_l, j, _⟩ mL hrecL ⟨hj_le, hk_l, sL, bs, hbs_l, hposL,
          hsL_eq, hbs0, hLnode, hmL⟩ => by
          dsimp (config := { failIfUnchanged := false }) only at hj_le hbs_l hposL hbs0 hLnode hmL ⊢
          apply gate_wp_ult_branch (va := j) (vb := nl) rfl rfl
          · intro hj_lt
            clear hTail
            refine wp_join_group (ts := [.bool, i32]) (fun ⟨_, b, _⟩ mB => ∃ sB,
                  (s.pos.toNat ≤ s.nw.toNat → sB.pos.toNat ≤ s.nw.toNat) ∧
                  sB = { s with
                    pos := sB.pos, g_outs := sO.g_outs, g_innet := sI.g_innet,
                    g_inneg := sI.g_inneg, g_vs := sI.g_vs, g_lnode := sL.g_lnode,
                    g_lmask := sL.g_lmask } ∧
                  (expl = 0#32 → b =
                    bindArr.getD (sI.g_innet.getD j.toNat 0#32).toNat 0#32) ∧
                  (arCtxMem cx sB ⋆ bytes s.art artBytes ⋆ Frest) mB)
                  (fun _ ⟨okB, b, _⟩ mB ⟨sB, hposB, hsB_eq, hb0, hmB⟩ => by
                    have hsB_ok : ArCtxLengthsOk sB := by ar_ctx_lengths
                    have hgl_j : j.toNat < sB.g_lnode.length :=
                      hsB_ok.g_lnode ▸ Nat.lt_of_lt_of_le hj_lt hnl6
                    have hgm_j : j.toNat < sB.g_lmask.length :=
                      hsB_ok.g_lmask ▸ Nat.lt_of_lt_of_le hj_lt hnl6
                    have hmB_a : (arCtxMem cx sB ⋆ (bytes s.art artBytes ⋆ Frest)) mB :=
                      sep_cast hmB (by simp only [Std.ExtHashMap.sep_assoc])
                    have ⟨_, hmB_g⟩ := arCtxMem_iff_gate.mp hmB_a
                    dsimp only [arCtxGateMem] at hmB_g
                    have h_eqsB : Unit → (_ ∧ _ ∧ _ ∧ _ ∧ _) :=
                      fun _ => ⟨hsN_eq, hsL_eq, hsB_eq, hFailPre, hLnode⟩
                    clear hmB hmB_a hsN_eq hsL_eq hsB_eq hFailPre hLnode
                    sym => fsteps_nogrp; ftactic =>
                      have ⟨_, hsL_eq, hsB_eq, hFailPre, hLnode⟩ := h_eqsB (); clear h_eqsB
                      let sB1 := { sB with g_lnode := sB.g_lnode.set j.toNat (b >>> 1#32) }
                      have hsB1_ok := arCtxLengthsOk_set_g_lnode j.toNat (b >>> 1#32) hsB_ok
                      clear hmB_g
                      have hsB_mk : ∀ (v1 : List (BitVec 32)) (v2 : List (BitVec 64)),
                          { sB with g_lnode := v1, g_lmask := v2 } =
                          { s with
                            pos := sB.pos, g_outs := sO.g_outs, g_innet := sI.g_innet,
                            g_inneg := sI.g_inneg, g_vs := sI.g_vs,
                            g_lnode := v1, g_lmask := v2 } := fun v1 v2 =>
                        congrArg (fun x => { x with g_lnode := v1, g_lmask := v2 }) hsB_eq
                      have hsB1_eq : sB1 = { s with
                          pos := sB.pos, g_outs := sO.g_outs, g_innet := sI.g_innet,
                          g_inneg := sI.g_inneg, g_vs := sI.g_vs,
                          g_lnode := sB1.g_lnode, g_lmask := sL.g_lmask } :=
                        congrArg (fun x => { x with g_lnode := sB1.g_lnode }) hsB_eq
                      have hFailB1 : ∀ mQ,
                          (arCtxMem cx sB1 ⋆ (bytes s.art artBytes ⋆ Frest)) mQ →
                          Q (false, ⟨⟩) mQ := fun mQ hmQr =>
                        hFailPre sB1 mQ (by rw [hsB1_eq]; exact hrsn)
                          (by rw [hsB1_eq]; exact hrspt) hposB (by rw [hsB1_eq]; rfl)
                          (sep_cast hmQr (by simp only [Std.ExtHashMap.sep_assoc]))
                      dsimp only [sB1] at hsB1_ok hFailB1
                      generalize hsB1_def :
                        { sB with g_lnode := sB.g_lnode.set j.toNat (b >>> 1#32) } = sB1v
                        at hsB1_ok hFailB1
                      have hsB1_ln : sB1v.g_lnode = sB.g_lnode.set j.toNat (b >>> 1#32) := by
                        rw [← hsB1_def]
                      have hsB1_lm : sB1v.g_lmask = sL.g_lmask := by
                        rw [← hsB1_def]; show sB.g_lmask = sL.g_lmask; rw [hsB_eq]
                      have hsB1_pos : sB1v.pos = sB.pos := by rw [← hsB1_def]
                      have hsB1_upd : ∀ v2 : List (BitVec 64),
                          { sB1v with g_lmask := v2 } =
                          { s with
                            pos := sB1v.pos, g_outs := sO.g_outs, g_innet := sI.g_innet,
                            g_inneg := sI.g_inneg, g_vs := sI.g_vs,
                            g_lnode := sB1v.g_lnode, g_lmask := v2 } := fun v2 => by
                        rw [← hsB1_def]; exact hsB_mk _ v2
                      clear sB1 hsB1_eq hsB_mk hFailPre
                      refine wp_loop_group (ts := [i32]) (fun kq ⟨q, _⟩ mQ =>
                        q.toNat ≤ j.toNat ∧ kq = j.toNat - q.toNat ∧
                        (arCtxMem cx sB1v ⋆ bytes s.art artBytes ⋆ Frest) mQ)
                        (fun Jq kq ⟨q, _⟩ mQ hrecQ ⟨hq_le, hk_q, hmQ⟩ => by
                          clear hsB1_def
                          dsimp (config := { failIfUnchanged := false }) only at hq_le hmQ ⊢
                          apply gate_wp_ult_branch (va := q) (vb := j) rfl rfl
                          · intro hq_lt
                            have hgl_q_nat : q.toNat < sB1v.g_lnode.length :=
                              hsB1_ok.g_lnode ▸ Nat.lt_trans hq_lt (Nat.lt_of_lt_of_le hj_lt hnl6)
                            have hmQ_a : (arCtxMem cx sB1v ⋆ (bytes s.art artBytes ⋆ Frest)) mQ :=
                              sep_cast hmQ (by simp only [Std.ExtHashMap.sep_assoc])
                            have ⟨_, hmQ_g⟩ := arCtxMem_iff_gate.mp hmQ_a
                            dsimp only [arCtxGateMem] at hmQ_g
                            clear hmQ hmQ_a hsB_eq hLnode hsB1_upd hsB1_ln hsB1_lm
                            sym =>
                              fsteps_nogrp
                              · ftactic =>
                                  exact arCtxMem_iff_gate.mpr ⟨hsB1_ok, hmQ_g⟩
                              · ftactic =>
                                  have hqp1 := gate_bv32_add1_lt6
                                    (Nat.lt_trans hq_lt (Nat.lt_of_lt_of_le hj_lt hnl6))
                                  have hmQ_r := arCtxMem_iff_gate.mpr ⟨hsB1_ok, hmQ_g⟩
                                  refine hrecQ (j.toNat - (q + 1).toNat) (q + 1, ()) mQ
                                    (gate_rem_lt (by assumption) hq_lt hqp1)
                                    ⟨gate_j_le_of_lt hq_lt hqp1, rfl,
                                      sep_cast hmQ_r (by simp only [Std.ExtHashMap.sep_assoc])⟩
                          · intro _hq_nlt
                            clear hFailB1
                            sym => fsteps_nogrp; ftactic =>
                              apply gate_wp_call; dsimp only [vals, Arg.val]
                              refine hMask6 (j, ()) _ _ _ ⟨Nat.lt_of_lt_of_le hj_lt hnl6, ?_⟩
                              refine wp_join_group (ts := [i64]) (fun ⟨msk, _⟩ mM =>
                                (arCtxMem cx sB1v ⋆ bytes s.art artBytes ⋆ Frest) mM ∧
                                msk = if b &&& 1#32 ≠ 0#32 then all else 0#64)
                                (fun _ ⟨msk, _⟩ mM ⟨hm_m, hmsk⟩ => by
                                  have hgm_j1' : j.toNat < sB1v.g_lmask.length :=
                                    hsB1_ok.g_lmask ▸ Nat.lt_of_lt_of_le hj_lt hnl6
                                  have hmM_a :
                                      (arCtxMem cx sB1v ⋆ (bytes s.art artBytes ⋆ Frest)) mM :=
                                    sep_cast hm_m (by simp only [Std.ExtHashMap.sep_assoc])
                                  have ⟨_, hmM_g⟩ := arCtxMem_iff_gate.mp hmM_a
                                  dsimp only [arCtxGateMem] at hmM_g
                                  have h_eqsM : Unit → (_ ∧ _ ∧ _ ∧ _) :=
                                    fun _ => ⟨hsB_eq, hsB1_pos, hsB1_upd, hLnode⟩
                                  clear hmQ hm_m hmM_a hsB_eq hsB1_pos hsB1_upd hLnode
                                  sym => fsteps; ftactic =>
                                    rename_i pk_h _ hm2
                                    rw [pk_h] at hm2
                                    have ⟨hsB_eq, hsB1_pos, hsB1_upd, hLnode⟩ := h_eqsM ()
                                    clear h_eqsM
                                    let mskJ := (BitVec.ofNat 64 (xmask j.toNat) &&& all) ^^^ msk
                                    let sB2 :=
                                      { sB1v with g_lmask := sB1v.g_lmask.set j.toNat mskJ }
                                    have hsB2_ok := arCtxLengthsOk_set_g_lmask j.toNat mskJ hsB1_ok
                                    have hjp1 := gate_bv32_add1_lt6 (Nat.lt_of_lt_of_le hj_lt hnl6)
                                    refine hrecL (nl.toNat - (j + 1).toNat) (okB, j + 1, ()) _
                                      (gate_rem_lt (by assumption) hj_lt hjp1)
                                      ⟨gate_j_le_of_lt hj_lt hjp1, rfl, sB2,
                                       bs.set j.toNat b, by rw [List.length_set]; exact hbs_l,
                                       by dsimp only [sB2]; rw [hsB1_pos]; exact hposB,
                                       hsB1_upd _, fun he q hq => ?_, fun q hq => ?_,
                                       arCtxMem_of_gate sB1v hsB2_ok
                                         (by dsimp only [arCtxGateMem, sB2, mskJ]
                                             dsimp only [vals, Arg.val, lift2] at hm2
                                             exact sep_cast hm2 (by ac_rfl))⟩
                                    · rw [hjp1] at hq
                                      rcases Nat.eq_or_lt_of_le (Nat.lt_succ_iff.mp hq)
                                        with rfl | hqlt
                                      · rw [d_getD_set_eq bs 0#32 b
                                            (hbs_l ▸ Nat.lt_of_lt_of_le hj_lt hnl6)]
                                        exact hb0 he
                                      · rw [getD_set_ne bs 0#32 b (Nat.ne_of_lt hqlt)]
                                        exact hbs0 he q hqlt
                                    · dsimp only [sB2, mskJ]
                                      rw [hjp1] at hq
                                      rcases Nat.eq_or_lt_of_le (Nat.lt_succ_iff.mp hq)
                                        with rfl | hqlt
                                      · rw [d_getD_set_eq bs 0#32 b
                                            (hbs_l ▸ Nat.lt_of_lt_of_le hj_lt hnl6),
                                          hsB1_ln, d_getD_set_eq _ 0#32 _ hgl_j,
                                          d_getD_set_eq _ 0#64 _ hgm_j1', hmsk]
                                        exact ⟨rfl, rfl⟩
                                      · rw [getD_set_ne bs 0#32 b (Nat.ne_of_lt hqlt),
                                          hsB1_ln, getD_set_ne _ 0#32 _ (Nat.ne_of_lt hqlt),
                                          getD_set_ne _ 0#64 _ (Nat.ne_of_lt hqlt),
                                          show sB.g_lnode = sL.g_lnode by rw [hsB_eq],
                                          hsB1_lm]
                                        exact hLnode q hqlt)
                                (fun Jm hJm => by
                                  have hmQ_s : Unit → _ := fun _ => hmQ
                                  clear hmQ hsB_eq hsB1_upd hLnode
                                  sym =>
                                    fsteps_nogrp
                                    · ftactic =>
                                        have hmQ := hmQ_s (); clear hmQ_s
                                        refine ⟨hmQ, (ite_eq_left
                                          (gate_bit1_ne_zero (by assumption))).symm⟩
                                    · ftactic =>
                                        have hmQ := hmQ_s (); clear hmQ_s
                                        refine ⟨hmQ, (ite_eq_right fun h =>
                                          gate_bit1_eq_zero (by assumption) h).symm⟩))
                                (fun Jq hJq => by
                          have h_def : Unit → _ := fun _ => hsB1_def
                          clear hsB1_def hsB_eq hLnode hsB1_upd hFailB1
                          sym => fsteps; ftactic =>
                            rename_i pk_h _ hmQ' _
                            have hsB1_def := h_def (); clear h_def
                            refine hJq j.toNat (0#32, ()) _ ⟨Nat.zero_le _, Nat.sub_zero _, ?_⟩
                            rw [← hsB1_def]
                            exact arCtxMem_of_gate sB (by rw [hsB1_def]; exact hsB1_ok)
                              (by rw [pk_h, gate_shr1_eq] at hmQ'
                                  dsimp only [arCtxGateMem]; exact sep_cast hmQ' (by ac_rfl))))
                  (fun Jb hJb => by
                    have hmL_s : Unit → _ := fun _ => hmL; clear hmL
                    sym =>
                      fsteps_nogrp
                      · ftactic =>
                          have hmL := hmL_s (); clear hmL_s
                          have hexp : expl ≠ 0#32 := gate_expl_ne_zero (by assumption)
                          have hmL' : (arCtxMem cx sL ⋆ bytes sL.art artBytes ⋆ Frest) mL := by
                            rw [show sL.art = s.art by rw [hsL_eq]]; exact hmL
                          refine gate_nw_step (F := Frest) (cx := cx) hNW rfl
                            (by rw [show sL.art = s.art by rw [hsL_eq]]; exact hart64)
                            (by rw [show sL.nw = s.nw by rw [hsL_eq]]; exact hnw4) hmL' ?_ ?_
                          · intro _ mB1 hmB1
                            apply gate_wp_jnz_false rfl
                            rw [show sL.art = s.art by rw [hsL_eq]] at hmB1
                            exact hFailPre sL mB1 (by rw [hsL_eq]; exact hrsn)
                              (by rw [hsL_eq]; exact hrspt) hposL (by rw [hsL_eq]; rfl) hmB1
                          · intro b sB1 mB1 _ hposB1 _ hsB1_eq hmB1
                            apply gate_wp_jnz_true rfl
                            have hposB1' : s.pos.toNat ≤ s.nw.toNat → sB1.pos.toNat ≤ s.nw.toNat :=
                              fun _ => by
                                rw [show sL.nw = s.nw by rw [hsL_eq]] at hposB1; exact hposB1
                            rw [show sL.art = s.art by rw [hsL_eq]] at hmB1
                            have hmB1_s : Unit → _ := fun _ => hmB1
                            clear hmL hmL'
                            sym =>
                              fsteps_nogrp
                              · ftactic =>
                                  exact hFailPre sB1 mB1 (by rw [hsB1_eq, hsL_eq]; exact hrsn)
                                    (by rw [hsB1_eq, hsL_eq]; exact hrspt) hposB1'
                                    (by rw [hsB1_eq, hsL_eq]; rfl) (hmB1_s ())
                              · ftactic =>
                                  exact ⟨sB1, hposB1', by rw [hsB1_eq, hsL_eq],
                                    fun he => absurd he hexp, hmB1_s ()⟩
                      · ftactic =>
                          have hmL := hmL_s (); clear hmL_s
                          have he0 : expl = 0#32 := gate_expl_eq_zero (by assumption)
                          have hj_nin : j.toNat < nin.toNat := by rw [← hnl_e0 he0]; exact hj_lt
                          have hsL_ok : ArCtxLengthsOk sL := by ar_ctx_lengths
                          have hn2 : nin.toNat ≤ 3 := by rcases hnin with rfl | rfl <;> decide
                          have hnin_lt_in : j.toNat < sL.g_innet.length :=
                            hsL_ok.g_innet ▸ Nat.lt_of_lt_of_le hj_nin hn2
                          have hbind_len := hBind.bind_len
                          have hbi_nl' :
                              (sL.g_innet[j.toNat]'hnin_lt_in).toNat < bindArr.length := by
                            rw [← d_getD_eq_getElem _ 0#32 hnin_lt_in,
                              show sL.g_innet = sI.g_innet by rw [hsL_eq]]
                            exact Nat.lt_of_lt_of_le (hins j.toNat hj_nin) hbind_len
                          have hmLu : (arCtxMem cx sL ⋆ (array (t := i32) sL.bind bindArr ⋆
                              array (t := i32) sL.rule_n ruleN ⋆ gateFnbMem s artBytes aig olit
                                bindArr ruleOff ruleN partnerArr flippedArr inNetArr outRefArr
                                stkN stkP memoN memoV dense gsy gcl gch rsM rsL rsH rsPool R))
                              mL := by
                            have hmLp := hmL; rw [← hFrest, gate_fnb_pack] at hmLp
                            rw [show s.bind = sL.bind by rw [hsL_eq],
                              show s.rule_n = sL.rule_n by rw [hsL_eq]] at hmLp
                            exact sep_cast hmLp (by ac_rfl)
                          generalize hFnbL : gateFnbMem s artBytes aig olit bindArr ruleOff ruleN
                            partnerArr flippedArr inNetArr outRefArr stkN stkP memoN memoV dense gsy
                            gcl gch rsM rsL rsH rsPool R = FnbL at hmLu
                          have ⟨_, hmLu_g⟩ := arCtxMem_iff_gate.mp hmLu
                          dsimp only [arCtxGateMem] at hmLu_g
                          have hblk0_l : sL.blk0.length = 26 := rfl
                          have hblk0_bind :
                              sL.blk0[11]'(hblk0_l ▸ (by decide : 11 < 26)) = sL.bind := rfl
                          have hmL_s : Unit → _ := fun _ => hmL
                          clear hmLu hmL hFnbL
                          sym => fsteps; ftactic =>
                            have hmL := hmL_s (); clear hmL_s hmLu_g
                            refine ⟨sL, hposL, hsL_eq, ?_, hmL⟩
                            intro _
                            rw [← d_getD_eq_getElem bindArr 0#32 hbi_nl',
                              ← d_getD_eq_getElem sL.g_innet 0#32 hnin_lt_in,
                              show sL.g_innet = sI.g_innet by rw [hsL_eq]])
          · intro hj_nlt
            have hj_eq := gate_lt_eq_of_nlt hj_le hj_nlt
            rw [hj_eq] at hbs0 hLnode
            have hbs0' : expl = 0#32 → ∀ q < nin.toNat, bs.getD q 0#32 =
                bindArr.getD (sI.g_innet.getD q 0#32).toNat 0#32 := fun he q hq =>
              hbs0 he q (by rw [hnl_e0 he]; exact hq)
            refine FC.Ext.wp_congr_expr (rfl : _ = gateTailExpr cx ok_l kraw nout nin nl all) ?_
            exact hTail sL ok_l bs all mL hall hposL hsL_eq hbs0' hLnode hmL)
        (fun Jl hJl => by
          have hmN_s : Unit → _ := fun _ => hmN; clear hmN; sym => fsteps; ftactic =>
            have hmN := hmN_s (); clear hmN_s
            exact hJl nl.toNat (ok_nl, 0#32, ()) mNl
              ⟨Nat.zero_le _, Nat.sub_zero _, sN, List.replicate 6 0#32, by decide, hposN,
               by rw [hsN_eq], fun _ _ hq => absurd hq (Nat.not_lt_zero _),
               fun _ hq => absurd hq (Nat.not_lt_zero _), hmN⟩))
    (fun Ja hJa => by
      have hmN_s : Unit → _ := fun _ => hmN; clear hmN
      sym =>
        fsteps_nogrp
        · ftactic =>
            clear hmN_s
            refine ⟨rfl, fun t ht => ?_⟩
            have hnl6' : nl.toNat = 6 := by c0_omega
            have ht64 : t < 64 := by rw [hnl6'] at ht; omega
            have hval : (~~~(0 : BitVec 64)).toNat = 2 ^ 64 - 1 := by decide
            rw [hval, Nat.testBit_two_pow_sub_one]; exact decide_eq_true ht64
        · ftactic =>
            clear hmN_s
            have hne6 : nl ≠ 6#32 := fun h => by subst h; c0_omega
            refine ⟨rfl, fun t ht => ?_⟩
            have hlt6 : nl.toNat ≠ 6 := fun h => hne6 (BitVec.eq_of_toNat_eq h)
            have hnlc : nl.toNat = 1 ∨ nl.toNat = 2 ∨ nl.toNat = 3 ∨
              nl.toNat = 4 ∨ nl.toNat = 5 := by omega
            have hsz : ∀ (m : Nat) (x : BitVec 64),
                x.toNat = 2 ^ m - 1 → t < m → x.toNat.testBit t = true := fun m x hx htm => by
              rw [hx, Nat.testBit_two_pow_sub_one]; exact decide_eq_true htm
            rcases hnlc with h | h | h | h | h
            · rw [BitVec.eq_of_toNat_eq (y := 1#32) h] at ht ⊢; exact hsz 2 _ (by decide) ht
            · rw [BitVec.eq_of_toNat_eq (y := 2#32) h] at ht ⊢; exact hsz 4 _ (by decide) ht
            · rw [BitVec.eq_of_toNat_eq (y := 3#32) h] at ht ⊢; exact hsz 8 _ (by decide) ht
            · rw [BitVec.eq_of_toNat_eq (y := 4#32) h] at ht ⊢; exact hsz 16 _ (by decide) ht
            · rw [BitVec.eq_of_toNat_eq (y := 5#32) h] at ht ⊢; exact hsz 32 _ (by decide) ht)

/-- Leaf-count (`nl`) & truth-table phase WP wrapper for `ar_do_gate`. -/
public theorem ar_do_gate_nl_wp {Γ : LeanQbe.T.Env}
    {cx : BitVec 64} {kraw nout nin : BitVec 32} {s sO sI : ArCtxState} {g : Aig}
    {artBytes : List UInt8}
    {aig : List (BitVec 64)} {olit bindArr ruleOff ruleN partnerArr : List (BitVec 32)}
    {flippedArr : List (BitVec 8)} {inNetArr outRefArr stkN stkP memoN : List (BitVec 32)}
    {memoV dense : List (BitVec 64)} {gsy rsM rsPool : List (BitVec 32)}
    {gcl gch rsL rsH : List (BitVec 64)} {R : Mem 64 → Prop} {mI : Mem 64}
    {Q : Post [.bool]} {X : XPost}
    (hcm : GateCommon Γ s g artBytes aig olit bindArr ruleOff ruleN partnerArr flippedArr
      inNetArr outRefArr stkN stkP memoN memoV dense gsy gcl gch rsM rsL rsH rsPool)
    (hkraw : (kraw &&& 255#32) = 6#32 → nout = 2#32)
    (hnout : nout = 1#32 ∨ nout = 2#32) (hnin : nin = 2#32 ∨ nin = 3#32)
    (houts : ∀ q < nout.toNat, (sO.g_outs.getD q 0#32).toNat < s.n_nets.toNat)
    (hneU : nout.toNat = 2 → sO.g_outs.getD 0 0#32 ≠ sO.g_outs.getD 1 0#32)
    (hins : ∀ q < nin.toNat, (sI.g_innet.getD q 0#32).toNat < s.n_nets.toNat)
    (hVsIn : ∀ q < nin.toNat, (sI.g_vs.getD q 0#32).toNat / 2 < s.n_nets.toNat)
    (hposI : s.pos.toNat ≤ s.nw.toNat → sI.pos.toNat ≤ s.nw.toNat)
    (hsI_eq : sI = { s with
      pos := sI.pos, g_outs := sO.g_outs, g_innet := sI.g_innet,
      g_inneg := sI.g_inneg, g_vs := sI.g_vs })
    (hmI : (arCtxMem cx sI ⋆ bytes s.art artBytes ⋆ gateBodyMem s aig olit bindArr ruleOff
      ruleN partnerArr flippedArr inNetArr outRefArr stkN stkP memoN memoV dense gsy gcl gch
      rsM rsL rsH rsPool R) mI)
    (hFailPre : GateFailPre cx s artBytes aig olit bindArr ruleOff ruleN partnerArr
      flippedArr inNetArr outRefArr stkN stkP memoN memoV dense gsy gcl gch rsM rsL rsH rsPool R Q)
    (hFail : GateFailScratch cx s artBytes aig olit bindArr ruleOff ruleN partnerArr
      flippedArr inNetArr outRefArr stkN stkP memoN memoV dense gsy gcl gch rsM rsL rsH rsPool R Q)
    (hQ : GatePostQ cx s g artBytes aig olit bindArr ruleOff ruleN partnerArr flippedArr
      inNetArr outRefArr stkN stkP memoN memoV dense gsy gcl gch rsM rsL rsH rsPool R Q) :
    wp Γ Q X (gateNlExpr cx kraw nout nin) mI := by
  have hNW := hcm.nw; have hart64 := hcm.art64; have hnw4 := hcm.nw4
  have hrsn := hcm.rsn; have hrspt := hcm.rspt
  let expl := (kraw >>> 8#32) &&& 1#32
  let Frest := gateBodyMem s aig olit bindArr ruleOff ruleN partnerArr flippedArr
    inNetArr outRefArr stkN stkP memoN memoV dense gsy gcl gch rsM rsL rsH rsPool R
  refine wp_join_group (ts := [.bool, i32]) (fun ⟨_, nl, _⟩ mNl =>
    1 ≤ nl.toNat ∧ nl.toNat ≤ 6 ∧ (expl = 0#32 → nl = nin) ∧
    ∃ sN, (s.pos.toNat ≤ s.nw.toNat → sN.pos.toNat ≤ s.nw.toNat) ∧
      sN = { s with
        pos := sN.pos, g_outs := sO.g_outs, g_innet := sI.g_innet,
        g_inneg := sI.g_inneg, g_vs := sI.g_vs } ∧
      (arCtxMem cx sN ⋆ bytes s.art artBytes ⋆ Frest) mNl) ?_ ?_
  · rintro _ ⟨ok_nl, nl, _⟩ mNl ⟨hnl1, hnl6, hnl_e0, sN, hposN, hsN_eq, hmN⟩
    refine FC.Ext.wp_congr_expr (rfl : _ = gateLmaskExpr cx ok_nl kraw nout nin nl) ?_
    exact ar_do_gate_lmask_wp hcm hnin hnl1 hnl6 hnl_e0 hins hposN hsN_eq hmN hFailPre
      (fun sL ok_l bs all mL hall hposL hsL_eq hbs0 hLnode hmL =>
        ar_do_gate_tail_wp hcm hkraw hnout hnin hnl1 hnl6 hnl_e0 hall houts hneU hins hVsIn
          hposL hsL_eq hbs0 hLnode hmL hFail hQ)
  · intro Jnl hJnl
    have hmI_s : Unit → _ := fun _ => hmI; clear hmI
    sym =>
      fsteps_nogrp
      · ftactic =>
          have hmI := hmI_s (); clear hmI_s
          have hexp : expl ≠ 0#32 := gate_expl_ne_zero (by assumption)
          have hmI' : (arCtxMem cx sI ⋆ bytes sI.art artBytes ⋆ Frest) mI := by
            rw [show sI.art = s.art by rw [hsI_eq]]; exact hmI
          refine gate_nw_step (F := Frest) (cx := cx) hNW rfl
            (by rw [show sI.art = s.art by rw [hsI_eq]]; exact hart64)
            (by rw [show sI.nw = s.nw by rw [hsI_eq]]; exact hnw4) hmI' ?_ ?_
          · intro _ mN1 hmN1
            apply gate_wp_jnz_false rfl
            rw [show sI.art = s.art by rw [hsI_eq]] at hmN1
            exact hFailPre sI mN1 (by rw [hsI_eq]; exact hrsn)
              (by rw [hsI_eq]; exact hrspt) hposI (by rw [hsI_eq]; rfl) hmN1
          · intro nl sN1 mN1 _ hposN1 _ hsN1_eq hmN1
            apply gate_wp_jnz_true rfl
            have hposN1' : s.pos.toNat ≤ s.nw.toNat → sN1.pos.toNat ≤ s.nw.toNat := fun _ => by
              rw [show sI.nw = s.nw by rw [hsI_eq]] at hposN1; exact hposN1
            rw [show sI.art = s.art by rw [hsI_eq]] at hmN1
            have hmN1_s : Unit → _ := fun _ => hmN1; clear hmI hmI' hmN1
            sym =>
              fsteps_nogrp
              · ftactic =>
                  have hmN1 := hmN1_s (); clear hmN1_s
                  exact hFailPre sN1 mN1 (by rw [hsN1_eq, hsI_eq]; exact hrsn)
                    (by rw [hsN1_eq, hsI_eq]; exact hrspt) hposN1'
                    (by rw [hsN1_eq, hsI_eq]; rfl) hmN1
              · ftactic =>
                  have hmN1 := hmN1_s (); clear hmN1_s
                  exact hFailPre sN1 mN1 (by rw [hsN1_eq, hsI_eq]; exact hrsn)
                    (by rw [hsN1_eq, hsI_eq]; exact hrspt) hposN1'
                    (by rw [hsN1_eq, hsI_eq]; rfl) hmN1
              · ftactic =>
                  have hmN1 := hmN1_s (); clear hmN1_s
                  have hnl1' : 1 ≤ nl.toNat := by c0_omega
                  have hnl6' : nl.toNat ≤ 6 := by c0_omega
                  exact ⟨hnl1', hnl6', fun he => absurd he hexp,
                    sN1, hposN1', by rw [hsN1_eq, hsI_eq], hmN1⟩
      · ftactic =>
          have hmI := hmI_s (); clear hmI_s
          have hnin1 : 1 ≤ nin.toNat := by rcases hnin with rfl | rfl <;> decide
          have hnin6 : nin.toNat ≤ 6 := by rcases hnin with rfl | rfl <;> decide
          exact ⟨hnin1, hnin6, fun _ => rfl, sI, hposI, hsI_eq, hmI⟩

/-- Input-net reading phase WP proof for `ar_do_gate`. -/
public theorem ar_do_gate_in_wp {Γ : LeanQbe.T.Env}
    {cx : BitVec 64} {kraw nout nin : BitVec 32} {s sO : ArCtxState} {g : Aig}
    {artBytes : List UInt8}
    {aig : List (BitVec 64)} {olit bindArr ruleOff ruleN partnerArr : List (BitVec 32)}
    {flippedArr : List (BitVec 8)} {inNetArr outRefArr stkN stkP memoN : List (BitVec 32)}
    {memoV dense : List (BitVec 64)} {gsy rsM rsPool : List (BitVec 32)}
    {gcl gch rsL rsH : List (BitVec 64)} {R : Mem 64 → Prop} {mO : Mem 64}
    {Q : Post [.bool]} {X : XPost}
    (hcm : GateCommon Γ s g artBytes aig olit bindArr ruleOff ruleN partnerArr flippedArr
      inNetArr outRefArr stkN stkP memoN memoV dense gsy gcl gch rsM rsL rsH rsPool)
    (hnin : nin = 2#32 ∨ nin = 3#32)
    (hposO : s.pos.toNat ≤ s.nw.toNat → sO.pos.toNat ≤ s.nw.toNat)
    (hsO_eq : sO = { s with pos := sO.pos, g_outs := sO.g_outs })
    (hmO : (arCtxMem cx sO ⋆ bytes s.art artBytes ⋆ gateBodyMem s aig olit bindArr ruleOff
      ruleN partnerArr flippedArr inNetArr outRefArr stkN stkP memoN memoV dense gsy gcl gch
      rsM rsL rsH rsPool R) mO)
    (hFailPre : GateFailPre cx s artBytes aig olit bindArr ruleOff ruleN partnerArr flippedArr
      inNetArr outRefArr stkN stkP memoN memoV dense gsy gcl gch rsM rsL rsH rsPool R Q)
    (hNl : ∀ sI mI,
      (∀ q < nin.toNat, (sI.g_innet.getD q 0#32).toNat < s.n_nets.toNat) →
      (∀ q < nin.toNat, (sI.g_vs.getD q 0#32).toNat / 2 < s.n_nets.toNat) →
      (s.pos.toNat ≤ s.nw.toNat → sI.pos.toNat ≤ s.nw.toNat) →
      sI = { s with
        pos := sI.pos, g_outs := sO.g_outs, g_innet := sI.g_innet,
        g_inneg := sI.g_inneg, g_vs := sI.g_vs } →
      (arCtxMem cx sI ⋆ bytes s.art artBytes ⋆ gateBodyMem s aig olit bindArr ruleOff
        ruleN partnerArr flippedArr inNetArr outRefArr stkN stkP memoN memoV dense gsy gcl gch
        rsM rsL rsH rsPool R) mI →
      wp Γ Q X (gateNlExpr cx kraw nout nin) mI) :
    wp Γ Q X (gateInExpr cx kraw nout nin) mO := by
  have hNW := hcm.nw; have hart64 := hcm.art64; have hnw4 := hcm.nw4
  have hbind_len : s.n_nets.toNat ≤ bindArr.length := hcm.bind.bind_len
  have hrsn := hcm.rsn; have hrspt := hcm.rspt
  have hn2 : nin.toNat ≤ 3 := by rcases hnin with rfl | rfl <;> decide
  let Frest := gateBodyMem s aig olit bindArr ruleOff ruleN partnerArr flippedArr
    inNetArr outRefArr stkN stkP memoN memoV dense gsy gcl gch rsM rsL rsH rsPool R
  let Fnb := gateFnbMem s artBytes aig olit bindArr ruleOff ruleN partnerArr flippedArr
    inNetArr outRefArr stkN stkP memoN memoV dense gsy gcl gch rsM rsL rsH rsPool R
  refine wp_loop_group (ts := [.bool, i32]) (fun kj ⟨okI, j, _⟩ mI =>
    okI = true ∧ j.toNat ≤ nin.toNat ∧ kj = nin.toNat - j.toNat ∧ ∃ sI,
      (s.pos.toNat ≤ s.nw.toNat → sI.pos.toNat ≤ s.nw.toNat) ∧
      sI = { s with
        pos := sI.pos, g_outs := sO.g_outs, g_innet := sI.g_innet,
        g_inneg := sI.g_inneg, g_vs := sI.g_vs } ∧
      (∀ q < j.toNat, (sI.g_innet.getD q 0#32).toNat < s.n_nets.toNat) ∧
      (∀ q < j.toNat, (sI.g_vs.getD q 0#32).toNat / 2 < s.n_nets.toNat) ∧
      (arCtxMem cx sI ⋆ bytes s.art artBytes ⋆ Frest) mI)
    (fun J2 kj ⟨okI, j, _⟩ mI hrec2 ⟨hokI, hj_le, hk_2, sI, hposI, hsI_eq, hInsI, hVsI, hmI⟩ => by
      dsimp (config := { failIfUnchanged := false }) only at hj_le hposI hInsI hmI ⊢
      apply gate_wp_ult_branch (va := j) (vb := nin) rfl rfl
      · intro hj_lt
        clear hNl
        have hmI' : (arCtxMem cx sI ⋆ bytes sI.art artBytes ⋆ Frest) mI := by
          rw [show sI.art = s.art by rw [hsI_eq]]; exact hmI
        refine gate_nw_step (F := Frest) (cx := cx) hNW rfl
          (by rw [show sI.art = s.art by rw [hsI_eq]]; exact hart64)
          (by rw [show sI.nw = s.nw by rw [hsI_eq]]; exact hnw4) hmI' ?_ ?_
        · intro _ mI1 hmI1
          apply gate_wp_jnz_false rfl
          rw [show sI.art = s.art by rw [hsI_eq]] at hmI1
          exact hFailPre sI mI1 (by rw [hsI_eq]; exact hrsn)
            (by rw [hsI_eq]; exact hrspt) hposI (by rw [hsI_eq]; rfl) hmI1
        · intro wd sI1 mI1 _ hposI1 hwd hsI1_eq hmI1
          apply gate_wp_jnz_true rfl
          have hposI1' : s.pos.toNat ≤ s.nw.toNat → sI1.pos.toNat ≤ s.nw.toNat := fun _ => by
            rw [show sI.nw = s.nw by rw [hsI_eq]] at hposI1; exact hposI1
          have hsI1_ok : ArCtxLengthsOk sI1 := by ar_ctx_lengths
          have hj_lt_in : j.toNat < sI1.g_innet.length :=
            hsI1_ok.g_innet ▸ Nat.lt_of_lt_of_le hj_lt hn2
          have hj_lt_neg : j.toNat < sI1.g_inneg.length :=
            hsI1_ok.g_inneg ▸ Nat.lt_of_lt_of_le hj_lt hn2
          rw [show sI.art = s.art by rw [hsI_eq]] at hmI1
          have hmI1u : (arCtxMem cx sI1 ⋆ (array (t := i32) sI1.bind bindArr ⋆
              array (t := i32) sI1.rule_n ruleN ⋆ Fnb)) mI1 := by
            dsimp only [Frest, Fnb] at hmI1 ⊢; rw [gate_fnb_pack] at hmI1
            rw [show sI1.bind = s.bind by rw [hsI1_eq, hsI_eq],
              show sI1.rule_n = s.rule_n by rw [hsI1_eq, hsI_eq]]
            exact sep_cast hmI1 (by ac_rfl)
          have hPackI : ∀ (sX : ArCtxState) mF,
              (arCtxMem cx sX ⋆ (array (t := i32) sI1.bind bindArr ⋆
                array (t := i32) sI1.rule_n ruleN ⋆ Fnb)) mF →
              (arCtxMem cx sX ⋆ bytes s.art artBytes ⋆ Frest) mF := by
            intro sX mF hmF
            have hmF' : (arCtxMem cx sX ⋆ array (t := i32) s.bind bindArr ⋆
                array (t := i32) s.rule_n ruleN ⋆ Fnb) mF := by
              rw [show sI1.bind = s.bind by rw [hsI1_eq, hsI_eq],
                show sI1.rule_n = s.rule_n by rw [hsI1_eq, hsI_eq]] at hmF
              exact sep_cast hmF (by ac_rfl)
            dsimp only [Frest, Fnb]; rw [← gate_fnb_pack] at hmF'; exact hmF'
          have hFailI2 : ∀ mF,
              (arCtxMem cx { sI1 with
                g_innet := sI1.g_innet.set j.toNat (wd >>> 1#32),
                g_inneg := sI1.g_inneg.set j.toNat (wd &&& 1#32) } ⋆
                (array (t := i32) sI1.bind bindArr ⋆
                  array (t := i32) sI1.rule_n ruleN ⋆ Fnb)) mF →
              Q (false, ⟨⟩) mF := fun mF hmF =>
            hFailPre
              { sI1 with
                g_innet := sI1.g_innet.set j.toNat (wd >>> 1#32),
                g_inneg := sI1.g_inneg.set j.toNat (wd &&& 1#32) }
              mF (by rw [hsI1_eq, hsI_eq]; exact hrsn)
              (by rw [hsI1_eq, hsI_eq]; exact hrspt) hposI1'
              (by rw [hsI1_eq, hsI_eq]; rfl) (hPackI _ mF hmF)
          have hsI1_nn : sI1.n_nets = s.n_nets := by rw [hsI1_eq, hsI_eq]
          dsimp only [Fnb] at hmI1u hPackI hFailI2
          generalize hFnbI : gateFnbMem s artBytes aig olit bindArr ruleOff ruleN partnerArr
            flippedArr inNetArr outRefArr stkN stkP memoN memoV dense gsy gcl gch rsM rsL rsH
            rsPool R = FnbI at hmI1u hPackI hFailI2
          have ⟨_, hmI1_g⟩ := arCtxMem_iff_gate.mp hmI1u
          dsimp only [arCtxGateMem] at hmI1_g
          have hblk0_l : sI1.blk0.length = 26 := rfl
          have hblk0_bind : sI1.blk0[11]'(hblk0_l ▸ (by decide : 11 < 26)) = sI1.bind := rfl
          have hu32_l : sI1.u32Blk.length = 21 := rfl
          have hu32_nn : sI1.u32Blk[7]'(hu32_l ▸ (by decide : 7 < 21)) = sI1.n_nets := rfl
          have h_hideI : Unit → (_ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _) :=
            fun _ => ⟨hsO_eq, hsI_eq, hsI1_eq, hwd, hPackI, hFailI2, hrec2⟩
          have hsI2_ok := arCtxLengthsOk_set_g_in hsI1_ok j.toNat (wd >>> 1#32) (wd &&& 1#32) rfl
          have hFailI2_raw : ∀ mF,
              (array64 cx sI1.blk0 ⋆ array (t := i32) (cx + 616#64) sI1.u32Blk ⋆
                (array64 (cx + 208#64) sI1.g_lmask ⋆ array64 (cx + 256#64) sI1.g_tin ⋆
                 array64 (cx + 280#64) sI1.g_tto ⋆ array (t := i32) (cx + 700#64) sI1.g_outs ⋆
                 array (t := i32) (cx + 708#64) (sI1.g_innet.set j.toNat (wd >>> 1#32)) ⋆
                 array (t := i32) (cx + 720#64) (sI1.g_inneg.set j.toNat (wd &&& 1#32)) ⋆
                 array (t := i32) (cx + 732#64) sI1.g_lnode ⋆
                 array (t := i32) (cx + 756#64) sI1.g_vs) ⋆
                arCtxNonGateEval cx sI1 ⋆
                (array (t := i32) sI1.bind bindArr ⋆ array (t := i32) sI1.rule_n ruleN ⋆ FnbI)) mF →
              Q (false, ⟨⟩) mF := fun mF hmF =>
            hFailI2 mF (arCtxMem_iff_gate_upd sI1 hsI2_ok
              (by dsimp only [arCtxGateMem]; exact sep_cast hmF (by ac_rfl)))
          clear hmO hmI hmI' hmI1 hmI1u hFnbI Fnb hFailPre
            hsO_eq hsI_eq hsI1_eq hwd hPackI hFailI2 hrec2 hsI2_ok
          sym =>
            fsteps_nogrp
            · ftactic =>
                rename_i pk_h2 _ _ _ _ pk_h1 _ hmF
                rw [pk_h1, pk_h2, gate_shr1_eq] at hmF
                exact sep_cast hmF (by ac_rfl)
            · ftactic =>
                rename_i pk_h2 _ _ _ _ pk_h1 _ hmF _
                rw [pk_h1, pk_h2, gate_shr1_eq] at hmF
                exact sep_cast hmF (by ac_rfl)
            · ftactic =>
                clear hFailI2_raw
                rename_i pk_h2 _ _ _ _ pk_h1 _ _ _
                have hin_lt : (wd >>> 1#32).toNat < s.n_nets.toNat := by
                  have h1 : ¬ (sI1.u32Blk[7]'(hu32_l ▸ (by decide : 7 < 21))).toNat ≤
                      (wd >>> (1 : Nat)).toNat := by c0_omega
                  rw [hu32_nn, hsI1_nn] at h1; exact Nat.lt_of_not_le h1
                have hj_lt_vs : j.toNat < sI1.g_vs.length :=
                  hsI1_ok.g_vs ▸ Nat.lt_of_lt_of_le hj_lt (Nat.le_trans hn2 (by decide : 3 ≤ 4))
                have hj_lt_vs64 : (BitVec.setWidth 64 j).toNat < sI1.g_vs.length := by
                  rw [bv64_sw_toNat]; exact hj_lt_vs
              fsteps_nogrp
              ftactic =>
                rename_i pk_h _ hmF3
                rw [pk_h, pk_h1, pk_h2, gate_shr1_eq] at hmF3
                have ⟨_, hsI_eq, hsI1_eq, hwd, hPackI, _, hrec2⟩ := h_hideI (); clear h_hideI
                let sI3 := { sI1 with
                  g_innet := sI1.g_innet.set j.toNat (wd >>> 1#32),
                  g_inneg := sI1.g_inneg.set j.toNat (wd &&& 1#32),
                  g_vs := sI1.g_vs.set j.toNat (2#32 * (wd >>> 1#32)) }
                have hsI3_ok : ArCtxLengthsOk sI3 :=
                  arCtxLengthsOk_set_g_in hsI1_ok j.toNat (wd >>> 1#32) (wd &&& 1#32)
                    List.length_set
                have hjp1 := gate_bv32_add1_lt6
                  (Nat.lt_trans (Nat.lt_of_lt_of_le hj_lt hn2) (by decide : 3 < 6))
                refine hrec2 (nin.toNat - (j + 1).toNat) (true, j + 1, ()) _
                  (gate_rem_lt (by assumption) hj_lt hjp1)
                  ⟨rfl, gate_j_le_of_lt hj_lt hjp1, rfl, sI3,
                   by dsimp only [sI3]; exact hposI1',
                   by dsimp only [sI3]; rw [hsI1_eq, hsI_eq], fun q hq => ?_,
                   fun q hq => ?_,
                   hPackI sI3 _ (arCtxMem_iff_gate_upd sI1 hsI3_ok
                     (by dsimp only [arCtxGateMem, sI3]
                         exact sep_cast hmF3 (by simp only [Std.ExtHashMap.sep_assoc])))⟩
                · dsimp only [sI3]; rw [hjp1] at hq
                  rcases Nat.eq_or_lt_of_le (Nat.lt_succ_iff.mp hq) with rfl | hqlt
                  · rw [d_getD_set_eq _ 0#32 _ hj_lt_in]; exact hin_lt
                  · rw [getD_set_ne _ 0#32 _ (Nat.ne_of_lt hqlt), hsI1_eq]
                    exact hInsI q hqlt
                · dsimp only [sI3]; rw [hjp1] at hq
                  rcases Nat.eq_or_lt_of_le (Nat.lt_succ_iff.mp hq) with rfl | hqlt
                  · rw [d_getD_set_eq _ 0#32 _ hj_lt_vs, BitVec.toNat_mul,
                      show (2#32 : BitVec 32).toNat = 2 from rfl]
                    have hnn30 := hcm.nn30
                    rw [Nat.mod_eq_of_lt (by wnf_omega)]; wnf_omega
                  · rw [getD_set_ne _ 0#32 _ (Nat.ne_of_lt hqlt), hsI1_eq]
                    exact hVsI q hqlt
      · intro hj_nlt
        have hj_eq := gate_lt_eq_of_nlt hj_le hj_nlt
        rw [hj_eq] at hInsI hVsI; subst hokI
        refine FC.Ext.wp_congr_expr (rfl : _ = gateNlExpr cx kraw nout nin) ?_
        exact hNl sI mI hInsI hVsI hposI hsI_eq hmI)
    (fun J2 hJ2 => by
      have hmO_s : Unit → _ := fun _ => hmO; clear hmO; sym => fsteps; ftactic =>
        have hmO := hmO_s (); clear hmO_s
        exact hJ2 nin.toNat (true, 0#32, ()) mO
          ⟨rfl, Nat.zero_le _, Nat.sub_zero _, sO, hposO, by rw [hsO_eq],
           fun _ h => absurd h (Nat.not_lt_zero _),
           fun _ h => absurd h (Nat.not_lt_zero _), hmO⟩)

end LeanQbe.T.Examples.Arisca.Proofs.Driver
