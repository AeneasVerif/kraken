/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Arisca.Spec.Module.arisca_full_solve_and_check_bytes
public import LeanQbe.T.Examples.Arisca.Spec.Module.arisca_full_solve_and_check_aig
public import LeanQbe.T.Examples.Arisca.Spec.Parse.ar_parse_aig
public import LeanQbe.T.Examples.Arisca.WasmFull.Module
import LeanQbe.T.Examples.Arisca.Proofs.Module.Basic
import LeanQbe.T.Examples.Arisca.Proofs.Parse.Basic
import LeanQbe.T.Examples.Arisca.Proofs.Lib.ProofPrelude
import LeanQbe.T.Logic.BitVec
import LeanQbe.T.Logic.Bytes
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.Arith
import Kraken.Separation
meta import Lean.Elab.Tactic

/-!
# WP Soundness Proof for `arisca_full_solve_and_check_bytes`
(`Arisca.Proofs.Module.arisca_full_solve_and_check_bytes`)

Proves `arisca_full_solve_and_check_bytes_wp` (`<= std3`, `0` `sorry`, strictly arch-neutral),
covering the 5-argument `ArBytesDesc` wrapper across `spec ∈ {0, 1, 2}`:
1. Validates `bytesDescPtr`, `vmCtx`, `workPtr`, `workLen`, `aig`, `aigLen`, and `spec`.
2. Zero-initializes the `ArCtx` at aligned `workBase`, calls `ar_parse_aig`, and bounds-checks the
   aligned `ArAigDesc` scratch slot in `workBase`.
3. Initializes the `ArAigDesc` fields and delegates to `arisca_full_solve_and_check_aig` on the
   remaining tail of `workBase`.

Zero `Proof.*` imports, zero `WasmFull.Proof*` imports, zero hub imports, zero `public section`,
`framecalc.check = true`.
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.foldPk true
set_option framecalc.canonAddr true

namespace LeanQbe.T.Examples.Arisca.Proofs.Module

open Std Std.ExtHashMap
open LeanQbe.T LeanQbe.T.ProofUtil LeanQbe.T.Wasm
open LeanQbe.T.Examples.Arisca.Proofs.Lib
open scoped LeanQbe.T.FC LeanQbe.T.FC.Wnf LeanQbe.T.FC.Ext
open scoped LeanQbe.T.C0Grind LeanQbe.T.Examples.Arisca.Proofs.Lib
open scoped LeanQbe.T.Examples.Arisca.Proofs.Module
open LeanQbe.T.Examples.Arisca LeanQbe.T.Examples.Arisca.Spec
open LeanQbe.T.Examples.Arisca.Spec.Parse
open LeanQbe.T.Examples.Arisca.Spec.Module
open LeanQbe.T.Examples.Arisca.WasmFull
open LeanQbe.T.Examples.Arisca.Proofs.Parse

meta section
private def isHeavyModOmega (ty : Lean.Expr) : Bool :=
  let t := ty.consumeMData
  (t.isForall && t.bindingBody!.hasLooseBVars) ||
  Option.isSome (t.find? fun e =>
    match e with
    | .const nm _ =>
      nm == ``Mem || nm == ``arCtxMem || nm == ``ArCtxState ||
      nm == ``ArCtxLengthsOk || nm == ``arBytesDescMem || nm == ``arAigDescMem ||
      nm == ``WasmMemInv || nm == ``AigRep || nm == ``AigArraysRep ||
      nm == ``array || nm == ``array64 || nm == ``bytes || nm == ``region ||
      nm == ``LeanQbe.T.wp || nm == ``LeanQbe.T.Func.wp
    | _ => false)
end

local elab "fast_omega" : tactic => open Lean Meta Elab Tactic in withMainContext do
  let mut g1 ← getMainGoal
  let ty ← instantiateMVars (← g1.getType)
  let lctx ← getLCtx
  for d in lctx.decls.toList.reverse do
    if let some d := d then
      if !d.isImplementationDetail then
        if (d.isLet && !ty.containsFVar d.fvarId) ||
            ((← isProp d.type) && isHeavyModOmega d.type) then
          if let some g2 ← observing? (g1.clear d.fvarId) then
            g1 := g2
  Lean.Elab.Tactic.replaceMainGoal [g1]
  evalTactic (← `(tactic| omega))

local elab "fast_bv_omega" : tactic => open Lean Meta Elab Tactic in withMainContext do
  let mut g1 ← getMainGoal
  let ty ← instantiateMVars (← g1.getType)
  let lctx ← getLCtx
  for d in lctx.decls.toList.reverse do
    if let some d := d then
      if !d.isImplementationDetail then
        if (d.isLet && !ty.containsFVar d.fvarId) ||
            ((← isProp d.type) && isHeavyModOmega d.type) then
          if let some g2 ← observing? (g1.clear d.fvarId) then
            g1 := g2
  Lean.Elab.Tactic.replaceMainGoal [g1]
  evalTactic (← `(tactic| bv_omega))

private theorem bv64_sub_max_fit {p cap : BitVec 64} {len : Nat} (hlen : cap.toNat = len)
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
  have hpad := bv64_pad8_eq workPtr
  have hlt : (8 - workPtr.toNat % 8) % 8 < 8 := Nat.mod_lt _ (by decide)
  have h776 : BitVec.toNat (776 : BitVec 64) = 776 := by
    rw [BitVec.ofNat_eq_ofNat, BitVec.toNat_ofNat]
  rw [hpad, h776, Nat.mod_eq_of_lt (by omega)] at h
  omega

private theorem wp_ugt64_ret {Γ : T.Env} {Q : Post [i64]}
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

private theorem wp_ult64_ret {Γ : T.Env} {Q : Post [i64]}
    {X : XPost} {a b : Arg Val i64} {va vb : BitVec 64} {f : Expr Val Cont [i64]} {m : Mem 64}
    (ha : a.val = va) (hb : b.val = vb) (hFail : Q (0#64, ⟨⟩) m)
    (hf : ¬ va.toNat < vb.toNat → wp Γ Q X f m) :
    wp Γ Q X (.let_ (Op.mk (.cmp .ult i64 .bool rfl) (a, b, ()))
      fun p => .jnz (Arg.var p.1) (.ret (Arg.imm 0, ())) f) m := by
  apply FC.Head.head_wp_cmp_bits ha hb
  by_cases h : va.toNat < vb.toNat
  · refine FC.Head.head_wp_jnz rfl (fun _ => FC.Head.head_wp_ret rfl hFail) (fun hfl => ?_)
    exfalso; simp [Arg.val, CmpOp.evalBits, BitVec.ult, h] at hfl
  · refine FC.Head.head_wp_jnz rfl (fun htr => ?_) (fun _ => hf h)
    exfalso; simp [Arg.val, CmpOp.evalBits, BitVec.ult, h] at htr

private theorem sub_ge32_of_not_lt {avBv dBv : BitVec 64} {avail dOff : Nat}
    (hav : avBv.toNat = avail) (hd : dBv.toNat = dOff) (hle : dOff ≤ avail)
    (h : ¬ (avBv - dBv).toNat < ((32 : BitVec 64)).toNat) :
    dOff + 32 ≤ avail := by
  have h32 : ((32 : BitVec 64)).toNat = 32 := by rw [BitVec.ofNat_eq_ofNat, BitVec.toNat_ofNat]
  rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by omega)), hav, hd, h32] at h
  omega

private theorem arisca_bytes_collapse_work {workBase workPtr : BitVec 64}
    {avail padNat workLen : Nat}
    (hpad : padNat + avail = workLen) (hav : 776 ≤ avail)
    (hfit : workPtr.toNat + workLen < 2 ^ 64)
    (hwb : workBase = workPtr + BitVec.ofNat 64 padNat)
    {s' : ArCtxState} {m' : Mem 64} {Rpre Rextra : Mem 64 → Prop}
    (hm' : (arCtxMem workBase s' ⋆ region (workBase + 776#64) (avail - 776) ⋆
      Rpre ⋆ region workPtr padNat ⋆ Rextra) m') :
    (Rpre ⋆ region workPtr workLen ⋆ Rextra) m' := by
  have hsp := region_split3 workPtr workBase (workBase + 776#64) hwb.symm
    (by subst hwb
        rw [show (776#64 : BitVec 64) = BitVec.ofNat 64 776 from rfl,
          BitVec.add_assoc, ← BitVec.ofNat_add])
    (by omega : padNat + 776 + (avail - 776) = workLen) (by omega)
  rw [hsp]
  framecalc using hm' [→ arCtxMem_to_region, -FC.region_open]

private theorem arisca_bytes_collapse_post_solve
    {workBase workPtr bytesDescPtr aigPtr aigLen spec vmCtx memBase memLen' memCap : BitVec 64}
    {s1 : ArCtxState} {aigArr : List (BitVec 64)} {olit : List (BitVec 32)}
    {aigBytes : List UInt8} {R : Mem 64 → Prop} {m2 : Mem 64}
    {avail dOff padTop padNat workLen : Nat}
    (hle : dOff + 32 ≤ avail) (hge_top : s1.top.toNat ≤ dOff)
    (hpadTop : padTop = dOff - s1.top.toNat)
    (hs1top' : s1.top.toNat = 776 + 8 * aigArr.length + 4 * olit.length)
    (hs1tle : s1.top.toNat ≤ avail)
    (hs1aig : s1.aig = workBase + 776#64)
    (hs1ol' : s1.olit = workBase + BitVec.ofNat 64 (776 + 8 * aigArr.length))
    (hpad : padNat + avail = workLen) (hav : 776 ≤ avail)
    (hfit : workPtr.toNat + workLen < 2 ^ 64)
    (hwb : workBase = workPtr + BitVec.ofNat 64 padNat)
    (hwb_toNat : workBase.toNat = workPtr.toNat + padNat)
    (hm2 : WasmMemInv true vmCtx memBase memLen' memCap
      (arAigDescMem (workBase + BitVec.ofNat 64 dOff) s1.aig s1.olit s1.M s1.I s1.A s1.O ⋆
        array64 s1.aig aigArr ⋆ array (t := i32) s1.olit olit ⋆
        region (workBase + BitVec.ofNat 64 (dOff + 32)) (avail - (dOff + 32)) ⋆
        region (workBase + s1.top) padTop ⋆ arCtxMem workBase s1 ⋆
        arBytesDescMem bytesDescPtr aigPtr aigLen spec ⋆
        bytes aigPtr aigBytes ⋆ region workPtr padNat ⋆ R) m2) :
    WasmMemInv true vmCtx memBase memLen' memCap
      (arBytesDescMem bytesDescPtr aigPtr aigLen spec ⋆
        bytes aigPtr aigBytes ⋆ region workPtr workLen ⋆ R) m2 := by
  refine ⟨hm2.1, ?_⟩
  have htop_bv : s1.top = BitVec.ofNat 64 s1.top.toNat :=
    BitVec.eq_of_toNat_eq (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt s1.top.isLt])
  have hsp := region_split3 (workBase + s1.top) (workBase + BitVec.ofNat 64 dOff)
    (workBase + BitVec.ofNat 64 (dOff + 32))
    (by rw [htop_bv, BitVec.add_assoc, ← BitVec.ofNat_add,
          show s1.top.toNat + padTop = dOff by omega])
    (by rw [htop_bv, BitVec.add_assoc, ← BitVec.ofNat_add,
          show s1.top.toNat + (padTop + 32) = dOff + 32 by omega])
    (by omega : padTop + 32 + (avail - (dOff + 32)) = avail - s1.top.toNat) (by omega)
  have hm2_2 := hm2.2
  have hpre : (array64 s1.aig aigArr ⋆ array (t := i32) s1.olit olit ⋆
      region (workBase + s1.top) (avail - s1.top.toNat) ⋆
      (arCtxMem workBase s1 ⋆ arBytesDescMem bytesDescPtr aigPtr aigLen spec ⋆
        bytes aigPtr aigBytes ⋆ region workPtr padNat ⋆
        (cell64 vmCtx memBase ⋆ cell64 (vmCtx + 8#64) memLen' ⋆
          cell64 (vmCtx + 16#64) memCap ⋆ region memBase memCap.toNat ⋆ R))) m2 := by
    rw [hsp]; framecalc using hm2_2 [→ arAigDescMem_to_region, -FC.region_open]
  have hcol := aigArraysPre_collapse (by omega) hs1top' hs1tle hs1aig hs1ol' hpre
  exact sep_cast
    (arisca_bytes_collapse_work (m' := m2) (Rpre := bytes aigPtr aigBytes)
      (Rextra := arBytesDescMem bytesDescPtr aigPtr aigLen spec ⋆
        cell64 vmCtx memBase ⋆ cell64 (vmCtx + 8#64) memLen' ⋆
        cell64 (vmCtx + 16#64) memCap ⋆ region memBase memCap.toNat ⋆ R)
      hpad hav hfit hwb (by framecalc using hcol [-FC.region_open]))
    (by ac_rfl)

set_option maxHeartbeats 600000 in
/-- Weakest-precondition soundness certificate for `arisca_full_solve_and_check_bytes`. -/
public theorem arisca_full_solve_and_check_bytes_wp (Γ : T.Env)
    (hParse : Γ.Has "ar_parse_aig" arParseAigSpec)
    (hSolveAig : Γ.Has "arisca_full_solve_and_check_aig" ariscaFullSolveAndCheckAigSpec) :
    ∀ xs m Q X, ariscaFullSolveAndCheckBytesSpec xs m Q X →
      Func.wp Γ arisca_full_solve_and_check_bytes_body xs m Q X := by
  rintro ⟨bytesDescPtr, vmCtx, fuel, workPtr, workLen, ⟨⟩⟩ m Q X
    ⟨aigPtr, aigLen, spec, aigBytes, memBase, memLen, memCap, R, haigLen, hm, hQ⟩
  let Rhost : Mem 64 → Prop :=
    arBytesDescMem bytesDescPtr aigPtr aigLen spec ⋆
    bytes aigPtr aigBytes ⋆ region workPtr workLen.toNat ⋆ R
  have hm0 : WasmMemInv true vmCtx memBase memLen memCap Rhost m := hm
  have hQ0 : ∀ m', WasmMemInv true vmCtx memBase memLen memCap Rhost m' → Q (0#64, ()) m' :=
    fun m' hm' => hQ 0#64 m' (fun h => absurd h (by decide)) ⟨memLen, Nat.le_refl _, hm'⟩
  have hfail0 : Q (0#64, ()) m := hQ0 m hm0
  let padNat := (8 - workPtr.toNat % 8) % 8
  have hpad_lt8 : padNat < 8 := Nat.mod_lt _ (by decide)
  have hpad_eq :
      (((8 : BitVec 64) - (workPtr &&& (7 : BitVec 64)) &&& (7 : BitVec 64))).toNat =
        padNat := bv64_pad8_eq workPtr
  have hpad_bv :
      (((8 : BitVec 64) - (workPtr &&& (7 : BitVec 64)) &&& (7 : BitVec 64))) =
        BitVec.ofNat 64 padNat :=
    BitVec.eq_of_toNat_eq (by rw [hpad_eq, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by fast_omega)])
  let Rvm : Mem 64 → Prop :=
    cell64 vmCtx memBase ⋆ cell64 (vmCtx + 8#64) memLen ⋆
    cell64 (vmCtx + 16#64) memCap ⋆ region memBase memCap.toNat
  have hm_bdesc : (arBytesDescMem bytesDescPtr aigPtr aigLen spec ⋆
      (Rvm ⋆ bytes aigPtr aigBytes ⋆ region workPtr workLen.toNat ⋆ R)) m := by
    have hm0_2 := hm0.2
    dsimp only [Rhost, Rvm] at hm0_2 ⊢
    framecalc using hm0_2 [-FC.region_open]
  unfold Func.wp arisca_full_solve_and_check_bytes_body
  sym =>
    fstep; fstep
    · fstep; ftactic => exact hfail0
    · fstep; fstep
      · fstep; ftactic => exact hfail0
      · fstep; fstep
        · fstep; ftactic => exact hfail0
        · ftactic =>
            have hw_ne0 : workPtr ≠ 0#64 := by
              simpa [BitVec.ofNat_eq_ofNat] using (by assumption : ¬ workPtr = _)
            have hw_pos : 0 < workPtr.toNat :=
              Nat.pos_of_ne_zero fun h0 => hw_ne0 (BitVec.eq_of_toNat_eq (by simp [h0]))
            apply FC.Head.head_wp_sub rfl rfl
            refine wp_ugt64_ret rfl rfl hfail0 fun hc_w => ?_
            have hw_fit : workPtr.toNat + workLen.toNat < 2 ^ 64 :=
              bv64_sub_max_fit rfl hc_w
            clear hc_w
            sym =>
              fstep; fstep; fstep; fstep; fstep; fstep
              · fstep; ftactic => exact hfail0
              · fstep; fstep; fstep; fstep; fstep; fstep; fstep; fstep; fstep
                · fstep; ftactic => exact hfail0
                · fstep; fstep
                  · fstep; ftactic => exact hfail0
                  · ftactic =>
                      have hlen_ge : padNat + 776 ≤ workLen.toNat :=
                        pad_ge_of_not_lt_mod (by assumption)
                      apply FC.Head.head_wp_sub rfl rfl
                      refine wp_ugt64_ret rfl rfl hfail0 fun _ => ?_
                      let workBase := workPtr + BitVec.ofNat 64 padNat
                      let avail := workLen.toNat - padNat
                      have hav_bv : workLen - BitVec.ofNat 64 padNat = BitVec.ofNat 64 avail := by
                        apply BitVec.eq_of_toNat_eq; dsimp only [avail]; fast_bv_omega
                      let padR : Mem 64 → Prop :=
                        arBytesDescMem bytesDescPtr aigPtr aigLen spec ⋆
                          region workPtr padNat ⋆ Rvm ⋆ R
                      have hwork_sp := region_split3 workPtr workBase (workBase + 776#64) rfl
                        (by dsimp only [workBase]
                            rw [show (776#64 : BitVec 64) = BitVec.ofNat 64 776 from rfl,
                              BitVec.add_assoc, ← BitVec.ofNat_add])
                        (by fast_omega : padNat + 776 + (avail - 776) = workLen.toNat)
                        (by fast_omega)
                      have hm_sp2 :
                          (region workBase 776 ⋆ (region (workBase + 776#64) (avail - 776) ⋆
                            bytes aigPtr aigBytes ⋆ padR)) m := by
                        have hm0_2 := hm0.2
                        dsimp only [Rhost] at hm0_2
                        rw [hwork_sp] at hm0_2
                        dsimp only [padR, Rvm]
                        clear hm_bdesc; framecalc using hm0_2 [-FC.region_open]
                      clear hm_bdesc
                      rw [hpad_bv, hav_bv]
                      refine zero_arctx_loop hm_sp2 fun mL hmL_ctx => ?_
                      have hlen_z : ArCtxLengthsOk zeroArCtxState := by ar_ctx_lengths
                      let s0 : ArCtxState :=
                        { zeroArCtxState with
                          w := workBase, wlen := BitVec.ofNat 64 avail, top := 776#64 }
                      have hs0_len : ArCtxLengthsOk s0 := by dsimp only [s0]; ar_ctx_lengths
                      have hwb_toNat : workBase.toNat = workPtr.toNat + padNat := by
                        dsimp only [workBase]; fast_bv_omega
                      have hwb_pos : 0 < workBase.toNat := by fast_omega
                      have hav64 : (BitVec.ofNat 64 avail).toNat = avail := by
                        dsimp only [avail]; fast_bv_omega
                      sym =>
                        fsteps
                        ftactic =>
                          dsimp only [Arg.val]
                          apply wp_call_of_spec
                          refine hParse (workBase, aigPtr, aigLen, ()) _ _ _ ⟨s0, aigBytes, padR,
                            hwb_pos, rfl, by rw [hav64]; fast_omega,
                            by dsimp only [s0]; rw [hav64, hwb_toNat]; fast_omega, haigLen,
                            by
                              dsimp only [s0]; rw [hav64]; clear hm hm0 hm_sp2 hmL_ctx
                              framecalc [-FC.region_open],
                            fun ok m1 hpost => ?_⟩
                          rcases hpost with ⟨rfl, s1, _, _, _, _, _, _, _, _, _, hm1⟩ |
                            ⟨rfl, g, aigArr, olit, s1, hParseG, hAigRep, _, hs1w, hs1wl, _, _, _,
                              _, _, _, _, _, _, _, _, _, _, hs1M, hs1I, hs1A, hs1O, hs1aig, hs1ol,
                              hs1top, hs1tle, hm1⟩
                          · rw [show s0.w = workBase from rfl,
                              show s0.wlen = BitVec.ofNat 64 avail from rfl, hav64] at hm1
                            sym =>
                              fsteps
                              ftactic =>
                                refine hQ 0#64 m1 (fun h => absurd h (by decide))
                                  ⟨memLen, Nat.le_refl _, hm0.1, ?_⟩
                                dsimp only [Rhost, padR, Rvm] at hm1 ⊢; rw [hwork_sp]
                                clear hm hm0 hm_sp2 hmL_ctx
                                framecalc using hm1 [→ arCtxMem_to_region, -FC.region_open]
                          · rw [show s0.w = workBase from rfl] at hs1w hs1aig hs1ol
                            rw [show s0.wlen = BitVec.ofNat 64 avail from rfl] at hs1wl
                            rw [hs1w] at hm1; rw [hs1wl, hav64] at hs1tle hm1
                            have hs1_len : ArCtxLengthsOk s1 := by ar_ctx_lengths
                            have hs1top' :
                                s1.top.toNat = 776 + 8 * aigArr.length + 4 * olit.length := by
                              rw [hs1top, hAigRep.aig_len, hAigRep.olit_len]
                            have hs1ol' :
                                s1.olit = workBase + BitVec.ofNat 64 (776 + 8 * aigArr.length) := by
                              rw [hs1ol, hAigRep.aig_len]
                            have halign_lt : align8 s1.top.toNat < avail + 8 := by
                              unfold align8; fast_omega
                            have hal_lt64 : align8 s1.top.toNat < 2 ^ 64 := by fast_omega
                            have hd_eq : (s1.top + 7 &&& ~~~7).toNat = align8 s1.top.toNat :=
                              bv64_align8_toNat s1.top hal_lt64
                            have collapse_pre {m' : Mem 64}
                                (hm' : (arCtxMem workBase s1 ⋆ array64 s1.aig aigArr ⋆
                                  array (t := i32) s1.olit olit ⋆
                                  region (workBase + s1.top) (avail - s1.top.toNat) ⋆
                                  bytes aigPtr aigBytes ⋆ padR) m') :
                                WasmMemInv true vmCtx memBase memLen memCap Rhost m' :=
                              ⟨hm0.1, by
                                have hcol :=
                                  aigArraysPre_collapse (m := m') (by fast_omega) hs1top' hs1tle
                                    hs1aig hs1ol'
                                    (by framecalc using hm' [-FC.region_open])
                                dsimp only [Rhost, padR, Rvm] at hcol ⊢; rw [hwork_sp]
                                clear hm hm0 hm_sp2 hmL_ctx
                                framecalc using hcol [→ arCtxMem_to_region, -FC.region_open]⟩
                            sym =>
                              fstep; fstep; fstep; fstep; fstep
                              ftactic =>
                                apply FC.Head.head_wp_and rfl rfl
                                refine wp_ugt64_ret rfl rfl (hQ0 m1 (collapse_pre hm1))
                                  fun hc_d => ?_
                                dsimp only [Arg.val] at hc_d ⊢
                                have hd_le : align8 s1.top.toNat ≤ avail := by
                                  rw [hd_eq, hav64] at hc_d; exact Nat.not_lt.mp hc_d
                                clear hc_d
                                apply FC.Head.head_wp_sub rfl rfl
                                refine wp_ult64_ret rfl rfl (hQ0 m1 (collapse_pre hm1))
                                  fun hc_32 => ?_
                                dsimp only [Arg.val] at hc_32 ⊢
                                have hd32_le : align8 s1.top.toNat + 32 ≤ avail :=
                                  sub_ge32_of_not_lt hav64 hd_eq hd_le hc_32
                                clear hc_32
                                let dOff := align8 s1.top.toNat
                                let padTop := dOff - s1.top.toNat
                                let descPtr := workBase + BitVec.ofNat 64 dOff
                                have hdOff_bv : (s1.top + 7 &&& ~~~7) = BitVec.ofNat 64 dOff :=
                                  BitVec.eq_of_toNat_eq (by
                                    rw [hd_eq, BitVec.toNat_ofNat,
                                      Nat.mod_eq_of_lt (by fast_omega)])
                                have hge_top := align8_ge s1.top.toNat
                                have htop_bv : s1.top = BitVec.ofNat 64 s1.top.toNat :=
                                  BitVec.eq_of_toNat_eq
                                    (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt s1.top.isLt])
                                have hdesc_sp := region_split3 (workBase + s1.top) descPtr
                                  (workBase + BitVec.ofNat 64 (dOff + 32))
                                  (by dsimp only [descPtr]
                                      rw [htop_bv, BitVec.add_assoc, ← BitVec.ofNat_add,
                                        show s1.top.toNat + padTop = dOff by fast_omega])
                                  (by rw [htop_bv, BitVec.add_assoc, ← BitVec.ofNat_add,
                                        show s1.top.toNat + (padTop + 32) = dOff + 32
                                          by fast_omega])
                                  (by fast_omega :
                                    padTop + 32 + (avail - (dOff + 32)) = avail - s1.top.toNat)
                                  (by fast_omega)
                                let Rbuf : Mem 64 → Prop :=
                                  region (workBase + s1.top) padTop ⋆
                                    region (workBase + BitVec.ofNat 64 (dOff + 32))
                                      (avail - (dOff + 32)) ⋆
                                    array64 s1.aig aigArr ⋆ array (t := i32) s1.olit olit ⋆
                                    bytes aigPtr aigBytes ⋆ padR
                                have hm1_sp :
                                    (region descPtr 32 ⋆ (arCtxMem workBase s1 ⋆ Rbuf)) m1 := by
                                  rw [hdesc_sp] at hm1; dsimp only [Rbuf]
                                  clear hm hm0 hm_sp2 hmL_ctx
                                  framecalc using hm1 [-FC.region_open]
                                obtain ⟨⟨a0, o0, m0, i0, a1, o1⟩, hm1_desc⟩ := sep_ex_l.mp
                                  (sep_mono (P := region descPtr 32)
                                    (P' := fun f => ∃ x : BitVec 64 × BitVec 64 × BitVec 32 ×
                                        BitVec 32 × BitVec 32 × BitVec 32,
                                      arAigDescMem descPtr x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2.1
                                        x.2.2.2.2.2 f)
                                    (fun _ hr =>
                                      let ⟨a0, o0, m0, i0, a1, o1, hd⟩ :=
                                        region32_to_arAigDescMem hr
                                      ⟨(a0, o0, m0, i0, a1, o1), hd⟩) hm1_sp)
                                have hm1_d : (arCtxMem workBase s1 ⋆
                                    (arAigDescMem descPtr a0 o0 m0 i0 a1 o1 ⋆ Rbuf)) m1 :=
                                  sep_cast hm1_desc (by ac_rfl)
                                clear hm1 hm1_sp hm1_desc collapse_pre
                                dsimp only [workBase, descPtr] at hm1_d
                                rw [hdOff_bv]
                                generalize hm1_eq : m1 = m1' at hm1_d ⊢
                                sym =>
                                  fsteps
                                  ftactic =>
                                    subst hm1_eq
                                    have hsub32 :
                                        BitVec.ofNat 64 avail -
                                          (BitVec.ofNat 64 dOff + (32 : BitVec 64)) =
                                        BitVec.ofNat 64 (avail - (dOff + 32)) := by
                                      apply BitVec.eq_of_toNat_eq; fast_bv_omega
                                    rw [hsub32]
                                    have hAigArr : AigArraysRep g aigArr olit :=
                                      ⟨hAigRep.aig_len, hAigRep.olit_len,
                                        hAigRep.ands_eq, hAigRep.olit_eq⟩
                                    let tailWork := workBase + BitVec.ofNat 64 (dOff + 32)
                                    let tailLen := BitVec.ofNat 64 (avail - (dOff + 32))
                                    have htail_ptr :
                                        workBase + BitVec.ofNat 64 dOff + (32 : BitVec 64) =
                                          tailWork := by
                                      dsimp only [tailWork]
                                      rw [show ((32 : BitVec 64)) = BitVec.ofNat 64 32 from rfl,
                                        BitVec.add_assoc, ← BitVec.ofNat_add]
                                    have htail_toNat : tailLen.toNat = avail - (dOff + 32) := by
                                      dsimp only [tailLen]; fast_bv_omega
                                    let Rinner : Mem 64 → Prop :=
                                      region (workBase + s1.top) padTop ⋆ arCtxMem workBase s1 ⋆
                                      arBytesDescMem bytesDescPtr aigPtr aigLen spec ⋆
                                      bytes aigPtr aigBytes ⋆ region workPtr padNat ⋆ R
                                    dsimp only [Arg.val]
                                    apply wp_call_of_spec
                                    refine hSolveAig (descPtr, spec, vmCtx, fuel,
                                        workBase + BitVec.ofNat 64 dOff + (32 : BitVec 64),
                                        tailLen, ())
                                        _ _ _
                                      ⟨g, aigArr, olit, s1.aig, s1.olit, memBase, memLen, memCap,
                                        s1.M, s1.I, s1.A, s1.O, Rinner,
                                        hAigArr, hs1M, hs1I, hs1A, hs1O,
                                        ⟨hm0.1, by
                                          rw [htail_ptr, htail_toNat]
                                          dsimp only [Rvm, padR, Rinner, descPtr, tailWork,
                                            Rbuf, workBase] at *
                                          clear hm hm0 hm_sp2 hmL_ctx hm1_d
                                          framecalc [-FC.region_open]⟩,
                                        fun ret m2 hret ⟨memLen', hle', hm2⟩ => ?_⟩
                                    rw [htail_ptr, htail_toNat] at hm2
                                    dsimp only [Rinner, descPtr, tailWork] at hm2
                                    exact hQ ret m2
                                      (fun h20 => let ⟨hs, hp⟩ := hret h20; ⟨hs, g, hParseG, hp⟩)
                                      ⟨memLen', hle',
                                        arisca_bytes_collapse_post_solve hd32_le (align8_ge _) rfl
                                          hs1top' hs1tle hs1aig hs1ol'
                                          (by fast_omega) (by fast_omega) hw_fit rfl hwb_toNat
                                          ⟨hm2.1, sep_cast hm2.2 (by simp only [sep_assoc]; rfl)⟩⟩

end LeanQbe.T.Examples.Arisca.Proofs.Module
