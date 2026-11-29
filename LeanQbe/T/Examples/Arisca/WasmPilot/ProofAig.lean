/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Arisca.WasmPilot.ProofCommon
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.ControlComb
import LeanQbe.T.Logic.ProofKit
import LeanQbe.T.Logic.C0Step
import LeanQbe.T.Logic.C0HeadStep
import LeanQbe.T.Logic.C0StepAttr
meta import LeanQbe.T.Logic.C0StepAttr
import LeanQbe.T.Logic.Arith
import LeanQbe.T.Logic.SlabLayout
import Kraken.Separation

/-!
# WP Soundness Proof for `arisca_solve_and_check_aig` (`Arisca.WasmPilot.ProofAig`)

Proves `arisca_solve_and_check_aig_wp` (`<= std3`, `0` `sorry`, strictly arch-neutral), split into
3 modular phases (`aig_post_wasm_phase`, `aig_copy_and_call_phase`, `aig_pre_wasm_phase`) sharing
exact `Expr` abbreviations (`aigPostExpr`, `aigCopyCallExpr`) so kernel unification is `O(1)`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Arisca.WasmPilot

open Std Std.ExtHashMap
open LeanQbe.T LeanQbe.T.C0Step LeanQbe.T.C0HeadStep
open LeanQbe.T.ProofKit LeanQbe.T.ProofUtil LeanQbe.T.Wasm
open LeanQbe.T.Examples.Arisca LeanQbe.T.Examples.Arisca.Src
open LeanQbe.T.Examples.Arisca.Src.Module
open LeanQbe.T.Examples.Arisca.Proof

public section

private abbrev aigPostExpr (V : Ty → Type) (L : List Ty → Type)
    (vmCtx memBase memCap hostAigPtr hostOlitPtr : V i64)
    (wb av aigWBv aigB top0Bv artOffBv maxArtBv : V i64)
    (M I A O status artLen : V i32) : Expr V L [i64] :=
  .let_ (op1 (.sext 32 64) (Arg.imm 1#32)) fun o1 =>
  .let_ (op2 (.mul i64) (Arg.var o1.1) (Arg.imm 8#64)) fun b1 =>
  .let_ (op2 (.add i64) (Arg.var vmCtx) (Arg.var b1.1)) fun p1 =>
  .load i64 (Arg.var p1.1) fun memLen2 =>
  .let_ (op2 (.cmp .ugt i64 .bool) (Arg.var memLen2) (Arg.var memCap)) fun cBadL =>
  .jnz (Arg.var cBadL.1) (.ret (Arg.imm 0#64, ())) <|
  .let_ (op2 (.cmp .ne i32 .bool) (Arg.var status) (Arg.imm 0#32)) fun cSt =>
  .jnz (Arg.var cSt.1) (.ret (Arg.imm 0#64, ())) <|
  .let_ (op2 (.cmp .ult i32 .bool) (Arg.var artLen) (Arg.imm 40#32)) fun cSml =>
  .jnz (Arg.var cSml.1) (.ret (Arg.imm 0#64, ())) <|
  .let_ (op1 (.zext 32 64) (Arg.var artLen)) fun artLen64 =>
  .let_ (op2 (.cmp .ugt i64 .bool) (Arg.var artLen64.1) (Arg.var maxArtBv)) fun cBig =>
  .jnz (Arg.var cBig.1) (.ret (Arg.imm 0#64, ())) <|
  .let_ (op1 (.zext 32 64) (Arg.var artLen)) fun artLen64' =>
  .let_ (op2 (.sub i64) (Arg.var memLen2) (Arg.var artOffBv)) fun rem2 =>
  .let_ (op2 (.cmp .ugt i64 .bool) (Arg.var artLen64'.1) (Arg.var rem2.1)) fun cOob =>
  .jnz (Arg.var cOob.1) (.ret (Arg.imm 0#64, ())) <|
  .let_ (op2 (.add i64) (Arg.var memBase) (Arg.var artOffBv)) fun artPtr =>
  .let_ (op2 (.add i64) (Arg.var artPtr.1) (Arg.imm 8#64)) fun specPtr =>
  .call (as := [i64]) (bs := [i32]) "ar_rd32" (Arg.var specPtr.1, ()) fun specW =>
  .let_ (op2 (.cmp .ne i32 .bool) (Arg.var specW.1) (Arg.imm 2#32)) fun cSp =>
  .jnz (Arg.var cSp.1) (.ret (Arg.imm 0#64, ())) <|
  .group (sig := [[i64]])
    (fun Jz => Blocks.cons (ts := [i64]) (fun zi =>
      .let_ (op2 (.cmp .ult i64 .bool) (Arg.var zi.1) (Arg.imm 776#64)) fun cz =>
      .jnz (Arg.var cz.1)
        (.let_ (op2 (.add i64) (Arg.var wb) (Arg.var zi.1)) fun zp =>
         .let_ (op1 (.trunc 32 8) (Arg.imm 0#32)) fun z8 =>
         .store (t := i8) (Arg.var z8.1) (Arg.var zp.1)
           (.let_ (op2 (.add i64) (Arg.var zi.1) (Arg.imm 1#64)) fun zi1 =>
            .jump Jz.1 (Arg.var zi1.1, ())))
        (.store (t := i64) (Arg.var wb) (Arg.var wb) <|
         .let_ (op2 (.add i64) (Arg.var wb) (Arg.imm 8)) fun pWl =>
         .store (t := i64) (Arg.var av) (Arg.var pWl.1) <|
         .let_ (op2 (.add i64) (Arg.var wb) (Arg.imm 776#64)) fun cxA =>
         .let_ (op2 (.add i64) (Arg.var wb) (Arg.imm 40)) fun pAig =>
         .store (t := i64) (Arg.var cxA.1) (Arg.var pAig.1) <|
         .let_ (op2 (.add i64) (Arg.var wb) (Arg.imm 776#64)) fun cxO0 =>
         .let_ (op2 (.add i64) (Arg.var cxO0.1) (Arg.var aigB)) fun cxO =>
         .let_ (op2 (.add i64) (Arg.var wb) (Arg.imm 56)) fun pOl =>
         .store (t := i64) (Arg.var cxO.1) (Arg.var pOl.1) <|
         .let_ (op2 (.add i64) (Arg.var wb) (Arg.imm 16)) fun pTop =>
         .store (t := i64) (Arg.var top0Bv) (Arg.var pTop.1) <|
         .let_ (op2 (.add i64) (Arg.var wb) (Arg.imm 620)) fun pM =>
         .store (t := i32) (Arg.var M) (Arg.var pM.1) <|
         .let_ (op2 (.add i64) (Arg.var wb) (Arg.imm 624)) fun pI =>
         .store (t := i32) (Arg.var I) (Arg.var pI.1) <|
         .let_ (op2 (.add i64) (Arg.var wb) (Arg.imm 628)) fun pA =>
         .store (t := i32) (Arg.var A) (Arg.var pA.1) <|
         .let_ (op2 (.add i64) (Arg.var wb) (Arg.imm 632)) fun pO =>
         .store (t := i32) (Arg.var O) (Arg.var pO.1) <|
         .group (sig := [[i64]])
           (fun Js => Blocks.cons (ts := [i64]) (fun ki =>
             .let_ (op2 (.cmp .ult i64 .bool) (Arg.var ki.1) (Arg.var aigWBv)) fun c1 =>
             .jnz (Arg.var c1.1)
               (.let_ (op2 (.add i64) (Arg.var wb) (Arg.imm 40)) fun pA =>
                .load i64 (Arg.var pA.1) fun pAig =>
                .let_ (op2 (.mul i64) (Arg.var ki.1) (Arg.imm 8#64)) fun o1 =>
                .let_ (op2 (.add i64) (Arg.var pAig) (Arg.var o1.1)) fun dst1 =>
                .let_ (op2 (.mul i64) (Arg.var ki.1) (Arg.imm 8#64)) fun o2 =>
                .let_ (op2 (.add i64) (Arg.var hostAigPtr) (Arg.var o2.1)) fun src1 =>
                .load i64 (Arg.var src1.1) fun v1 =>
                .store (t := i64) (Arg.var v1) (Arg.var dst1.1)
                  (.let_ (op2 (.add i64) (Arg.var ki.1) (Arg.imm 1#64)) fun ki1 =>
                   .jump Js.1 (Arg.var ki1.1, ())))
               (.group (sig := [[i32]])
                 (fun Js2 => Blocks.cons (ts := [i32]) (fun kj =>
                   .let_ (op2 (.cmp .ult i32 .bool) (Arg.var kj.1) (Arg.var O)) fun c2 =>
                   .jnz (Arg.var c2.1)
                     (.let_ (op2 (.add i64) (Arg.var wb) (Arg.imm 56)) fun pO =>
                      .load i64 (Arg.var pO.1) fun pOl =>
                      .let_ (op1 (.zext 32 64) (Arg.var kj.1)) fun kj64 =>
                      .let_ (op2 (.mul i64) (Arg.var kj64.1) (Arg.imm 4#64)) fun o4 =>
                      .let_ (op2 (.add i64) (Arg.var pOl) (Arg.var o4.1)) fun dst2 =>
                      .let_ (op1 (.zext 32 64) (Arg.var kj.1)) fun kj64' =>
                      .let_ (op2 (.mul i64) (Arg.var kj64'.1) (Arg.imm 4#64)) fun o5 =>
                      .let_ (op2 (.add i64) (Arg.var hostOlitPtr) (Arg.var o5.1)) fun src2 =>
                      .load i32 (Arg.var src2.1) fun v2 =>
                      .store (t := i32) (Arg.var v2) (Arg.var dst2.1)
                        (.let_ (op2 (.add i32) (Arg.var kj.1) (Arg.imm 1#32)) fun kj1 =>
                         .jump Js2.1 (Arg.var kj1.1, ())))
                     (.let_ (op2 (.add i64) (Arg.var memBase) (Arg.var artOffBv)) fun artP =>
                      .let_ (op1 (.zext 32 64) (Arg.var artLen)) fun artL =>
                      .call (as := [i64, i64, i64]) (bs := [.bool]) "arisca_check_aig"
                        (Arg.var wb, Arg.var artP.1, Arg.var artL.1, ()) fun ok =>
                      .jnz (Arg.var ok.1) (.ret (Arg.imm 20#64, ())) (.ret (Arg.imm 0#64, ()))))
                 Blocks.nil)
                 (fun Js2 => .jump Js2.1 (Arg.imm 0#32, ()))))
           Blocks.nil)
           (fun Js => .jump Js.1 (Arg.imm 0#64, ()))))
    Blocks.nil)
    (fun Jz => .jump Jz.1 (Arg.imm 0#64, ()))

private abbrev aigCopyCallExpr (V : Ty → Type) (L : List Ty → Type)
    (vmCtx fuel memBase hostAigPtr hostOlitPtr aigWBv aigB artOffBv maxArtBv : V i64)
    (M I A O : V i32) (k_post : V i32 → V i32 → Expr V L [i64]) : Expr V L [i64] :=
  .let_ (op1 (.sext 32 64) (Arg.imm 0#32)) fun z0 =>
  .let_ (op2 (.mul i64) (Arg.var z0.1) (Arg.imm 4#64)) fun o0 =>
  .let_ (op2 (.add i64) (Arg.var memBase) (Arg.var o0.1)) fun pw0 =>
  .store (t := i32) (Arg.var M) (Arg.var pw0.1) <|
  .let_ (op1 (.sext 32 64) (Arg.imm 1#32)) fun z1 =>
  .let_ (op2 (.mul i64) (Arg.var z1.1) (Arg.imm 4#64)) fun o1 =>
  .let_ (op2 (.add i64) (Arg.var memBase) (Arg.var o1.1)) fun pw1 =>
  .store (t := i32) (Arg.var I) (Arg.var pw1.1) <|
  .let_ (op1 (.sext 32 64) (Arg.imm 2#32)) fun z2 =>
  .let_ (op2 (.mul i64) (Arg.var z2.1) (Arg.imm 4#64)) fun o2 =>
  .let_ (op2 (.add i64) (Arg.var memBase) (Arg.var o2.1)) fun pw2 =>
  .store (t := i32) (Arg.var A) (Arg.var pw2.1) <|
  .let_ (op1 (.sext 32 64) (Arg.imm 3#32)) fun z3 =>
  .let_ (op2 (.mul i64) (Arg.var z3.1) (Arg.imm 4#64)) fun o3 =>
  .let_ (op2 (.add i64) (Arg.var memBase) (Arg.var o3.1)) fun pw3 =>
  .store (t := i32) (Arg.var O) (Arg.var pw3.1) <|
  .let_ (op2 (.add i64) (Arg.var memBase) (Arg.imm 16#64)) fun b1 =>
  .group (sig := [[i64]])
    (fun Js => Blocks.cons (ts := [i64]) (fun ki =>
      .let_ (op2 (.cmp .ult i64 .bool) (Arg.var ki.1) (Arg.var aigWBv)) fun c1 =>
      .jnz (Arg.var c1.1)
        (.let_ (op2 (.mul i64) (Arg.var ki.1) (Arg.imm 8#64)) fun off1 =>
         .let_ (op2 (.add i64) (Arg.var b1.1) (Arg.var off1.1)) fun dst1 =>
         .let_ (op2 (.mul i64) (Arg.var ki.1) (Arg.imm 8#64)) fun off2 =>
         .let_ (op2 (.add i64) (Arg.var hostAigPtr) (Arg.var off2.1)) fun src1 =>
         .load i64 (Arg.var src1.1) fun v1 =>
         .store (t := i64) (Arg.var v1) (Arg.var dst1.1)
           (.let_ (op2 (.add i64) (Arg.var ki.1) (Arg.imm 1#64)) fun ki1 =>
            .jump Js.1 (Arg.var ki1.1, ())))
        (.let_ (op2 (.add i64) (Arg.var memBase) (Arg.imm 16#64)) fun b2a =>
         .let_ (op2 (.add i64) (Arg.var b2a.1) (Arg.var aigB)) fun b2 =>
         .group (sig := [[i32]])
           (fun Js2 => Blocks.cons (ts := [i32]) (fun kj =>
             .let_ (op2 (.cmp .ult i32 .bool) (Arg.var kj.1) (Arg.var O)) fun c2 =>
             .jnz (Arg.var c2.1)
               (.let_ (op1 (.zext 32 64) (Arg.var kj.1)) fun kj64 =>
                .let_ (op2 (.mul i64) (Arg.var kj64.1) (Arg.imm 4#64)) fun o4 =>
                .let_ (op2 (.add i64) (Arg.var b2.1) (Arg.var o4.1)) fun dst2 =>
                .let_ (op1 (.zext 32 64) (Arg.var kj.1)) fun kj64' =>
                .let_ (op2 (.mul i64) (Arg.var kj64'.1) (Arg.imm 4#64)) fun o5 =>
                .let_ (op2 (.add i64) (Arg.var hostOlitPtr) (Arg.var o5.1)) fun src2 =>
                .load i32 (Arg.var src2.1) fun v2 =>
                .store (t := i32) (Arg.var v2) (Arg.var dst2.1)
                  (.let_ (op2 (.add i32) (Arg.var kj.1) (Arg.imm 1#32)) fun kj1 =>
                   .jump Js2.1 (Arg.var kj1.1, ())))
               (.let_ (op1 (.trunc 64 32) (Arg.var artOffBv)) fun ao32 =>
                .let_ (op1 (.trunc 64 32) (Arg.var maxArtBv)) fun ma32 =>
                .call (as := [i64, i64, i32, i32, i32]) (bs := [i32, i64, i32])
                  "arisca_wasm_solve_aig"
                  (Arg.var vmCtx, Arg.var fuel, Arg.imm 0#32, Arg.var ao32.1, Arg.var ma32.1, ())
                  fun res => k_post res.1 res.2.2.1))
           Blocks.nil)
           (fun Js2 => .jump Js2.1 (Arg.imm 0#32, ()))))
    Blocks.nil)
    (fun Js => .jump Js.1 (Arg.imm 0#64, ()))

private theorem aig_post_wasm_phase {Γ : T.Env} {Q : Post [i64]} {X : XPost}
    (hRd32 : ∀ xs m Q X, arRd32Spec xs m Q X → Γ "ar_rd32" [i64] [i32] xs m Q X)
    (hCheckAig : ∀ xs m Q X, ariscaCheckAigSpec xs m Q X →
      Γ "arisca_check_aig" [i64, i64, i64] [.bool] xs m Q X)
    {g : Aig} {aigArr : List (BitVec 64)} {olit : List (BitVec 32)}
    {descPtr vmCtx workPtr workLen hostAigPtr hostOlitPtr : BitVec 64}
    {memBase memLen memLen' memCap aigWBv aigB top0Bv : BitVec 64}
    {M I A O : BitVec 32} {R : Mem 64 → Prop}
    {padNat aigW top0Nat avail artOffNat maxArtNat : Nat}
    {status artLen : BitVec 32} {m2 : Mem 64}
    (hAigArr : AigArraysRep g aigArr olit)
    (hM : M.toNat = g.M) (hI : I.toNat = g.I)
    (hA : A.toNat = g.ands.length) (hO : O.toNat = g.outs.length)
    (haigLen : aigArr.length = aigW) (holLen : olit.length = O.toNat)
    (hO_ge2 : 2 ≤ O.toNat) (hO_even : O.toNat % 2 = 0) (hO_le256 : O.toNat ≤ 256)
    (hM_bd : M.toNat ≤ 0x3FFFFFF0) (hIA_eq : I.toNat + A.toNat = M.toNat)
    (hw_pos : 0 < workPtr.toNat)
    (hw_fit : workPtr.toNat + workLen.toNat < 2 ^ 64)
    (hpad_lt8 : padNat < 8) (hlen_ge : padNat + 776 ≤ workLen.toNat)
    (haigW_nat : aigW = M.toNat + 1)
    (haigW_eq : aigWBv = BitVec.ofNat 64 aigW)
    (haigB_eq : aigB = BitVec.ofNat 64 (8 * aigW))
    (htop0_def : top0Nat = 776 + 8 * aigW + 4 * O.toNat)
    (_htop0_bv : top0Bv = 776#64 + 8#64 * (M.setWidth 64 + 1#64) + 4#64 * O.setWidth 64)
    (htop0_eq : top0Bv.toNat = top0Nat)
    (hav_def : avail = workLen.toNat - padNat) (hav_top0 : top0Nat ≤ avail)
    (hcap_le32 : memCap.toNat ≤ 0xFFFFFFFF) (hmem_fit : memBase.toNat + memCap.toNat < 2 ^ 64)
    {artOffBv maxArtBv : BitVec 64}
    (hart_bv : artOffBv = BitVec.ofNat 64 artOffNat) (hart_32 : artOffBv.toNat = artOffNat)
    (hart_le_len : artOffNat ≤ memLen.toNat) (hart_lt_cap : artOffNat < memCap.toNat)
    (_hmax_bv : maxArtBv = BitVec.ofNat 64 maxArtNat) (hmax_32 : maxArtBv.toNat = maxArtNat)
    (hmax_lt_cap : maxArtNat ≤ memCap.toNat)
    (hle_len : memLen.toNat ≤ memLen'.toNat)
    (hm2 : WasmMemInv true vmCtx memBase memLen' memCap
      (arAigDescMem descPtr hostAigPtr hostOlitPtr M I A O ⋆ array64 hostAigPtr aigArr ⋆
        array (t := i32) hostOlitPtr olit ⋆ region workPtr workLen.toNat ⋆ R) m2)
    (hQ : ∀ ret m', (ret = 20#64 → ariscaCircuitProp 2#32 g) →
      (∃ ml' : BitVec 64, memLen.toNat ≤ ml'.toNat ∧ WasmMemInv true vmCtx memBase ml' memCap
        (arAigDescMem descPtr hostAigPtr hostOlitPtr M I A O ⋆ array64 hostAigPtr aigArr ⋆
          array (t := i32) hostOlitPtr olit ⋆ region workPtr workLen.toNat ⋆ R) m') →
      Q (ret, ()) m') :
    wp Γ Q X (aigPostExpr Val Cont vmCtx memBase memCap hostAigPtr hostOlitPtr
      (workPtr + BitVec.ofNat 64 padNat) (BitVec.ofNat 64 avail) aigWBv aigB top0Bv
      artOffBv maxArtBv M I A O status artLen) m2 := by
  let Rhost : Mem 64 → Prop :=
    arAigDescMem descPtr hostAigPtr hostOlitPtr M I A O ⋆
    array64 hostAigPtr aigArr ⋆ array (t := i32) hostOlitPtr olit ⋆
    region workPtr workLen.toNat ⋆ R
  let workBase := workPtr + BitVec.ofNat 64 padNat
  dsimp only [aigPostExpr]
  c0_hstraight
  refine wp_load_of (loadVal_cell (by decide) hm2.focus_len) ?_
  c0_hstraight
  c0_hsplit
  · c0_hstraight; exact hQ 0#64 m2 (fun h => absurd h (by decide)) ⟨memLen', hle_len, hm2⟩
  · clear hc; c0_hstraight
    c0_hsplit
    · c0_hstraight; exact hQ 0#64 m2 (fun h => absurd h (by decide)) ⟨memLen', hle_len, hm2⟩
    · clear hc; c0_hstraight
      c0_hsplit
      · c0_hstraight; exact hQ 0#64 m2 (fun h => absurd h (by decide)) ⟨memLen', hle_len, hm2⟩
      · have hart_ge40 : 40 ≤ artLen.toNat := by omega
        clear hc; c0_hstraight
        c0_hsplit
        · c0_hstraight; exact hQ 0#64 m2 (fun h => absurd h (by decide)) ⟨memLen', hle_len, hm2⟩
        · have hart_le_max : artLen.toNat ≤ maxArtNat := by
            rw [hmax_32] at hc; omega
          clear hc; c0_hstraight
          refine head_wp_jnz rfl (fun _ => ?_) (fun hc => ?_)
          · c0_hstraight; exact hQ 0#64 m2 (fun h => absurd h (by decide)) ⟨memLen', hle_len, hm2⟩
          · have hart_in_mem2 : artOffNat + artLen.toNat ≤ memLen'.toNat := by
              have hcap' : memLen'.toNat ≤ memCap.toNat := hm2.1
              have hle_art : artOffNat ≤ memLen'.toNat := Nat.le_trans hart_le_len hle_len
              simp only [Arg.val] at hc
              have hsub : (memLen' - artOffBv).toNat = memLen'.toNat - artOffNat := by
                rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by rw [hart_32]; omega)), hart_32]
              simp only [BitVec.ult, decide_eq_false_iff_not, hsub, BitVec.toNat_setWidth] at hc
              omega
            clear hc; c0_hstraight
            have hart_in_cap : artOffNat + artLen.toNat ≤ memCap.toNat :=
              Nat.le_trans hart_in_mem2 hm2.1
            let artPtr := memBase + artOffBv
            let artTailPtr := artPtr + BitVec.ofNat 64 artLen.toNat
            let artTailLen := memCap.toNat - (artOffNat + artLen.toNat)
            have hreg_sp : (region memBase artOffNat ⋆ region artPtr artLen.toNat ⋆
                region artTailPtr artTailLen) = region memBase memCap.toNat := by
              have h1 := region_merge_eq (a := artPtr)
                (n1 := artLen.toNat) (n2 := artTailLen) (n := memCap.toNat - artOffNat)
                (by omega) (by omega)
              have h2 := region_merge_eq (a := memBase)
                (n1 := artOffNat) (n2 := memCap.toNat - artOffNat) (n := memCap.toNat)
                (by omega) (by omega)
              dsimp only [artPtr, artTailPtr, artTailLen] at h1 ⊢
              rw [hart_bv] at h1 ⊢
              rw [sep_assoc, h1, h2]
            have hm2_sp := hm2.2
            rw [← hreg_sp] at hm2_sp
            have hm2_sp' : (region artPtr artLen.toNat ⋆
                (cell64 vmCtx memBase ⋆ cell64 (vmCtx + 8#64) memLen' ⋆
                  cell64 (vmCtx + 16#64) memCap ⋆ region memBase artOffNat ⋆
                  region artTailPtr artTailLen ⋆ Rhost)) m2 :=
              sep_cast hm2_sp (by dsimp only [Rhost]; ac_rfl)
            obtain ⟨artBytes, hartBytes_len, hm2_art⟩ := region_sep_elim hm2_sp'
            let R_vm_rest : Mem 64 → Prop :=
              cell64 vmCtx memBase ⋆ cell64 (vmCtx + 8#64) memLen' ⋆
              cell64 (vmCtx + 16#64) memCap ⋆ region memBase artOffNat ⋆
              region artTailPtr artTailLen
            have hm2_bytes : (bytes artPtr artBytes ⋆ (R_vm_rest ⋆ Rhost)) m2 :=
              sep_cast hm2_art (by dsimp only [R_vm_rest]; try ac_rfl)
            have collapse_wasm {m' : Mem 64} {R' : Mem 64 → Prop}
                (h' : (bytes artPtr artBytes ⋆ (R_vm_rest ⋆ R')) m') :
                WasmMemInv true vmCtx memBase memLen' memCap R' m' := by
              refine ⟨hm2.1, ?_⟩
              have hb := sep_mono (P := bytes artPtr artBytes) (P' := region artPtr artLen.toNat)
                (Q := R_vm_rest ⋆ R')
                (fun _ hb => hartBytes_len ▸ bytes_to_region hb) h'
              dsimp only [R_vm_rest] at hb
              rw [← hreg_sp]
              exact sep_cast hb (by ac_rfl)
            apply wp_call_of_spec
            refine hRd32 (artPtr + 8#64, ()) _ _ _
              ⟨artPtr, artBytes, 8, R_vm_rest ⋆ Rhost, rfl, by omega, by omega, hm2_bytes, ?_⟩
            c0_hstraight
            c0_hsplit
            · c0_hstraight
              exact hQ 0#64 m2 (fun h => absurd h (by decide))
                ⟨memLen', hle_len, collapse_wasm (R' := Rhost) (sep_cast hm2_bytes (by ac_rfl))⟩
            · have hspec2 : BitVec.ofNat 32 (wordAt artBytes 2) = 2#32 := by
                dsimp only [wordAt]; simpa using hc
              clear hc; c0_hstraight
              have hwb_toNat : workBase.toNat = workPtr.toNat + padNat := by
                dsimp only [workBase]
                rw [BitVec.toNat_add, BitVec.toNat_ofNat,
                  Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
              have hwb_pos : 0 < workBase.toNat := by rw [hwb_toNat]; omega
              have hav64 : (BitVec.ofNat 64 avail).toNat = avail := by
                rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
              have hm2_work : (region workPtr workLen.toNat ⋆
                  (bytes artPtr artBytes ⋆ R_vm_rest ⋆
                    arAigDescMem descPtr hostAigPtr hostOlitPtr M I A O ⋆
                    array64 hostAigPtr aigArr ⋆
                    array (t := i32) hostOlitPtr olit ⋆ R)) m2 :=
                sep_cast hm2_bytes (by dsimp only [Rhost]; ac_rfl)
              have hm2_w1 : (region workBase avail ⋆
                  (region workPtr padNat ⋆ bytes artPtr artBytes ⋆ R_vm_rest ⋆
                    arAigDescMem descPtr hostAigPtr hostOlitPtr M I A O ⋆
                    array64 hostAigPtr aigArr ⋆ array (t := i32) hostOlitPtr olit ⋆ R)) m2 := by
                rw [show workLen.toNat = padNat + avail by omega, region_split (by omega)]
                  at hm2_work
                exact sep_cast hm2_work (by dsimp only [workBase]; ac_rfl)
              have hm2_w2 : (region workBase 776 ⋆
                  (region (workBase + 776#64) (avail - 776) ⋆
                    region workPtr padNat ⋆ bytes artPtr artBytes ⋆ R_vm_rest ⋆
                    arAigDescMem descPtr hostAigPtr hostOlitPtr M I A O ⋆
                    array64 hostAigPtr aigArr ⋆ array (t := i32) hostOlitPtr olit ⋆ R)) m2 := by
                rw [show avail = 776 + (avail - 776) by omega, region_split (by omega)] at hm2_w1
                have h776_bv : (776#64 : BitVec 64) = BitVec.ofNat 64 776 := rfl
                exact sep_cast hm2_w1 (by rw [h776_bv]; ac_rfl)
              obtain ⟨zs0, hzs0, hm2_arr⟩ := region776_to_array_u8 (a := workBase) (m := m2) hm2_w2
              let RwRest : Mem 64 → Prop :=
                region (workBase + 776#64) (avail - 776) ⋆
                region workPtr padNat ⋆ bytes artPtr artBytes ⋆ R_vm_rest ⋆
                arAigDescMem descPtr hostAigPtr hostOlitPtr M I A O ⋆
                array64 hostAigPtr aigArr ⋆ array (t := i32) hostOlitPtr olit ⋆ R
              refine wp_loop_group (fun rem (args : Tup Val [i64]) mL =>
                let ⟨zi, _⟩ := args
                zi.toNat ≤ 776 ∧ rem = 776 - zi.toNat ∧
                ∃ zs : List (BitVec 8), zs.length = 776 ∧
                  (∀ k < zi.toNat, zs.getD k 0#8 = 0#8) ∧
                  (array (t := i8) workBase zs ⋆ RwRest) mL) ?_ ?_
              · intro J rem ⟨zi, _⟩ mL hrec ⟨hzi_le, _, zs, hzs_len, hzs0_k, hmL⟩
                c0_hstraight
                refine head_wp_jnz rfl (fun hcz => ?_) (fun hcz => ?_)
                · simp only [Arg.val, BitVec.ult, decide_eq_true_eq,
                    show (776#64 : BitVec 64).toNat = 776 from rfl] at hcz
                  have hzi_lt : zi.toNat < zs.length := by rw [hzs_len]; exact hcz
                  c0_hstraight
                  have hzi1 : (zi + 1#64).toNat = zi.toNat + 1 := by
                    rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl,
                      Nat.mod_eq_of_lt (by omega)]
                  refine hrec (776 - (zi + 1#64).toNat) (zi + 1#64, ()) m (by omega)
                    ⟨by omega, by rw [hzi1], zs.set zi.toNat 0#8, by simp [hzs_len],
                      fun k hk => ?_, sep_cast hm (by ac_rfl)⟩
                  rw [hzi1] at hk
                  rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hk) with hlt | rfl
                  · rw [getD_eq_getElem (zs.set _ _) 0#8 (by simp [hzs_len]; omega),
                      List.getElem_set_ne (by omega)]
                    have h := hzs0_k k hlt
                    rwa [getD_eq_getElem zs 0#8 (by omega)] at h
                  · rw [getD_eq_getElem (zs.set _ _) 0#8 (by simp [hzs_len]; omega),
                      List.getElem_set_self (by simp [hzs_len]; exact hcz)]
                · simp only [Arg.val, BitVec.ult, decide_eq_false_iff_not,
                    show (776#64 : BitVec 64).toNat = 776 from rfl] at hcz
                  have hzi_eq : zi.toNat = 776 := by omega
                  have hzs_rep : zs = List.replicate 776 0#8 := by
                    refine List.ext_getElem (by rw [hzs_len, List.length_replicate])
                      (fun k hk1 hk2 => ?_)
                    simp only [List.getElem_replicate]
                    have h := hzs0_k k (by omega)
                    rwa [getD_eq_getElem zs 0#8 (by omega)] at h
                  rw [hzs_rep] at hmL
                  have hmL_ctx := array_zero776_to_arCtxMem (cx := workBase)
                    (R := RwRest) (m := mL) hmL
                  c0_hstraight
                  rw [haigB_eq] at hm
                  rw [haigW_eq, haigW_nat]
                  let s1 : ArCtxState :=
                    { zeroArCtxState with
                      w := workBase, wlen := BitVec.ofNat 64 avail,
                      aig := workBase + 776#64,
                      olit := workBase + 776#64 + BitVec.ofNat 64 (8 * aigW),
                      top := top0Bv,
                      M := M, I := I, A := A, O := O }
                  have hs1_ol_alt : workBase + 776#64 + BitVec.ofNat 64 (8 * aigW) =
                      workBase + BitVec.ofNat 64 (776 + 8 * aigW) := by
                    rw [show (776#64 : BitVec 64) = BitVec.ofNat 64 776 from rfl,
                      BitVec.add_assoc, ← BitVec.ofNat_add]
                  have hmL_s1 : (arCtxMem workBase s1 ⋆ RwRest) m :=
                    sep_cast hm (by dsimp only [s1] <;> try rw [hs1_ol_alt])
                  have hs1_ol : s1.olit = workBase + BitVec.ofNat 64 (776 + 8 * (M.toNat + 1)) := by
                    dsimp only [s1]; rw [hs1_ol_alt, haigW_nat]
                  have hs1_top : s1.top.toNat = top0Nat := htop0_eq
                  have hs1_aig : s1.aig = workBase + 776#64 := rfl
                  have htail_sp : region (workBase + 776#64) (avail - 776) =
                      (region (workBase + 776#64) (8 * aigW) ⋆
                       (region (workBase + BitVec.ofNat 64 (776 + 8 * aigW)) (4 * O.toNat) ⋆
                        region (workBase + s1.top) (avail - top0Nat))) := by
                    have h1 := region_merge_eq (a := workBase + BitVec.ofNat 64 (776 + 8 * aigW))
                      (n1 := 4 * O.toNat) (n2 := avail - top0Nat)
                      (n := avail - (776 + 8 * aigW)) (by omega) (by omega)
                    have h2 := region_merge_eq (a := workBase + 776#64)
                      (n1 := 8 * aigW) (n2 := avail - (776 + 8 * aigW))
                      (n := avail - 776) (by omega) (by omega)
                    have hadd1 : (workBase + BitVec.ofNat 64 (776 + 8 * aigW)) +
                        BitVec.ofNat 64 (4 * O.toNat) = workBase + s1.top := by
                      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
                      exact congrArg (workBase + ·) (BitVec.eq_of_toNat_eq (by
                        rw [hs1_top, htop0_def, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]))
                    have hadd2 : (workBase + 776#64) + BitVec.ofNat 64 (8 * aigW) =
                        workBase + BitVec.ofNat 64 (776 + 8 * aigW) := by
                      rw [show (776#64 : BitVec 64) = BitVec.ofNat 64 776 from rfl,
                        BitVec.add_assoc, ← BitVec.ofNat_add]
                    rw [hadd1] at h1; rw [hadd2] at h2
                    exact ((congrArg (region (workBase + 776#64) (8 * aigW) ⋆ ·) h1).trans h2).symm
                  have hmL_sp : (region s1.aig (8 * aigW) ⋆
                      (region s1.olit (4 * O.toNat) ⋆ arCtxMem workBase s1 ⋆
                        region (workBase + s1.top) (avail - top0Nat) ⋆
                        region workPtr padNat ⋆ bytes artPtr artBytes ⋆
                        R_vm_rest ⋆ arAigDescMem descPtr hostAigPtr hostOlitPtr M I A O ⋆
                        array64 hostAigPtr aigArr ⋆
                        array (t := i32) hostOlitPtr olit ⋆ R)) m := by
                    dsimp only [RwRest] at hmL_s1
                    rw [htail_sp, ← hs1_aig] at hmL_s1
                    have hs1_ol' : s1.olit = workBase + BitVec.ofNat 64 (776 + 8 * aigW) := by
                      dsimp only [s1]; exact hs1_ol_alt
                    rw [← hs1_ol'] at hmL_s1
                    exact sep_cast hmL_s1 (by ac_rfl)
                  obtain ⟨cxAig, hmL_ca1⟩ := sep_ex_l.mp
                    (sep_mono (fun _ hr => region_to_array_u64 aigW (by omega) hr) hmL_sp)
                  obtain ⟨hcxAig_len, hmL_ca⟩ := sep_pure_l.mp hmL_ca1
                  have hmL_ca' : (region s1.olit (4 * O.toNat) ⋆ (array64 s1.aig cxAig ⋆
                      arCtxMem workBase s1 ⋆ region (workBase + s1.top) (avail - top0Nat) ⋆
                      region workPtr padNat ⋆ bytes artPtr artBytes ⋆
                      R_vm_rest ⋆ arAigDescMem descPtr hostAigPtr hostOlitPtr M I A O ⋆
                      array64 hostAigPtr aigArr ⋆ array (t := i32) hostOlitPtr olit ⋆ R)) m :=
                    sep_cast hmL_ca (by ac_rfl)
                  obtain ⟨cxOlit, hmL_co1⟩ := sep_ex_l.mp
                    (sep_mono (fun _ hr => region_to_array_u32 O.toNat (by omega) hr) hmL_ca')
                  obtain ⟨hcxOlit_len, hmL_co⟩ := sep_pure_l.mp hmL_co1
                  let Rchk : Mem 64 → Prop :=
                    region (workBase + s1.top) (avail - top0Nat) ⋆
                    region workPtr padNat ⋆ bytes artPtr artBytes ⋆
                    R_vm_rest ⋆ arAigDescMem descPtr hostAigPtr hostOlitPtr M I A O ⋆ R
                  have hmL_copy : (arCtxMem workBase s1 ⋆ array64 s1.aig cxAig ⋆
                      array (t := i32) s1.olit cxOlit ⋆
                      array64 hostAigPtr aigArr ⋆
                      array (t := i32) hostOlitPtr olit ⋆ Rchk) m :=
                    sep_cast hmL_co (by dsimp only [Rchk]; ac_rfl)
                  refine solve_aig_copy_to_ctx_loops hs1_aig hs1_ol
                    (haigLen.trans (by rw [haigW_nat])) (hcxAig_len.trans (by rw [haigW_nat]))
                    holLen hcxOlit_len hmL_copy fun m3 hm3 => ?_
                  c0_hstraight
                  apply wp_call_of_spec
                  have hartPtr_toNat : artPtr.toNat = memBase.toNat + artOffNat := by
                    dsimp only [artPtr]
                    rw [BitVec.toNat_add, hart_32, Nat.mod_eq_of_lt (by omega)]
                  have hm3_chk : (arCtxMem workBase s1 ⋆ array64 s1.aig aigArr ⋆
                      array (t := i32) s1.olit olit ⋆
                      region (s1.w + s1.top) (s1.wlen.toNat - s1.top.toNat) ⋆
                      bytes artPtr artBytes ⋆
                      (region workPtr padNat ⋆ R_vm_rest ⋆
                        arAigDescMem descPtr hostAigPtr hostOlitPtr M I A O ⋆
                        array64 hostAigPtr aigArr ⋆
                        array (t := i32) hostOlitPtr olit ⋆ R)) m3 := by
                    dsimp only [Rchk] at hm3
                    rw [show s1.w = workBase from rfl, hav64, hs1_top]
                    exact sep_cast hm3 (by ac_rfl)
                  refine hCheckAig (workBase, artPtr, artLen.setWidth 64, ()) _ _ _
                    ⟨s1, g, aigArr, olit, artBytes,
                      region workPtr padNat ⋆ R_vm_rest ⋆
                        arAigDescMem descPtr hostAigPtr hostOlitPtr M I A O ⋆
                        array64 hostAigPtr aigArr ⋆ array (t := i32) hostOlitPtr olit ⋆ R,
                      hwb_pos, by rw [show s1.w = workBase from rfl, hav64]; omega,
                      by rw [hs1_top, htop0_def, haigW_nat]; rw [hI, hA, hO] at *; omega,
                      by rw [hs1_top, hav64]; exact hav_top0,
                      hs1_aig,
                      by rw [hs1_ol, show s1.w = workBase from rfl, ← hI, ← hA,
                           show I.toNat + 1 + A.toNat = M.toNat + 1 by omega],
                      hAigArr, hM, hI, hA, hO,
                      rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
                      by rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by omega)]
                         exact hartBytes_len.symm,
                      by rw [hartPtr_toNat]; omega, hm3_chk, fun ok m4 hok ⟨s', hm4⟩ => ?_⟩
                  have hm4_all : WasmMemInv true vmCtx memBase memLen' memCap Rhost m4 := by
                    have h1 : (arCtxMem workBase s' ⋆ (region (workBase + 776#64) (avail - 776) ⋆
                        bytes artPtr artBytes ⋆ region workPtr padNat ⋆ R_vm_rest ⋆
                        arAigDescMem descPtr hostAigPtr hostOlitPtr M I A O ⋆
                        array64 hostAigPtr aigArr ⋆
                        array (t := i32) hostOlitPtr olit ⋆ R)) m4 :=
                      sep_cast hm4 (by rw [show s1.w = workBase from rfl, hav64]; ac_rfl)
                    have h2 := sep_mono (P := arCtxMem workBase s') (P' := region workBase 776)
                      (fun _ h => arCtxMem_to_region h) h1
                    have h776_bv : (776#64 : BitVec 64) = BitVec.ofNat 64 776 := rfl
                    have h3 : ((region workBase 776 ⋆
                        region (workBase + BitVec.ofNat 64 776) (avail - 776)) ⋆
                        (region workPtr padNat ⋆ bytes artPtr artBytes ⋆ R_vm_rest ⋆
                          arAigDescMem descPtr hostAigPtr hostOlitPtr M I A O ⋆
                          array64 hostAigPtr aigArr ⋆
                          array (t := i32) hostOlitPtr olit ⋆ R)) m4 := by
                      rw [h776_bv] at h2
                      exact sep_cast h2 (by ac_rfl)
                    rw [region_merge_eq (n := avail) (by omega) (by omega)] at h3
                    have h4 : ((region workPtr padNat ⋆
                        region (workPtr + BitVec.ofNat 64 padNat) avail) ⋆
                        (bytes artPtr artBytes ⋆ R_vm_rest ⋆
                          arAigDescMem descPtr hostAigPtr hostOlitPtr M I A O ⋆
                          array64 hostAigPtr aigArr ⋆ array (t := i32) hostOlitPtr olit ⋆ R)) m4 :=
                      sep_cast h3 (by dsimp only [workBase]; ac_rfl)
                    rw [region_merge_eq (n := workLen.toNat) (by omega) (by omega)] at h4
                    exact collapse_wasm (R' := Rhost) (sep_cast h4 (by dsimp only [Rhost]; ac_rfl))
                  cases ok
                  · refine head_wp_jnz rfl (fun h => by cases h) (fun _ => ?_)
                    c0_hstraight
                    exact hQ 0#64 m4 (fun h => absurd h (by decide)) ⟨memLen', hle_len, hm4_all⟩
                  · refine head_wp_jnz rfl (fun _ => ?_) (fun h => by cases h)
                    c0_hstraight
                    exact hQ 20#64 m4 (fun _ => hspec2 ▸ hok rfl) ⟨memLen', hle_len, hm4_all⟩
              · intro J hJ; c0_hsteps
                exact hJ 776 (0#64, ()) m2 ⟨Nat.zero_le _, rfl, zs0, hzs0,
                  fun k hk => absurd hk (Nat.not_lt_zero _), hm2_arr⟩

private theorem aig_copy_and_call_phase {Γ : T.Env} {Q : Post [i64]} {X : XPost}
    (hWasm : ∀ xs m Q X, wasmSolveAigSpec xs m Q X →
      Γ "arisca_wasm_solve_aig" [i64, i64, i32, i32, i32] [i32, i64, i32] xs m Q X)
    {g : Aig} {aigArr : List (BitVec 64)} {olit : List (BitVec 32)}
    {descPtr vmCtx fuel workPtr workLen hostAigPtr hostOlitPtr : BitVec 64}
    {memBase memLen memCap aigW_bv aigB artOffBv maxArtBv : BitVec 64}
    {M I A O : BitVec 32} {R : Mem 64 → Prop}
    {aigW artOffNat maxArtNat : Nat} {m : Mem 64}
    (_hAigArr : AigArraysRep g aigArr olit)
    (_hI : I.toNat = g.I) (_hA : A.toNat = g.ands.length) (hO : O.toNat = g.outs.length)
    (haigLen : aigArr.length = aigW) (holLen : olit.length = O.toNat)
    (_hIA_eq : I.toNat + A.toNat = M.toNat) (haigW_nat : aigW = M.toNat + 1)
    (haigW_bv : aigW_bv = BitVec.ofNat 64 aigW)
    (haigB_bv : aigB = BitVec.ofNat 64 (8 * aigW))
    (hart_32 : artOffBv.toNat = artOffNat) (_hmax_32 : maxArtBv.toNat = maxArtNat)
    (hart_lt_cap : artOffNat + 16 ≤ memCap.toNat)
    (hin_le_cap : 16 + 8 * aigW + 4 * O.toNat ≤ memCap.toNat)
    (hm0 : WasmMemInv true vmCtx memBase memLen memCap
      (arAigDescMem descPtr hostAigPtr hostOlitPtr M I A O ⋆
        array64 hostAigPtr aigArr ⋆ array (t := i32) hostOlitPtr olit ⋆
        region workPtr workLen.toNat ⋆ R) m)
    (k_post : Val i32 → Val i32 → Expr Val Cont [i64])
    (hk_post : ∀ (status artLen : Val i32) (memLen' : Val i64) (m2 : Mem 64),
      (status = 0#32 ∨ status = 1#32 ∨ status = 2#32) →
      memLen.toNat ≤ memLen'.toNat →
      WasmMemInv true vmCtx memBase memLen' memCap
        (arAigDescMem descPtr hostAigPtr hostOlitPtr M I A O ⋆
          array64 hostAigPtr aigArr ⋆ array (t := i32) hostOlitPtr olit ⋆
          region workPtr workLen.toNat ⋆ R) m2 →
      wp Γ Q X (k_post status artLen) m2) :
    wp Γ Q X (aigCopyCallExpr Val Cont vmCtx fuel memBase hostAigPtr hostOlitPtr
      aigW_bv aigB artOffBv maxArtBv M I A O k_post) m := by
  let Rhost : Mem 64 → Prop :=
    arAigDescMem descPtr hostAigPtr hostOlitPtr M I A O ⋆
    array64 hostAigPtr aigArr ⋆ array (t := i32) hostOlitPtr olit ⋆
    region workPtr workLen.toNat ⋆ R
  dsimp only [aigCopyCallExpr]
  c0_hstraight
  have hm_s0 := hm0.store_w .w32 (ea := 0) (by show 0 + 4 ≤ memCap.toNat; omega) M
  dsimp only [WMemWidth.memTy] at hm_s0
  rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at hm_s0
  rw [wp_store_]
  simp only [Arg.val]
  rw [show memBase + BitVec.ofNat 64 0 * 4#64 = memBase from by c0_bv_omega]
  refine ⟨hm_s0.1, ?_⟩
  have hm0' := hm_s0.2
  c0_hstraight
  have hm_s1 := hm0'.store_w .w32 (ea := 4) (by show 4 + 4 ≤ memCap.toNat; omega) I
  dsimp only [WMemWidth.memTy] at hm_s1
  rw [show BitVec.ofNat 64 4 = 4#64 from rfl] at hm_s1
  rw [wp_store_]
  simp only [Arg.val]
  rw [show memBase + BitVec.ofNat 64 1 * 4#64 = memBase + 4#64 from by c0_bv_omega]
  refine ⟨hm_s1.1, ?_⟩
  have hm0'' := hm_s1.2
  c0_hstraight
  have hm_s2 := hm0''.store_w .w32 (ea := 8) (by show 8 + 4 ≤ memCap.toNat; omega) A
  dsimp only [WMemWidth.memTy] at hm_s2
  rw [show BitVec.ofNat 64 8 = 8#64 from rfl] at hm_s2
  rw [wp_store_]
  simp only [Arg.val]
  rw [show memBase + BitVec.ofNat 64 2 * 4#64 = memBase + 8#64 from by c0_bv_omega]
  refine ⟨hm_s2.1, ?_⟩
  have hm0''' := hm_s2.2
  c0_hstraight
  have hm_s3 := hm0'''.store_w .w32 (ea := 12) (by show 12 + 4 ≤ memCap.toNat; omega) O
  dsimp only [WMemWidth.memTy] at hm_s3
  rw [show BitVec.ofNat 64 12 = 12#64 from rfl] at hm_s3
  rw [wp_store_]
  simp only [Arg.val]
  rw [show memBase + BitVec.ofNat 64 3 * 4#64 = memBase + 12#64 from by c0_bv_omega]
  refine ⟨hm_s3.1, ?_⟩
  have hm_hdr := hm_s3.2
  have hm_sub : WasmMemInv true vmCtx memBase memLen memCap
      (array64 hostAigPtr aigArr ⋆ array (t := i32) hostOlitPtr olit ⋆
        (arAigDescMem descPtr hostAigPtr hostOlitPtr M I A O ⋆
          region workPtr workLen.toNat ⋆ R)) _ :=
    ⟨hm_hdr.1, sep_cast hm_hdr.2 (by ac_rfl)⟩
  rw [haigW_bv, haigB_bv, haigW_nat]
  refine solve_aig_copy_to_wasm_loops (haigLen.trans (by rw [haigW_nat])) holLen
    (by omega) hm_sub fun m1 hm1 => ?_
  c0_hstraight
  apply wp_call_of_spec
  have hm1_restored : WasmMemInv true vmCtx memBase memLen memCap Rhost m1 :=
    ⟨hm1.1, sep_cast hm1.2 (by dsimp only [Rhost]; ac_rfl)⟩
  refine hWasm (vmCtx, fuel, 0#32, artOffBv.setWidth 32, maxArtBv.setWidth 32, ()) _ _ _
    ⟨memBase, memLen, memCap, Rhost, hm1_restored,
      fun ⟨status, _, artLen, _⟩ m2 hpost => ?_⟩
  rcases hpost with ⟨hst, _, memLen', hle_len, hm2⟩
  exact hk_post status artLen memLen' m2 hst hle_len hm2

private theorem aig_pre_wasm_phase {Γ : T.Env} {Q : Post [i64]} {X : XPost}
    {aigArr : List (BitVec 64)} {olit : List (BitVec 32)}
    {descPtr vmCtx workPtr workLen hostAigPtr hostOlitPtr : BitVec 64}
    {memBase memLen memCap avBv : BitVec 64} {M I A O : BitVec 32} {R : Mem 64 → Prop}
    {padNat : Nat} {m : Mem 64}
    (_hw_fit : workPtr.toNat + workLen.toNat < 2 ^ 64)
    (hpad_lt8 : padNat < 8) (hlen_ge : padNat + 776 ≤ workLen.toNat)
    (_hpad_bv : (8#64 - (workPtr &&& 7#64) &&& 7#64) = BitVec.ofNat 64 padNat)
    (hav_bv : avBv = BitVec.ofNat 64 (workLen.toNat - padNat))
    (hm0 : WasmMemInv true vmCtx memBase memLen memCap
      (arAigDescMem descPtr hostAigPtr hostOlitPtr M I A O ⋆
        array64 hostAigPtr aigArr ⋆ array (t := i32) hostOlitPtr olit ⋆
        region workPtr workLen.toNat ⋆ R) m)
    (hQ0 : ∀ m', WasmMemInv true vmCtx memBase memLen memCap
      (arAigDescMem descPtr hostAigPtr hostOlitPtr M I A O ⋆
        array64 hostAigPtr aigArr ⋆ array (t := i32) hostOlitPtr olit ⋆
        region workPtr workLen.toNat ⋆ R) m' → Q (0#64, ()) m')
    (k : Val i64 → Val i64 → Val i64 → Val i64 → Val i64 → Val i64 → Val i64 → Val i64 →
      Expr Val Cont [i64])
    (hk : ∀ (aigW_bv aigB top0Bv artOff maxArt : BitVec 64)
        (aigW top0Nat avail artOffNat maxArtNat : Nat),
      aigW = M.toNat + 1 →
      aigW_bv = BitVec.ofNat 64 aigW →
      aigB = BitVec.ofNat 64 (8 * aigW) →
      top0Nat = 776 + 8 * aigW + 4 * O.toNat →
      top0Bv = 776#64 + 8#64 * (M.setWidth 64 + 1#64) + 4#64 * O.setWidth 64 →
      top0Bv.toNat = top0Nat →
      avail = workLen.toNat - padNat →
      top0Nat ≤ avail →
      M.toNat ≤ 0x3FFFFFF0 →
      I.toNat + A.toNat = M.toNat →
      2 ≤ O.toNat → O.toNat % 2 = 0 → O.toNat ≤ 256 →
      memCap.toNat ≤ 0xFFFFFFFF →
      memBase.toNat + memCap.toNat < 2 ^ 64 →
      16 + 8 * aigW + 4 * O.toNat ≤ memCap.toNat →
      artOff = BitVec.ofNat 64 artOffNat → artOff.toNat = artOffNat →
      artOffNat ≤ memLen.toNat → artOffNat < memCap.toNat →
      artOffNat + 16 ≤ memCap.toNat →
      maxArt = BitVec.ofNat 64 maxArtNat → maxArt.toNat = maxArtNat →
      maxArtNat ≤ memCap.toNat →
      WasmMemInv true vmCtx memBase memLen memCap
        (arAigDescMem descPtr hostAigPtr hostOlitPtr M I A O ⋆
          array64 hostAigPtr aigArr ⋆ array (t := i32) hostOlitPtr olit ⋆
          region workPtr workLen.toNat ⋆ R) m →
      wp Γ Q X (k memBase memLen memCap aigW_bv aigB top0Bv artOff maxArt) m) :
    wp Γ Q X
      (.let_ (op2 (.cmp .ugt i32 .bool) (Arg.var M) (Arg.imm 0x3FFFFFF0#32)) fun ⟨cM, _⟩ =>
      .jnz (Arg.var cM) (.ret (Arg.imm 0#64, ())) <|
      .let_ (op1 (.zext 32 64) (Arg.var I)) fun ⟨I64, _⟩ =>
      .let_ (op1 (.zext 32 64) (Arg.var A)) fun ⟨A64, _⟩ =>
      .let_ (op2 (.add i64) (Arg.var I64) (Arg.var A64)) fun ⟨IA64, _⟩ =>
      .let_ (op1 (.zext 32 64) (Arg.var M)) fun ⟨M64, _⟩ =>
      .let_ (op2 (.cmp .ne i64 .bool) (Arg.var IA64) (Arg.var M64)) fun ⟨cIA, _⟩ =>
      .jnz (Arg.var cIA) (.ret (Arg.imm 0#64, ())) <|
      .let_ (op2 (.cmp .ult i32 .bool) (Arg.var O) (Arg.imm 2#32)) fun ⟨cO0, _⟩ =>
      .jnz (Arg.var cO0) (.ret (Arg.imm 0#64, ())) <|
      .let_ (op2 (.and i32) (Arg.var O) (Arg.imm 1#32)) fun ⟨Om, _⟩ =>
      .let_ (op2 (.cmp .ne i32 .bool) (Arg.var Om) (Arg.imm 0#32)) fun ⟨cO1, _⟩ =>
      .jnz (Arg.var cO1) (.ret (Arg.imm 0#64, ())) <|
      .let_ (op2 (.lshr i32) (Arg.var O) (Arg.imm 1#32)) fun ⟨Oh, _⟩ =>
      .let_ (op2 (.cmp .ugt i32 .bool) (Arg.var Oh) (Arg.imm 128#32)) fun ⟨cO2, _⟩ =>
      .jnz (Arg.var cO2) (.ret (Arg.imm 0#64, ())) <|
      .let_ (op2 (.cmp .eq i64 .bool) (Arg.var hostAigPtr) (Arg.imm 0#64)) fun ⟨cHa, _⟩ =>
      .jnz (Arg.var cHa) (.ret (Arg.imm 0#64, ())) <|
      .let_ (op2 (.cmp .eq i64 .bool) (Arg.var hostOlitPtr) (Arg.imm 0#64)) fun ⟨cHo, _⟩ =>
      .jnz (Arg.var cHo) (.ret (Arg.imm 0#64, ())) <|
      .let_ (op1 (.zext 32 64) (Arg.var M)) fun ⟨M64', _⟩ =>
      .let_ (op2 (.add i64) (Arg.var M64') (Arg.imm 1#64)) fun ⟨aigW, _⟩ =>
      .let_ (op2 (.mul i64) (Arg.imm 8#64) (Arg.var aigW)) fun ⟨aigB, _⟩ =>
      .let_ (op1 (.zext 32 64) (Arg.var O)) fun ⟨O64, _⟩ =>
      .let_ (op2 (.mul i64) (Arg.imm 4#64) (Arg.var O64)) fun ⟨olB, _⟩ =>
      .let_ (op2 (.add i64) (Arg.imm 776#64) (Arg.var aigB)) fun ⟨t0a, _⟩ =>
      .let_ (op2 (.add i64) (Arg.var t0a) (Arg.var olB)) fun ⟨top0, _⟩ =>
      .let_ (op2 (.cmp .ult i64 .bool) (Arg.var avBv) (Arg.var top0)) fun ⟨cAv, _⟩ =>
      .jnz (Arg.var cAv) (.ret (Arg.imm 0#64, ())) <|
      .let_ (op1 (.sext 32 64) (Arg.imm 0#32)) fun ⟨i0, _⟩ =>
      .let_ (op2 (.mul i64) (Arg.var i0) (Arg.imm 8#64)) fun ⟨o0, _⟩ =>
      .let_ (op2 (.add i64) (Arg.var vmCtx) (Arg.var o0)) fun ⟨p0, _⟩ =>
      .load i64 (Arg.var p0) fun memBase =>
      .let_ (op1 (.sext 32 64) (Arg.imm 1#32)) fun ⟨i1, _⟩ =>
      .let_ (op2 (.mul i64) (Arg.var i1) (Arg.imm 8#64)) fun ⟨o1, _⟩ =>
      .let_ (op2 (.add i64) (Arg.var vmCtx) (Arg.var o1)) fun ⟨p1, _⟩ =>
      .load i64 (Arg.var p1) fun memLen =>
      .let_ (op1 (.sext 32 64) (Arg.imm 2#32)) fun ⟨i2, _⟩ =>
      .let_ (op2 (.mul i64) (Arg.var i2) (Arg.imm 8#64)) fun ⟨o2, _⟩ =>
      .let_ (op2 (.add i64) (Arg.var vmCtx) (Arg.var o2)) fun ⟨p2, _⟩ =>
      .load i64 (Arg.var p2) fun memCap =>
      .let_ (op2 (.cmp .eq i64 .bool) (Arg.var memBase) (Arg.imm 0#64)) fun ⟨cMb, _⟩ =>
      .jnz (Arg.var cMb) (.ret (Arg.imm 0#64, ())) <|
      .let_ (op2 (.cmp .ugt i64 .bool) (Arg.var memLen) (Arg.var memCap)) fun ⟨cMl, _⟩ =>
      .jnz (Arg.var cMl) (.ret (Arg.imm 0#64, ())) <|
      .let_ (op2 (.cmp .ugt i64 .bool) (Arg.var memCap) (Arg.imm 0xFFFFFFFF#64)) fun ⟨cMc, _⟩ =>
      .jnz (Arg.var cMc) (.ret (Arg.imm 0#64, ())) <|
      .let_ (op2 (.sub i64) (Arg.imm 0xFFFFFFFFFFFFFFFF#64) (Arg.var memBase)) fun ⟨mSub, _⟩ =>
      .let_ (op2 (.cmp .ugt i64 .bool) (Arg.var memCap) (Arg.var mSub)) fun ⟨cMf, _⟩ =>
      .jnz (Arg.var cMf) (.ret (Arg.imm 0#64, ())) <|
      .let_ (op2 (.add i64) (Arg.imm 16#64) (Arg.var aigB)) fun ⟨in1, _⟩ =>
      .let_ (op2 (.add i64) (Arg.var in1) (Arg.var olB)) fun ⟨inBytes, _⟩ =>
      .let_ (op2 (.cmp .ugt i64 .bool) (Arg.var inBytes) (Arg.var memLen)) fun ⟨cIn, _⟩ =>
      .jnz (Arg.var cIn) (.ret (Arg.imm 0#64, ())) <|
      .let_ (op2 (.sub i64) (Arg.var memLen) (Arg.var inBytes)) fun ⟨remI, _⟩ =>
      .let_ (op2 (.cmp .ult i64 .bool) (Arg.var remI) (Arg.imm 128#64)) fun ⟨c128, _⟩ =>
      .jnz (Arg.var c128) (.ret (Arg.imm 0#64, ())) <|
      .let_ (op2 (.add i64) (Arg.var inBytes) (Arg.imm 7#64)) fun ⟨a7, _⟩ =>
      .let_ (op1 (.not i64) (Arg.imm 7#64)) fun ⟨n7, _⟩ =>
      .let_ (op2 (.and i64) (Arg.var a7) (Arg.var n7)) fun ⟨artOff, _⟩ =>
      .let_ (op2 (.cmp .ugt i64 .bool) (Arg.var artOff) (Arg.var memLen)) fun ⟨cAo, _⟩ =>
      .jnz (Arg.var cAo) (.ret (Arg.imm 0#64, ())) <|
      .let_ (op2 (.sub i64) (Arg.var memLen) (Arg.var artOff)) fun ⟨remW, _⟩ =>
      .let_ (op1 (.sext 32 64) (Arg.imm 1#32)) fun ⟨sh1, _⟩ =>
      .let_ (op2 (.lshr i64) (Arg.var remW) (Arg.var sh1)) fun ⟨halfW, _⟩ =>
      .let_ (op1 (.not i64) (Arg.imm 7#64)) fun ⟨n7', _⟩ =>
      .let_ (op2 (.and i64) (Arg.var halfW) (Arg.var n7')) fun ⟨maxArt, _⟩ =>
      .let_ (op2 (.cmp .ult i64 .bool) (Arg.var maxArt) (Arg.imm 40#64)) fun ⟨cMa, _⟩ =>
      .jnz (Arg.var cMa) (.ret (Arg.imm 0#64, ()))
        (k memBase memLen memCap aigW aigB top0 artOff maxArt)) m := by
  let Rhost : Mem 64 → Prop :=
    arAigDescMem descPtr hostAigPtr hostOlitPtr M I A O ⋆
    array64 hostAigPtr aigArr ⋆ array (t := i32) hostOlitPtr olit ⋆
    region workPtr workLen.toNat ⋆ R
  let aigW := M.toNat + 1
  let avail := workLen.toNat - padNat
  let top0Nat := 776 + 8 * aigW + 4 * O.toNat
  c0_hstraight
  c0_hsplit
  · c0_hstraight; exact hQ0 m hm0
  · have hM_bd : M.toNat ≤ 0x3FFFFFF0 := by omega
    clear hc; c0_hstraight
    refine head_wp_jnz rfl (fun _ => ?_) (fun hc => ?_)
    · c0_hstraight; exact hQ0 m hm0
    · have hIA_eq : I.toNat + A.toNat = M.toNat := by
        have hadd64 : (I.setWidth 64 + A.setWidth 64).toNat = I.toNat + A.toNat := by
          rw [BitVec.toNat_add, BitVec.toNat_setWidth, BitVec.toNat_setWidth,
            Nat.mod_eq_of_lt (by have := I.isLt; omega),
            Nat.mod_eq_of_lt (by have := A.isLt; omega),
            Nat.mod_eq_of_lt (by have := I.isLt; have := A.isLt; omega)]
        have heq := congrArg BitVec.toNat (bne_eq_false_iff_eq.mp hc)
        rw [hadd64, BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by have := M.isLt; omega)] at heq
        exact heq
      clear hc; c0_hstraight
      c0_hsplit
      · c0_hstraight; exact hQ0 m hm0
      · have hO_ge2 : 2 ≤ O.toNat := by omega
        clear hc; c0_hstraight
        c0_hsplit
        · c0_hstraight; exact hQ0 m hm0
        · have hO_even : O.toNat % 2 = 0 := by
            have heq := congrArg BitVec.toNat hc
            rw [BitVec.toNat_and, show (1#32 : BitVec 32).toNat = 1 from rfl,
              show (0#32 : BitVec 32).toNat = 0 from rfl, Nat.and_one_is_mod] at heq
            exact heq
          clear hc; c0_hstraight
          c0_hsplit
          · c0_hstraight; exact hQ0 m hm0
          · have hO_le256 : O.toNat ≤ 256 := by
              simp only [Nat.pow_one] at hc
              omega
            clear hc; c0_hstraight
            c0_hsplit
            · c0_hstraight; exact hQ0 m hm0
            · clear hc; c0_hstraight
              c0_hsplit
              · c0_hstraight; exact hQ0 m hm0
              · clear hc; c0_hstraight
                have haigW_eq : (M.setWidth 64 + 1#64).toNat = aigW := by
                  dsimp only [aigW]
                  rw [BitVec.toNat_add, BitVec.toNat_setWidth,
                    show (1#64 : BitVec 64).toNat = 1 from rfl,
                    Nat.mod_eq_of_lt (by have := M.isLt; omega),
                    Nat.mod_eq_of_lt (by omega)]
                have htop0_eq : (776#64 + 8#64 * (M.setWidth 64 + 1#64) +
                    4#64 * O.setWidth 64).toNat = top0Nat := by
                  rw [BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_mul,
                    haigW_eq, BitVec.toNat_setWidth,
                    Nat.mod_eq_of_lt (by omega : O.toNat < 2 ^ 64),
                    show (776#64 : BitVec 64).toNat = 776 from rfl,
                    show (8#64 : BitVec 64).toNat = 8 from rfl,
                    show (4#64 : BitVec 64).toNat = 4 from rfl]
                  rw [Nat.mod_eq_of_lt (by omega : 8 * aigW < 2 ^ 64),
                    Nat.mod_eq_of_lt (by omega : 4 * O.toNat < 2 ^ 64),
                    Nat.mod_eq_of_lt (by omega : 776 + 8 * aigW < 2 ^ 64),
                    Nat.mod_eq_of_lt (by omega : 776 + 8 * aigW + 4 * O.toNat < 2 ^ 64)]
                refine head_wp_jnz rfl (fun _ => ?_) (fun hc => ?_)
                · c0_hstraight; exact hQ0 m hm0
                · have hav_top0 : top0Nat ≤ avail := by
                    simp only [Arg.val, BitVec.ult, decide_eq_false_iff_not, htop0_eq] at hc
                    rw [hav_bv, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at hc
                    omega
                  clear hc
                  c0_hstraight
                  have hld0 : loadVal m i64 (vmCtx + BitVec.ofNat 64 0 * 8#64) =
                      some memBase := by
                    rw [show vmCtx + BitVec.ofNat 64 0 * 8#64 = vmCtx from by c0_bv_omega]
                    exact loadVal_cell (by decide) hm0.focus_base
                  refine wp_load_of hld0 ?_
                  c0_hstraight
                  have hld1 : loadVal m i64 (vmCtx + BitVec.ofNat 64 1 * 8#64) =
                      some memLen := by
                    rw [show vmCtx + BitVec.ofNat 64 1 * 8#64 = vmCtx + 8#64 from by c0_bv_omega]
                    exact loadVal_cell (by decide) hm0.focus_len
                  refine wp_load_of hld1 ?_
                  c0_hstraight
                  have hld2 : loadVal m i64 (vmCtx + BitVec.ofNat 64 2 * 8#64) =
                      some memCap := by
                    rw [show vmCtx + BitVec.ofNat 64 2 * 8#64 = vmCtx + 16#64 from by c0_bv_omega]
                    exact loadVal_cell (by decide) hm0.focus_cap
                  refine wp_load_of hld2 ?_
                  c0_hstraight
                  c0_hsplit
                  · c0_hstraight; exact hQ0 m hm0
                  · clear hc; c0_hstraight
                    refine head_wp_jnz rfl (fun _ => ?_) (fun _ => ?_)
                    · c0_hstraight; exact hQ0 m hm0
                    · c0_hstraight
                      c0_hsplit
                      · c0_hstraight; exact hQ0 m hm0
                      · have hcap_le32 : memCap.toNat ≤ 0xFFFFFFFF := by omega
                        clear hc; c0_hstraight
                        refine head_wp_jnz rfl (fun _ => ?_) (fun hc => ?_)
                        · c0_hstraight; exact hQ0 m hm0
                        · have hmem_fit : memBase.toNat + memCap.toNat < 2 ^ 64 :=
                            bv64_ult_sub_max_toNat memBase memCap hc
                          clear hc; c0_hstraight
                          let inBytesNat := 16 + 8 * aigW + 4 * O.toNat
                          have hin_eq : (16#64 + 8#64 * (M.setWidth 64 + 1#64) +
                              4#64 * O.setWidth 64).toNat = inBytesNat := by
                            rw [BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_mul,
                              BitVec.toNat_mul, haigW_eq, BitVec.toNat_setWidth,
                              Nat.mod_eq_of_lt (by omega : O.toNat < 2 ^ 64),
                              show (16#64 : BitVec 64).toNat = 16 from rfl,
                              show (8#64 : BitVec 64).toNat = 8 from rfl,
                              show (4#64 : BitVec 64).toNat = 4 from rfl]
                            rw [Nat.mod_eq_of_lt (by omega : 8 * aigW < 2 ^ 64),
                              Nat.mod_eq_of_lt (by omega : 4 * O.toNat < 2 ^ 64),
                              Nat.mod_eq_of_lt (by omega : 16 + 8 * aigW < 2 ^ 64),
                              Nat.mod_eq_of_lt (by omega : 16 + 8 * aigW + 4 * O.toNat < 2 ^ 64)]
                          refine head_wp_jnz rfl (fun _ => ?_) (fun hc => ?_)
                          · c0_hstraight; exact hQ0 m hm0
                          · have hin_le_len : inBytesNat ≤ memLen.toNat := by
                              simp only [Arg.val, BitVec.ult, decide_eq_false_iff_not, hin_eq] at hc
                              omega
                            clear hc; c0_hstraight
                            refine head_wp_jnz rfl (fun _ => ?_) (fun hc => ?_)
                            · c0_hstraight; exact hQ0 m hm0
                            · have hrem_128 : 128 ≤ memLen.toNat - inBytesNat := by
                                simp only [Arg.val] at hc
                                have hsub : (memLen - (16#64 + 8#64 * (M.setWidth 64 + 1#64) +
                                    4#64 * O.setWidth 64)).toNat = memLen.toNat - inBytesNat := by
                                  rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by
                                    rw [hin_eq]; exact hin_le_len)), hin_eq]
                                simp only [BitVec.ult, decide_eq_false_iff_not, hsub,
                                  show (128#64 : BitVec 64).toNat = 128 from rfl] at hc
                                omega
                              clear hc; c0_hstraight
                              let artOffNat := align8 inBytesNat
                              have hart_le_len : artOffNat ≤ memLen.toNat := by
                                dsimp only [artOffNat, inBytesNat] at *; unfold align8; omega
                              have hart_lt_cap : artOffNat < memCap.toNat := by
                                have := hm0.1; dsimp only [artOffNat, inBytesNat] at *
                                unfold align8 at *; omega
                              have hart_eq :
                                  ((16#64 + 8#64 * (M.setWidth 64 + 1#64) +
                                    4#64 * O.setWidth 64 + 7#64) &&& ~~~7#64).toNat =
                                  artOffNat := by
                                have hx : align8 (16#64 + 8#64 * (M.setWidth 64 + 1#64) +
                                    4#64 * O.setWidth 64).toNat < 2 ^ 64 := by
                                  rw [hin_eq]; unfold align8; omega
                                have h1 := bv64_align8_toNat _ hx
                                rwa [hin_eq] at h1
                              refine head_wp_jnz rfl (fun _ => ?_) (fun _ => ?_)
                              · c0_hstraight; exact hQ0 m hm0
                              · c0_hstraight
                                let remWasm := memLen.toNat - artOffNat
                                let maxArtNat :=
                                  ((BitVec.ofNat 64 remWasm >>> 1) &&& ~~~7#64).toNat
                                have hmax_le_rem : maxArtNat ≤ remWasm := by
                                  have h1 := bv64_shr1_and_not7_le (BitVec.ofNat 64 remWasm)
                                  have h2 : (BitVec.ofNat 64 remWasm).toNat = remWasm := by
                                    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
                                  dsimp only [maxArtNat]; omega
                                refine head_wp_jnz rfl (fun _ => ?_) (fun hc => ?_)
                                · c0_hstraight; exact hQ0 m hm0
                                · have hmax_ge40 : 40 ≤ maxArtNat := by
                                    simp only [Arg.val, BitVec.ult, decide_eq_false_iff_not] at hc
                                    have hsub :
                                        (memLen - ((16#64 + 8#64 * (M.setWidth 64 + 1#64) +
                                          4#64 * O.setWidth 64 + 7#64) &&& ~~~7#64)).toNat =
                                        remWasm := by
                                      rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by
                                        rw [hart_eq]; exact hart_le_len)), hart_eq]
                                    have hx2 :
                                        (memLen - ((16#64 + 8#64 * (M.setWidth 64 + 1#64) +
                                          4#64 * O.setWidth 64 + 7#64) &&& ~~~7#64)) =
                                        BitVec.ofNat 64 remWasm := by
                                      apply BitVec.eq_of_toNat_eq
                                      rw [hsub, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
                                    rw [hx2] at hc
                                    change ¬ maxArtNat < (40#64 : BitVec 64).toNat at hc
                                    rw [show (40#64 : BitVec 64).toNat = 40 from rfl] at hc
                                    omega
                                  clear hc
                                  let artOffBv := BitVec.ofNat 64 artOffNat
                                  let maxArtBv := BitVec.ofNat 64 maxArtNat
                                  have hart_bv_eq : ((16#64 + 8#64 * (M.setWidth 64 + 1#64) +
                                      4#64 * O.setWidth 64 + 7#64) &&& ~~~7#64) = artOffBv :=
                                    BitVec.eq_of_toNat_eq (by
                                      rw [hart_eq, BitVec.toNat_ofNat,
                                        Nat.mod_eq_of_lt (by omega)])
                                  have hmax_bv_eq : (((memLen - ((16#64 + 8#64 *
                                      (M.setWidth 64 + 1#64) + 4#64 * O.setWidth 64 + 7#64) &&&
                                      ~~~7#64)) >>> 1) &&& ~~~7#64) = maxArtBv := by
                                    apply BitVec.eq_of_toNat_eq
                                    have hsub : memLen - ((16#64 + 8#64 * (M.setWidth 64 + 1#64) +
                                        4#64 * O.setWidth 64 + 7#64) &&& ~~~7#64) =
                                        BitVec.ofNat 64 remWasm := by
                                      apply BitVec.eq_of_toNat_eq
                                      rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by
                                        rw [hart_eq]; exact hart_le_len)), hart_eq,
                                        BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
                                    rw [hsub, BitVec.toNat_ofNat,
                                      Nat.mod_eq_of_lt (by dsimp only [maxArtNat]; omega)]
                                  have haigW_bv : (M.setWidth 64 + 1#64) =
                                      BitVec.ofNat 64 aigW := by
                                    apply BitVec.eq_of_toNat_eq
                                    rw [haigW_eq, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
                                  have haigB_eq : (8#64 * (M.setWidth 64 + 1#64)) =
                                      BitVec.ofNat 64 (8 * aigW) := by
                                    rw [haigW_bv]; c0_bv_omega
                                  have hmem_in_cap :
                                      16 + 8 * aigW + 4 * O.toNat ≤ memCap.toNat := by
                                    have := hm0.1; omega
                                  have hart16_cap : artOffNat + 16 ≤ memCap.toNat := by
                                    have := hm0.1; dsimp only [artOffNat, inBytesNat] at *
                                    unfold align8 at *; omega
                                  exact hk (M.setWidth 64 + 1#64)
                                    (8#64 * (M.setWidth 64 + 1#64))
                                    (776#64 + 8#64 * (M.setWidth 64 + 1#64) + 4#64 * O.setWidth 64)
                                    ((16#64 + 8#64 * (M.setWidth 64 + 1#64) +
                                      4#64 * O.setWidth 64 + 7#64) &&& ~~~7#64)
                                    (((memLen - ((16#64 + 8#64 * (M.setWidth 64 + 1#64) +
                                      4#64 * O.setWidth 64 + 7#64) &&& ~~~7#64)) >>> 1) &&& ~~~7#64)
                                    aigW top0Nat avail artOffNat maxArtNat
                                    rfl haigW_bv haigB_eq rfl rfl htop0_eq rfl hav_top0
                                    hM_bd hIA_eq hO_ge2 hO_even hO_le256 hcap_le32 hmem_fit
                                    hmem_in_cap hart_bv_eq
                                    (by rw [hart_bv_eq]; dsimp only [artOffBv]
                                        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)])
                                    hart_le_len hart_lt_cap hart16_cap hmax_bv_eq
                                    (by rw [hmax_bv_eq]; dsimp only [maxArtBv]
                                        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)])
                                    (by have := hm0.1; dsimp only [remWasm] at hmax_le_rem
                                        exact Nat.le_trans hmax_le_rem (by omega)) hm0

theorem arisca_solve_and_check_aig_wp (Γ : T.Env)
    (hRd32 : ∀ xs m Q X, arRd32Spec xs m Q X → Γ "ar_rd32" [i64] [i32] xs m Q X)
    (hCheckAig : ∀ xs m Q X, ariscaCheckAigSpec xs m Q X →
      Γ "arisca_check_aig" [i64, i64, i64] [.bool] xs m Q X)
    (hWasm : ∀ xs m Q X, wasmSolveAigSpec xs m Q X →
      Γ "arisca_wasm_solve_aig" [i64, i64, i32, i32, i32] [i32, i64, i32] xs m Q X) :
    ∀ xs m Q X, ariscaSolveAndCheckAigSpec xs m Q X →
      Func.wp Γ arisca_solve_and_check_aig_body xs m Q X := by
  rintro ⟨descPtr, vmCtx, fuel, workPtr, workLen, _⟩ m Q X
    ⟨g, aigArr, olit, hostAigPtr, hostOlitPtr, memBase, memLen, memCap, M, I, A, O, R,
      hAigArr, hM, hI, hA, hO, hm, hQ⟩
  let Rhost : Mem 64 → Prop :=
    arAigDescMem descPtr hostAigPtr hostOlitPtr M I A O ⋆
    array64 hostAigPtr aigArr ⋆ array (t := i32) hostOlitPtr olit ⋆
    region workPtr workLen.toNat ⋆ R
  have hm0 : WasmMemInv true vmCtx memBase memLen memCap Rhost m := hm
  c0_hstraight
  c0_hsplit
  · c0_hstraight; exact hQ 0#64 m (fun h => absurd h (by decide)) ⟨memLen, Nat.le_refl _, hm0⟩
  · clear hc; c0_hstraight
    c0_hsplit
    · c0_hstraight; exact hQ 0#64 m (fun h => absurd h (by decide)) ⟨memLen, Nat.le_refl _, hm0⟩
    · clear hc; c0_hstraight
      c0_hsplit
      · c0_hstraight; exact hQ 0#64 m (fun h => absurd h (by decide)) ⟨memLen, Nat.le_refl _, hm0⟩
      · have hw_ne0 : workPtr ≠ 0#64 := hc; clear hc
        have hw_pos : 0 < workPtr.toNat :=
          Nat.pos_of_ne_zero fun h0 => hw_ne0 (BitVec.eq_of_toNat_eq (by simp [h0]))
        c0_hstraight
        refine head_wp_jnz rfl (fun _ => ?_) (fun hc => ?_)
        · c0_hstraight; exact hQ 0#64 m (fun h => absurd h (by decide)) ⟨memLen, Nat.le_refl _, hm0⟩
        · have hw_fit : workPtr.toNat + workLen.toNat < 2 ^ 64 :=
            bv64_ult_sub_max_toNat workPtr workLen hc
          clear hc; c0_hstraight
          let padNat := (8 - workPtr.toNat % 8) % 8
          have hpad_lt8 : padNat < 8 := Nat.mod_lt _ (by decide)
          have hpad_eq :
              (((8 : BitVec 64) - (workPtr &&& (7 : BitVec 64)) &&& (7 : BitVec 64))).toNat =
                padNat := bv64_pad8_eq workPtr
          have hpad_bv :
              (((8 : BitVec 64) - (workPtr &&& (7 : BitVec 64)) &&& (7 : BitVec 64))) =
                BitVec.ofNat 64 padNat :=
            BitVec.eq_of_toNat_eq (by rw [hpad_eq, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)])
          refine head_wp_jnz rfl (fun _ => ?_) (fun hc => ?_)
          · c0_hstraight; exact hQ 0#64 m (fun h => absurd h (by decide))
              ⟨memLen, Nat.le_refl _, hm0⟩
          · have hlen_ge : padNat + 776 ≤ workLen.toNat := by
              have h776 :
                  (((8 : BitVec 64) - (workPtr &&& (7 : BitVec 64)) &&& (7 : BitVec 64)) +
                    776).toNat = padNat + 776 := by
                rw [BitVec.toNat_add, show ((776 : BitVec 64)).toNat = 776 from rfl,
                  hpad_eq, Nat.mod_eq_of_lt (by omega)]
              dsimp only [Arg.val] at hc
              simp only [BitVec.ult, decide_eq_false_iff_not, h776] at hc
              omega
            clear hc
            have hm_desc : (arAigDescMem descPtr hostAigPtr hostOlitPtr M I A O ⋆
                (cell64 vmCtx memBase ⋆ cell64 (vmCtx + 8#64) memLen ⋆
                  cell64 (vmCtx + 16#64) memCap ⋆ region memBase memCap.toNat ⋆
                  array64 hostAigPtr aigArr ⋆ array (t := i32) hostOlitPtr olit ⋆
                  region workPtr workLen.toNat ⋆ R)) m :=
              sep_cast hm0.2 (by dsimp only [Rhost]; ac_rfl)
            c0_hstraight
            rw [hpad_bv]
            have hav_bv : workLen - BitVec.ofNat 64 padNat =
                BitVec.ofNat 64 (workLen.toNat - padNat) := by
              apply BitVec.eq_of_toNat_eq
              rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by
                rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega)),
                BitVec.toNat_ofNat, BitVec.toNat_ofNat,
                Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
            rw [hav_bv]
            refine aig_pre_wasm_phase hw_fit hpad_lt8 hlen_ge hpad_bv rfl hm0
              (fun m' hm' => hQ 0#64 m' (fun h => absurd h (by decide))
                ⟨memLen, Nat.le_refl _, hm'⟩)
              (fun memBase memLen memCap aigW_bv aigB top0Bv artOff maxArt =>
                aigCopyCallExpr Val Cont vmCtx fuel memBase hostAigPtr hostOlitPtr
                  aigW_bv aigB artOff maxArt M I A O
                  (fun status artLen =>
                    aigPostExpr Val Cont vmCtx memBase memCap hostAigPtr hostOlitPtr
                      (workPtr + BitVec.ofNat 64 padNat)
                      (BitVec.ofNat 64 (workLen.toNat - padNat))
                      aigW_bv aigB top0Bv artOff maxArt M I A O status artLen))
              (fun aigW_bv aigB top0Bv artOff maxArt aigW top0Nat avail
                  artOffNat maxArtNat haigW_nat haigW_bv haigB_bv htop0_def htop0_bv htop0_eq
                  hav_def hav_top0 hM_bd hIA_eq hO_ge2 hO_even hO_le256 hcap_le32 hmem_fit
                  hin_cap hart_bv hart_32 hart_le_len hart_lt_cap hart16_cap hmax_bv hmax_32
                  hmax_lt_cap hm0' => ?_)
            have haigLen : aigArr.length = aigW := by
              rw [hAigArr.aig_len, hI, hA] at *; omega
            have holLen : olit.length = O.toNat := by rw [hAigArr.olit_len, hO]
            refine aig_copy_and_call_phase hWasm hAigArr hI hA hO haigLen holLen
              hIA_eq haigW_nat haigW_bv haigB_bv hart_32 hmax_32
              hart16_cap hin_cap hm0'
              (fun status artLen =>
                aigPostExpr Val Cont vmCtx memBase memCap hostAigPtr hostOlitPtr
                  (workPtr + BitVec.ofNat 64 padNat) (BitVec.ofNat 64 (workLen.toNat - padNat))
                  aigW_bv aigB top0Bv artOff maxArt M I A O status artLen)
              (fun status artLen memLen' m2 hst hle_len hm2 => ?_)
            rw [← hav_def]
            exact aig_post_wasm_phase hRd32 hCheckAig hAigArr hM hI hA hO haigLen holLen
              hO_ge2 hO_even hO_le256 hM_bd hIA_eq hw_pos hw_fit hpad_lt8 hlen_ge haigW_nat
              haigW_bv haigB_bv htop0_def htop0_bv htop0_eq hav_def hav_top0 hcap_le32 hmem_fit
              hart_bv hart_32 hart_le_len hart_lt_cap hmax_bv hmax_32 hmax_lt_cap hle_len hm2 hQ

end

end LeanQbe.T.Examples.Arisca.WasmPilot
