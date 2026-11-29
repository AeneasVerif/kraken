/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Arisca.WasmFull.ProofCommon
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
# WP Soundness Proof for `arisca_full_solve_and_check_aig` (`Arisca.WasmFull.ProofAig`)

Proves `arisca_full_solve_and_check_aig_wp` (`<= std3`, `0` `sorry`, strictly arch-neutral),
covering `spec ∈ {0, 1, 2}` and `in_base = 0x110000` (`"AIG0"`), split into modular phases
(`aig_post_wasm_phase`, `aig_copy_and_call_phase`, `aig_pre_wasm_phase`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Arisca.WasmFull

open Std Std.ExtHashMap
open LeanQbe.T LeanQbe.T.C0Step LeanQbe.T.C0HeadStep
open LeanQbe.T.ProofKit LeanQbe.T.ProofUtil LeanQbe.T.Wasm
open LeanQbe.T.Examples.Arisca LeanQbe.T.Examples.Arisca.Src
open LeanQbe.T.Examples.Arisca.Src.Module
open LeanQbe.T.Examples.Arisca.Proof

public section

private abbrev aigPostExpr (V : Ty → Type) (L : List Ty → Type)
    (spec vmCtx memBase memCap hostAigPtr hostOlitPtr : V i64)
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
  .let_ (op1 (.trunc 64 32) (Arg.var spec)) fun spec32 =>
  .let_ (op2 (.cmp .ne i32 .bool) (Arg.var specW.1) (Arg.var spec32.1)) fun cSp =>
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
    (spec vmCtx fuel memBase hostAigPtr hostOlitPtr : V i64)
    (aigOffBv olitOffBv aigWBv artOffBv maxArtBv : V i64)
    (I A O : V i32) (k_post : V i32 → V i32 → Expr V L [i64]) : Expr V L [i64] :=
  .let_ (op2 (.add i64) (Arg.var memBase) (Arg.imm 0x110000#64)) fun wmHdr =>
  .let_ (op1 (.sext 32 64) (Arg.imm 0#32)) fun z0 =>
  .let_ (op2 (.mul i64) (Arg.var z0.1) (Arg.imm 4#64)) fun o0 =>
  .let_ (op2 (.add i64) (Arg.var wmHdr.1) (Arg.var o0.1)) fun pw0 =>
  .store (t := i32) (Arg.imm 0x30474941#32) (Arg.var pw0.1) <|
  .let_ (op1 (.sext 32 64) (Arg.imm 1#32)) fun z1 =>
  .let_ (op2 (.mul i64) (Arg.var z1.1) (Arg.imm 4#64)) fun o1 =>
  .let_ (op2 (.add i64) (Arg.var wmHdr.1) (Arg.var o1.1)) fun pw1 =>
  .let_ (op1 (.trunc 64 32) (Arg.var spec)) fun sp32 =>
  .store (t := i32) (Arg.var sp32.1) (Arg.var pw1.1) <|
  .let_ (op1 (.sext 32 64) (Arg.imm 2#32)) fun z2 =>
  .let_ (op2 (.mul i64) (Arg.var z2.1) (Arg.imm 4#64)) fun o2 =>
  .let_ (op2 (.add i64) (Arg.var wmHdr.1) (Arg.var o2.1)) fun pw2 =>
  .store (t := i32) (Arg.var I) (Arg.var pw2.1) <|
  .let_ (op1 (.sext 32 64) (Arg.imm 3#32)) fun z3 =>
  .let_ (op2 (.mul i64) (Arg.var z3.1) (Arg.imm 4#64)) fun o3 =>
  .let_ (op2 (.add i64) (Arg.var wmHdr.1) (Arg.var o3.1)) fun pw3 =>
  .store (t := i32) (Arg.var A) (Arg.var pw3.1) <|
  .let_ (op1 (.sext 32 64) (Arg.imm 4#32)) fun z4 =>
  .let_ (op2 (.mul i64) (Arg.var z4.1) (Arg.imm 4#64)) fun o4 =>
  .let_ (op2 (.add i64) (Arg.var wmHdr.1) (Arg.var o4.1)) fun pw4 =>
  .store (t := i32) (Arg.var O) (Arg.var pw4.1) <|
  .let_ (op1 (.sext 32 64) (Arg.imm 5#32)) fun z5 =>
  .let_ (op2 (.mul i64) (Arg.var z5.1) (Arg.imm 4#64)) fun o5 =>
  .let_ (op2 (.add i64) (Arg.var wmHdr.1) (Arg.var o5.1)) fun pw5 =>
  .let_ (op1 (.trunc 64 32) (Arg.var aigOffBv)) fun ao32 =>
  .store (t := i32) (Arg.var ao32.1) (Arg.var pw5.1) <|
  .let_ (op1 (.sext 32 64) (Arg.imm 6#32)) fun z6 =>
  .let_ (op2 (.mul i64) (Arg.var z6.1) (Arg.imm 4#64)) fun o6 =>
  .let_ (op2 (.add i64) (Arg.var wmHdr.1) (Arg.var o6.1)) fun pw6 =>
  .let_ (op1 (.trunc 64 32) (Arg.var olitOffBv)) fun oo32 =>
  .store (t := i32) (Arg.var oo32.1) (Arg.var pw6.1) <|
  .let_ (op1 (.sext 32 64) (Arg.imm 7#32)) fun z7 =>
  .let_ (op2 (.mul i64) (Arg.var z7.1) (Arg.imm 4#64)) fun o7 =>
  .let_ (op2 (.add i64) (Arg.var wmHdr.1) (Arg.var o7.1)) fun pw7 =>
  .store (t := i32) (Arg.imm 0#32) (Arg.var pw7.1) <|
  .let_ (op2 (.add i64) (Arg.var memBase) (Arg.var aigOffBv)) fun b1 =>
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
        (.let_ (op2 (.add i64) (Arg.var memBase) (Arg.var olitOffBv)) fun b2 =>
         .group (sig := [[i32]])
           (fun Js2 => Blocks.cons (ts := [i32]) (fun kj =>
             .let_ (op2 (.cmp .ult i32 .bool) (Arg.var kj.1) (Arg.var O)) fun c2 =>
             .jnz (Arg.var c2.1)
               (.let_ (op1 (.zext 32 64) (Arg.var kj.1)) fun kj64 =>
                .let_ (op2 (.mul i64) (Arg.var kj64.1) (Arg.imm 4#64)) fun o8 =>
                .let_ (op2 (.add i64) (Arg.var b2.1) (Arg.var o8.1)) fun dst2 =>
                .let_ (op1 (.zext 32 64) (Arg.var kj.1)) fun kj64' =>
                .let_ (op2 (.mul i64) (Arg.var kj64'.1) (Arg.imm 4#64)) fun o9 =>
                .let_ (op2 (.add i64) (Arg.var hostOlitPtr) (Arg.var o9.1)) fun src2 =>
                .load i32 (Arg.var src2.1) fun v2 =>
                .store (t := i32) (Arg.var v2) (Arg.var dst2.1)
                  (.let_ (op2 (.add i32) (Arg.var kj.1) (Arg.imm 1#32)) fun kj1 =>
                   .jump Js2.1 (Arg.var kj1.1, ())))
               (.let_ (op1 (.trunc 64 32) (Arg.imm 0x110000#64)) fun ib32 =>
                .let_ (op1 (.trunc 64 32) (Arg.var artOffBv)) fun art32 =>
                .let_ (op1 (.trunc 64 32) (Arg.var maxArtBv)) fun ma32 =>
                .call (as := [i64, i64, i32, i32, i32]) (bs := [i32, i64, i32])
                  "arisca_wasm_solve_aig"
                  (Arg.var vmCtx, Arg.var fuel, Arg.var ib32.1, Arg.var art32.1, Arg.var ma32.1, ())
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
    {descPtr spec vmCtx workPtr workLen hostAigPtr hostOlitPtr : BitVec 64}
    {memBase memLen memLen' memCap aigWBv aigB top0Bv : BitVec 64}
    {M I A O : BitVec 32} {R : Mem 64 → Prop}
    {padNat aigW top0Nat avail artOffNat maxArtNat : Nat}
    {status artLen : BitVec 32} {m2 : Mem 64}
    (hspec_le2 : spec.toNat ≤ 2)
    (hAigArr : AigArraysRep g aigArr olit)
    (hM : M.toNat = g.M) (hI : I.toNat = g.I)
    (hA : A.toNat = g.ands.length) (hO : O.toNat = g.outs.length)
    (haigLen : aigArr.length = aigW) (holLen : olit.length = O.toNat)
    (hO_le256 : O.toNat ≤ 256)
    (hM_bd : M.toNat ≤ 0x3FFFFFF0) (hIA_eq : I.toNat + A.toNat = M.toNat)
    (hw_pos : 0 < workPtr.toNat)
    (hw_fit : workPtr.toNat + workLen.toNat < 2 ^ 64)
    (hpad_lt8 : padNat < 8) (hlen_ge : padNat + 776 ≤ workLen.toNat)
    (haigW_nat : aigW = M.toNat + 1)
    (haigW_eq : aigWBv = BitVec.ofNat 64 aigW)
    (haigB_eq : aigB = BitVec.ofNat 64 (8 * aigW))
    (htop0_def : top0Nat = 776 + 8 * aigW + 4 * O.toNat)
    (htop0_eq : top0Bv.toNat = top0Nat)
    (hav_def : avail = workLen.toNat - padNat) (hav_top0 : top0Nat ≤ avail)
    (hcap_le32 : memCap.toNat ≤ 0xFFFFFFFF) (hmem_fit : memBase.toNat + memCap.toNat < 2 ^ 64)
    {artOffBv maxArtBv : BitVec 64}
    (hart_bv : artOffBv = BitVec.ofNat 64 artOffNat) (hart_32 : artOffBv.toNat = artOffNat)
    (hart_le_len : artOffNat ≤ memLen.toNat) (hart_lt_cap : artOffNat < memCap.toNat)
    (hmax_32 : maxArtBv.toNat = maxArtNat)
    (hle_len : memLen.toNat ≤ memLen'.toNat)
    (hm2 : WasmMemInv true vmCtx memBase memLen' memCap
      (arAigDescMem descPtr hostAigPtr hostOlitPtr M I A O ⋆ array64 hostAigPtr aigArr ⋆
        array (t := i32) hostOlitPtr olit ⋆ region workPtr workLen.toNat ⋆ R) m2)
    (hQ : ∀ ret m', (ret = 20#64 → spec.toNat ≤ 2 ∧ ariscaCircuitProp (spec.setWidth 32) g) →
      (∃ ml' : BitVec 64, memLen.toNat ≤ ml'.toNat ∧ WasmMemInv true vmCtx memBase ml' memCap
        (arAigDescMem descPtr hostAigPtr hostOlitPtr M I A O ⋆ array64 hostAigPtr aigArr ⋆
          array (t := i32) hostOlitPtr olit ⋆ region workPtr workLen.toNat ⋆ R) m') →
      Q (ret, ()) m') :
    wp Γ Q X (aigPostExpr Val Cont spec vmCtx memBase memCap hostAigPtr hostOlitPtr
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
            · have hspec_eq : BitVec.ofNat 32 (wordAt artBytes 2) = spec.setWidth 32 := by
                dsimp only [wordAt]; simpa [BitVec.truncate] using hc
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
              let RwRest : Mem 64 → Prop :=
                region (workBase + 776#64) (avail - 776) ⋆
                region workPtr padNat ⋆ bytes artPtr artBytes ⋆ R_vm_rest ⋆
                arAigDescMem descPtr hostAigPtr hostOlitPtr M I A O ⋆
                array64 hostAigPtr aigArr ⋆ array (t := i32) hostOlitPtr olit ⋆ R
              have hm2_w2 : (region workBase 776 ⋆ RwRest) m2 := by
                rw [show avail = 776 + (avail - 776) by omega, region_split (by omega)] at hm2_w1
                have h776_bv : (776#64 : BitVec 64) = BitVec.ofNat 64 776 := rfl
                exact sep_cast hm2_w1 (by dsimp only [RwRest]; rw [h776_bv]; ac_rfl)
              refine zero_arctx_loop hm2_w2 fun mL hmL_ctx => ?_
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
              refine full_copy_to_ctx_loops hs1_aig hs1_ol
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
                exact hQ 20#64 m4 (fun _ => ⟨hspec_le2, hspec_eq ▸ hok rfl⟩)
                  ⟨memLen', hle_len, hm4_all⟩

private theorem aig_copy_and_call_phase {Γ : T.Env} {Q : Post [i64]} {X : XPost}
    (hWasm : ∀ xs m Q X, wasmSolveAigSpec xs m Q X →
      Γ "arisca_wasm_solve_aig" [i64, i64, i32, i32, i32] [i32, i64, i32] xs m Q X)
    {aigArr : List (BitVec 64)} {olit : List (BitVec 32)}
    {descPtr spec vmCtx fuel workPtr workLen hostAigPtr hostOlitPtr : BitVec 64}
    {memBase memLen memCap aigOffBv olitOffBv aigW_bv artOffBv maxArtBv : BitVec 64}
    {M I A O : BitVec 32} {R : Mem 64 → Prop}
    {aigW : Nat} {m : Mem 64}
    (haigLen : aigArr.length = aigW) (holLen : olit.length = O.toNat)
    (haigW_nat : aigW = M.toNat + 1)
    (haigW_bv : aigW_bv = BitVec.ofNat 64 aigW)
    (hin_cap : 0x110000 + 32 ≤ memCap.toNat)
    (haig_cap : aigOffBv.toNat + 8 * aigW ≤ memCap.toNat)
    (hol_cap : olitOffBv.toNat + 4 * O.toNat ≤ memCap.toNat)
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
    wp Γ Q X (aigCopyCallExpr Val Cont spec vmCtx fuel memBase hostAigPtr hostOlitPtr
      aigOffBv olitOffBv aigW_bv artOffBv maxArtBv I A O k_post) m := by
  let Rhost : Mem 64 → Prop :=
    arAigDescMem descPtr hostAigPtr hostOlitPtr M I A O ⋆
    array64 hostAigPtr aigArr ⋆ array (t := i32) hostOlitPtr olit ⋆
    region workPtr workLen.toNat ⋆ R
  have hcap_lt : memCap.toNat < 2 ^ 64 := memCap.isLt
  have hstoreHdr {m' : Mem 64} (hm' : WasmMemInv true vmCtx memBase memLen memCap Rhost m')
      (k : Nat) (hk : k < 8) (v : BitVec 32) :
      storeOk m' i32 (memBase + 0x110000#64 + BitVec.ofNat 64 k * 4#64) ∧
        WasmMemInv true vmCtx memBase memLen memCap Rhost
          (storeMem m' i32 (memBase + 0x110000#64 + BitVec.ofNat 64 k * 4#64) v) := by
    have hoff : (0x110000#64 + BitVec.ofNat 64 k * 4#64).toNat + 4 ≤ memCap.toNat := by
      have hmul : (BitVec.ofNat 64 k * 4#64).toNat = 4 * k := by
        rw [BitVec.toNat_mul, BitVec.toNat_ofNat, show (4#64 : BitVec 64).toNat = 4 from rfl,
          Nat.mod_eq_of_lt (by omega), Nat.mul_comm, Nat.mod_eq_of_lt (by omega)]
      rw [BitVec.toNat_add, show (0x110000#64 : BitVec 64).toNat = 0x110000 from rfl,
        hmul, Nat.mod_eq_of_lt (by omega)]
      omega
    have hst := wasmMemInv_store32_at hm' (off := 0x110000#64 + BitVec.ofNat 64 k * 4#64) hoff v
    rwa [← BitVec.add_assoc] at hst
  dsimp only [aigCopyCallExpr]
  c0_hstraight
  have h0 := hstoreHdr hm0 0 (by decide) 0x30474941#32
  rw [wp_store_]; simp only [Arg.val]; refine ⟨h0.1, ?_⟩; have hm1 := h0.2
  c0_hstraight
  have h1 := hstoreHdr hm1 1 (by decide) (BitVec.truncate 32 spec)
  rw [wp_store_]; simp only [Arg.val]; refine ⟨h1.1, ?_⟩; have hm2 := h1.2
  c0_hstraight
  have h2 := hstoreHdr hm2 2 (by decide) I
  rw [wp_store_]; simp only [Arg.val]; refine ⟨h2.1, ?_⟩; have hm3 := h2.2
  c0_hstraight
  have h3 := hstoreHdr hm3 3 (by decide) A
  rw [wp_store_]; simp only [Arg.val]; refine ⟨h3.1, ?_⟩; have hm4 := h3.2
  c0_hstraight
  have h4 := hstoreHdr hm4 4 (by decide) O
  rw [wp_store_]; simp only [Arg.val]; refine ⟨h4.1, ?_⟩; have hm5 := h4.2
  c0_hstraight
  have h5 := hstoreHdr hm5 5 (by decide) (BitVec.truncate 32 aigOffBv)
  rw [wp_store_]; simp only [Arg.val]; refine ⟨h5.1, ?_⟩; have hm6 := h5.2
  c0_hstraight
  have h6 := hstoreHdr hm6 6 (by decide) (BitVec.truncate 32 olitOffBv)
  rw [wp_store_]; simp only [Arg.val]; refine ⟨h6.1, ?_⟩; have hm7 := h6.2
  c0_hstraight
  have h7 := hstoreHdr hm7 7 (by decide) 0#32
  rw [wp_store_]; simp only [Arg.val]; refine ⟨h7.1, ?_⟩; have hm_hdr := h7.2
  have hm_sub : WasmMemInv true vmCtx memBase memLen memCap
      (array64 hostAigPtr aigArr ⋆ array (t := i32) hostOlitPtr olit ⋆
        (arAigDescMem descPtr hostAigPtr hostOlitPtr M I A O ⋆
          region workPtr workLen.toNat ⋆ R)) _ :=
    ⟨hm_hdr.1, sep_cast hm_hdr.2 (by dsimp only [Rhost]; ac_rfl)⟩
  rw [haigW_bv, haigW_nat]
  refine full_copy_to_wasm_loops (haigLen.trans (by rw [haigW_nat])) holLen
    (by rw [← haigW_nat]; exact haig_cap) hol_cap hm_sub fun m1 hm1 => ?_
  c0_hstraight
  apply wp_call_of_spec
  have hm1_restored : WasmMemInv true vmCtx memBase memLen memCap Rhost m1 :=
    ⟨hm1.1, sep_cast hm1.2 (by dsimp only [Rhost]; ac_rfl)⟩
  refine hWasm (vmCtx, fuel, (0x110000#64 : BitVec 64).setWidth 32,
      artOffBv.setWidth 32, maxArtBv.setWidth 32, ()) _ _ _
    ⟨memBase, memLen, memCap, Rhost, hm1_restored,
      fun ⟨status, _, artLen, _⟩ m2 hpost => ?_⟩
  rcases hpost with ⟨hst, _, memLen', hle_len, hm2⟩
  exact hk_post status artLen memLen' m2 hst hle_len hm2

private theorem aig_pre_wasm_phase {Γ : T.Env} {Q : Post [i64]} {X : XPost}
    {aigArr : List (BitVec 64)} {olit : List (BitVec 32)}
    {descPtr vmCtx workPtr workLen hostAigPtr hostOlitPtr : BitVec 64}
    {memBase memLen memCap avBv : BitVec 64} {M I A O : BitVec 32} {R : Mem 64 → Prop}
    {padNat : Nat} {m : Mem 64}
    (hpad_lt8 : padNat < 8) (hlen_ge : padNat + 776 ≤ workLen.toNat)
    (hav_bv : avBv = BitVec.ofNat 64 (workLen.toNat - padNat))
    (hM_bd : M.toNat ≤ 0x3FFFFFF0) (hO_le256 : O.toNat ≤ 256)
    (hm0 : WasmMemInv true vmCtx memBase memLen memCap
      (arAigDescMem descPtr hostAigPtr hostOlitPtr M I A O ⋆
        array64 hostAigPtr aigArr ⋆ array (t := i32) hostOlitPtr olit ⋆
        region workPtr workLen.toNat ⋆ R) m)
    (hQ0 : ∀ m', WasmMemInv true vmCtx memBase memLen memCap
      (arAigDescMem descPtr hostAigPtr hostOlitPtr M I A O ⋆
        array64 hostAigPtr aigArr ⋆ array (t := i32) hostOlitPtr olit ⋆
        region workPtr workLen.toNat ⋆ R) m' → Q (0#64, ()) m')
    (k : Val i64 → Val i64 → Val i64 → Val i64 → Val i64 → Val i64 → Val i64 →
      Val i64 → Val i64 → Val i64 → Expr Val Cont [i64])
    (hk : ∀ (aigW_bv aigB top0Bv aigOff olitOff artOff maxArt : BitVec 64)
        (aigW top0Nat avail artOffNat maxArtNat : Nat),
      aigW = M.toNat + 1 →
      aigW_bv = BitVec.ofNat 64 aigW →
      aigB = BitVec.ofNat 64 (8 * aigW) →
      top0Nat = 776 + 8 * aigW + 4 * O.toNat →
      top0Bv.toNat = top0Nat →
      avail = workLen.toNat - padNat →
      top0Nat ≤ avail →
      memCap.toNat ≤ 0xFFFFFFFF →
      memBase.toNat + memCap.toNat < 2 ^ 64 →
      0x110000 + 32 ≤ memCap.toNat →
      aigOff.toNat + 8 * aigW ≤ memCap.toNat →
      olitOff.toNat + 4 * O.toNat ≤ memCap.toNat →
      artOff = BitVec.ofNat 64 artOffNat → artOff.toNat = artOffNat →
      artOffNat ≤ memLen.toNat → artOffNat < memCap.toNat →
      maxArt.toNat = maxArtNat →
      WasmMemInv true vmCtx memBase memLen memCap
        (arAigDescMem descPtr hostAigPtr hostOlitPtr M I A O ⋆
          array64 hostAigPtr aigArr ⋆ array (t := i32) hostOlitPtr olit ⋆
          region workPtr workLen.toNat ⋆ R) m →
      wp Γ Q X
        (k memBase memLen memCap aigW_bv aigB top0Bv aigOff olitOff artOff maxArt) m) :
    wp Γ Q X
      (.let_ (op2 (.cmp .eq i64 .bool) (Arg.var hostAigPtr) (Arg.imm 0#64)) fun ⟨cHa, _⟩ =>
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
      .let_ (op2 (.cmp .ule i64 .bool) (Arg.var memLen) (Arg.imm 0x110000#64)) fun ⟨cIb, _⟩ =>
      .jnz (Arg.var cIb) (.ret (Arg.imm 0#64, ())) <|
      .let_ (op2 (.add i64) (Arg.imm 0x110000#64) (Arg.imm 32#64)) fun ⟨aigOff, _⟩ =>
      .let_ (op2 (.add i64) (Arg.var aigOff) (Arg.var aigB)) fun ⟨olitOff, _⟩ =>
      .let_ (op2 (.add i64) (Arg.var olitOff) (Arg.var olB)) fun ⟨inEnd, _⟩ =>
      .let_ (op2 (.add i64) (Arg.var inEnd) (Arg.imm 7#64)) fun ⟨a7, _⟩ =>
      .let_ (op1 (.not i64) (Arg.imm 7#64)) fun ⟨n7, _⟩ =>
      .let_ (op2 (.and i64) (Arg.var a7) (Arg.var n7)) fun ⟨artOff, _⟩ =>
      .let_ (op2 (.cmp .ugt i64 .bool) (Arg.var artOff) (Arg.var memLen)) fun ⟨cAo, _⟩ =>
      .jnz (Arg.var cAo) (.ret (Arg.imm 0#64, ())) <|
      .let_ (op2 (.sub i64) (Arg.var memLen) (Arg.var artOff)) fun ⟨rem1, _⟩ =>
      .let_ (op2 (.cmp .ult i64 .bool) (Arg.var rem1) (Arg.imm 128#64)) fun ⟨c128, _⟩ =>
      .jnz (Arg.var c128) (.ret (Arg.imm 0#64, ())) <|
      .let_ (op2 (.sub i64) (Arg.var memLen) (Arg.var artOff)) fun ⟨remW, _⟩ =>
      .let_ (op1 (.sext 32 64) (Arg.imm 2#32)) fun ⟨sh2, _⟩ =>
      .let_ (op2 (.lshr i64) (Arg.var remW) (Arg.var sh2)) fun ⟨qW, _⟩ =>
      .let_ (op1 (.not i64) (Arg.imm 7#64)) fun ⟨n7', _⟩ =>
      .let_ (op2 (.and i64) (Arg.var qW) (Arg.var n7')) fun ⟨maxArt0, _⟩ =>
      .group (sig := [[i64]])
        (fun _Jm => Blocks.cons (ts := [i64]) (fun ⟨maxArt, _⟩ =>
          .let_ (op2 (.cmp .ult i64 .bool) (Arg.var maxArt) (Arg.imm 40#64)) fun ⟨cMa, _⟩ =>
          .jnz (Arg.var cMa) (.ret (Arg.imm 0#64, ()))
            (k memBase memLen memCap aigW aigB top0 aigOff olitOff artOff maxArt))
          Blocks.nil)
        (fun Jm =>
          .let_ (op2 (.cmp .ugt i64 .bool) (Arg.var maxArt0) (Arg.imm 0x2000000#64))
            fun ⟨cCap, _⟩ =>
          .jnz (Arg.var cCap)
            (.jump Jm.1 (Arg.imm 0x2000000#64, ()))
            (.jump Jm.1 (Arg.var maxArt0, ())))) m := by
  let aigW := M.toNat + 1
  let avail := workLen.toNat - padNat
  let top0Nat := 776 + 8 * aigW + 4 * O.toNat
  c0_hstraight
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
        clear hc; c0_hstraight
        have hld0 : loadVal m i64 (vmCtx + BitVec.ofNat 64 0 * 8#64) = some memBase := by
          rw [show vmCtx + BitVec.ofNat 64 0 * 8#64 = vmCtx from by c0_bv_omega]
          exact loadVal_cell (by decide) hm0.focus_base
        refine wp_load_of hld0 ?_; c0_hstraight
        have hld1 : loadVal m i64 (vmCtx + BitVec.ofNat 64 1 * 8#64) = some memLen := by
          rw [show vmCtx + BitVec.ofNat 64 1 * 8#64 = vmCtx + 8#64 from by c0_bv_omega]
          exact loadVal_cell (by decide) hm0.focus_len
        refine wp_load_of hld1 ?_; c0_hstraight
        have hld2 : loadVal m i64 (vmCtx + BitVec.ofNat 64 2 * 8#64) = some memCap := by
          rw [show vmCtx + BitVec.ofNat 64 2 * 8#64 = vmCtx + 16#64 from by c0_bv_omega]
          exact loadVal_cell (by decide) hm0.focus_cap
        refine wp_load_of hld2 ?_; c0_hstraight
        c0_hsplit
        · c0_hstraight; exact hQ0 m hm0
        · clear hc; c0_hstraight
          refine head_wp_jnz rfl (fun _ => ?_) (fun _ => ?_)
          · c0_hstraight; exact hQ0 m hm0
          · c0_hstraight; c0_hsplit
            · c0_hstraight; exact hQ0 m hm0
            · have hcap_le32 : memCap.toNat ≤ 0xFFFFFFFF := by omega
              clear hc; c0_hstraight
              refine head_wp_jnz rfl (fun _ => ?_) (fun hc => ?_)
              · c0_hstraight; exact hQ0 m hm0
              · have hmem_fit : memBase.toNat + memCap.toNat < 2 ^ 64 :=
                  bv64_ult_sub_max_toNat memBase memCap hc
                clear hc; c0_hstraight
                refine head_wp_jnz rfl (fun _ => ?_) (fun _ => ?_)
                · c0_hstraight; exact hQ0 m hm0
                · c0_hstraight
                  let aigOffNat := 0x110000 + 32
                  let olitOffNat := aigOffNat + 8 * aigW
                  let inEndNat := olitOffNat + 4 * O.toNat
                  let artOffNat := align8 inEndNat
                  have haigOff_toNat : (0x110000#64 + 32#64 : BitVec 64).toNat = aigOffNat := by
                    decide
                  have holitOff_toNat :
                      (0x110000#64 + 32#64 + 8#64 * (M.setWidth 64 + 1#64)).toNat =
                        olitOffNat := by
                    rw [BitVec.toNat_add, haigOff_toNat, BitVec.toNat_mul, haigW_eq,
                      show (8#64 : BitVec 64).toNat = 8 from rfl,
                      Nat.mod_eq_of_lt (by omega : 8 * aigW < 2 ^ 64),
                      Nat.mod_eq_of_lt (by omega : aigOffNat + 8 * aigW < 2 ^ 64)]
                  have hinEnd_toNat :
                      (0x110000#64 + 32#64 + 8#64 * (M.setWidth 64 + 1#64) +
                        4#64 * O.setWidth 64).toNat = inEndNat := by
                    rw [BitVec.toNat_add, holitOff_toNat, BitVec.toNat_mul, BitVec.toNat_setWidth,
                      show (4#64 : BitVec 64).toNat = 4 from rfl,
                      Nat.mod_eq_of_lt (by omega : O.toNat < 2 ^ 64),
                      Nat.mod_eq_of_lt (by omega : 4 * O.toNat < 2 ^ 64),
                      Nat.mod_eq_of_lt (by omega : olitOffNat + 4 * O.toNat < 2 ^ 64)]
                  have hart_eq :
                      ((0x110000#64 + 32#64 + 8#64 * (M.setWidth 64 + 1#64) +
                        4#64 * O.setWidth 64 + 7#64) &&& ~~~7#64).toNat = artOffNat := by
                    have hx : align8 (0x110000#64 + 32#64 + 8#64 * (M.setWidth 64 + 1#64) +
                        4#64 * O.setWidth 64).toNat < 2 ^ 64 := by
                      rw [hinEnd_toNat]; unfold align8; omega
                    have h1 := bv64_align8_toNat _ hx
                    rwa [hinEnd_toNat] at h1
                  refine head_wp_jnz rfl (fun _ => ?_) (fun hc => ?_)
                  · c0_hstraight; exact hQ0 m hm0
                  · have hart_le_len : artOffNat ≤ memLen.toNat := by
                      simp only [Arg.val, BitVec.ult, decide_eq_false_iff_not, hart_eq] at hc
                      omega
                    clear hc; c0_hstraight
                    refine head_wp_jnz rfl (fun _ => ?_) (fun hc => ?_)
                    · c0_hstraight; exact hQ0 m hm0
                    · have hrem_128 : 128 ≤ memLen.toNat - artOffNat := by
                        simp only [Arg.val] at hc
                        have hsub : (memLen - ((0x110000#64 + 32#64 + 8#64 *
                            (M.setWidth 64 + 1#64) + 4#64 * O.setWidth 64 + 7#64) &&&
                            ~~~7#64)).toNat = memLen.toNat - artOffNat := by
                          rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by
                            rw [hart_eq]; exact hart_le_len)), hart_eq]
                        simp only [BitVec.ult, decide_eq_false_iff_not, hsub,
                          show (128#64 : BitVec 64).toNat = 128 from rfl] at hc
                        omega
                      clear hc; c0_hstraight
                      have hlen_le_cap := hm0.1
                      have hart_lt_cap : artOffNat < memCap.toNat := by omega
                      have hin_le_art : inEndNat ≤ artOffNat := align8_ge inEndNat
                      have haigW_bv : (M.setWidth 64 + 1#64) = BitVec.ofNat 64 aigW := by
                        apply BitVec.eq_of_toNat_eq
                        rw [haigW_eq, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
                      have haigB_eq : (8#64 * (M.setWidth 64 + 1#64)) =
                          BitVec.ofNat 64 (8 * aigW) := by
                        rw [haigW_bv]; c0_bv_omega
                      have hart_bv_eq : ((0x110000#64 + 32#64 + 8#64 * (M.setWidth 64 + 1#64) +
                          4#64 * O.setWidth 64 + 7#64) &&& ~~~7#64) = BitVec.ofNat 64 artOffNat :=
                        BitVec.eq_of_toNat_eq (by
                          rw [hart_eq, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)])
                      refine wp_join_group (fun _ m' => m' = m) ?_ ?_
                      · intro _Jm ⟨maxArt, _⟩ m' hm'
                        subst m'
                        c0_hstraight
                        refine head_wp_jnz rfl (fun _ => ?_) (fun _ => ?_)
                        · c0_hstraight; exact hQ0 m hm0
                        · exact hk (M.setWidth 64 + 1#64) (8#64 * (M.setWidth 64 + 1#64))
                            (776#64 + 8#64 * (M.setWidth 64 + 1#64) + 4#64 * O.setWidth 64)
                            (0x110000#64 + 32#64)
                            (0x110000#64 + 32#64 + 8#64 * (M.setWidth 64 + 1#64))
                            ((0x110000#64 + 32#64 + 8#64 * (M.setWidth 64 + 1#64) +
                              4#64 * O.setWidth 64 + 7#64) &&& ~~~7#64)
                            maxArt aigW top0Nat avail artOffNat maxArt.toNat
                            rfl haigW_bv haigB_eq rfl htop0_eq rfl hav_top0
                            hcap_le32 hmem_fit
                            (by dsimp only [aigOffNat, olitOffNat, inEndNat] at *; omega)
                            (by rw [haigOff_toNat]
                                dsimp only [aigOffNat, olitOffNat, inEndNat] at *; omega)
                            (by rw [holitOff_toNat]
                                dsimp only [aigOffNat, olitOffNat, inEndNat] at *; omega)
                            hart_bv_eq hart_eq hart_le_len hart_lt_cap rfl hm0
                      · intro Jm hJm
                        c0_hstraight
                        refine head_wp_jnz rfl (fun _ => ?_) (fun _ => ?_)
                        · c0_hsteps; exact hJm (0x2000000#64, ()) m rfl
                        · c0_hsteps; exact hJm (_, ()) m rfl

theorem arisca_full_solve_and_check_aig_wp (Γ : T.Env)
    (hRd32 : ∀ xs m Q X, arRd32Spec xs m Q X → Γ "ar_rd32" [i64] [i32] xs m Q X)
    (hCheckAig : ∀ xs m Q X, ariscaCheckAigSpec xs m Q X →
      Γ "arisca_check_aig" [i64, i64, i64] [.bool] xs m Q X)
    (hWasm : ∀ xs m Q X, wasmSolveAigSpec xs m Q X →
      Γ "arisca_wasm_solve_aig" [i64, i64, i32, i32, i32] [i32, i64, i32] xs m Q X) :
    ∀ xs m Q X, ariscaFullSolveAndCheckAigSpec xs m Q X →
      Func.wp Γ arisca_full_solve_and_check_aig_body xs m Q X := by
  rintro ⟨descPtr, spec, vmCtx, fuel, workPtr, workLen, _⟩ m Q X
    ⟨g, aigArr, olit, hostAigPtr, hostOlitPtr, memBase, memLen, memCap, M, I, A, O, R,
      hAigArr, hM, hI, hA, hO, hm, hQ⟩
  let Rhost : Mem 64 → Prop :=
    arAigDescMem descPtr hostAigPtr hostOlitPtr M I A O ⋆
    array64 hostAigPtr aigArr ⋆ array (t := i32) hostOlitPtr olit ⋆
    region workPtr workLen.toNat ⋆ R
  have hm0 : WasmMemInv true vmCtx memBase memLen memCap Rhost m := hm
  have hQ0 : ∀ m', WasmMemInv true vmCtx memBase memLen memCap Rhost m' → Q (0#64, ()) m' :=
    fun m' hm' => hQ 0#64 m' (fun h => absurd h (by decide)) ⟨memLen, Nat.le_refl _, hm'⟩
  c0_hstraight
  c0_hsplit
  · c0_hstraight; exact hQ0 m hm0
  · clear hc; c0_hstraight
    c0_hsplit
    · c0_hstraight; exact hQ0 m hm0
    · clear hc; c0_hstraight
      c0_hsplit
      · c0_hstraight; exact hQ0 m hm0
      · have hw_ne0 : workPtr ≠ 0#64 := hc; clear hc
        have hw_pos : 0 < workPtr.toNat :=
          Nat.pos_of_ne_zero fun h0 => hw_ne0 (BitVec.eq_of_toNat_eq (by simp [h0]))
        c0_hstraight
        c0_hsplit
        · c0_hstraight; exact hQ0 m hm0
        · have hspec_le2 : spec.toNat ≤ 2 := by
            rw [show (2 : BitVec 64).toNat = 2 from rfl] at hc; omega
          clear hc; c0_hstraight
          refine head_wp_jnz rfl (fun _ => ?_) (fun hc => ?_)
          · c0_hstraight; exact hQ0 m hm0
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
              BitVec.eq_of_toNat_eq
                (by rw [hpad_eq, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)])
            refine head_wp_jnz rfl (fun _ => ?_) (fun hc => ?_)
            · c0_hstraight; exact hQ0 m hm0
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
              c0_hsplit
              · c0_hstraight; exact hQ0 m hm0
              · have hM_bd : M.toNat ≤ 0x3FFFFFF0 := by
                  rw [show (0x3FFFFFF0 : BitVec 32).toNat = 0x3FFFFFF0 from rfl] at hc; omega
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
                    rw [hadd64, BitVec.toNat_setWidth,
                      Nat.mod_eq_of_lt (by have := M.isLt; omega)] at heq
                    exact heq
                  clear hc
                  rw [hpad_bv]
                  have hav_bv : workLen - BitVec.ofNat 64 padNat =
                      BitVec.ofNat 64 (workLen.toNat - padNat) := by
                    apply BitVec.eq_of_toNat_eq
                    rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by
                      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega)),
                      BitVec.toNat_ofNat, BitVec.toNat_ofNat,
                      Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
                  rw [hav_bv]
                  refine wp_join_group (fun _ m' => m' = m ∧ O.toNat ≤ 256) ?_ ?_
                  · intro J _ m' ⟨hm', hO_le256⟩
                    subst m'
                    refine aig_pre_wasm_phase hpad_lt8 hlen_ge rfl hM_bd hO_le256 hm0 hQ0
                      (fun memBase memLen memCap aigW_bv aigB top0Bv aigOff olitOff artOff maxArt =>
                        aigCopyCallExpr Val Cont spec vmCtx fuel memBase hostAigPtr hostOlitPtr
                          aigOff olitOff aigW_bv artOff maxArt I A O
                          (fun status artLen =>
                            aigPostExpr Val Cont spec vmCtx memBase memCap hostAigPtr hostOlitPtr
                              (workPtr + BitVec.ofNat 64 padNat)
                              (BitVec.ofNat 64 (workLen.toNat - padNat))
                              aigW_bv aigB top0Bv artOff maxArt M I A O status artLen))
                      (fun aigW_bv aigB top0Bv aigOff olitOff artOff maxArt aigW top0Nat avail
                          artOffNat maxArtNat haigW_nat haigW_bv haigB_bv htop0_def htop0_eq
                          hav_def hav_top0 hcap_le32 hmem_fit hin_cap haig_cap hol_cap
                          hart_bv hart_32 hart_le_len hart_lt_cap hmax_32 hm0' => ?_)
                    have haigLen : aigArr.length = aigW := by
                      rw [hAigArr.aig_len, hI, hA] at *; omega
                    have holLen : olit.length = O.toNat := by rw [hAigArr.olit_len, hO]
                    refine aig_copy_and_call_phase hWasm haigLen holLen haigW_nat haigW_bv
                      hin_cap haig_cap hol_cap hm0'
                      (fun status artLen =>
                        aigPostExpr Val Cont spec vmCtx memBase memCap hostAigPtr hostOlitPtr
                          (workPtr + BitVec.ofNat 64 padNat)
                          (BitVec.ofNat 64 (workLen.toNat - padNat))
                          aigW_bv aigB top0Bv artOff maxArt M I A O status artLen)
                      (fun status artLen memLen' m2 _ hle_len hm2 => ?_)
                    rw [← hav_def]
                    exact aig_post_wasm_phase hRd32 hCheckAig hspec_le2 hAigArr hM hI hA hO
                      haigLen holLen hO_le256 hM_bd hIA_eq hw_pos hw_fit hpad_lt8 hlen_ge
                      haigW_nat haigW_bv haigB_bv htop0_def htop0_eq hav_def hav_top0 hcap_le32
                      hmem_fit hart_bv hart_32 hart_le_len hart_lt_cap hmax_32 hle_len hm2 hQ
                  · intro J hJ
                    c0_hstraight
                    c0_hsplit
                    · clear hc; c0_hstraight
                      c0_hsplit
                      · c0_hstraight; exact hQ0 m hm0
                      · clear hc; c0_hstraight
                        c0_hsplit
                        · c0_hstraight; exact hQ0 m hm0
                        · have hO_even : O.toNat % 2 = 0 := by
                            have heq := congrArg BitVec.toNat hc
                            rw [BitVec.toNat_and, show (1 : BitVec 32).toNat = 1 from rfl,
                              show (0 : BitVec 32).toNat = 0 from rfl, Nat.and_one_is_mod] at heq
                            exact heq
                          clear hc; c0_hstraight
                          c0_hsplit
                          · c0_hstraight; exact hQ0 m hm0
                          · have hO256 : O.toNat ≤ 256 := by
                              simp only [Nat.pow_one, show (128 : BitVec 32).toNat = 128 from rfl]
                                at hc
                              omega
                            c0_hsteps; exact hJ () m ⟨rfl, hO256⟩
                    · clear hc; c0_hstraight
                      c0_hsplit
                      · c0_hstraight; exact hQ0 m hm0
                      · clear hc; c0_hstraight
                        c0_hsplit
                        · c0_hstraight; exact hQ0 m hm0
                        · clear hc; c0_hstraight
                          c0_hsplit
                          · c0_hstraight; exact hQ0 m hm0
                          · clear hc; c0_hstraight
                            c0_hsplit
                            · c0_hstraight; exact hQ0 m hm0
                            · have hO256 : O.toNat ≤ 256 := by
                                rw [show (128 : BitVec 32).toNat = 128 from rfl] at hc; omega
                              c0_hsteps; exact hJ () m ⟨rfl, hO256⟩

end

end LeanQbe.T.Examples.Arisca.WasmFull
