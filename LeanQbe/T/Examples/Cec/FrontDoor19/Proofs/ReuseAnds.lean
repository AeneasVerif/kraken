/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanQbe Contributors
-/
module

public import LeanQbe.T.Examples.Cec.FrontDoor19.Spec.Inv
public import LeanQbe.T.Examples.Cec.FrontDoor19.Spec.StepMiter
public import LeanQbe.T.Examples.Cec.FrontDoor.Spec.Header
public import LeanQbe.T.Examples.Cec.FrontDoor.Spec.Inv
public import LeanQbe.T.Examples.Cec.FrontDoor.Src.ParseAiger
import LeanQbe.T.Examples.Cec.FrontDoor19.Proofs.ReuseParse
import LeanQbe.T.Examples.Cec.FrontDoor.Proofs.ParseAigerEnd
import LeanQbe.T.Logic.FrameCalc.C0Stepper

/-!
# FrontDoor19 — Reuse `fd_emit_ands` WP Proof

Proves `fd19_emit_ands_wp : fd19EmitAndsSpec xs m Q X → Func.wp Γ fd_emit_ands_body xs m Q X`
against real AIGER 1.9 byte buffers (`Fd19InitOk`), reusing `fd_emit_ands_body`,
`fd_pvarint_wp`, `fd_wr32_wp`, `fd_remap_gold_lit_wp`, `fd_remap_impl_lit_wp`,
and the arena helpers from `FrontDoor.Proofs.ParseAigerEnd` / `ReuseParse`.
-/

namespace LeanQbe.T.Examples.Cec.FrontDoor19.Proofs

set_option framecalc.check true

open LeanQbe.T
open LeanQbe.T.Examples.Cec.Seq
open LeanQbe.T.Examples.Cec.Ref
open LeanQbe.T.Examples.Cec.Spec
open LeanQbe.T.Examples.Cec.FrontDoor.Spec
open LeanQbe.T.Examples.Cec.FrontDoor.Src.ParseAiger
open LeanQbe.T.Examples.Cec.FrontDoor.Proofs
open LeanQbe.T.Examples.Cec.FrontDoor19.Spec

private theorem lift2_sub32 (a b : BitVec 32) :
    lift2 (fun {_} x1 x2 => x1 - x2) (fun x1 x2 => x1 ^^ x2) i32 a b = a - b := rfl

private theorem bv64_base_slot_eq (wp : BitVec 64) (baseOff : Nat) (j : BitVec 32)
    (jNat : Nat) (hj : j.toNat = jNat) :
    (wp + BitVec.ofNat 64 baseOff) + 8#64 * BitVec.setWidth 64 j =
      wp + BitVec.ofNat 64 (baseOff + 8 * jNat) := by
  subst hj
  have hMul : 8#64 * BitVec.setWidth 64 j = BitVec.ofNat 64 (8 * j.toNat) := by
    apply BitVec.eq_of_toNat_eq
    have h8j : 8 * j.toNat < 2 ^ 64 :=
      Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_left j.isLt (by decide)) (by decide)
    simp [BitVec.toNat_mul, BitVec.toNat_setWidth, Nat.mod_eq_of_lt h8j]
  rw [hMul, BitVec.add_assoc, ← BitVec.ofNat_add]

private theorem u32sLE_pair_append {α : Type} (f : α → UInt32 × UInt32) (xs : Array α) (x : α)
    (v1 v0 : BitVec 32)
    (hv1 : v1.toNat = (f x).1.toNat) (hv0 : v0.toNat = (f x).2.toNat) :
    u32sLE (List.flatMap (fun g => [g.1.toNat, g.2.toNat]) (List.map f xs.toList)) ++
        (u32LE v1.toNat ++ u32LE v0.toNat) =
      u32sLE (List.flatMap (fun g => [g.1.toNat, g.2.toNat])
        (List.map f (xs.push x).toList)) := by
  simp only [u32sLE, Array.toList_push, List.map_append, List.map_cons, List.map_nil,
    List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil, hv1, hv0]

private def fd19AndsRest (s : FdCtxState) (cxPtr : BitVec 64) (cec2Len : Nat)
    (lnxt0 out0 lnxt1 out1 : List (BitVec 32)) (R : Mem 64 → Prop) : Mem 64 → Prop :=
  have off := align8Nat s.cec2_len.toNat
  have szPi := align8Nat (4 * s.I0.toNat)
  have szR1 := align8Nat (4 * s.L1.toNat)
  have szL0 := align8Nat (4 * s.L0.toNat)
  have szO0 := align8Nat (4 * s.O0.toNat)
  have scrEnd := s.work_ptr.toNat + off + szPi + szR1 + szL0 + szO0 + szR1 + szO0
  region (s.work_ptr + BitVec.ofNat 64 cec2Len) (off - cec2Len) ⋆
    (region (s.pi_val + BitVec.ofNat 64 (4 * s.I0.toNat)) (szPi - 4 * s.I0.toNat) ⋆
      (region (s.remap1_latch + BitVec.ofNat 64 (4 * s.L1.toNat)) (szR1 - 4 * s.L1.toNat) ⋆
        (array (t := i32) s.lnxt0 lnxt0 ⋆
          (region (s.lnxt0 + BitVec.ofNat 64 (4 * s.L0.toNat)) (szL0 - 4 * s.L0.toNat) ⋆
            (array (t := i32) s.out0 out0 ⋆
              (region (s.out0 + BitVec.ofNat 64 (4 * s.O0.toNat)) (szO0 - 4 * s.O0.toNat) ⋆
                (array (t := i32) s.lnxt1 lnxt1 ⋆
                  (region (s.lnxt1 + BitVec.ofNat 64 (4 * s.L1.toNat)) (szR1 - 4 * s.L1.toNat) ⋆
                    (array (t := i32) s.out1 out1 ⋆
                      (region (s.out1 + BitVec.ofNat 64 (4 * s.O1.toNat)) (szO0 - 4 * s.O1.toNat) ⋆
                        (region (BitVec.ofNat 64 scrEnd) (cxPtr.toNat - scrEnd) ⋆
                          (region (cxPtr + BitVec.ofNat 64 fdCtxBytesNat)
                            (s.work_ptr.toNat + s.work_cap.toNat -
                              (cxPtr.toNat + fdCtxBytesNat)) ⋆
                            R))))))))))))

private theorem fd19Ands_unpack {s : FdCtxState} {cxPtr : BitVec 64}
    {aig0Bs aig1Bs cec2Bs : List UInt8}
    {piVal r1Latch lnxt0 out0 lnxt1 out1 : List (BitVec 32)}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (bytesMem s.aig0_ptr aig0Bs ⋆ bytesMem s.aig1_ptr aig1Bs ⋆
      fdArenaMem s cxPtr cec2Bs piVal r1Latch lnxt0 out0 lnxt1 out1 ⋆ R) m) :
    (fdCtxMem cxPtr s ⋆ (bytesMem s.aig0_ptr aig0Bs ⋆ (bytesMem s.aig1_ptr aig1Bs ⋆
      (bytesMem s.work_ptr cec2Bs ⋆ (array (t := i32) s.pi_val piVal ⋆
        (array (t := i32) s.remap1_latch r1Latch ⋆
          fd19AndsRest s cxPtr cec2Bs.length lnxt0 out0 lnxt1 out1 R)))))) m := by
  dsimp only [fdArenaMem, fd19AndsRest] at hm ⊢
  framecalc

private theorem fd19Ands_pack {s s' : FdCtxState} {cxPtr : BitVec 64}
    {aig0Bs aig1Bs cec2Bs' : List UInt8} {cec2Len : Nat}
    {piVal r1Latch lnxt0 out0 lnxt1 out1 : List (BitVec 32)}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hLen : cec2Bs'.length = cec2Len)
    (hSame : s'.work_ptr = s.work_ptr ∧ s'.work_cap = s.work_cap ∧
      s'.cec2_len = s.cec2_len ∧ s'.pi_val = s.pi_val ∧ s'.remap1_latch = s.remap1_latch ∧
      s'.lnxt0 = s.lnxt0 ∧ s'.out0 = s.out0 ∧ s'.lnxt1 = s.lnxt1 ∧ s'.out1 = s.out1 ∧
      s'.I0 = s.I0 ∧ s'.L0 = s.L0 ∧ s'.O0 = s.O0 ∧ s'.L1 = s.L1 ∧ s'.O1 = s.O1)
    (hm : (fdCtxMem cxPtr s' ⋆ (bytesMem s.aig0_ptr aig0Bs ⋆ (bytesMem s.aig1_ptr aig1Bs ⋆
      (bytesMem s.work_ptr cec2Bs' ⋆ (array (t := i32) s.pi_val piVal ⋆
        (array (t := i32) s.remap1_latch r1Latch ⋆
          fd19AndsRest s cxPtr cec2Len lnxt0 out0 lnxt1 out1 R)))))) m) :
    (bytesMem s.aig0_ptr aig0Bs ⋆ bytesMem s.aig1_ptr aig1Bs ⋆
      fdArenaMem s' cxPtr cec2Bs' piVal r1Latch lnxt0 out0 lnxt1 out1 ⋆ R) m := by
  rcases hSame with ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14⟩
  dsimp only [fdArenaMem, fd19AndsRest] at hm ⊢
  rw [hLen, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14] at ⊢
  framecalc

private def fd19RemapLitBv (isImpl32 lit : BitVec 32)
    (s : FdCtxState) (rm : RMap) : BitVec 32 :=
  if (isImpl32 == 0#32) = true then
    (remapGoldLit s.I0.toNat s.L0.toNat s.n_pi_m.toNat rm.piConsts ⟨lit⟩).toBitVec
  else
    (remapImplLit s.I0.toNat s.L0.toNat s.A0.toNat s.n_pi_m.toNat rm ⟨lit⟩).toBitVec

private def andsRemapGroup (cxPtr : BitVec 64) (isImpl32 lit : BitVec 32)
    (k : Tup Val [i32] → Expr Val Cont [Ty.bool]) : Expr Val Cont [Ty.bool] :=
  Expr.group
    (fun (_ : Tup Cont [[i32]]) => Blocks.cons k Blocks.nil)
    fun Js =>
    Expr.let_ { sig := [i32, i32], code := OpCode.cmp CmpOp.eq i32 Ty.bool (by simp),
                args := (Arg.var isImpl32, Arg.imm 0, ()) } fun p =>
      Expr.jnz (Arg.var p.fst)
        (Expr.call "fd_remap_gold_lit" (as := [i64, i32]) (bs := [i32])
          (Arg.var cxPtr, Arg.var lit, ()) fun (pr : Tup Val [i32]) =>
          Expr.jump Js.fst (Arg.var pr.fst, ()))
        (Expr.call "fd_remap_impl_lit" (as := [i64, i32]) (bs := [i32])
          (Arg.var cxPtr, Arg.var lit, ()) fun (pr : Tup Val [i32]) =>
          Expr.jump Js.fst (Arg.var pr.fst, ()))

private theorem fd19_emit_ands_remap_wp (Γ : Env)
    (hRG : Γ.Has "fd_remap_gold_lit" fdRemapGoldLitSpec)
    (hRI : Γ.Has "fd_remap_impl_lit" fdRemapImplLitSpec)
    (cxPtr : BitVec 64) (isImpl32 lit : BitVec 32)
    (s : FdCtxState) (piVal r1Latch : List (BitVec 32))
    (rm : RMap) (Rrem : Mem 64 → Prop)
    (hRmWf : rm.Wf s.I0.toNat s.L0.toNat s.L1.toNat)
    (hPiEq : piVal = fdPiValList rm s.I0.toNat)
    (hR1Eq : r1Latch = fdRemap1LatchList s.I0.toNat s.L0.toNat rm)
    (hM0Eq : s.M0.toNat = s.I0.toNat + s.L0.toNat + s.A0.toNat)
    (hM1Eq : s.M1.toNat = s.I0.toNat + s.L1.toNat + s.A1.toNat)
    (hNPiM : s.n_pi_m.toNat = s.I0.toNat + s.L0.toNat + rm.nFree)
    (hNodes : s.n_pi_m.toNat + 1 + (s.A0.toNat + s.A1.toNat) < fdCecMaxNodesNat)
    (hLitBd : lit.toNat / 2 ≤ if (isImpl32 == 0#32) = true then s.M0.toNat else s.M1.toNat)
    (k : Tup Val [i32] → Expr Val Cont [Ty.bool])
    (Q : Post [Ty.bool]) (X : XPost) (m : Mem 64)
    (hm : (fdCtxMem cxPtr s ⋆ array (t := i32) s.pi_val piVal ⋆
      array (t := i32) s.remap1_latch r1Latch ⋆ Rrem) m)
    (hK : wp Γ Q X (k (fd19RemapLitBv isImpl32 lit s rm, ())) m) :
    wp Γ Q X (andsRemapGroup cxPtr isImpl32 lit k) m := by
  dsimp only [andsRemapGroup]
  refine wp_join1 (fun (xs : Tup Val [i32]) ml =>
      xs.fst = fd19RemapLitBv isImpl32 lit s rm ∧ ml = m) ?_ ?_
  · intro _ xs ml ⟨hEq, hMl⟩
    rw [hMl]
    change wp Γ Q X (k xs) m
    have hTup : xs = (xs.fst, ()) := by rcases xs with ⟨v, ⟨⟩⟩; rfl
    rw [hTup, hEq]
    exact hK
  · intro J hJ
    apply wp_let_cmp (hm := rfl); · rfl
    rw [liftCmp_eq_i32, wp_jnz]; constructor
    · intro hEqTrue
      dsimp only [Arg.val] at hEqTrue
      have hG : (isImpl32 == 0#32) = true := hEqTrue
      apply wp_call_of_spec; apply hRG
      have hmG : (fdCtxMem cxPtr s ⋆ array (t := i32) s.pi_val (fdPiValList rm s.I0.toNat) ⋆
          (array (t := i32) s.remap1_latch r1Latch ⋆ Rrem)) m := by
        rw [← hPiEq]; framecalc
      refine ⟨s, rm, (array (t := i32) s.remap1_latch r1Latch ⋆ Rrem), ?_, hM0Eq, ?_, ?_, hmG, ?_⟩
      · simpa [hG] using hLitBd
      · omega
      · omega
      · dsimp only [Arg.val]; rw [wp_jump]; apply hJ
        refine ⟨?_, rfl⟩
        simp [fd19RemapLitBv, hG]
    · intro hEqFalse
      dsimp only [Arg.val] at hEqFalse
      have hG : (isImpl32 == 0#32) = false := hEqFalse
      apply wp_call_of_spec; apply hRI
      have hmI : (fdCtxMem cxPtr s ⋆ array (t := i32) s.pi_val (fdPiValList rm s.I0.toNat) ⋆
          array (t := i32) s.remap1_latch
            (fdRemap1LatchList s.I0.toNat s.L0.toNat rm) ⋆ Rrem) m := by
        rw [← hPiEq, ← hR1Eq]; framecalc
      refine ⟨s, rm, Rrem, hRmWf, ?_, hM1Eq, hNPiM, hNodes, hmI, ?_⟩
      · simpa [hG] using hLitBd
      · dsimp only [Arg.val]; rw [wp_jump]; apply hJ
        refine ⟨?_, rfl⟩
        simp [fd19RemapLitBv, hG]

private abbrev andsWriteGateStep (cxPtr baseDst pos2 : BitVec 64)
    (isImpl32 j d0 d1 r032 r132 : BitVec 32) (ok1 : Bool)
    (J : Cont [i64, i32, Ty.bool, i32, i32]) : Expr Val Cont [Ty.bool] :=
  andsRemapGroup cxPtr isImpl32 r132 fun p_24 =>
    andsRemapGroup cxPtr isImpl32 r032 fun p =>
      Expr.let_ { sig := [i32], code := OpCode.zext 32 64, args := (Arg.var j, ()) } fun p_25 =>
        Expr.let_ { sig := [i64, i64], code := OpCode.mul i64,
                    args := (Arg.imm 8, Arg.var p_25.fst, ()) } fun p_26 =>
          Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                      args := (Arg.var baseDst, Arg.var p_26.fst, ()) } fun p_27 =>
            Expr.call "fd_wr32" (as := [i64, i32]) (bs := [])
              (Arg.var p_27.fst, Arg.var p_24.fst, ()) fun (_ : Tup Val []) =>
              Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                          args := (Arg.var p_27.fst, Arg.imm 4, ()) } fun p_29 =>
                Expr.call "fd_wr32" (as := [i64, i32]) (bs := [])
                  (Arg.var p_29.fst, Arg.var p.fst, ()) fun (_ : Tup Val []) =>
                  Expr.let_ { sig := [i32, i32], code := OpCode.add i32,
                              args := (Arg.var j, Arg.imm 1, ()) } fun p_inc =>
                    Expr.jump J (Arg.var pos2, Arg.var p_inc.fst, Arg.var ok1,
                      Arg.var d0, Arg.var d1, ())

private abbrev andsLoopExitGroup (cxPtr : BitVec 64) (pCur : Val i64) (isImpl32 : BitVec 32) :
    Expr Val Cont [Ty.bool] :=
  Expr.group
    (fun (_ : Tup Cont [[]]) => Blocks.cons (fun _ => Expr.ret (Arg.imm true, ())) Blocks.nil)
    fun Js =>
    Expr.let_ { sig := [i32, i32], code := OpCode.cmp CmpOp.eq i32 Ty.bool (by simp),
                args := (Arg.var isImpl32, Arg.imm 0, ()) } fun p_13 =>
      Expr.jnz (Arg.var p_13.fst)
        (Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                     args := (Arg.var cxPtr, Arg.imm 16, ()) } fun p =>
          Expr.store (Arg.var pCur) (Arg.var p.fst) (Expr.jump Js.fst ()))
        (Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                     args := (Arg.var cxPtr, Arg.imm 40, ()) } fun p =>
          Expr.store (Arg.var pCur) (Arg.var p.fst) (Expr.jump Js.fst ()))

private def andsLoopInner (cxPtr bufPtr bufLen : BitVec 64) (isImpl32 : BitVec 32)
    (ibuf32 lbuf32 abuf32 : BitVec 32) (baseDst : BitVec 64)
    (Js : Tup Cont [[i64, i32, Ty.bool, i32, i32]])
    (p_11 : Tup Val [i64, i32, Ty.bool, i32, i32]) : Expr Val Cont [Ty.bool] :=
  Expr.let_ { sig := [i32, i32], code := OpCode.cmp CmpOp.ult i32 Ty.bool (by simp),
              args := (Arg.var p_11.snd.fst, Arg.var abuf32, ()) } fun p_12 =>
    Expr.jnz (Arg.var p_12.fst)
      (Expr.let_ { sig := [i32, i32], code := OpCode.add i32,
                   args := (Arg.var ibuf32, Arg.var lbuf32, ()) } fun p_13 =>
        Expr.let_ { sig := [i32, i32], code := OpCode.add i32,
                     args := (Arg.var p_13.fst, Arg.imm 1, ()) } fun p_14 =>
          Expr.let_ { sig := [i32, i32], code := OpCode.add i32,
                       args := (Arg.var p_14.fst, Arg.var p_11.snd.fst, ()) } fun p_15 =>
            Expr.let_ { sig := [i32, i32], code := OpCode.mul i32,
                         args := (Arg.imm 2, Arg.var p_15.fst, ()) } fun p_16 =>
              Expr.call "fd_pvarint" (as := [i64, i64, i64])
                (Arg.var bufPtr, Arg.var bufLen, Arg.var p_11.fst, ())
                fun (p_17 : Tup Val [Ty.bool, i64, i32]) =>
                Expr.jnz (Arg.var p_17.fst)
                  (Expr.let_ { sig := [i32, i32], code := OpCode.cmp CmpOp.eq i32 Ty.bool (by simp),
                               args := (Arg.var p_17.snd.snd.fst, Arg.imm 0, ()) } fun p_18 =>
                    Expr.jnz (Arg.var p_18.fst) (Expr.ret (Arg.imm false, ()))
                      (Expr.let_ { sig := [i32, i32],
                                   code := OpCode.cmp CmpOp.ugt i32 Ty.bool (by simp),
                                   args := (Arg.var p_17.snd.snd.fst, Arg.var p_16.fst, ()) }
                        fun p_19 =>
                        Expr.jnz (Arg.var p_19.fst) (Expr.ret (Arg.imm false, ()))
                          (Expr.let_ { sig := [i32, i32], code := OpCode.sub i32,
                                       args := (Arg.var p_16.fst, Arg.var p_17.snd.snd.fst, ()) }
                            fun p_20 =>
                            Expr.call "fd_pvarint" (as := [i64, i64, i64])
                              (Arg.var bufPtr, Arg.var bufLen, Arg.var p_17.snd.fst, ())
                              fun (p_21 : Tup Val [Ty.bool, i64, i32]) =>
                              Expr.jnz (Arg.var p_21.fst)
                                (Expr.let_
                                  { sig := [i32, i32],
                                    code := OpCode.cmp CmpOp.ugt i32 Ty.bool (by simp),
                                    args := (Arg.var p_21.snd.snd.fst, Arg.var p_20.fst, ()) }
                                  fun p_22 =>
                                  Expr.jnz (Arg.var p_22.fst) (Expr.ret (Arg.imm false, ()))
                                    (Expr.let_
                                      { sig := [i32, i32], code := OpCode.sub i32,
                                        args := (Arg.var p_20.fst, Arg.var p_21.snd.snd.fst,
                                          ()) } fun p_23 =>
                                      andsWriteGateStep cxPtr baseDst p_21.snd.fst isImpl32
                                        p_11.snd.fst p_17.snd.snd.fst p_21.snd.snd.fst
                                        p_20.fst p_23.fst p_21.fst Js.fst))
                                (Expr.ret (Arg.imm false, ())))))
                  (Expr.ret (Arg.imm false, ())))
      (andsLoopExitGroup cxPtr p_11.fst isImpl32)

private structure AndsLoopSt where
  pCur : BitVec 64
  j : BitVec 32
  okPrev : Bool
  d0Prev : BitVec 32
  d1Prev : BitVec 32
  jNat : Nat
  acc : Array (UInt32 × UInt32)
  curCec2 : List UInt8

private def fd19RemapGate (isGold : Bool) (hdr0 : AigerHdr19) (nPiM : Nat)
    (rm : RMap) (g : UInt32 × UInt32) : UInt32 × UInt32 :=
  if isGold then
    (remapGoldLit hdr0.I hdr0.L nPiM rm.piConsts g.1,
     remapGoldLit hdr0.I hdr0.L nPiM rm.piConsts g.2)
  else
    (remapImplLit hdr0.I hdr0.L hdr0.A nPiM rm g.1,
     remapImplLit hdr0.I hdr0.L hdr0.A nPiM rm g.2)

private def AndsLoopInv (bufPtr cxPtr initPos : BitVec 64) (isImpl32 : BitVec 32)
    (bufBs cec2Bs : List UInt8) (s : FdCtxState) (piVal r1Latch : List (BitVec 32))
    (hdr0 : AigerHdr19) (rm : RMap) (hdrI hdrL hdrA baseOff : Nat)
    (Rloop : Mem 64 → Prop) (st : AndsLoopSt) (ml : Mem 64) : Prop :=
  st.j.toNat = st.jNat ∧
  st.jNat ≤ hdrA ∧
  st.acc.size = st.jNat ∧
  st.curCec2.length = cec2Bs.length ∧
  List.take baseOff st.curCec2 = List.take baseOff cec2Bs ∧
  List.drop (baseOff + 8 * hdrA) st.curCec2 = List.drop (baseOff + 8 * hdrA) cec2Bs ∧
  List.take (8 * st.jNat) (List.drop baseOff st.curCec2) =
    u32sLE (List.flatMap (fun g => [g.1.toNat, g.2.toNat])
      (List.map (fd19RemapGate (isImpl32 == 0#32) hdr0 s.n_pi_m.toNat rm) st.acc.toList)) ∧
  parseAigAndsAux bufBs hdrI hdrL hdrA 0 initPos.toNat #[] =
    parseAigAndsAux bufBs hdrI hdrL hdrA st.jNat st.pCur.toNat st.acc ∧
  (bytesMem bufPtr bufBs ⋆ bytesMem s.work_ptr st.curCec2 ⋆ fdCtxMem cxPtr s ⋆
    array (t := i32) s.pi_val piVal ⋆ array (t := i32) s.remap1_latch r1Latch ⋆ Rloop) ml

private theorem fd19_emit_ands_write_gate_wp (Γ : Env)
    (hWr32 : Γ.Has "fd_wr32" fdWr32Spec)
    (hRG : Γ.Has "fd_remap_gold_lit" fdRemapGoldLitSpec)
    (hRI : Γ.Has "fd_remap_impl_lit" fdRemapImplLitSpec)
    {cxPtr bufPtr initPos baseDst pos2 : BitVec 64}
    {isImpl32 d0 d1 r032 r132 : BitVec 32} {ok1 : Bool}
    {bufBs cec2Bs : List UInt8} {s : FdCtxState}
    {piVal r1Latch : List (BitVec 32)} {hdr0 hdr1 : AigerHdr19} {rm : RMap}
    {hdrI hdrL hdrM hdrA baseOff : Nat} {Rloop : Mem 64 → Prop}
    {st : AndsLoopSt} {ml : Mem 64}
    {J : Cont [i64, i32, Ty.bool, i32, i32]} {Q : Post [Ty.bool]} {X : XPost}
    (hBaseDst : baseDst = s.work_ptr + BitVec.ofNat 64 baseOff)
    (hCecLen : baseOff + 8 * hdrA ≤ cec2Bs.length)
    (hRmWf : rm.Wf s.I0.toNat s.L0.toNat s.L1.toNat)
    (hPiEq : piVal = fdPiValList rm s.I0.toNat)
    (hR1Eq : r1Latch = fdRemap1LatchList s.I0.toNat s.L0.toNat rm)
    (hM0Eq : s.M0.toNat = s.I0.toNat + s.L0.toNat + s.A0.toNat)
    (hM1Eq : s.M1.toNat = s.I0.toNat + s.L1.toNat + s.A1.toNat)
    (hNPiM : s.n_pi_m.toNat = s.I0.toNat + s.L0.toNat + rm.nFree)
    (hNodes : s.n_pi_m.toNat + 1 + (s.A0.toNat + s.A1.toNat) < fdCecMaxNodesNat)
    (hSide : if (isImpl32 == 0#32) = true
      then hdrI = hdr0.I ∧ hdrL = hdr0.L ∧ hdrM = s.M0.toNat ∧ hdrA = hdr0.A ∧ baseOff = 20 ∧
           hdr0.I = s.I0.toNat ∧ hdr0.L = s.L0.toNat
      else hdrI = hdr1.I ∧ hdrL = hdr1.L ∧ hdrM = s.M1.toNat ∧ hdrA = hdr1.A ∧
           hdr0.I = s.I0.toNat ∧ hdr0.L = s.L0.toNat ∧ hdr0.A = s.A0.toNat ∧
           baseOff = 20 + 8 * hdr0.A)
    (hInv : AndsLoopInv bufPtr cxPtr initPos isImpl32 bufBs cec2Bs s piVal r1Latch hdr0 rm
      hdrI hdrL hdrA baseOff Rloop st ml)
    (hUltNat : st.jNat < hdrA) (hUlt32 : st.jNat + 1 < 2 ^ 32)
    (hR0Div : r032.toNat / 2 ≤ hdrM) (hR1Div : r132.toNat / 2 ≤ hdrM)
    (hStepParse : parseAigAndsAux bufBs hdrI hdrL hdrA st.jNat st.pCur.toNat st.acc =
      parseAigAndsAux bufBs hdrI hdrL hdrA (st.jNat + 1) pos2.toNat
        (st.acc.push (⟨r132⟩, ⟨r032⟩)))
    (hRec : ∀ (st' : AndsLoopSt) (m' : Mem 64), hdrA - st'.jNat < hdrA - st.jNat →
      AndsLoopInv bufPtr cxPtr initPos isImpl32 bufBs cec2Bs s piVal r1Latch hdr0 rm
        hdrI hdrL hdrA baseOff Rloop st' m' →
      J (st'.pCur, st'.j, st'.okPrev, st'.d0Prev, st'.d1Prev, ()) m') :
    wp Γ Q X (andsWriteGateStep cxPtr baseDst pos2 isImpl32 st.j d0 d1 r032 r132 ok1 J) ml := by
  rcases hInv with ⟨hJEq, _, hAccSz, hCurLen, hPref, hSuff, hMidEq, hEqParse, hml⟩
  let remapFn := fd19RemapGate (isImpl32 == 0#32) hdr0 s.n_pi_m.toNat rm
  have hR0LitBd : r032.toNat / 2 ≤
      (if (isImpl32 == 0#32) = true then s.M0.toNat else s.M1.toNat) := by
    by_cases hG : (isImpl32 == 0#32) = true
    · simp only [hG, ↓reduceIte] at hSide ⊢; omega
    · simp only [Bool.eq_false_iff.mpr hG, Bool.false_eq_true, ↓reduceIte] at hSide ⊢; omega
  have hR1LitBd : r132.toNat / 2 ≤
      (if (isImpl32 == 0#32) = true then s.M0.toNat else s.M1.toNat) := by
    by_cases hG : (isImpl32 == 0#32) = true
    · simp only [hG, ↓reduceIte] at hSide ⊢; omega
    · simp only [Bool.eq_false_iff.mpr hG, Bool.false_eq_true, ↓reduceIte] at hSide ⊢; omega
  have hmRem : (fdCtxMem cxPtr s ⋆ array (t := i32) s.pi_val piVal ⋆
      array (t := i32) s.remap1_latch r1Latch ⋆
      (bytesMem bufPtr bufBs ⋆ bytesMem s.work_ptr st.curCec2 ⋆ Rloop)) ml := by framecalc
  dsimp only [andsWriteGateStep]
  refine fd19_emit_ands_remap_wp Γ hRG hRI cxPtr isImpl32 r132 s piVal r1Latch rm
    (bytesMem bufPtr bufBs ⋆ bytesMem s.work_ptr st.curCec2 ⋆ Rloop)
    hRmWf hPiEq hR1Eq hM0Eq hM1Eq hNPiM hNodes hR1LitBd _ Q X ml hmRem ?_
  dsimp only []
  refine fd19_emit_ands_remap_wp Γ hRG hRI cxPtr isImpl32 r032 s piVal r1Latch rm
    (bytesMem bufPtr bufBs ⋆ bytesMem s.work_ptr st.curCec2 ⋆ Rloop)
    hRmWf hPiEq hR1Eq hM0Eq hM1Eq hNPiM hNodes hR0LitBd _ Q X ml hmRem ?_
  dsimp only [Arg.val]
  rw [wp_let_zext_eq]; constructor; · decide
  rw [wp_let_mul_eq, lift2_mul64]; dsimp only [Arg.val, Ty.hasFloat]
  simp only [Bool.false_eq_true, ↓reduceIte]
  rw [wp_let_add_eq, lift2_add64]; dsimp only [Arg.val, Ty.hasFloat]
  simp only [Bool.false_eq_true, ↓reduceIte]
  have hDst : baseDst + 8#64 * BitVec.setWidth 64 st.j =
      s.work_ptr + BitVec.ofNat 64 (baseOff + 8 * st.jNat) := by
    rw [hBaseDst]; exact bv64_base_slot_eq s.work_ptr baseOff st.j st.jNat hJEq
  let dst : BitVec 64 := baseDst + 8#64 * BitVec.setWidth 64 st.j
  have hCecBound : baseOff + 8 * hdrA ≤ st.curCec2.length := by rw [hCurLen]; exact hCecLen
  have hmWork : (bytesMem s.work_ptr st.curCec2 ⋆
      (bytesMem bufPtr bufBs ⋆ fdCtxMem cxPtr s ⋆ array (t := i32) s.pi_val piVal ⋆
        array (t := i32) s.remap1_latch r1Latch ⋆ Rloop)) ml := by framecalc using hml
  rcases cec2_slice_for_pair hUltNat hCecBound hDst hmWork with ⟨hM0L, hM1L, hmSl⟩
  apply wp_call_of_spec; apply hWr32
  refine ⟨List.take 4 (List.take 8 (List.drop (baseOff + 8 * st.jNat) st.curCec2)),
    bytesMem (dst + 4#64)
      (List.drop 4 (List.take 8 (List.drop (baseOff + 8 * st.jNat) st.curCec2))) ⋆
      (bytesMem s.work_ptr (List.take (baseOff + 8 * st.jNat) st.curCec2) ⋆
        bytesMem (s.work_ptr + BitVec.ofNat 64 (baseOff + 8 * st.jNat + 8))
          (List.drop (baseOff + 8 * st.jNat + 8) st.curCec2) ⋆
        (bytesMem bufPtr bufBs ⋆ fdCtxMem cxPtr s ⋆ array (t := i32) s.pi_val piVal ⋆
          array (t := i32) s.remap1_latch r1Latch ⋆ Rloop)),
    hM0L, ?_, ?_⟩
  · dsimp only [Arg.val, dst]; framecalc using hmSl
  intro mW0 hmW0; dsimp only [Arg.val] at hmW0
  rw [wp_let_add_eq, lift2_add64]; dsimp only [Arg.val, Ty.hasFloat]
  simp only [Bool.false_eq_true, ↓reduceIte]
  apply wp_call_of_spec; apply hWr32
  refine ⟨List.drop 4 (List.take 8 (List.drop (baseOff + 8 * st.jNat) st.curCec2)),
    bytesMem dst (u32LE (fd19RemapLitBv isImpl32 r132 s rm).toNat) ⋆
      (bytesMem s.work_ptr (List.take (baseOff + 8 * st.jNat) st.curCec2) ⋆
        bytesMem (s.work_ptr + BitVec.ofNat 64 (baseOff + 8 * st.jNat + 8))
          (List.drop (baseOff + 8 * st.jNat + 8) st.curCec2) ⋆
        (bytesMem bufPtr bufBs ⋆ fdCtxMem cxPtr s ⋆ array (t := i32) s.pi_val piVal ⋆
          array (t := i32) s.remap1_latch r1Latch ⋆ Rloop)),
    hM1L, ?_, ?_⟩
  · dsimp only [Arg.val, dst]; framecalc using hmW0
  intro mW1 hmW1; dsimp only [Arg.val] at hmW1
  have hmRej : (bytesMem dst (u32LE (fd19RemapLitBv isImpl32 r132 s rm).toNat) ⋆
      bytesMem (dst + 4#64) (u32LE (fd19RemapLitBv isImpl32 r032 s rm).toNat) ⋆
      (bytesMem s.work_ptr (List.take (baseOff + 8 * st.jNat) st.curCec2) ⋆
        bytesMem (s.work_ptr + BitVec.ofNat 64 (baseOff + 8 * st.jNat + 8))
          (List.drop (baseOff + 8 * st.jNat + 8) st.curCec2) ⋆
        (bytesMem bufPtr bufBs ⋆ fdCtxMem cxPtr s ⋆ array (t := i32) s.pi_val piVal ⋆
          array (t := i32) s.remap1_latch r1Latch ⋆ Rloop))) mW1 := by
    dsimp only [dst]; framecalc using hmW1
  have hmJoined := cec2_rejoin_pair (by omega) hDst hmRej
  let v1 := fd19RemapLitBv isImpl32 r132 s rm
  let v0 := fd19RemapLitBv isImpl32 r032 s rm
  let mid := u32LE v1.toNat ++ u32LE v0.toNat
  have hMidLen : mid.length = 8 := by dsimp only [mid, u32LE]; simp
  rcases cec2_write_pair_props hUltNat hCecBound hMidLen with ⟨hWLen, hWPref, hWSuff, hWMid⟩
  let nextCec2 : List UInt8 :=
    List.take (baseOff + 8 * st.jNat) st.curCec2 ++ mid ++
      List.drop (baseOff + 8 * st.jNat + 8) st.curCec2
  rw [wp_let_add_eq, lift2_add32]; dsimp only [Arg.val, Ty.hasFloat]
  simp only [Bool.false_eq_true, ↓reduceIte, wp_jump]
  have hJP1 : (st.j + 1#32).toNat = st.jNat + 1 := by
    rw [BitVec.toNat_add, hJEq]; simp [Nat.mod_eq_of_lt hUlt32]
  let gNew : UInt32 × UInt32 := (⟨r132⟩, ⟨r032⟩)
  have hv1Eq : v1.toNat = (remapFn gNew).1.toNat := by
    dsimp only [v1, fd19RemapLitBv, remapFn, fd19RemapGate, gNew]
    by_cases hG : (isImpl32 == 0#32) = true
    · simp only [hG, ↓reduceIte] at hSide ⊢
      rcases hSide with ⟨hI0, hL0, _, _, _, hIs0, hLs0⟩
      rw [← hIs0, ← hLs0, ← hI0, ← hL0]; exact fd19_u32_ofBV_toNat _
    · simp only [hG, Bool.false_eq_true, ↓reduceIte] at hSide ⊢
      rcases hSide with ⟨_, _, _, _, hI0, hL0, hA0, _⟩
      rw [← hI0, ← hL0, ← hA0]; exact fd19_u32_ofBV_toNat _
  have hv0Eq : v0.toNat = (remapFn gNew).2.toNat := by
    dsimp only [v0, fd19RemapLitBv, remapFn, fd19RemapGate, gNew]
    by_cases hG : (isImpl32 == 0#32) = true
    · simp only [hG, ↓reduceIte] at hSide ⊢
      rcases hSide with ⟨hI0, hL0, _, _, _, hIs0, hLs0⟩
      rw [← hIs0, ← hLs0, ← hI0, ← hL0]; exact fd19_u32_ofBV_toNat _
    · simp only [hG, Bool.false_eq_true, ↓reduceIte] at hSide ⊢
      rcases hSide with ⟨_, _, _, _, hI0, hL0, hA0, _⟩
      rw [← hI0, ← hL0, ← hA0]; exact fd19_u32_ofBV_toNat _
  have hMidNext :
      List.take (8 * (st.jNat + 1)) (List.drop baseOff nextCec2) =
        u32sLE (List.flatMap (fun g => [g.1.toNat, g.2.toNat])
          (List.map remapFn (st.acc.push gNew).toList)) := by
    rw [hWMid, hMidEq]; exact u32sLE_pair_append remapFn st.acc gNew v1 v0 hv1Eq hv0Eq
  let st' : AndsLoopSt :=
    ⟨pos2, st.j + 1#32, ok1, d0, d1, st.jNat + 1, st.acc.push gNew, nextCec2⟩
  refine hRec st' mW1 (by dsimp only [st']; omega) ⟨hJP1, (by dsimp only [st']; omega),
    by simp [st', hAccSz], hWLen.trans hCurLen, hWPref.trans hPref,
    hWSuff.trans hSuff, hMidNext, hEqParse.trans hStepParse, ?_⟩
  dsimp only [st']; framecalc using hmJoined

private theorem fd19_emit_ands_exit_wp (Γ : Env)
    {cxPtr bufPtr initPos : BitVec 64} {isImpl32 : BitVec 32}
    {bufBs cec2Bs : List UInt8} {s : FdCtxState}
    {piVal r1Latch : List (BitVec 32)} {hdr0 : AigerHdr19} {rm : RMap}
    {hdrI hdrL hdrA baseOff : Nat} {Rloop : Mem 64 → Prop}
    {st : AndsLoopSt} {ml : Mem 64} {Q : Post [Ty.bool]} {X : XPost}
    (hInv : AndsLoopInv bufPtr cxPtr initPos isImpl32 bufBs cec2Bs s piVal r1Latch hdr0 rm
      hdrI hdrL hdrA baseOff Rloop st ml)
    (hJEqA : st.jNat = hdrA)
    (hPost : ∀ (ok : Bool) (s' : FdCtxState) (cec2Bs' : List UInt8) (m' : Mem 64),
      (ok = true → ∃ arr posEnd,
        parseAigAndsAux bufBs hdrI hdrL hdrA 0 initPos.toNat #[] = some (arr, posEnd) ∧
        s' = (if (isImpl32 == 0#32) = true
              then { s with pos0 := BitVec.ofNat 64 posEnd }
              else { s with pos1 := BitVec.ofNat 64 posEnd }) ∧
        List.take baseOff cec2Bs' = List.take baseOff cec2Bs ∧
        List.take (8 * hdrA) (List.drop baseOff cec2Bs') =
          u32sLE (List.flatMap (fun g => [g.1.toNat, g.2.toNat])
            (List.map (fd19RemapGate (isImpl32 == 0#32) hdr0 s.n_pi_m.toNat rm) arr.toList)) ∧
        List.drop (baseOff + 8 * hdrA) cec2Bs' = List.drop (baseOff + 8 * hdrA) cec2Bs) →
      (ok = false → s' = s) →
      cec2Bs'.length = cec2Bs.length →
      (bytesMem bufPtr bufBs ⋆ bytesMem s.work_ptr cec2Bs' ⋆ fdCtxMem cxPtr s' ⋆
        array (t := i32) s.pi_val piVal ⋆ array (t := i32) s.remap1_latch r1Latch ⋆ Rloop) m' →
      Q (ok, ()) m') :
    wp Γ Q X (andsLoopExitGroup cxPtr st.pCur isImpl32) ml := by
  rcases hInv with ⟨_, _, _, hCurLen, hPref, hSuff, hMidEq, hEqParse, hml⟩
  have hDoneParse :
      parseAigAndsAux bufBs hdrI hdrL hdrA 0 initPos.toNat #[] =
        some (st.acc, st.pCur.toNat) := by
    rw [hEqParse, parseAigAndsAux_step]; simp [hJEqA]
  dsimp only [andsLoopExitGroup]
  refine wp_join1 (fun _ ml => ∃ s' m', s' = (if (isImpl32 == 0#32) = true
      then { s with pos0 := st.pCur } else { s with pos1 := st.pCur }) ∧ m' = ml ∧
      (bytesMem bufPtr bufBs ⋆ bytesMem s.work_ptr st.curCec2 ⋆ fdCtxMem cxPtr s' ⋆
        array (t := i32) s.pi_val piVal ⋆ array (t := i32) s.remap1_latch r1Latch ⋆
        Rloop) m') ?_ ?_
  · intro _ _ ml' ⟨s', m', hs', hm'Eq, hm'⟩
    rw [hm'Eq] at hm'
    simp only [Blocks.get, wp_ret]
    refine hPost true s' st.curCec2 ml' ?_
      (fun h => absurd h.symm Bool.false_ne_true) hCurLen hm'
    intro _
    refine ⟨st.acc, st.pCur.toNat, ?_, ?_, hPref, ?_, hSuff⟩
    · simpa [Nat.mod_eq_of_lt st.pCur.isLt] using hDoneParse
    · simp [hs', BitVec.ofNat_toNat]
    · rw [← hJEqA]; exact hMidEq
  · intro Jexit hJexit
    apply wp_let_cmp (hm := rfl); · rfl
    rw [liftCmp_eq_i32, wp_jnz]; constructor
    · intro hG
      have hG' : (isImpl32 == 0#32) = true := by simpa using hG
      rw [wp_let_add_eq, lift2_add64]; dsimp only [Arg.val, Ty.hasFloat]
      simp only [Bool.false_eq_true, ↓reduceIte]
      have hSt := store_fd_u64 2 (by decide) 16 rfl (cx := cxPtr) (s := s) (m := ml)
        (R := bytesMem bufPtr bufBs ⋆ bytesMem s.work_ptr st.curCec2 ⋆
          array (t := i32) s.pi_val piVal ⋆ array (t := i32) s.remap1_latch r1Latch ⋆ Rloop)
        (by framecalc using hml) st.pCur { s with pos0 := st.pCur } rfl rfl
      rw [wp_store]; dsimp only [Arg.val]
      refine ⟨hSt.1, ?_⟩
      rw [wp_jump]; apply hJexit
      have hSt2 := hSt.2
      refine ⟨{ s with pos0 := st.pCur }, _, by simp [hG'], rfl, ?_⟩
      framecalc using hSt2
    · intro hI'
      have hI'' : (isImpl32 == 0#32) = false := by simpa using hI'
      rw [wp_let_add_eq, lift2_add64]; dsimp only [Arg.val, Ty.hasFloat]
      simp only [Bool.false_eq_true, ↓reduceIte]
      have hSt := store_fd_u64 5 (by decide) 40 rfl (cx := cxPtr) (s := s) (m := ml)
        (R := bytesMem bufPtr bufBs ⋆ bytesMem s.work_ptr st.curCec2 ⋆
          array (t := i32) s.pi_val piVal ⋆ array (t := i32) s.remap1_latch r1Latch ⋆ Rloop)
        (by framecalc using hml) st.pCur { s with pos1 := st.pCur } rfl rfl
      rw [wp_store]; dsimp only [Arg.val]
      refine ⟨hSt.1, ?_⟩
      rw [wp_jump]; apply hJexit
      have hSt2 := hSt.2
      refine ⟨{ s with pos1 := st.pCur }, _, by simp [hI''], rfl, ?_⟩
      framecalc using hSt2

private theorem fd19_emit_ands_loop_wp (Γ : Env)
    (hWr32 : Γ.Has "fd_wr32" fdWr32Spec)
    (hPvar : Γ.Has "fd_pvarint" fdPvarintSpec)
    (hRG : Γ.Has "fd_remap_gold_lit" fdRemapGoldLitSpec)
    (hRI : Γ.Has "fd_remap_impl_lit" fdRemapImplLitSpec)
    (cxPtr bufPtr bufLen initPos baseDst : BitVec 64)
    (isImpl32 ibuf32 lbuf32 abuf32 : BitVec 32)
    (bufBs cec2Bs : List UInt8) (s : FdCtxState)
    (piVal r1Latch : List (BitVec 32)) (hdr0 hdr1 : AigerHdr19) (rm : RMap)
    (hdrI hdrL hdrM hdrA baseOff : Nat) (Rloop : Mem 64 → Prop)
    (hBufLen : bufLen.toNat = bufBs.length)
    (hBufBound : bufPtr.toNat + bufLen.toNat < 2 ^ 64)
    (hI : ibuf32.toNat = hdrI) (hL : lbuf32.toNat = hdrL)
    (hA : abuf32.toNat = hdrA)
    (hMBound : hdrM ≤ aigerMaxM) (hMEq : hdrM = hdrI + hdrL + hdrA)
    (hBaseDst : baseDst = s.work_ptr + BitVec.ofNat 64 baseOff)
    (hCecLen : baseOff + 8 * hdrA ≤ cec2Bs.length)
    (hRmWf : rm.Wf s.I0.toNat s.L0.toNat s.L1.toNat)
    (hPiEq : piVal = fdPiValList rm s.I0.toNat)
    (hR1Eq : r1Latch = fdRemap1LatchList s.I0.toNat s.L0.toNat rm)
    (hM0Eq : s.M0.toNat = s.I0.toNat + s.L0.toNat + s.A0.toNat)
    (hM1Eq : s.M1.toNat = s.I0.toNat + s.L1.toNat + s.A1.toNat)
    (hNPiM : s.n_pi_m.toNat = s.I0.toNat + s.L0.toNat + rm.nFree)
    (hNodes : s.n_pi_m.toNat + 1 + (s.A0.toNat + s.A1.toNat) < fdCecMaxNodesNat)
    (hSide : if (isImpl32 == 0#32) = true
      then hdrI = hdr0.I ∧ hdrL = hdr0.L ∧ hdrM = s.M0.toNat ∧ hdrA = hdr0.A ∧ baseOff = 20 ∧
           hdr0.I = s.I0.toNat ∧ hdr0.L = s.L0.toNat
      else hdrI = hdr1.I ∧ hdrL = hdr1.L ∧ hdrM = s.M1.toNat ∧ hdrA = hdr1.A ∧
           hdr0.I = s.I0.toNat ∧ hdr0.L = s.L0.toNat ∧ hdr0.A = s.A0.toNat ∧
           baseOff = 20 + 8 * hdr0.A)
    (Q : Post [Ty.bool]) (X : XPost) (m0 : Mem 64)
    (hm0 : (bytesMem bufPtr bufBs ⋆ bytesMem s.work_ptr cec2Bs ⋆ fdCtxMem cxPtr s ⋆
      array (t := i32) s.pi_val piVal ⋆ array (t := i32) s.remap1_latch r1Latch ⋆ Rloop) m0)
    (hPost : ∀ (ok : Bool) (s' : FdCtxState) (cec2Bs' : List UInt8) (m' : Mem 64),
      (ok = true → ∃ arr posEnd,
        parseAigAndsAux bufBs hdrI hdrL hdrA 0 initPos.toNat #[] = some (arr, posEnd) ∧
        s' = (if (isImpl32 == 0#32) = true
              then { s with pos0 := BitVec.ofNat 64 posEnd }
              else { s with pos1 := BitVec.ofNat 64 posEnd }) ∧
        List.take baseOff cec2Bs' = List.take baseOff cec2Bs ∧
        List.take (8 * hdrA) (List.drop baseOff cec2Bs') =
          u32sLE (List.flatMap (fun g => [g.1.toNat, g.2.toNat])
            (List.map (fd19RemapGate (isImpl32 == 0#32) hdr0 s.n_pi_m.toNat rm) arr.toList)) ∧
        List.drop (baseOff + 8 * hdrA) cec2Bs' = List.drop (baseOff + 8 * hdrA) cec2Bs) →
      (ok = false → s' = s) →
      cec2Bs'.length = cec2Bs.length →
      (bytesMem bufPtr bufBs ⋆ bytesMem s.work_ptr cec2Bs' ⋆ fdCtxMem cxPtr s' ⋆
        array (t := i32) s.pi_val piVal ⋆ array (t := i32) s.remap1_latch r1Latch ⋆ Rloop) m' →
      Q (ok, ()) m') :
    wp Γ Q X
      (Expr.group
        (fun (Js : Tup Cont [[i64, i32, Ty.bool, i32, i32]]) =>
          Blocks.cons
            (andsLoopInner cxPtr bufPtr bufLen isImpl32 ibuf32 lbuf32 abuf32 baseDst Js)
            Blocks.nil)
        fun Js => Expr.jump Js.fst (Arg.var initPos, Arg.imm 0, Arg.imm false,
          Arg.imm 0, Arg.imm 0, ()))
      m0 := by
  let proj : AndsLoopSt → Tup Val [i64, i32, Ty.bool, i32, i32] :=
    fun st => (st.pCur, st.j, st.okPrev, st.d0Prev, st.d1Prev, ())
  let μ : AndsLoopSt → Nat := fun st => hdrA - st.jNat
  let Inv := AndsLoopInv bufPtr cxPtr initPos isImpl32 bufBs cec2Bs s piVal r1Latch hdr0 rm
    hdrI hdrL hdrA baseOff Rloop
  apply wp_while_record_mem proj μ Inv
  · intro J hJ
    rw [wp_jump]
    apply hJ ⟨initPos, 0#32, false, 0#32, 0#32, 0, #[], cec2Bs⟩
    refine ⟨by simp, Nat.zero_le _, by simp, rfl, rfl, rfl, ?_, rfl, hm0⟩
    simp [u32sLE]
  · intro J st ml hInv hRec
    have ⟨hJEq, hJLe, _, hCurLen, _, _, _, _, hml⟩ := hInv
    simp only [Blocks.get, andsLoopInner]
    dsimp only [proj]
    apply wp_let_cmp (hm := rfl); · rfl
    rw [liftCmp_ult_i32, wp_jnz]; constructor
    · intro hUlt
      have hUltNat : st.jNat < hdrA := by
        dsimp only [Arg.val] at hUlt
        have hB : st.j < abuf32 := of_decide_eq_true hUlt
        have := BitVec.lt_def.mp hB
        simpa [hJEq, hA] using this
      have hLhsBds : hdrI + hdrL + 1 + st.jNat ≤ hdrM ∧
          2 * (hdrI + hdrL + 1 + st.jNat) < 2 ^ 32 := by
        unfold aigerMaxM at hMBound; omega
      have hIL32 : hdrI + hdrL < 2 ^ 32 := by omega
      have hILp132 : hdrI + hdrL + 1 < 2 ^ 32 := by omega
      have hILp1J32 : hdrI + hdrL + 1 + st.jNat < 2 ^ 32 := by omega
      have hLhsEqBv :
          (2#32 * (ibuf32 + lbuf32 + 1#32 + st.j)).toNat = 2 * (hdrI + hdrL + 1 + st.jNat) := by
        have h1 : (ibuf32 + lbuf32).toNat = hdrI + hdrL := by
          rw [BitVec.toNat_add, hI, hL, Nat.mod_eq_of_lt hIL32]
        have h2 : (ibuf32 + lbuf32 + 1#32).toNat = hdrI + hdrL + 1 := by
          rw [BitVec.toNat_add, h1]; simp [Nat.mod_eq_of_lt hILp132]
        have h3 : (ibuf32 + lbuf32 + 1#32 + st.j).toNat = hdrI + hdrL + 1 + st.jNat := by
          rw [BitVec.toNat_add, h2, hJEq, Nat.mod_eq_of_lt hILp1J32]
        rw [BitVec.toNat_mul, h3]; simp [Nat.mod_eq_of_lt hLhsBds.2]
      rw [wp_let_add_eq, lift2_add32]; dsimp only [Arg.val, Ty.hasFloat]
      simp only [Bool.false_eq_true, ↓reduceIte]
      rw [wp_let_add_eq, lift2_add32]; dsimp only [Arg.val, Ty.hasFloat]
      simp only [Bool.false_eq_true, ↓reduceIte]
      rw [wp_let_add_eq, lift2_add32]; dsimp only [Arg.val, Ty.hasFloat]
      simp only [Bool.false_eq_true, ↓reduceIte]
      rw [wp_let_mul_eq, lift2_mul32]; dsimp only [Arg.val, Ty.hasFloat]
      simp only [Bool.false_eq_true, ↓reduceIte]
      let lhs32 : BitVec 32 := 2#32 * (ibuf32 + lbuf32 + 1#32 + st.j)
      have hLhsEqNat : lhs32.toNat = 2 * (hdrI + hdrL + 1 + st.jNat) := hLhsEqBv
      apply wp_call_of_spec; apply hPvar
      refine ⟨bufBs, (bytesMem s.work_ptr st.curCec2 ⋆ fdCtxMem cxPtr s ⋆
        array (t := i32) s.pi_val piVal ⋆ array (t := i32) s.remap1_latch r1Latch ⋆ Rloop),
        Nat.le_of_eq hBufLen, hBufBound, ?_, ?_⟩
      · dsimp only [Arg.val]; framecalc
      intro ok0 pos1 d0 hP0 _
      rw [wp_jnz]; constructor
      · intro hOk0True
        dsimp only [Arg.val] at hOk0True
        have hPv0 := hP0 hOk0True
        dsimp only [Arg.val] at hPv0
        rw [hBufLen, List.take_length] at hPv0
        apply wp_let_cmp (hm := rfl); · rfl
        rw [liftCmp_eq_i32, wp_jnz]; constructor
        · intro hD0Zero
          rw [wp_ret]
          exact hPost false s st.curCec2 ml (fun h => absurd h Bool.false_ne_true)
            (fun _ => rfl) hCurLen hml
        · intro hD0NeZero
          dsimp only [Arg.val] at hD0NeZero
          have hD0Pos : 0 < d0.toNat := Nat.pos_of_ne_zero fun hZ => by
            have hBv0 : d0 = 0#32 := BitVec.eq_of_toNat_eq (by simpa using hZ)
            rw [hBv0] at hD0NeZero
            exact Bool.noConfusion hD0NeZero
          apply wp_let_cmp (hm := rfl); · rfl
          rw [liftCmp_ugt_i32, wp_jnz]; constructor
          · intro hD0Gt
            rw [wp_ret]
            exact hPost false s st.curCec2 ml (fun h => absurd h Bool.false_ne_true)
              (fun _ => rfl) hCurLen hml
          · intro hD0LeLhs
            dsimp only [Arg.val] at hD0LeLhs
            have hD0NotGt : ¬ (lhs32.toNat < d0.toNat) := by
              have hNotLt : ¬ (lhs32 < d0) := of_decide_eq_false hD0LeLhs
              rwa [BitVec.lt_def] at hNotLt
            have hD0LeNat : d0.toNat ≤ 2 * (hdrI + hdrL + 1 + st.jNat) := by omega
            rw [wp_let_sub_eq, lift2_sub32]; dsimp only [Arg.val, Ty.hasFloat]
            simp only [Bool.false_eq_true, ↓reduceIte]
            let r032 : BitVec 32 := lhs32 - d0
            have hR0ToNat : r032.toNat = 2 * (hdrI + hdrL + 1 + st.jNat) - d0.toNat := by
              dsimp only [r032]
              rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by omega)), hLhsEqNat]
            apply wp_call_of_spec; apply hPvar
            refine ⟨bufBs, (bytesMem s.work_ptr st.curCec2 ⋆ fdCtxMem cxPtr s ⋆
              array (t := i32) s.pi_val piVal ⋆
              array (t := i32) s.remap1_latch r1Latch ⋆ Rloop),
              Nat.le_of_eq hBufLen, hBufBound, ?_, ?_⟩
            · dsimp only [Arg.val]; framecalc
            intro ok1 pos2 d1 hP1 _
            rw [wp_jnz]; constructor
            · intro hOk1True
              dsimp only [Arg.val] at hOk1True
              have hPv1 := hP1 hOk1True
              dsimp only [Arg.val] at hPv1
              rw [hBufLen, List.take_length] at hPv1
              apply wp_let_cmp (hm := rfl); · rfl
              rw [liftCmp_ugt_i32, wp_jnz]; constructor
              · intro hD1Gt
                rw [wp_ret]
                exact hPost false s st.curCec2 ml (fun h => absurd h Bool.false_ne_true)
                  (fun _ => rfl) hCurLen hml
              · intro hD1LeR0
                dsimp only [Arg.val] at hD1LeR0
                have hD1NotGt : ¬ (r032.toNat < d1.toNat) := by
                  have hNotLt : ¬ (r032 < d1) := of_decide_eq_false hD1LeR0
                  rwa [BitVec.lt_def] at hNotLt
                have hD1LeNat : d1.toNat ≤ r032.toNat := Nat.le_of_not_lt hD1NotGt
                rw [wp_let_sub_eq, lift2_sub32]; dsimp only [Arg.val, Ty.hasFloat]
                simp only [Bool.false_eq_true, ↓reduceIte]
                let r132 : BitVec 32 := r032 - d1
                have hR1ToNat : r132.toNat = r032.toNat - d1.toNat :=
                  BitVec.toNat_sub_of_le (BitVec.le_def.mpr hD1LeNat)
                have hR0Bound : r032.toNat ≤ 2 * hdrM := by
                  have hM := hLhsBds.1; rw [hR0ToNat]; omega
                have hR1Bound : r132.toNat ≤ 2 * hdrM := by rw [hR1ToNat]; omega
                have hR0Div : r032.toNat / 2 ≤ hdrM := by omega
                have hR1Div : r132.toNat / 2 ≤ hdrM := by omega
                have hStepParse :
                    parseAigAndsAux bufBs hdrI hdrL hdrA st.jNat st.pCur.toNat st.acc =
                      parseAigAndsAux bufBs hdrI hdrL hdrA (st.jNat + 1) pos2.toNat
                        (st.acc.push (⟨r132⟩, ⟨r032⟩)) := by
                  rw [parseAigAndsAux_step bufBs hdrI hdrL hdrA st.jNat st.pCur.toNat st.acc]
                  simp only [hUltNat, ↓reduceIte]; rw [hPv0]
                  have hd0Ne : ({ toBitVec := d0 } : UInt32) ≠ 0 := fun h => by
                    have hTn : d0.toNat = 0 :=
                      by simpa using congrArg BitVec.toNat (congrArg UInt32.toBitVec h)
                    omega
                  have hBad0 : (({ toBitVec := d0 } : UInt32) == 0 ||
                      decide (2 * (hdrI + hdrL + 1 + st.jNat) < d0.toNat)) = false := by
                    simp [beq_false_of_ne hd0Ne,
                      decide_eq_false (by omega : ¬ 2 * (hdrI + hdrL + 1 + st.jNat) < d0.toNat)]
                  simp only [hBad0, Bool.false_eq_true, ↓reduceIte, fd19_u32_ofBV_toNat]
                  rw [hPv1]
                  have hLt1 : ¬ (2 * (hdrI + hdrL + 1 + st.jNat) - d0.toNat < d1.toNat) := by
                    omega
                  simp only [hLt1, ↓reduceIte, fd19_u32_ofBV_toNat]
                  have hR0Lt : 2 * (hdrI + hdrL + 1 + st.jNat) - d0.toNat < 2 ^ 32 := by omega
                  have hR1Nat :
                      r132.toNat = 2 * (hdrI + hdrL + 1 + st.jNat) - d0.toNat - d1.toNat := by
                    omega
                  have hR1Lt :
                      2 * (hdrI + hdrL + 1 + st.jNat) - d0.toNat - d1.toNat < 2 ^ 32 := by omega
                  have hR0Of : UInt32.ofNat (2 * (hdrI + hdrL + 1 + st.jNat) - d0.toNat) =
                      ⟨r032⟩ :=
                    UInt32.toBitVec_inj.mp (fd19_u32_ofNat_bv_eq r032 _ hR0Lt hR0ToNat).symm
                  have hR1Of : UInt32.ofNat (2 * (hdrI + hdrL + 1 + st.jNat) - d0.toNat -
                      d1.toNat) = ⟨r132⟩ :=
                    UInt32.toBitVec_inj.mp (fd19_u32_ofNat_bv_eq r132 _ hR1Lt hR1Nat).symm
                  rw [hR0Of, hR1Of]
                exact fd19_emit_ands_write_gate_wp Γ hWr32 hRG hRI hBaseDst hCecLen hRmWf hPiEq
                  hR1Eq hM0Eq hM1Eq hNPiM hNodes hSide hInv hUltNat (by omega) hR0Div hR1Div
                  hStepParse hRec
            · intro hOk1False
              rw [wp_ret]
              exact hPost false s st.curCec2 ml (fun h => absurd h Bool.false_ne_true)
                (fun _ => rfl) hCurLen hml
      · intro hOk0False
        rw [wp_ret]
        exact hPost false s st.curCec2 ml (fun h => absurd h Bool.false_ne_true)
          (fun _ => rfl) hCurLen hml
    · intro hNotUlt
      dsimp only [Arg.val] at hNotUlt
      have hGe : ¬ (st.jNat < hdrA) := by
        have hNotLt : ¬ (st.j < abuf32) := of_decide_eq_false hNotUlt
        rw [BitVec.lt_def] at hNotLt
        simpa [hJEq, hA] using hNotLt
      exact fd19_emit_ands_exit_wp Γ hInv (Nat.le_antisymm hJLe (Nat.not_lt.mp hGe)) hPost

private theorem fd19_ands_init_facts {s : FdCtxState} {cxPtr : BitVec 64}
    {aig0Bs aig1Bs rmapBs cec2Bs : List UInt8}
    {piVal r1Latch lnxt0 out0 lnxt1 out1 : List (BitVec 32)}
    {hdr0 hdr1 : AigerHdr19} {rm : RMap}
    (h : Fd19InitOk s cxPtr aig0Bs aig1Bs rmapBs cec2Bs piVal r1Latch lnxt0 out0 lnxt1 out1
      hdr0 hdr1 rm) :
    s.A0.toNat = hdr0.A ∧ s.A1.toNat = hdr1.A ∧ hdr0.I = hdr1.I ∧
    rm.Wf s.I0.toNat s.L0.toNat s.L1.toNat ∧
    s.M0.toNat = s.I0.toNat + s.L0.toNat + s.A0.toNat ∧
    s.M1.toNat = s.I0.toNat + s.L1.toNat + s.A1.toNat ∧
    s.n_pi_m.toNat = s.I0.toNat + s.L0.toNat + rm.nFree ∧
    s.n_pi_m.toNat + 1 + (s.A0.toNat + s.A1.toNat) < fdCecMaxNodesNat ∧
    20 + 8 * hdr0.A ≤ cec2Bs.length ∧
    20 + 8 * hdr0.A + 8 * hdr1.A ≤ cec2Bs.length := by
  rcases fd19_hdr_bounds_of_initOk h with ⟨_, _, hM0, hM1, _, _, _, _, _, _,
    _, hI0Eq, hL0Eq, _, _, hI1Eq, hL1Eq, _, _, _, _, _⟩
  unfold Fd19InitOk at h
  rcases h with ⟨_, _, _, _, hRmap, hI01, _, _, _, _, _, _, hA0Eq, _, _, _, _, hA1Eq,
    _, _, _, hNPiM, hNGatesM, _, _, hNodes, hCecLenDef, hCecLenEq, _⟩
  refine ⟨hA0Eq, hA1Eq, hI01, ?_, by omega, by omega, by omega, by omega, by omega, by omega⟩
  rw [hI0Eq, hL0Eq, hL1Eq]; exact parseRMap_wf hRmap

/-- Full WP soundness of `fd_emit_ands` for AIGER 1.9 byte buffers (`fd19EmitAndsSpec`). -/
public theorem fd19_emit_ands_wp (Γ : Env)
    (hWr32 : Γ.Has "fd_wr32" fdWr32Spec)
    (hPvar : Γ.Has "fd_pvarint" fdPvarintSpec)
    (hRG : Γ.Has "fd_remap_gold_lit" fdRemapGoldLitSpec)
    (hRI : Γ.Has "fd_remap_impl_lit" fdRemapImplLitSpec)
    (xs : Tup Val [i64, i32]) (m : Mem 64) (Q : Post [Ty.bool]) (X : XPost) :
    fd19EmitAndsSpec xs m Q X → Func.wp Γ fd_emit_ands_body xs m Q X := by
  rcases xs with ⟨cxPtr, isImpl32, ⟨⟩⟩
  rintro ⟨s, aig0Bs, aig1Bs, rmapBs, cec2Bs, lnxt0, out0, lnxt1, out1, hdr0, hdr1, rm, R,
    hInit, hm0, hQ⟩
  rcases fd19_hdr_bounds_of_initOk hInit with ⟨hM0Le, hM1Le, hM0, hM1, _, _,
    hAig0Len, hAig1Len, hB0, hB1, hM0Eq, hI0Eq, hL0Eq, _, hM1Eq, hI1Eq, hL1Eq, _,
    _, _, _, _⟩
  rcases fd19_ands_init_facts hInit with ⟨hA0Eq, hA1Eq, _, hRmWf, hM0Ctx, hM1Ctx,
    hNPiMCtx, hNodesCtx, hCec0, hCec1⟩
  have hmCtxReal : (fdCtxMem cxPtr s ⋆
      (bytesMem s.aig0_ptr aig0Bs ⋆ (bytesMem s.aig1_ptr aig1Bs ⋆ (bytesMem s.work_ptr cec2Bs ⋆
        (array (t := i32) s.pi_val (fdPiValList rm hdr0.I) ⋆
          (array (t := i32) s.remap1_latch (fdRemap1LatchList hdr0.I hdr0.L rm) ⋆
            fd19AndsRest s cxPtr cec2Bs.length lnxt0 out0 lnxt1 out1 R)))))) m :=
    fd19Ands_unpack hm0
  clear hm0
  dsimp only [Func.wp, fd_emit_ands_body]
  refine wp_join1 (fun (xs : Tup Val [i64]) ml => xs.fst = (if (isImpl32 == 0#32) = true
      then s.aig0_ptr else s.aig1_ptr) ∧ ml = m) ?_ ?_
  · intro _ xs ml ⟨hPtrEq, hMl⟩
    rw [hMl]
    have hTupPtr : xs = (xs.fst, ()) := by rcases xs with ⟨v, ⟨⟩⟩; rfl
    rw [hTupPtr, hPtrEq]
    refine wp_join_fd i64 (load_fd_u64 1 (by decide) 8 rfl hmCtxReal)
      (load_fd_u64 4 (by decide) 32 rfl hmCtxReal) ?_
    intro bufLen hLenEq; subst hLenEq
    refine wp_join_fd i64 (load_fd_u64 2 (by decide) 16 rfl hmCtxReal)
      (load_fd_u64 5 (by decide) 40 rfl hmCtxReal) ?_
    intro initPos hPosEq; subst hPosEq
    refine wp_join_fd i32 (load_fd_u32 1 (by decide) 140 rfl hmCtxReal)
      (load_fd_u32 6 (by decide) 160 rfl hmCtxReal) ?_
    intro ibuf32 hIEq; subst hIEq
    refine wp_join_fd i32 (load_fd_u32 2 (by decide) 144 rfl hmCtxReal)
      (load_fd_u32 7 (by decide) 164 rfl hmCtxReal) ?_
    intro lbuf32 hLEq; subst hLEq
    refine wp_join_fd i32 (load_fd_u32 4 (by decide) 152 rfl hmCtxReal)
      (load_fd_u32 9 (by decide) 172 rfl hmCtxReal) ?_
    intro abuf32 hAEq; subst hAEq
    rw [wp_let_add_eq, lift2_add64]; dsimp only [Arg.val, Ty.hasFloat]
    simp only [Bool.false_eq_true, ↓reduceIte]
    rw [wp_load]; refine ⟨s.work_ptr, load_fd_u64 8 (by decide) 64 rfl hmCtxReal, ?_⟩
    rw [wp_let_add_eq, lift2_add64]; dsimp only [Arg.val, Ty.hasFloat]
    simp only [Bool.false_eq_true, ↓reduceIte]
    refine wp_join1 (fun (xs : Tup Val [i64]) ml => xs.fst = (if (isImpl32 == 0#32) = true
        then 0#64 else 8#64 * BitVec.setWidth 64 s.A0) ∧ ml = m) ?_ ?_
    · intro _ xs ml ⟨hRel, hMl⟩
      rw [hMl]
      simp only [Blocks.get]
      have hTup : xs = (xs.fst, ()) := by rcases xs with ⟨v, ⟨⟩⟩; rfl
      rw [hTup, hRel]
      rw [wp_let_add_eq, lift2_add64]; dsimp only [Arg.val, Ty.hasFloat]
      simp only [Bool.false_eq_true, ↓reduceIte]
      let baseOff : Nat := if (isImpl32 == 0#32) = true then 20 else 20 + 8 * hdr0.A
      have hBaseDst : (s.work_ptr + 20#64) +
          (if (isImpl32 == 0#32) = true then 0#64 else 8#64 * BitVec.setWidth 64 s.A0) =
          s.work_ptr + BitVec.ofNat 64 baseOff := by
        by_cases hG : (isImpl32 == 0#32) = true
        · simp [baseOff, hG]
        · simp only [baseOff, hG, Bool.false_eq_true, ↓reduceIte]
          have hM := bv64_base_slot_eq s.work_ptr 20 s.A0 hdr0.A hA0Eq
          exact hM
      let bufPtr := if (isImpl32 == 0#32) = true then s.aig0_ptr else s.aig1_ptr
      let bufLen := if (isImpl32 == 0#32) = true then s.aig0_len else s.aig1_len
      let initPos := if (isImpl32 == 0#32) = true then s.pos0 else s.pos1
      let ibuf32 := if (isImpl32 == 0#32) = true then s.I0 else s.I1
      let lbuf32 := if (isImpl32 == 0#32) = true then s.L0 else s.L1
      let abuf32 := if (isImpl32 == 0#32) = true then s.A0 else s.A1
      let baseDst := (s.work_ptr + 20#64) +
        (if (isImpl32 == 0#32) = true then 0#64 else 8#64 * BitVec.setWidth 64 s.A0)
      change wp Γ Q X
        (Expr.group
          (fun (Js : Tup Cont [[i64, i32, Ty.bool, i32, i32]]) =>
            Blocks.cons
              (andsLoopInner cxPtr bufPtr bufLen isImpl32 ibuf32 lbuf32 abuf32 baseDst Js)
              Blocks.nil)
          fun Js => Expr.jump Js.fst (Arg.var initPos, Arg.imm 0, Arg.imm false,
            Arg.imm 0, Arg.imm 0, ()))
        m
      by_cases hG : (isImpl32 == 0#32) = true
      · dsimp only [bufPtr, bufLen, initPos, ibuf32, lbuf32, abuf32, baseDst]
        dsimp only [baseOff] at hBaseDst
        simp only [hG, ↓reduceIte] at hBaseDst ⊢
        let R0 : Mem 64 → Prop :=
          bytesMem s.aig1_ptr aig1Bs ⋆ fd19AndsRest s cxPtr cec2Bs.length lnxt0 out0 lnxt1 out1 R
        have hmLoop0 : (bytesMem s.aig0_ptr aig0Bs ⋆ bytesMem s.work_ptr cec2Bs ⋆
            fdCtxMem cxPtr s ⋆ array (t := i32) s.pi_val (fdPiValList rm hdr0.I) ⋆
            array (t := i32) s.remap1_latch (fdRemap1LatchList hdr0.I hdr0.L rm) ⋆ R0) m := by
          dsimp only [R0]; framecalc
        refine fd19_emit_ands_loop_wp Γ hWr32 hPvar hRG hRI cxPtr s.aig0_ptr s.aig0_len s.pos0
          ((s.work_ptr + 20#64) + 0#64) isImpl32 s.I0 s.L0 s.A0 aig0Bs cec2Bs s
          (fdPiValList rm hdr0.I) (fdRemap1LatchList hdr0.I hdr0.L rm) hdr0 hdr1 rm
          hdr0.I hdr0.L hdr0.M hdr0.A 20 R0 hAig0Len hB0 hI0Eq hL0Eq hA0Eq hM0Le hM0
          hBaseDst hCec0 hRmWf (by rw [hI0Eq]) (by rw [hI0Eq, hL0Eq]) hM0Ctx hM1Ctx
          hNPiMCtx hNodesCtx (by simp [hG, hM0Eq, hI0Eq, hL0Eq]) Q X m hmLoop0 ?_
        intro ok s' cec2Bs' m' hT hF hLen' hm'
        refine hQ ok s' cec2Bs' m' hLen' ?_ hF ?_
        · intro hOk
          rcases hT hOk with ⟨arr, posEnd, hAux, hs', hPref, hMid, hSuff⟩
          simp only [hG, ↓reduceIte] at hMid ⊢
          exact ⟨arr, posEnd, hAux, by simpa [hG] using hs', hPref, hMid, hSuff⟩
        · by_cases hOk : ok = true
          · rcases hT hOk with ⟨_, _, _, hs', _⟩
            simp only [hG, ↓reduceIte] at hs'
            rw [hs'] at hm' ⊢
            refine fd19Ands_pack (s := s) hLen' ?_ ?_
            · simp
            · dsimp only [R0] at hm'; framecalc
          · have hOkF : ok = false := Bool.eq_false_iff.mpr hOk
            rw [hF hOkF] at hm' ⊢
            refine fd19Ands_pack (s := s) hLen' ?_ ?_
            · simp
            · dsimp only [R0] at hm'; framecalc
      · have hGF : (isImpl32 == 0#32) = false := Bool.eq_false_iff.mpr hG
        dsimp only [bufPtr, bufLen, initPos, ibuf32, lbuf32, abuf32, baseDst]
        dsimp only [baseOff] at hBaseDst
        simp only [hGF, Bool.false_eq_true, ↓reduceIte] at hBaseDst ⊢
        let R1 : Mem 64 → Prop :=
          bytesMem s.aig0_ptr aig0Bs ⋆ fd19AndsRest s cxPtr cec2Bs.length lnxt0 out0 lnxt1 out1 R
        have hmLoop1 : (bytesMem s.aig1_ptr aig1Bs ⋆ bytesMem s.work_ptr cec2Bs ⋆
            fdCtxMem cxPtr s ⋆ array (t := i32) s.pi_val (fdPiValList rm hdr0.I) ⋆
            array (t := i32) s.remap1_latch (fdRemap1LatchList hdr0.I hdr0.L rm) ⋆ R1) m := by
          dsimp only [R1]; framecalc
        refine fd19_emit_ands_loop_wp Γ hWr32 hPvar hRG hRI cxPtr s.aig1_ptr s.aig1_len s.pos1
          ((s.work_ptr + 20#64) + 8#64 * BitVec.setWidth 64 s.A0) isImpl32 s.I1 s.L1 s.A1
          aig1Bs cec2Bs s (fdPiValList rm hdr0.I) (fdRemap1LatchList hdr0.I hdr0.L rm) hdr0 hdr1 rm
          hdr1.I hdr1.L hdr1.M hdr1.A (20 + 8 * hdr0.A) R1 hAig1Len hB1 hI1Eq hL1Eq hA1Eq hM1Le hM1
          hBaseDst hCec1 hRmWf (by rw [hI0Eq]) (by rw [hI0Eq, hL0Eq]) hM0Ctx hM1Ctx
          hNPiMCtx hNodesCtx (by simp [hGF, hM1Eq, hI0Eq, hL0Eq, hA0Eq]) Q X m hmLoop1 ?_
        intro ok s' cec2Bs' m' hT hF hLen' hm'
        refine hQ ok s' cec2Bs' m' hLen' ?_ hF ?_
        · intro hOk
          rcases hT hOk with ⟨arr, posEnd, hAux, hs', hPref, hMid, hSuff⟩
          simp only [hGF, Bool.false_eq_true, ↓reduceIte] at hMid ⊢
          have hSuff' : List.drop (20 + 8 * (hdr0.A + hdr1.A)) cec2Bs' =
              List.drop (20 + 8 * (hdr0.A + hdr1.A)) cec2Bs := by
            simpa [Nat.mul_add, Nat.add_assoc] using hSuff
          exact ⟨arr, posEnd, hAux, by simpa [hGF] using hs', hPref, hMid, hSuff'⟩
        · by_cases hOk : ok = true
          · rcases hT hOk with ⟨_, _, _, hs', _⟩
            simp only [hGF, Bool.false_eq_true, ↓reduceIte] at hs'
            rw [hs'] at hm' ⊢
            refine fd19Ands_pack (s := s) hLen' ?_ ?_
            · simp
            · dsimp only [R1] at hm'; framecalc
          · have hOkF : ok = false := Bool.eq_false_iff.mpr hOk
            rw [hF hOkF] at hm' ⊢
            refine fd19Ands_pack (s := s) hLen' ?_ ?_
            · simp
            · dsimp only [R1] at hm'; framecalc
    · intro J hJ
      apply wp_let_cmp (hm := rfl); · rfl
      rw [liftCmp_eq_i32, wp_jnz]; constructor
      · intro hG
        have hG' : (isImpl32 == 0#32) = true := by simpa using hG
        rw [wp_jump]; apply hJ
        exact ⟨by simp [hG'], rfl⟩
      · intro hI'
        have hI'' : (isImpl32 == 0#32) = false := by simpa using hI'
        rw [wp_let_add_eq, lift2_add64]; dsimp only [Arg.val, Ty.hasFloat]
        simp only [Bool.false_eq_true, ↓reduceIte]
        rw [wp_load]; refine ⟨s.A0, load_fd_u32 4 (by decide) 152 rfl hmCtxReal, ?_⟩
        rw [wp_let_zext_eq]; constructor; · decide
        rw [wp_let_mul_eq, lift2_mul64]; dsimp only [Arg.val, Ty.hasFloat]
        simp only [Bool.false_eq_true, ↓reduceIte]
        rw [wp_jump]; apply hJ
        exact ⟨by simp [hI''], rfl⟩
  · intro J hJ
    apply wp_let_cmp (hm := rfl); · rfl
    rw [liftCmp_eq_i32, wp_jnz]; constructor
    · intro hG
      have hG' : (isImpl32 == 0#32) = true := by simpa using hG
      rw [wp_load]; refine ⟨s.aig0_ptr, by
        have h := load_fd_u64 0 (by decide) 0 rfl hmCtxReal
        rwa [show cxPtr + 0 = cxPtr from BitVec.add_zero cxPtr] at h, ?_⟩
      rw [wp_jump]; apply hJ
      exact ⟨by simp [hG'], rfl⟩
    · intro hI'
      have hI'' : (isImpl32 == 0#32) = false := by simpa using hI'
      rw [wp_let_add_eq, lift2_add64]; dsimp only [Arg.val, Ty.hasFloat]
      simp only [Bool.false_eq_true, ↓reduceIte]
      rw [wp_load]; refine ⟨s.aig1_ptr, load_fd_u64 3 (by decide) 24 rfl hmCtxReal, ?_⟩
      rw [wp_jump]; apply hJ
      exact ⟨by simp [hI''], rfl⟩

end LeanQbe.T.Examples.Cec.FrontDoor19.Proofs
