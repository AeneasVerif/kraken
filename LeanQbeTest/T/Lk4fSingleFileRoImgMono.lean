/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Amd64.AsmV2.Codec
import LeanQbe.T.Native.Std3Guard
meta import Lean
meta import LeanQbe.T.Native.Std3Guard
meta import LeanQbeTest.T.Common.AxiomAudit

/-!
# Flat-`Except` Monotonicity of `encodeDirectiveAt` (`Lk4fSingleFileRoImgMono`)

Arch-isolated (`0` Arm64 imports, `<= std3`, `0` `sorry`, `0` `maxHeartbeats`) helper proving
`encodeDirectiveAt_mono`: if label resolver `L2` extends `L1` (`∀ s off, L1 s = some off →
L2 s = some off`), then `encodeDirectiveAt rc L1 pc br d = .ok r` implies
`encodeDirectiveAt rc L2 pc br d = .ok r`.
-/

set_option autoImplicit false

namespace LeanQbeTest.T.Lk4fSingleFileRoImgMono

open Kraken.X64
open LeanQbe.T.Asm
open LeanQbe.T.Amd64.AsmV2

#eval LeanQbeTest.T.Common.AxiomAudit.checkEnvNoArm "Lk4fSingleFileRoImgMono"

private abbrev RipMono (rr1 rr2 : Nat → ConstExpr → Except String (BitVec 32)) : Prop :=
  ∀ len disp v, rr1 len disp = .ok v → rr2 len disp = .ok v

private theorem resolveMemAddrScaled_mono {scale : Nat}
    {rr1 rr2 : Nat → ConstExpr → Except String (BitVec 32)}
    (hmono : RipMono rr1 rr2) {insLen : Nat} {a : AddrExpr} {ma : MemAddr}
    (h : resolveMemAddrScaled scale rr1 insLen a = .ok ma) :
    resolveMemAddrScaled scale rr2 insLen a = .ok ma := by
  rcases a with ⟨base, idx, disp⟩
  unfold resolveMemAddrScaled at h ⊢
  dsimp only at h ⊢
  cases base with
  | none => cases idx <;> exact h
  | some b =>
    cases b with
    | reg _ => cases idx <;> exact h
    | rip =>
      cases idx with
      | some _ => exact h
      | none =>
        dsimp only [bind, Except.bind] at h ⊢
        cases hr : rr1 insLen disp with
        | error _ => rw [hr] at h; cases h
        | ok v => rw [hr] at h; rw [hmono insLen disp v hr]; exact h

private theorem resolveMemAddr_mono
    {rr1 rr2 : Nat → ConstExpr → Except String (BitVec 32)}
    (hmono : RipMono rr1 rr2) {insLen : Nat} {a : AddrExpr} {ma : MemAddr}
    (h : resolveMemAddr rr1 insLen a = .ok ma) :
    resolveMemAddr rr2 insLen a = .ok ma := by
  rcases a with ⟨base, idx, disp⟩
  unfold resolveMemAddr at h ⊢
  dsimp only at h ⊢
  cases base with
  | none => cases idx <;> exact h
  | some b =>
    cases b with
    | reg _ => cases idx <;> exact h
    | rip =>
      cases idx with
      | some _ => exact h
      | none =>
        dsimp only [bind, Except.bind] at h ⊢
        cases hr : rr1 insLen disp with
        | error _ => rw [hr] at h; cases h
        | ok v => rw [hr] at h; rw [hmono insLen disp v hr]; exact h

private theorem resolveRm_mono
    {rr1 rr2 : Nat → ConstExpr → Except String (BitVec 32)}
    (hmono : RipMono rr1 rr2) {insLen : Nat} {w : Width} {rm : RegOrMem w} {out : Rm}
    (h : resolveRm rr1 insLen rm = .ok out) :
    resolveRm rr2 insLen rm = .ok out := by
  cases rm with
  | reg _ => exact h
  | mem a =>
    unfold resolveRm at h ⊢
    dsimp only [bind, Except.bind] at h ⊢
    cases hm : resolveMemAddr rr1 insLen a with
    | error _ => rw [hm] at h; cases h
    | ok ma => rw [hm] at h; rw [resolveMemAddr_mono hmono hm]; exact h

private theorem withRipEst_mono
    {mk : (Nat → ConstExpr → Except String (BitVec 32)) → Except String EncPacket}
    {rr1 rr2 : Nat → ConstExpr → Except String (BitVec 32)} {pkt : EncPacket}
    (hmk : ∀ n p, mk (fun _ d => rr1 n d) = .ok p → mk (fun _ d => rr2 n d) = .ok p)
    (h : withRipEst mk rr1 = .ok pkt) :
    withRipEst mk rr2 = .ok pkt := by
  unfold withRipEst at h ⊢
  dsimp only [bind, Except.bind] at h ⊢
  cases h0 : mk (fun _ _ => .ok 0#32) with
  | error _ => rw [h0] at h; cases h
  | ok p0 => rw [h0] at h; dsimp only at h ⊢; exact hmk (encodePacket p0).length pkt h

private theorem withRipEst_mem_mono
    {rr1 rr2 : Nat → ConstExpr → Except String (BitVec 32)} (hmono : RipMono rr1 rr2)
    {a : AddrExpr} {f : MemAddr → Except String EncPacket} {pkt : EncPacket}
    (h : withRipEst (fun rr => do let ma ← resolveMemAddr rr 0 a; f ma) rr1 = .ok pkt) :
    withRipEst (fun rr => do let ma ← resolveMemAddr rr 0 a; f ma) rr2 = .ok pkt := by
  refine withRipEst_mono (fun n _ hp => ?_) h
  dsimp only [bind, Except.bind] at hp ⊢
  cases hm : resolveMemAddr (fun _ d => rr1 n d) 0 a with
  | error _ => rw [hm] at hp; cases hp
  | ok ma => rw [hm] at hp; rw [resolveMemAddr_mono (fun _ d v hv => hmono n d v hv) hm]; exact hp

private theorem withRipEst_memS_mono {scale : Nat}
    {rr1 rr2 : Nat → ConstExpr → Except String (BitVec 32)} (hmono : RipMono rr1 rr2)
    {a : AddrExpr} {f : MemAddr → Except String EncPacket} {pkt : EncPacket}
    (h : withRipEst (fun rr => do let ma ← resolveMemAddrScaled scale rr 0 a; f ma) rr1 = .ok pkt) :
    withRipEst (fun rr => do let ma ← resolveMemAddrScaled scale rr 0 a; f ma) rr2 = .ok pkt := by
  refine withRipEst_mono (fun n _ hp => ?_) h
  dsimp only [bind, Except.bind] at hp ⊢
  cases hm : resolveMemAddrScaled scale (fun _ d => rr1 n d) 0 a with
  | error _ => rw [hm] at hp; cases hp
  | ok ma =>
    rw [hm] at hp
    rw [resolveMemAddrScaled_mono (fun _ d v hv => hmono n d v hv) hm]
    exact hp

private theorem withRipEst_rm_mono
    {rr1 rr2 : Nat → ConstExpr → Except String (BitVec 32)} (hmono : RipMono rr1 rr2)
    {w : Width} {rm : RegOrMem w} {f : Rm → Except String EncPacket} {pkt : EncPacket}
    (h : withRipEst (fun rr => do let r ← resolveRm rr 0 rm; f r) rr1 = .ok pkt) :
    withRipEst (fun rr => do let r ← resolveRm rr 0 rm; f r) rr2 = .ok pkt := by
  refine withRipEst_mono (fun n _ hp => ?_) h
  dsimp only [bind, Except.bind] at hp ⊢
  cases hr : resolveRm (fun _ d => rr1 n d) 0 rm with
  | error _ => rw [hr] at hp; cases hp
  | ok r => rw [hr] at hp; rw [resolveRm_mono (fun _ d v hv => hmono n d v hv) hr]; exact hp

local macro "m_opt " t:term " at " h:ident : tactic =>
  `(tactic| (
    try dsimp only [bind, Except.bind, MonadExcept.throw, throwThe,
      MonadExceptOf.throw] at $h:ident ⊢
    cases hx : $t
    · rw [hx] at $h:ident; cases ($h : _)
    rw [hx] at $h:ident; try dsimp only at $h:ident ⊢))

local macro "m_exc " t:term " at " h:ident : tactic =>
  `(tactic| (
    try dsimp only [bind, Except.bind, MonadExcept.throw, throwThe,
      MonadExceptOf.throw] at $h:ident ⊢
    cases hx : $t
    · rw [hx] at $h:ident; cases ($h : _)
    rw [hx] at $h:ident; try dsimp only at $h:ident ⊢))

local macro "m_if " c:term " at " h:ident : tactic =>
  `(tactic| (
    try dsimp only [bind, Except.bind, MonadExcept.throw, throwThe,
      MonadExceptOf.throw] at $h:ident ⊢
    cases hc : $c
    rotate_left 1
    · simp only [hc, ↓reduceIte] at $h:ident; cases ($h : _)
    simp only [hc, Bool.false_eq_true, ↓reduceIte] at $h:ident ⊢))

private theorem encodeAvxPacket_mono
    {rr1 rr2 : Nat → ConstExpr → Except String (BitVec 32)} (hmono : RipMono rr1 rr2)
    {aw : AvxWidth} {op : AvxOperation aw} {pkt : EncPacket}
    (h : encodeAvxPacket rr1 aw op = .ok pkt) :
    encodeAvxPacket rr2 aw op = .ok pkt := by
  have hSseMove : ∀ ic h66 hF3 opL opS d s,
      encodeSseMove ic h66 hF3 opL opS rr1 d s = .ok pkt →
      encodeSseMove ic h66 hF3 opL opS rr2 d s = .ok pkt := by
    intro ic h66 hF3 opL opS d s hm; unfold encodeSseMove at hm ⊢
    cases d with
    | avx rd =>
      cases rd with | xmm rx =>
      cases s with
      | avx rs => cases rs with | xmm _ => exact hm
      | mem _ => m_opt (xmmToReg64? rx) at hm; exact withRipEst_mem_mono hmono hm
    | mem _ =>
      cases s with
      | avx rs =>
        cases rs with | xmm rx => m_opt (xmmToReg64? rx) at hm; exact withRipEst_mem_mono hmono hm
      | mem _ => exact hm
  have hSseBin : ∀ ic h66 ops im d s,
      encodeSseBinOp ic h66 ops im rr1 d s = .ok pkt →
      encodeSseBinOp ic h66 ops im rr2 d s = .ok pkt := by
    intro ic h66 ops im d s hm; unfold encodeSseBinOp at hm ⊢
    cases d with
    | mem _ => exact hm
    | avx rd =>
      cases rd with | xmm rx =>
      m_opt (xmmToReg64? rx) at hm
      cases im with
      | none =>
        dsimp only at hm ⊢
        cases s with
        | avx rs => cases rs with | xmm _ => exact hm
        | mem _ => exact withRipEst_mem_mono hmono hm
      | some c =>
        m_exc (resolveImm8Const ic c) at hm
        cases s with
        | avx rs => cases rs with | xmm _ => exact hm
        | mem _ => exact withRipEst_mem_mono hmono hm
  have hVexMove : ∀ ic pp opL opS (w : AvxWidth) d s,
      encodeVexMove ic pp opL opS w rr1 d s = .ok pkt →
      encodeVexMove ic pp opL opS w rr2 d s = .ok pkt := by
    intro ic pp opL opS w d s hm; unfold encodeVexMove at hm ⊢
    m_if (w != .W128 && w != .W256) at hm
    cases d with
    | avx rd =>
      cases s with
      | avx _ => exact hm
      | mem _ => m_opt (avxRegToReg64? rd) at hm; exact withRipEst_mem_mono hmono hm
    | mem _ =>
      cases s with
      | avx rs => m_opt (avxRegToReg64? rs) at hm; exact withRipEst_mem_mono hmono hm
      | mem _ => exact hm
  have hVexPd3 : ∀ ic m w opc (av : AvxWidth) rd r1 s2,
      encodeVexPd3 ic m w opc av rr1 rd r1 s2 = .ok pkt →
      encodeVexPd3 ic m w opc av rr2 rd r1 s2 = .ok pkt := by
    intro ic m w opc av rd r1 s2 hm; unfold encodeVexPd3 at hm ⊢
    m_if (av != .W128 && av != .W256) at hm
    m_opt (avxRegToReg64? rd) at hm; m_opt (avxRegToReg64? r1) at hm
    cases s2 with | avx _ => exact hm | mem _ => exact withRipEst_mem_mono hmono hm
  have hVexSc3 : ∀ ic m w pp opc rd r1 s2,
      encodeVexScalar3 ic m w pp opc rr1 rd r1 s2 = .ok pkt →
      encodeVexScalar3 ic m w pp opc rr2 rd r1 s2 = .ok pkt := by
    intro ic m w pp opc rd r1 s2 hm; unfold encodeVexScalar3 at hm ⊢
    m_opt (xmmToReg64? rd) at hm; m_opt (xmmToReg64? r1) at hm
    cases s2 with
    | avx rs => cases rs with | xmm _ => exact hm
    | mem _ => exact withRipEst_mem_mono hmono hm
  have hEvexMove : ∀ ic w pp opL opS d s,
      encodeEvexMove ic w pp opL opS rr1 d s = .ok pkt →
      encodeEvexMove ic w pp opL opS rr2 d s = .ok pkt := by
    intro ic w pp opL opS d s hm; unfold encodeEvexMove at hm ⊢
    cases d with
    | avx rd =>
      cases rd with | zmm rx =>
      cases s with
      | avx rs => cases rs with | zmm _ => exact hm
      | mem _ => m_opt (xmmToReg64? rx) at hm; exact withRipEst_memS_mono hmono hm
    | mem _ =>
      cases s with
      | avx rs =>
        cases rs with | zmm rx => m_opt (xmmToReg64? rx) at hm; exact withRipEst_memS_mono hmono hm
      | mem _ => exact hm
  have hEvexPd3 : ∀ ic m w opc rd r1 s2,
      encodeEvexPd3 ic m w opc rr1 rd r1 s2 = .ok pkt →
      encodeEvexPd3 ic m w opc rr2 rd r1 s2 = .ok pkt := by
    intro ic m w opc rd r1 s2 hm; unfold encodeEvexPd3 at hm ⊢
    m_opt (xmmToReg64? rd) at hm; m_opt (xmmToReg64? r1) at hm
    cases s2 with
    | avx rs => cases rs with | zmm _ => exact hm
    | mem _ => exact withRipEst_memS_mono hmono hm
  have hVexGpr : ∀ isOut n rx s,
      encodeVexGprXfer isOut n rr1 rx s = .ok pkt →
      encodeVexGprXfer isOut n rr2 rx s = .ok pkt := by
    intro isOut n rx s hm; unfold encodeVexGprXfer at hm ⊢
    m_if (n != .W32 && n != .W64) at hm; m_opt (xmmToReg64? rx) at hm
    cases s with | reg _ => exact hm | mem _ => exact withRipEst_mem_mono hmono hm
  have hVpaddd : ∀ (w : AvxWidth) d s1 s2,
      encodeVpaddd w rr1 d s1 s2 = .ok pkt → encodeVpaddd w rr2 d s1 s2 = .ok pkt := by
    intro w d s1 s2 hm; unfold encodeVpaddd at hm ⊢
    m_if (w != .W128 && w != .W256) at hm
    cases d with
    | mem _ => exact hm
    | avx rd =>
      cases s1 with
      | mem _ => exact hm
      | avx r1 =>
        m_opt (avxRegToReg64? rd) at hm; m_opt (avxRegToReg64? r1) at hm
        cases s2 with | avx _ => exact hm | mem _ => exact withRipEst_mem_mono hmono hm
  cases aw with
  | W128 =>
    cases op with
    | movups d s =>
      unfold encodeAvxPacket encodeMovups at h ⊢
      cases d with
      | avx rd =>
        cases rd with | xmm rx =>
        cases s with
        | avx rs => cases rs with | xmm _ => exact h
        | mem _ => m_opt (xmmToReg64? rx) at h; exact withRipEst_mem_mono hmono h
      | mem _ =>
        cases s with
        | avx rs =>
          cases rs with | xmm rx => m_opt (xmmToReg64? rx) at h; exact withRipEst_mem_mono hmono h
        | mem _ => exact h
    | movaps d s | movdqu d s | movdqa d s =>
      dsimp only [encodeAvxPacket] at h ⊢; exact hSseMove _ _ _ _ _ d s h
    | addps d s | subps d s | pshufb d s | sha256rnds2 d s | sha256msg1 d s
    | sha256msg2 d s | pshufd d s _ | palignr d s _ | pblendw d s _ =>
      dsimp only [encodeAvxPacket] at h ⊢; exact hSseBin _ _ _ _ d s h
    | padd n d s =>
      cases n <;>
        (dsimp only [encodeAvxPacket] at h ⊢; first | exact hSseBin _ _ _ _ d s h | exact h)
    | vmovIn n rd s =>
      cases rd with | xmm rx => dsimp only [encodeAvxPacket] at h ⊢; exact hVexGpr false n rx s h
    | vmovOut n d rs =>
      cases rs with | xmm rx => dsimp only [encodeAvxPacket] at h ⊢; exact hVexGpr true n rx d h
    | vmovq rd rs =>
      cases rd with | xmm _ => cases rs with | xmm _ => dsimp only [encodeAvxPacket] at h ⊢; exact h
    | vzeroupper => dsimp only [encodeAvxPacket] at h ⊢; exact h
    | vmovups d s | vmovdqu d s =>
      dsimp only [encodeAvxPacket] at h ⊢; exact hVexMove _ _ _ _ .W128 d s h
    | vpadd n d s1 s2 =>
      cases n <;>
        (dsimp only [encodeAvxPacket] at h ⊢; first | exact hVpaddd .W128 d s1 s2 h | exact h)
    | vpsrl n d s cnt | vpsll n d s cnt =>
      cases n <;> cases d <;> cases s <;> cases cnt <;>
        (dsimp only [encodeAvxPacket] at h ⊢; exact h)
    | vaddsd rd r1 s2 | vsubsd rd r1 s2 | vmulsd rd r1 s2 | vdivsd rd r1 s2
    | vsqrtsd rd r1 s2 | vfmadd231sd rd r1 s2 =>
      cases rd with | xmm _ => cases r1 with | xmm _ =>
        dsimp only [encodeAvxPacket] at h ⊢; exact hVexSc3 _ _ _ _ _ _ _ s2 h
    | vucomisd r1 s2 =>
      cases r1 with | xmm rx =>
      unfold encodeAvxPacket encodeVucomisd at h ⊢
      m_opt (xmmToReg64? rx) at h
      cases s2 with
      | avx rs => cases rs with | xmm _ => exact h
      | mem _ => exact withRipEst_mem_mono hmono h
    | vcvtsi2sd n rd r1 s2 =>
      cases rd with | xmm rdx => cases r1 with | xmm r1x =>
      unfold encodeAvxPacket encodeVcvtsi2sd at h ⊢
      m_if (n != .W32 && n != .W64) at h
      m_opt (xmmToReg64? rdx) at h; m_opt (xmmToReg64? r1x) at h
      cases s2 with | reg _ => exact h | mem _ => exact withRipEst_mem_mono hmono h
    | vcvttsd2si n rd s =>
      unfold encodeAvxPacket encodeVcvttsd2si at h ⊢
      m_if (n != .W32 && n != .W64) at h
      m_exc (resolveReg64 rd) at h
      cases s with
      | avx rs => cases rs with | xmm _ => exact h
      | mem _ => exact withRipEst_mem_mono hmono h
    | vpand d s1 s2 | vpxor d s1 s2 =>
      cases d <;> cases s1 <;>
        (dsimp only [encodeAvxPacket] at h ⊢
         first | exact hVexPd3 _ _ _ _ .W128 _ _ s2 h | exact h)
    | vpcmpeq n d s1 s2 =>
      cases n <;> cases d <;> cases s1 <;>
        (dsimp only [encodeAvxPacket] at h ⊢
         first | exact hVexPd3 _ _ _ _ .W128 _ _ s2 h | exact h)
    | vaddpd rd r1 s2 | vsubpd rd r1 s2 | vmulpd rd r1 s2 | vfmadd231pd rd r1 s2
    | vunpcklpd rd r1 s2 | vunpckhpd rd r1 s2 =>
      dsimp only [encodeAvxPacket] at h ⊢; exact hVexPd3 _ _ _ _ .W128 rd r1 s2 h
    | _ => dsimp only [encodeAvxPacket] at h ⊢; exact h
  | W256 =>
    cases op with
    | vmovups d s | vmovdqu d s =>
      dsimp only [encodeAvxPacket] at h ⊢; exact hVexMove _ _ _ _ .W256 d s h
    | vpadd n d s1 s2 =>
      cases n <;>
        (dsimp only [encodeAvxPacket] at h ⊢; first | exact hVpaddd .W256 d s1 s2 h | exact h)
    | vpsrl n d s cnt | vpsll n d s cnt =>
      cases n <;> cases d <;> cases s <;> cases cnt <;>
        (dsimp only [encodeAvxPacket] at h ⊢; exact h)
    | vpand d s1 s2 | vpxor d s1 s2 =>
      cases d <;> cases s1 <;>
        (dsimp only [encodeAvxPacket] at h ⊢
         first | exact hVexPd3 _ _ _ _ .W256 _ _ s2 h | exact h)
    | vpcmpeq n d s1 s2 =>
      cases n <;> cases d <;> cases s1 <;>
        (dsimp only [encodeAvxPacket] at h ⊢
         first | exact hVexPd3 _ _ _ _ .W256 _ _ s2 h | exact h)
    | vaddpd rd r1 s2 | vsubpd rd r1 s2 | vmulpd rd r1 s2 | vfmadd231pd rd r1 s2
    | vunpcklpd rd r1 s2 | vunpckhpd rd r1 s2 =>
      dsimp only [encodeAvxPacket] at h ⊢; exact hVexPd3 _ _ _ _ .W256 rd r1 s2 h
    | vbroadcastsd rd s =>
      cases rd with | ymm rx =>
      unfold encodeAvxPacket encodeVbroadcastsd at h ⊢; m_opt (xmmToReg64? rx) at h
      cases s with
      | avx rs => cases rs with | xmm _ => exact h
      | mem _ => exact withRipEst_mem_mono hmono h
    | vcvtps2pd rd s =>
      cases rd with | ymm rx =>
      unfold encodeAvxPacket encodeVcvtps2pd at h ⊢; m_opt (xmmToReg64? rx) at h
      cases s with
      | avx rs => cases rs with | xmm _ => exact h
      | mem _ => exact withRipEst_mem_mono hmono h
    | vinsertf128 rd r1 s2 imm =>
      cases rd with | ymm rdx => cases r1 with | ymm r1x =>
      unfold encodeAvxPacket encodeVinsertf128 at h ⊢
      m_opt (xmmToReg64? rdx) at h; m_opt (xmmToReg64? r1x) at h
      m_exc (resolveImm8Const "vinsertf128" imm) at h
      cases s2 with
      | avx rs => cases rs with | xmm _ => exact h
      | mem _ => exact withRipEst_mem_mono hmono h
    | vextractf128 d rs imm =>
      cases rs with | ymm rsx =>
      unfold encodeAvxPacket encodeVextractf128 at h ⊢; m_opt (xmmToReg64? rsx) at h
      m_exc (resolveImm8Const "vextractf128" imm) at h
      cases d with
      | avx rd => cases rd with | xmm _ => exact h
      | mem _ => exact withRipEst_mem_mono hmono h
    | _ => dsimp only [encodeAvxPacket] at h ⊢; exact h
  | W512 =>
    cases op with
    | vmovdqu32 d s | vmovupd d s =>
      dsimp only [encodeAvxPacket] at h ⊢; exact hEvexMove _ _ _ _ _ d s h
    | vaddpd rd r1 s2 | vsubpd rd r1 s2 | vmulpd rd r1 s2 | vfmadd231pd rd r1 s2
    | vpandq rd r1 s2 | vpxorq rd r1 s2 =>
      cases rd with | zmm _ => cases r1 with | zmm _ =>
        dsimp only [encodeAvxPacket] at h ⊢; exact hEvexPd3 _ _ _ _ _ _ s2 h
    | vpternlog n d s2 s3 imm =>
      cases n with
      | W8 | W16 | W64 => dsimp only [encodeAvxPacket] at h ⊢; exact h
      | W32 =>
        unfold encodeAvxPacket encodeEvexTernlogD at h ⊢
        cases d with
        | mem _ => exact h
        | avx rd =>
          cases rd with | zmm rdx =>
          cases s2 with
          | mem _ => exact h
          | avx r2 =>
            cases r2 with | zmm r2x =>
            m_opt (xmmToReg64? rdx) at h; m_opt (xmmToReg64? r2x) at h
            m_exc (resolveImm8Const "vpternlogd" imm) at h
            cases s3 with
            | avx r3 => cases r3 with | zmm _ => exact h
            | mem _ => exact withRipEst_memS_mono hmono h
    | vbroadcastsd rd s =>
      cases rd with | zmm rx =>
      unfold encodeAvxPacket encodeEvexBroadcastSd at h ⊢; m_opt (xmmToReg64? rx) at h
      cases s with
      | avx rs => cases rs with | xmm _ => exact h
      | mem _ => exact withRipEst_memS_mono hmono h
    | vinsertf64x4 rd r1 s2 imm =>
      cases rd with | zmm rdx => cases r1 with | zmm r1x =>
      unfold encodeAvxPacket encodeEvexInsert64x4 at h ⊢
      m_opt (xmmToReg64? rdx) at h; m_opt (xmmToReg64? r1x) at h
      m_exc (resolveImm8Const "vinsertf64x4" imm) at h
      cases s2 with
      | avx rs => cases rs with | ymm _ => exact h
      | mem _ => exact withRipEst_memS_mono hmono h
    | vextractf64x4 d rs imm =>
      cases rs with | zmm rsx =>
      unfold encodeAvxPacket encodeEvexExtract64x4 at h ⊢; m_opt (xmmToReg64? rsx) at h
      m_exc (resolveImm8Const "vextractf64x4" imm) at h
      cases d with
      | avx rd => cases rd with | ymm _ => exact h
      | mem _ => exact withRipEst_memS_mono hmono h
    | vpsrl n d s cnt | vpsll n d s cnt =>
      cases n <;> cases cnt <;> cases d with
      | mem _ => dsimp only [encodeAvxPacket] at h ⊢; exact h
      | avx rd =>
        cases rd with | zmm _ =>
        cases s with
        | mem _ => dsimp only [encodeAvxPacket] at h ⊢; exact h
        | avx rs => cases rs with | zmm _ => dsimp only [encodeAvxPacket] at h ⊢; exact h
    | vmovups d s | vmovdqu d s =>
      dsimp only [encodeAvxPacket] at h ⊢; exact hVexMove _ _ _ _ .W512 d s h
    | vpadd n d s1 s2 =>
      cases n <;>
        (dsimp only [encodeAvxPacket] at h ⊢; first | exact hVpaddd .W512 d s1 s2 h | exact h)
    | vpand d s1 s2 | vpxor d s1 s2 =>
      cases d <;> cases s1 <;>
        (dsimp only [encodeAvxPacket] at h ⊢
         first | exact hVexPd3 _ _ _ _ .W512 _ _ s2 h | exact h)
    | vpcmpeq n d s1 s2 =>
      cases n <;> cases d <;> cases s1 <;>
        (dsimp only [encodeAvxPacket] at h ⊢
         first | exact hVexPd3 _ _ _ _ .W512 _ _ s2 h | exact h)
    | vunpcklpd rd r1 s2 | vunpckhpd rd r1 s2 =>
      dsimp only [encodeAvxPacket] at h ⊢; exact hVexPd3 _ _ _ _ .W512 rd r1 s2 h
    | _ => dsimp only [encodeAvxPacket] at h ⊢; exact h

private theorem encodeNonBranchPacket_mono
    {rr1 rr2 : Nat → ConstExpr → Except String (BitVec 32)} (hmono : RipMono rr1 rr2)
    {ins : Kraken.X64.Instr} {pkt : EncPacket}
    (h : encodeNonBranchPacket rr1 ins = .ok pkt) :
    encodeNonBranchPacket rr2 ins = .ok pkt := by
  cases ins with
  | avx az aw op =>
    cases az with
    | W8 | W16 | W32 => exact h
    | W64 => exact encodeAvxPacket_mono hmono h
  | regular aw w op =>
    cases aw with
    | W8 | W16 | W32 => cases op <;> exact h
    | W64 =>
      cases op with
      | add d s | or d s | adc d s | sbb d s | and d s | sub d s | xor d s | cmp d s =>
        unfold encodeNonBranchPacket encodeAluOp at h ⊢
        refine withRipEst_mono (fun n _ hp => ?_) h
        dsimp only [bind, Except.bind] at hp ⊢
        have hmn : RipMono (fun _ x => rr1 n x) (fun _ x => rr2 n x) := fun _ x v => hmono n x v
        cases hrm : resolveRm (fun _ x => rr1 n x) 0 d with
        | error _ => rw [hrm] at hp; cases hp
        | ok rm =>
          rw [hrm] at hp; rw [resolveRm_mono hmn hrm]; dsimp only at hp ⊢
          cases s with
          | imm _ => exact hp
          | regOrMem srm =>
            cases srm with
            | reg _ => exact hp
            | mem sa =>
              cases rm with
              | mem _ => exact hp
              | reg _ =>
                dsimp only at hp ⊢
                cases hma : resolveMemAddr (fun _ x => rr1 n x) 0 sa with
                | error _ => rw [hma] at hp; cases hp
                | ok ma => rw [hma] at hp; rw [resolveMemAddr_mono hmn hma]; exact hp
      | not _ | neg _ | mul _ | imul1 _ | div _ | idiv _ | inc _ | dec _ =>
        unfold encodeNonBranchPacket encodeRmGrp at h ⊢; exact withRipEst_rm_mono hmono h
      | rol _ _ | ror _ _ | shl _ _ | shr _ _ | sar _ _ =>
        unfold encodeNonBranchPacket encodeShiftOp at h ⊢; exact withRipEst_rm_mono hmono h
      | shld _ src _ | shrd _ src _ =>
        unfold encodeNonBranchPacket encodeDoubleShiftOp at h ⊢
        m_if (w == .W8) at h
        m_exc (resolveReg64 src) at h; exact withRipEst_rm_mono hmono h
      | shlx dst _ src2 | sarx dst _ src2 | shrx dst _ src2 =>
        unfold encodeNonBranchPacket encodeBmi2ShiftOp at h ⊢
        m_if (w != .W32 && w != .W64) at h
        m_exc (resolveReg64 dst) at h; m_exc (resolveReg64 src2) at h
        exact withRipEst_rm_mono hmono h
      | popcnt d _ | tzcnt d _ | lzcnt d _ =>
        unfold encodeNonBranchPacket at h ⊢
        m_if (w == .W8) at h
        m_exc (resolveReg64 d) at h; exact withRipEst_rm_mono hmono h
      | adcx d _ | adox d _ =>
        unfold encodeNonBranchPacket at h ⊢
        m_if (w != .W32 && w != .W64) at h
        m_exc (resolveReg64 d) at h; exact withRipEst_rm_mono hmono h
      | cmovcc _ d _ =>
        unfold encodeNonBranchPacket at h ⊢
        m_if (w == .W8) at h
        m_exc (resolveReg64 d) at h; exact withRipEst_rm_mono hmono h
      | mov d s =>
        unfold encodeNonBranchPacket encodeMovOp at h ⊢
        refine withRipEst_mono (fun n _ hp => ?_) h
        dsimp only [bind, Except.bind] at hp ⊢
        have hmn : RipMono (fun _ x => rr1 n x) (fun _ x => rr2 n x) := fun _ x v => hmono n x v
        cases s with
        | imm c =>
          m_exc (evalConstInt c) at hp
          cases d with
          | reg _ => exact hp
          | mem ma =>
            m_exc (resolveImmVal w c) at hp
            cases hma : resolveMemAddr (fun _ x => rr1 n x) 0 ma with
            | error _ => rw [hma] at hp; cases hp
            | ok _ => rw [hma] at hp; rw [resolveMemAddr_mono hmn hma]; exact hp
        | regOrMem srm =>
          cases srm with
          | reg _ =>
            cases hrm : resolveRm (fun _ x => rr1 n x) 0 d with
            | error _ => rw [hrm] at hp; cases hp
            | ok _ => rw [hrm] at hp; rw [resolveRm_mono hmn hrm]; exact hp
          | mem sa =>
            cases d with
            | mem _ => exact hp
            | reg dr =>
              m_exc (resolveReg64 dr) at hp
              cases hma : resolveMemAddr (fun _ x => rr1 n x) 0 sa with
              | error _ => rw [hma] at hp; cases hp
              | ok _ => rw [hma] at hp; rw [resolveMemAddr_mono hmn hma]; exact hp
      | movsx d _ =>
        unfold encodeNonBranchPacket encodeMovsxOp at h ⊢
        cases d with
        | mem _ => exact h
        | reg r =>
          dsimp only [bind, Except.bind] at h ⊢; m_exc (resolveReg64 r) at h
          split at h
          · cases h
          · next hok => simp only [hok]; exact withRipEst_rm_mono hmono h
      | movzx d _ =>
        unfold encodeNonBranchPacket encodeMovzxOp at h ⊢
        cases d with
        | mem _ => exact h
        | reg r =>
          dsimp only [bind, Except.bind] at h ⊢; m_exc (resolveReg64 r) at h
          split at h
          · cases h
          · next hok => simp only [hok]; exact withRipEst_rm_mono hmono h
      | setcc _ _ =>
        unfold encodeNonBranchPacket at h ⊢; m_if (w != .W8) at h; exact withRipEst_rm_mono hmono h
      | lea d _ =>
        unfold encodeNonBranchPacket at h ⊢
        m_if (w == .W8) at h
        m_exc (resolveReg64 d) at h; exact withRipEst_mem_mono hmono h
      | test _ _ =>
        unfold encodeNonBranchPacket encodeTestOp at h ⊢; exact withRipEst_rm_mono hmono h
      | imul o d s =>
        cases o with
        | some _ => dsimp only [encodeNonBranchPacket] at h ⊢; exact h
        | none =>
          cases d with
          | mem _ => dsimp only [encodeNonBranchPacket] at h ⊢; exact h
          | reg r =>
            unfold encodeNonBranchPacket encodeImul2Op at h ⊢
            m_if (w == .W8) at h
            m_exc (resolveReg64 r) at h
            refine withRipEst_mono (fun n _ hp => ?_) h
            cases s with
            | imm _ => exact hp
            | regOrMem rm =>
              dsimp only at hp ⊢
              cases hrm : resolveRm (fun _ x => rr1 n x) 0 rm with
              | error _ => rw [hrm] at hp; cases hp
              | ok _ => rw [hrm] at hp; rw [resolveRm_mono (fun _ x v => hmono n x v) hrm]; exact hp
      | rorx d _ c =>
        unfold encodeNonBranchPacket at h ⊢
        m_if (w != .W32 && w != .W64) at h
        m_exc (resolveReg64 d) at h; m_exc (resolveImm8Const "rorx" c) at h
        exact withRipEst_rm_mono hmono h
      | mulx hi lo _ =>
        unfold encodeNonBranchPacket at h ⊢
        m_if (w != .W32 && w != .W64) at h
        m_exc (resolveReg64 hi) at h; m_exc (resolveReg64 lo) at h; exact withRipEst_rm_mono hmono h
      | jmp tgt | call tgt =>
        cases tgt with
        | mem _ =>
          unfold encodeNonBranchPacket at h ⊢; m_if (w != .W64) at h
          exact withRipEst_mem_mono hmono h
        | _ => dsimp only [encodeNonBranchPacket] at h ⊢; exact h
      | prefetch hint _ =>
        cases hint with
        | t0 | t1 =>
          unfold encodeNonBranchPacket at h ⊢; m_if (w != .W64) at h
          exact withRipEst_mem_mono hmono h
        | t2 | nta => dsimp only [encodeNonBranchPacket] at h ⊢; exact h
      | push src =>
        cases src with
        | imm _ => dsimp only [encodeNonBranchPacket] at h ⊢; exact h
        | regOrMem rm => cases rm <;> (dsimp only [encodeNonBranchPacket] at h ⊢; exact h)
      | pop dst =>
        cases dst <;> (dsimp only [encodeNonBranchPacket] at h ⊢; exact h)
      | _ => dsimp only [encodeNonBranchPacket] at h ⊢; exact h

/-- Monotonicity of `encodeDirectiveAt` when the label resolver `L2` extends `L1`. -/
public theorem encodeDirectiveAt_mono {rc : RelaxChoices}
    {L1 L2 : String → Option Nat}
    (hL : ∀ s off, L1 s = some off → L2 s = some off)
    {pc br : Nat} {d : Kraken.X64.Directive} {r : List UInt8 × Nat}
    (h : encodeDirectiveAt rc L1 pc br d = .ok r) :
    encodeDirectiveAt rc L2 pc br d = .ok r := by
  cases d with
  | label _ | byteArray _ | word _ _ | align _ _ | nop _ | nops _ => exact h
  | instr ins =>
    unfold encodeDirectiveAt at h ⊢
    dsimp only [bind, Except.bind] at h ⊢
    cases hbr : isRelBranchInstr ins with
    | some b =>
      rcases b with ⟨isJcc, cc, res⟩
      rw [hbr] at h; dsimp only at h ⊢
      cases hres : res with
      | error _ => rw [hres] at h; cases h
      | ok tgt =>
        rw [hres] at h; dsimp only at h ⊢
        cases tgt with
        | inr _ => exact h
        | inl sym =>
          dsimp only at h ⊢
          cases hl1 : L1 sym with
          | none => rw [hl1] at h; cases h
          | some tpc => rw [hl1] at h; rw [hL sym tpc hl1]; exact h
    | none =>
      rw [hbr] at h; dsimp only at h ⊢
      cases hcl : isRelCallInstr ins with
      | some res =>
        rw [hcl] at h; dsimp only at h ⊢
        cases hres : res with
        | error _ => rw [hres] at h; cases h
        | ok tgt =>
          rw [hres] at h; dsimp only at h ⊢
          cases tgt with
          | inr _ => exact h
          | inl sym =>
            dsimp only at h ⊢
            cases hl1 : L1 sym with
            | none => rw [hl1] at h; cases h
            | some tpc => rw [hl1] at h; rw [hL sym tpc hl1]; exact h
      | none =>
        rw [hcl] at h; dsimp only at h ⊢
        let rr1 : Nat → ConstExpr → Except String (BitVec 32) := fun len disp =>
          match extractRelLabel? disp with
          | some sym => match L1 sym with
            | some tpc => checkSignedBits "ripRel32" 32 ((tpc : Int) - ((pc + len : Nat) : Int))
            | none => .error s!"undefined RIP-relative target '{sym}'"
          | none => do checkSignedBits "ripRel32" 32 (← evalConstInt disp)
        let rr2 : Nat → ConstExpr → Except String (BitVec 32) := fun len disp =>
          match extractRelLabel? disp with
          | some sym => match L2 sym with
            | some tpc => checkSignedBits "ripRel32" 32 ((tpc : Int) - ((pc + len : Nat) : Int))
            | none => .error s!"undefined RIP-relative target '{sym}'"
          | none => do checkSignedBits "ripRel32" 32 (← evalConstInt disp)
        change (Except.bind (encodeNonBranchPacket rr1 ins) fun pkt =>
          Except.ok (encodePacket pkt, br)) = .ok r at h
        change (Except.bind (encodeNonBranchPacket rr2 ins) fun pkt =>
          Except.ok (encodePacket pkt, br)) = .ok r
        cases hp : encodeNonBranchPacket rr1 ins with
        | error _ => rw [hp] at h; cases h
        | ok pkt =>
          rw [hp] at h
          have hp2 : encodeNonBranchPacket rr2 ins = .ok pkt :=
            encodeNonBranchPacket_mono (fun len disp v hv => by
              dsimp only [rr1, rr2] at hv ⊢
              cases hx : extractRelLabel? disp with
              | none => rw [hx] at hv; exact hv
              | some sym =>
                rw [hx] at hv; dsimp only at hv ⊢
                cases hl1 : L1 sym with
                | none => rw [hl1] at hv; cases hv
                | some tpc => rw [hl1] at hv; rw [hL sym tpc hl1]; exact hv) hp
          rw [hp2]; exact h

#assert_std3 encodeDirectiveAt_mono

end LeanQbeTest.T.Lk4fSingleFileRoImgMono
