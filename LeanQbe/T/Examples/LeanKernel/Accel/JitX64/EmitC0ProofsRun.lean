/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.Accel.JitX64.EmitC0Program
public import LeanQbe.T.Examples.LeanKernel.Accel.JitX64.EmitC0Spec
public import LeanQbe.T.Examples.LeanKernel.Accel.JitX64.EmitC0ProofsBase
public import LeanQbe.T.Examples.LeanKernel.Accel.Proofs
import LeanQbe.T.Examples.LeanKernel.Accel.CoreVM.Spec
import LeanQbe.T.Examples.LeanKernel.Accel.CoreVM.ProofsDecode
import LeanQbe.T.Logic.Rules
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.C0StepRules
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.Bytes
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.Std.Array
import LeanQbe.T.Logic.FrameCalc.Std.Loop
import LeanQbe.T.Logic.FrameCalc.Std.Region
import LeanQbe.T.Logic.FrameCalc.Std.RegionBytes
import LeanQbe.T.Logic.FrameCalc.C0Stepper
meta import LeanQbe.T.Logic.FrameCalc.C0Stepper

/-!
# Runtime Validator, SFI Checker, Pass-1/Pass-2, & Entrypoint WP Proofs (`JitX64.EmitC0ProofsRun`)

Architecture-free (`0` ISA imports, `framecalc.check true`, `<= std3`):
1. Wire-format bridges reusing `CoreVM.ProofsDecode` (`ValidHeaderMod`, `fnWordOff`, `readWord64`).
2. FrameCalc WP proofs for `jit_validate_header_mod`, `jit_find_fn`, `jit_instr_valid_raw`,
   `jit_is_guarded_op`, `jit_mem_width`, `jit_is_module_ok`, `jit_x64_pass1`, `jit_x64_pass2`,
   and `jit_x64_emit_lqb0`.
3. Full `ModuleOk emitC0_module emitC0Env` certification.
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.LeanKernel.Accel.JitX64.EmitC0

open Std Std.ExtHashMap
open LeanQbe.T LeanQbe.T.FC LeanQbe.T.FC.RegionBytes
open LeanQbe.T.Examples.LeanKernel.Accel
open scoped LeanQbe.T.FC

public section

/-! ## 1. BitVec, `CoreVM` Bridges, & `wp_call_*` Combinators -/

private theorem validHeaderMod_eq_coreVM (progBs : List UInt8) (m : FlatMod0) :
    ValidHeaderMod progBs m ↔ CoreVM.ValidModBytes progBs m := Iff.rfl

private theorem fnWordOffAux_eq_coreVM (fns : List FlatFn0) (acc i : Nat) :
    fnWordOffAux fns acc i = CoreVM.fnWordOffAux fns acc i := by
  induction fns generalizing acc i with
  | nil => cases i <;> rfl
  | cons fn rest ih =>
    cases i with
    | zero => rfl
    | succ k => exact ih (acc + 1 + fn.code.length) k

private theorem fnWordOff_eq_coreVM (fns : List FlatFn0) (i : Nat) :
    fnWordOff fns i = CoreVM.fnWordOff fns i :=
  fnWordOffAux_eq_coreVM fns 2 i

private theorem encodeBytesU8_eq_coreVM (bs : List UInt8) :
    CoreVM.encodeBytesU8 bs = encodeBytesU8 bs := rfl

private theorem bytesToNats_eq_coreVM (bs : List UInt8) :
    CoreVM.bytesToNats bs = bytesToNats bs := rfl

private theorem bv64_and_u32_toNat (w : BitVec 64) :
    (w &&& 0xFFFFFFFF).toNat = w.toNat % u32Mod := by
  rw [BitVec.toNat_and, show (0xFFFFFFFF : BitVec 64).toNat = 2 ^ 32 - 1 from rfl,
    Nat.and_two_pow_sub_one_eq_mod]

private theorem bv64_lshr32_toNat (w : BitVec 64) :
    (w >>> 32).toNat = (Nat.shiftRight w.toNat 32) % u32Mod := by
  rw [BitVec.toNat_ushiftRight,
    show Nat.shiftRight w.toNat 32 = w.toNat >>> 32 from rfl, Nat.shiftRight_eq_div_pow]
  have hlt : w.toNat / 2 ^ 32 < u32Mod := by unfold u32Mod; omega
  exact (Nat.mod_eq_of_lt hlt).symm

private theorem bv64_and_u8_toNat (w : BitVec 64) : (w &&& 0xFF).toNat = w.toNat % 256 := by
  rw [BitVec.toNat_and, show (0xFF : BitVec 64).toNat = 2 ^ 8 - 1 from rfl,
    Nat.and_two_pow_sub_one_eq_mod]

private theorem bv64_shr8_u8_toNat (w : BitVec 64) :
    ((w >>> 8) &&& 0xFF).toNat = (Nat.shiftRight w.toNat 8) % 256 := by
  rw [BitVec.toNat_and, BitVec.toNat_ushiftRight,
    show (0xFF : BitVec 64).toNat = 2 ^ 8 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]; rfl

private theorem bv64_shr16_u8_toNat (w : BitVec 64) :
    ((w >>> 16) &&& 0xFF).toNat = (Nat.shiftRight w.toNat 16) % 256 := by
  rw [BitVec.toNat_and, BitVec.toNat_ushiftRight,
    show (0xFF : BitVec 64).toNat = 2 ^ 8 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]; rfl

private theorem bv64_shr24_u8_toNat (w : BitVec 64) :
    ((w >>> 24) &&& 0xFF).toNat = (Nat.shiftRight w.toNat 24) % 256 := by
  rw [BitVec.toNat_and, BitVec.toNat_ushiftRight,
    show (0xFF : BitVec 64).toNat = 2 ^ 8 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]; rfl

private theorem bv64_shr16_u16_toNat (w : BitVec 64) :
    ((w >>> 16) &&& 0xFFFF).toNat = (Nat.shiftRight w.toNat 16) % 65536 := by
  rw [BitVec.toNat_and, BitVec.toNat_ushiftRight,
    show (0xFFFF : BitVec 64).toNat = 2 ^ 16 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]; rfl

private theorem bv64_lshr3_toNat (w : BitVec 64) : (w >>> 3).toNat = w.toNat / 8 := by
  rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]

private theorem bv64_and7_toNat (w : BitVec 64) : (w &&& 7).toNat = w.toNat % 8 := by
  rw [BitVec.toNat_and, show (7 : BitVec 64).toNat = 2 ^ 3 - 1 from rfl,
    Nat.and_two_pow_sub_one_eq_mod]

private theorem bv64_ofNat_loadLE8_toNat (bs : List UInt8) (addr : Nat) :
    (BitVec.ofNat 64 (loadLE (bytesToNats bs) addr 8)).toNat =
      loadLE (bytesToNats bs) addr 8 := by
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (loadLE_lt (bytesToNats bs) addr 8)]

private theorem readWord64_progBs (bs : List UInt8) (idx : Nat) (h : 8 * idx + 8 ≤ bs.length) :
    readWord64 (encodeBytesU8 bs) idx = loadLE (bytesToNats bs) (8 * idx) 8 :=
  CoreVM.readWord64_encodeBytesU8 bs idx h

theorem wp_call_jit_load_le64 {Γ : Env} (hLoad : Γ.Has "jit_load_le64" jitLoadLe64Spec)
    {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {a1 a2 : Arg Val i64} {k : Tup Val [i64] → Expr Val Cont rs}
    (bs : List UInt8) (R : Mem 64 → Prop) (bufPtr : BitVec 64) (offNat : Nat)
    (hbuf : a1.val = bufPtr) (hoff : a2.val.toNat = offNat)
    (hfit : bs.length ≤ 2 ^ 64) (hbounds : offNat + 8 ≤ bs.length)
    (hm : (Eq (bs.At bufPtr) ⋆ R) m)
    (hk : ∀ v : BitVec 64, v.toNat = loadLE (bytesToNats bs) offNat 8 →
      wp Γ Q X (k (v, ())) m) :
    wp Γ Q X (.call "jit_load_le64" (as := [i64, i64]) (bs := [i64]) (a1, a2, ()) k) m := by
  refine ⟨fun r m' => wp Γ Q X (k r) m', X, ?_, fun _ _ h => h, fun _ _ _ _ h => h⟩
  refine hLoad (a1.val, a2.val, ()) m _ X ⟨bs, R, hfit, ?_, ?_, ?_⟩
  · rw [hoff]; exact hbounds
  · rw [hbuf]; exact hm
  · change wp Γ Q X (k (BitVec.ofNat 64 (loadLE (bytesToNats bs) a2.val.toNat 8), ())) m
    rw [hoff]; exact hk _ (bv64_ofNat_loadLE8_toNat bs offNat)

theorem wp_call_jit_find_fn {Γ : Env} (hFind : Γ.Has "jit_find_fn" jitFindFnSpec)
    {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {a1 a2 : Arg Val i64} {k : Tup Val [i64] → Expr Val Cont rs}
    (progBs : List UInt8) (p : FlatMod0) (R : Mem 64 → Prop) (modPtr : BitVec 64) (idx : Nat)
    (hmod : a1.val = modPtr) (hidx : a2.val.toNat = idx)
    (hv : ValidHeaderMod progBs p) (hlt : idx < p.fns.length) (hm : (Eq (progBs.At modPtr) ⋆ R) m)
    (hk : wp Γ Q X (k (BitVec.ofNat 64 (fnWordOff p.fns idx), ())) m) :
    wp Γ Q X (.call "jit_find_fn" (as := [i64, i64]) (bs := [i64]) (a1, a2, ()) k) m := by
  refine ⟨fun r m' => wp Γ Q X (k r) m', X, ?_, fun _ _ h => h, fun _ _ _ _ h => h⟩
  refine hFind (a1.val, a2.val, ()) m _ X ⟨progBs, p, R, hv, ?_, ?_, ?_⟩
  · rw [hidx]; exact hlt
  · rw [hmod]; exact hm
  · change wp Γ Q X (k (BitVec.ofNat 64 (fnWordOff p.fns a2.val.toNat), ())) m
    rw [hidx]; exact hk

/-! ## 2. WP Proofs: `jit_validate_header_mod` & `jit_find_fn` -/

private def validFnsTail (prog wordIdx totalWords remFns : Nat) (needAbi0 : Bool) : Prop :=
  ∃ fns,
    decodeFns prog wordIdx totalWords remFns = some (fns, totalWords) ∧
    fnsRegsOk fns = true ∧
    (needAbi0 = true → match fns with
      | [] => False
      | fn0 :: _ => Nat.beq fn0.numArgs abiNumArgs = true ∧
                    Nat.ble abiNumArgs fn0.numRegs = true)

private theorem validFnsTail_zero_iff (prog wordIdx totalWords : Nat) :
    validFnsTail prog wordIdx totalWords 0 false ↔ wordIdx = totalWords := by
  constructor
  · rintro ⟨fns, hdec, _, _⟩
    simp only [decodeFns, Option.some.injEq, Prod.mk.injEq] at hdec
    exact hdec.2
  · intro heq
    exact ⟨[], by simp [decodeFns, heq], rfl, by intro h; cases h⟩

private theorem validFnsTail_succ_oob {prog wordIdx totalWords k : Nat} {needAbi0 : Bool}
    (hge : totalWords ≤ wordIdx) :
    ¬ validFnsTail prog wordIdx totalWords (k + 1) needAbi0 := by
  rintro ⟨fns, hdec, _, _⟩
  unfold decodeFns at hdec
  have hble : Nat.ble (wordIdx + 1) totalWords = false :=
    Bool.eq_false_iff.mpr (mt Nat.ble_eq.mp (by omega))
  rw [hble] at hdec; cases hdec

private theorem validFnsTail_succ_iff {prog wordIdx totalWords k : Nat} {needAbi0 : Bool}
    (hlt : wordIdx < totalWords) :
    validFnsTail prog wordIdx totalWords (k + 1) needAbi0 ↔
      ((Nat.shiftRight (readWord64 prog wordIdx) 16) % 65536 = 0 ∧
       (Nat.shiftRight (readWord64 prog wordIdx) 32) % u32Mod ≤ totalWords - (wordIdx + 1) ∧
       readWord64 prog wordIdx % 256 ≤ (Nat.shiftRight (readWord64 prog wordIdx) 8) % 256 ∧
       (needAbi0 = true →
         readWord64 prog wordIdx % 256 = abiNumArgs ∧
         abiNumArgs ≤ (Nat.shiftRight (readWord64 prog wordIdx) 8) % 256) ∧
       validFnsTail prog (wordIdx + 1 + (Nat.shiftRight (readWord64 prog wordIdx) 32) % u32Mod)
         totalWords k false) := by
  have hble1 : Nat.ble (wordIdx + 1) totalWords = true := Nat.ble_eq.mpr (by omega)
  have hnrMax : (Nat.shiftRight (readWord64 prog wordIdx) 8) % 256 ≤ maxRegs := by
    dsimp only [maxRegs]; omega
  constructor
  · rintro ⟨fns, hdec, hreg, habi⟩
    unfold decodeFns at hdec
    rw [hble1] at hdec; simp only [↓reduceIte] at hdec
    split at hdec
    · rename_i hchk
      split at hdec
      · rename_i rest endIdx hrec
        simp only [Bool.and_eq_true, Nat.beq_eq, Nat.ble_eq] at hchk
        simp only [Option.some.injEq, Prod.mk.injEq] at hdec
        rcases hdec with ⟨rfl, rfl⟩
        simp only [fnsRegsOk, Bool.and_eq_true, Nat.ble_eq] at hreg
        refine ⟨hchk.1, hchk.2, hreg.1.1, ?_, ⟨rest, hrec, hreg.2, by intro h; cases h⟩⟩
        intro hn; have ha := habi hn; simp only [Nat.beq_eq, Nat.ble_eq] at ha; exact ha
      · cases hdec
    · cases hdec
  · rintro ⟨hrsv, hcl, hnaNr, habi, ⟨rest, hrec, hregRest, _⟩⟩
    have hchk : (Nat.beq ((Nat.shiftRight (readWord64 prog wordIdx) 16) % 65536) 0 &&
        Nat.ble ((Nat.shiftRight (readWord64 prog wordIdx) 32) % u32Mod)
          (totalWords - (wordIdx + 1))) = true := by
      simp only [Bool.and_eq_true, Nat.beq_eq, Nat.ble_eq]; exact ⟨hrsv, hcl⟩
    refine ⟨{ numArgs := readWord64 prog wordIdx % 256
              numRegs := (Nat.shiftRight (readWord64 prog wordIdx) 8) % 256
              code := decodeInstrs prog (wordIdx + 1)
                ((Nat.shiftRight (readWord64 prog wordIdx) 32) % u32Mod) } :: rest,
            ?_, ?_, ?_⟩
    · unfold decodeFns; rw [hble1]; dsimp only; rw [hchk]; simp only [↓reduceIte, hrec]
    · simp only [fnsRegsOk, Bool.and_eq_true, Nat.ble_eq]
      exact ⟨⟨hnaNr, hnrMax⟩, hregRest⟩
    · intro hn; obtain ⟨h6a, h6r⟩ := habi hn; simp only [Nat.beq_eq, Nat.ble_eq]; exact ⟨h6a, h6r⟩

private theorem exists_validHeaderMod_iff_tail {progBs : List UInt8}
    (hlen : progBs.length < maxArenaLen) (hmod8 : progBs.length % 8 = 0)
    (hge2 : 2 ≤ progBs.length / 8) :
    let prog := encodeBytesU8 progBs
    let totalWords := progBs.length / 8
    let w0 := readWord64 prog 0
    let w1 := readWord64 prog 1
    (∃ m0, ValidHeaderMod progBs m0) ↔
      (w0 % u32Mod = lqb0Magic ∧
       (Nat.shiftRight w0 32) % u32Mod ≠ 0 ∧
       w1 % u32Mod ≤ maxBufLen ∧
       (Nat.shiftRight w1 32) % u32Mod ≤ maxAllowedDepth ∧
       validFnsTail prog 2 totalWords ((Nat.shiftRight w0 32) % u32Mod) true) := by
  dsimp only
  have hsbl : sizedBytesLen? (encodeBytesU8 progBs) = some progBs.length := by
    unfold encodeBytesU8
    have h := sizedBytesLen?_encodeBytesNat (bs := bytesToNats progBs)
      (by rw [bytesToNats_length]; exact hlen)
    rwa [bytesToNats_length] at h
  constructor
  · rintro ⟨m0, hv⟩
    have hv' := (validHeaderMod_eq_coreVM progBs m0).mp hv
    obtain ⟨_, _, _, _, _, _, _, hnfPos, _, houtLe, hmdLe⟩ :=
      CoreVM.validModBytes_props hv'
    obtain ⟨_, _, hmag, hnf, hout, hmd, hfns⟩ :=
      CoreVM.decodeMod0_encodeBytesU8_unpack hv.1 hv.2.1
    rw [encodeBytesU8_eq_coreVM] at hmag hnf hout hmd hfns
    refine ⟨hmag, by omega, by omega, by omega, ⟨m0.fns, ?_, ?_, ?_⟩⟩
    · rwa [hnf]
    · cases hfl : m0.fns with
      | nil => have hhok := hv.2.2; simp [headerOk, hfl] at hhok
      | cons _ _ =>
        have hhok := hv.2.2; simp only [headerOk, hfl, Bool.and_eq_true] at hhok; exact hhok.2
    · intro _
      cases hfl : m0.fns with
      | nil => have hhok := hv.2.2; simp [headerOk, hfl] at hhok
      | cons _ _ =>
        have hhok := hv.2.2; simp only [headerOk, hfl, Bool.and_eq_true] at hhok
        exact ⟨hhok.1.1.2, hhok.1.2⟩
  · rintro ⟨hmag, hnfNe, houtLe, hmdLe, ⟨fns, hdecFns, hregOk, habi⟩⟩
    let m0 : FlatMod0 :=
      { outLen := readWord64 (encodeBytesU8 progBs) 1 % u32Mod
        maxDepth := Nat.shiftRight (readWord64 (encodeBytesU8 progBs) 1) 32 % u32Mod
        fns := fns }
    refine ⟨m0, hlen, ?_, ?_⟩
    · unfold decodeMod0; rw [hsbl]; dsimp only
      rw [Nat.beq_eq.mpr hmod8, Nat.ble_eq.mpr hge2, Nat.beq_eq.mpr hmag, hdecFns]
      simp [m0]
    · cases hfl : fns with
      | nil =>
        have hlen0 := CoreVM.decodeFns_length hdecFns; rw [hfl] at hlen0
        exact absurd hlen0.symm hnfNe
      | cons fn0 rest =>
        have ha := habi rfl; rw [hfl] at ha
        simp only [headerOk, m0, hfl, Bool.and_eq_true, Nat.ble_eq]
        exact ⟨⟨⟨⟨houtLe, hmdLe⟩, ha.1⟩, Nat.ble_eq.mp ha.2⟩, hfl ▸ hregOk⟩

private theorem validate_tail_not_mod {progBs : List UInt8} {totalW numFns wordIdx fi : Nat}
    {needAbi0 : Bool}
    (hlenLt : progBs.length < maxArenaLen) (hmod8 : progBs.length % 8 = 0)
    (hge2 : 2 ≤ progBs.length / 8) (htot : totalW = progBs.length / 8)
    (hnf : numFns = (Nat.shiftRight (readWord64 (encodeBytesU8 progBs) 0) 32) % u32Mod)
    (hiff : validFnsTail (encodeBytesU8 progBs) 2 totalW numFns true ↔
      validFnsTail (encodeBytesU8 progBs) wordIdx totalW (numFns - fi) needAbi0)
    (hfail : ¬ validFnsTail (encodeBytesU8 progBs) wordIdx totalW (numFns - fi) needAbi0) :
    ∀ m0, ¬ ValidHeaderMod progBs m0 := by
  intro m0 hv
  have hvt := ((exists_validHeaderMod_iff_tail hlenLt hmod8 hge2).mp ⟨m0, hv⟩).2.2.2.2
  rw [← htot, ← hnf] at hvt
  exact hfail (hiff.mp hvt)

private theorem validate_step_fail_of_hdr {progBs : List UInt8} {totalW numFns wordIdx fi : Nat}
    {needAbi0 : Bool} {hdr : BitVec 64}
    (hwiLt : wordIdx < totalW) (hfiLt : fi < numFns)
    (hbd : 8 * wordIdx + 8 ≤ progBs.length)
    (hhdr : hdr.toNat = loadLE (bytesToNats progBs) (8 * wordIdx) 8)
    (hbad : (hdr >>> 16 &&& 0xFFFF) ≠ 0 ∨
            totalW - (wordIdx + 1) < (hdr >>> 32).toNat ∨
            (hdr >>> 8 &&& 0xFF).toNat < (hdr &&& 0xFF).toNat ∨
            (needAbi0 = true ∧ ((hdr &&& 0xFF) ≠ 6 ∨ (hdr >>> 8 &&& 0xFF).toNat < 6))) :
    ¬ validFnsTail (encodeBytesU8 progBs) wordIdx totalW (numFns - fi) needAbi0 := by
  intro htail
  have hhdrEq : readWord64 (encodeBytesU8 progBs) wordIdx = hdr.toNat := by
    rw [hhdr]; exact readWord64_progBs progBs wordIdx hbd
  rw [show numFns - fi = (numFns - (fi + 1)) + 1 by omega] at htail
  obtain ⟨hrsv, hcl, hnaNr, habi, _⟩ := (validFnsTail_succ_iff hwiLt).mp htail
  rw [hhdrEq] at hrsv hcl hnaNr habi
  rcases hbad with h1 | h2 | h3 | ⟨hneed, h4 | h5⟩
  · apply h1; apply BitVec.eq_of_toNat_eq; rw [bv64_shr16_u16_toNat, hrsv]; rfl
  · rw [bv64_lshr32_toNat] at h2; omega
  · rw [bv64_shr8_u8_toNat, bv64_and_u8_toNat] at h3; omega
  · obtain ⟨h6a, _⟩ := habi hneed
    apply h4; apply BitVec.eq_of_toNat_eq; rw [bv64_and_u8_toNat, h6a]; rfl
  · obtain ⟨_, h6r⟩ := habi hneed
    rw [bv64_shr8_u8_toNat] at h5; dsimp only [abiNumArgs] at h6r; omega

private theorem validate_step_ok_of_hdr {progBs : List UInt8} {totalW numFns wordIdx fi : Nat}
    {needAbi0 : Bool} {hdr : BitVec 64}
    (hwiLt : wordIdx < totalW) (hfiLt : fi < numFns)
    (hbd : 8 * wordIdx + 8 ≤ progBs.length)
    (hhdr : hdr.toNat = loadLE (bytesToNats progBs) (8 * wordIdx) 8)
    (hrsv : (hdr >>> 16 &&& 0xFFFF) = 0)
    (hcl : (hdr >>> 32).toNat ≤ totalW - (wordIdx + 1))
    (hnaNr : ¬ (hdr >>> 8 &&& 0xFF).toNat < (hdr &&& 0xFF).toNat)
    (habi : needAbi0 = true → (hdr &&& 0xFF) = 6 ∧ ¬ (hdr >>> 8 &&& 0xFF).toNat < 6) :
    validFnsTail (encodeBytesU8 progBs) wordIdx totalW (numFns - fi) needAbi0 ↔
      validFnsTail (encodeBytesU8 progBs) (wordIdx + 1 + (hdr >>> 32).toNat) totalW
        (numFns - (fi + 1)) false := by
  have hhdrEq : readWord64 (encodeBytesU8 progBs) wordIdx = hdr.toNat := by
    rw [hhdr]; exact readWord64_progBs progBs wordIdx hbd
  rw [show numFns - fi = (numFns - (fi + 1)) + 1 by omega, validFnsTail_succ_iff hwiLt, hhdrEq]
  have hrsv' : (Nat.shiftRight hdr.toNat 16) % 65536 = 0 := by
    have h := congrArg BitVec.toNat hrsv; rwa [bv64_shr16_u16_toNat] at h
  have hcl' : (Nat.shiftRight hdr.toNat 32) % u32Mod ≤ totalW - (wordIdx + 1) := by
    rwa [bv64_lshr32_toNat] at hcl
  have hclEq : (hdr >>> 32).toNat = (Nat.shiftRight hdr.toNat 32) % u32Mod := bv64_lshr32_toNat hdr
  have hnaNr' : hdr.toNat % 256 ≤ (Nat.shiftRight hdr.toNat 8) % 256 := by
    rw [bv64_shr8_u8_toNat, bv64_and_u8_toNat] at hnaNr; omega
  have habi' : needAbi0 = true →
      hdr.toNat % 256 = abiNumArgs ∧ abiNumArgs ≤ (Nat.shiftRight hdr.toNat 8) % 256 := by
    intro hn; obtain ⟨h6a, h6r⟩ := habi hn
    have h6a' := congrArg BitVec.toNat h6a; rw [bv64_and_u8_toNat] at h6a'
    rw [bv64_shr8_u8_toNat] at h6r; exact ⟨h6a', by dsimp only [abiNumArgs]; omega⟩
  rw [hclEq]; exact ⟨fun h => h.2.2.2.2, fun h => ⟨hrsv', hcl', hnaNr', habi', h⟩⟩

private theorem jit_validate_exit_bad {progBs : List UInt8}
    {totalWBv numFnsBv wordIdx fi : BitVec 64}
    (hlenLt : progBs.length < maxArenaLen) (hmod8 : progBs.length % 8 = 0)
    (hge2 : 2 ≤ progBs.length / 8)
    (htotEq : totalWBv.toNat = progBs.length / 8)
    (hnfEq : numFnsBv.toNat =
      (Nat.shiftRight (readWord64 (encodeBytesU8 progBs) 0) 32) % u32Mod)
    (hnfPos : numFnsBv.toNat ≠ 0)
    (hTailIff : validFnsTail (encodeBytesU8 progBs) 2 totalWBv.toNat numFnsBv.toNat true ↔
      validFnsTail (encodeBytesU8 progBs) wordIdx.toNat totalWBv.toNat
        (numFnsBv.toNat - fi.toNat) (fi == 0))
    (hfiLe : fi.toNat ≤ numFnsBv.toNat)
    (hnl : ¬ fi.toNat < numFnsBv.toNat)
    (hneW : wordIdx ≠ totalWBv) :
    ∀ p : FlatMod0, ¬ ValidHeaderMod progBs p := by
  have hfiEq : fi.toNat = numFnsBv.toNat := by omega
  have hfiBeqF : (fi == 0) = false := by
    have hne : fi ≠ 0 := by
      intro h; rw [h] at hfiEq; change 0 = numFnsBv.toNat at hfiEq
      exact absurd hfiEq.symm hnfPos
    exact Bool.eq_false_iff.mpr (mt beq_iff_eq.mp hne)
  refine validate_tail_not_mod hlenLt hmod8 hge2 htotEq hnfEq hTailIff ?_
  rw [hfiEq, Nat.sub_self, hfiBeqF, validFnsTail_zero_iff]
  exact fun heq => hneW (BitVec.eq_of_toNat_eq heq)

private theorem jit_validate_exit_ok {progBs : List UInt8}
    {totalWBv numFnsBv wordIdx fi : BitVec 64}
    (hlenLt : progBs.length < maxArenaLen) (hmod8 : progBs.length % 8 = 0)
    (hge2 : 2 ≤ progBs.length / 8)
    (htotEq : totalWBv.toNat = progBs.length / 8)
    (hmagOk : readWord64 (encodeBytesU8 progBs) 0 % u32Mod = lqb0Magic)
    (hnfEq : numFnsBv.toNat =
      (Nat.shiftRight (readWord64 (encodeBytesU8 progBs) 0) 32) % u32Mod)
    (hnfNe : (Nat.shiftRight (readWord64 (encodeBytesU8 progBs) 0) 32) % u32Mod ≠ 0)
    (houtOk : readWord64 (encodeBytesU8 progBs) 1 % u32Mod ≤ maxBufLen)
    (hmdOk : (Nat.shiftRight (readWord64 (encodeBytesU8 progBs) 1) 32) % u32Mod ≤
      maxAllowedDepth)
    (hnfPos : numFnsBv.toNat ≠ 0)
    (hTailIff : validFnsTail (encodeBytesU8 progBs) 2 totalWBv.toNat numFnsBv.toNat true ↔
      validFnsTail (encodeBytesU8 progBs) wordIdx.toNat totalWBv.toNat
        (numFnsBv.toNat - fi.toNat) (fi == 0))
    (hfiLe : fi.toNat ≤ numFnsBv.toNat)
    (hnl : ¬ fi.toNat < numFnsBv.toNat)
    (heqW : wordIdx = totalWBv) :
    ∃ p : FlatMod0, ValidHeaderMod progBs p := by
  have hfiEq : fi.toNat = numFnsBv.toNat := by omega
  have hfiBeqF : (fi == 0) = false := by
    have hne : fi ≠ 0 := by
      intro h; rw [h] at hfiEq; change 0 = numFnsBv.toNat at hfiEq
      exact absurd hfiEq.symm hnfPos
    exact Bool.eq_false_iff.mpr (mt beq_iff_eq.mp hne)
  have htail0 : validFnsTail (encodeBytesU8 progBs) wordIdx.toNat totalWBv.toNat
      (numFnsBv.toNat - fi.toNat) (fi == 0) := by
    rw [hfiEq, Nat.sub_self, hfiBeqF, validFnsTail_zero_iff, heqW]
  have hvt : validFnsTail (encodeBytesU8 progBs) 2 (progBs.length / 8)
      ((Nat.shiftRight (readWord64 (encodeBytesU8 progBs) 0) 32) % u32Mod) true := by
    rw [← htotEq, ← hnfEq]; exact hTailIff.mpr htail0
  exact (exists_validHeaderMod_iff_tail hlenLt hmod8 hge2).mpr
    ⟨hmagOk, hnfNe, houtOk, hmdOk, hvt⟩

private theorem jit_validate_bad_magic {progBs : List UInt8} {w0Bv : BitVec 64}
    (hw0Eq : readWord64 (encodeBytesU8 progBs) 0 = w0Bv.toNat)
    (hne : (w0Bv &&& 0xFFFFFFFF) ≠ 0x4142514C) :
    ∀ m0 : FlatMod0, ¬ ValidHeaderMod progBs m0 := by
  intro m0 hv
  obtain ⟨_, _, hmag, _, _, _, _⟩ := CoreVM.decodeMod0_encodeBytesU8_unpack hv.1 hv.2.1
  rw [encodeBytesU8_eq_coreVM, hw0Eq] at hmag
  exact hne (BitVec.eq_of_toNat_eq (by rw [bv64_and_u32_toNat, hmag]; rfl))

private theorem jit_validate_bad_nf0 {progBs : List UInt8} {w0Bv : BitVec 64}
    (hw0Eq : readWord64 (encodeBytesU8 progBs) 0 = w0Bv.toNat)
    (h0 : w0Bv >>> 32 = 0) :
    ∀ m0 : FlatMod0, ¬ ValidHeaderMod progBs m0 := by
  intro m0 hv
  have hv' := (validHeaderMod_eq_coreVM progBs m0).mp hv
  obtain ⟨_, _, _, _, _, _, _, hnfPos, _, _, _⟩ := CoreVM.validModBytes_props hv'
  obtain ⟨_, _, _, hnf, _, _, _⟩ := CoreVM.decodeMod0_encodeBytesU8_unpack hv.1 hv.2.1
  rw [encodeBytesU8_eq_coreVM, hw0Eq] at hnf
  have hnf0 : (w0Bv >>> 32).toNat = 0 := by rw [h0]; rfl
  rw [bv64_lshr32_toNat, hnf] at hnf0; omega

private theorem jit_validate_bad_out {progBs : List UInt8} {w1Bv : BitVec 64}
    (hw1Eq : readWord64 (encodeBytesU8 progBs) 1 = w1Bv.toNat)
    (hgt : (134217728 : BitVec 64).toNat < (w1Bv &&& 0xFFFFFFFF).toNat) :
    ∀ m0 : FlatMod0, ¬ ValidHeaderMod progBs m0 := by
  intro m0 hv
  have hv' := (validHeaderMod_eq_coreVM progBs m0).mp hv
  obtain ⟨_, _, _, _, _, _, _, _, _, houtLe, _⟩ := CoreVM.validModBytes_props hv'
  obtain ⟨_, _, _, _, hout, _, _⟩ := CoreVM.decodeMod0_encodeBytesU8_unpack hv.1 hv.2.1
  rw [encodeBytesU8_eq_coreVM, hw1Eq] at hout
  rw [bv64_and_u32_toNat, hout] at hgt
  change maxBufLen < m0.outLen at hgt; omega

private theorem jit_validate_bad_md {progBs : List UInt8} {w1Bv : BitVec 64}
    (hw1Eq : readWord64 (encodeBytesU8 progBs) 1 = w1Bv.toNat)
    (hgt : (256 : BitVec 64).toNat < (w1Bv >>> 32).toNat) :
    ∀ m0 : FlatMod0, ¬ ValidHeaderMod progBs m0 := by
  intro m0 hv
  have hv' := (validHeaderMod_eq_coreVM progBs m0).mp hv
  obtain ⟨_, _, _, _, _, _, _, _, _, _, hmdLe⟩ := CoreVM.validModBytes_props hv'
  obtain ⟨_, _, _, _, _, hmd, _⟩ := CoreVM.decodeMod0_encodeBytesU8_unpack hv.1 hv.2.1
  rw [encodeBytesU8_eq_coreVM, hw1Eq] at hmd
  rw [bv64_lshr32_toNat, hmd] at hgt
  change maxAllowedDepth < m0.maxDepth at hgt; omega

private theorem jit_validate_step_inv {progBs : List UInt8}
    {totalWBv numFnsBv wordIdx fi hdrBv : BitVec 64}
    (hlenLt : progBs.length < maxArenaLen)
    (htotEq : totalWBv.toNat = progBs.length / 8)
    (_hnfPos : numFnsBv.toNat ≠ 0)
    (hfiLt : fi.toNat < numFnsBv.toNat)
    (hwiLt : wordIdx.toNat < totalWBv.toNat)
    (hbd8 : 8 * wordIdx.toNat + 8 ≤ progBs.length)
    (hhdrDef : hdrBv.toNat = loadLE (bytesToNats progBs) (8 * wordIdx.toNat) 8)
    (hrsv : (hdrBv >>> 16 &&& 0xFFFF) = 0)
    (hngCl : ¬ (totalWBv - (wordIdx + 1)).toNat < (hdrBv >>> 32).toNat)
    (hnaNr : ¬ (hdrBv >>> 8 &&& 0xFF).toNat < (hdrBv &&& 0xFF).toNat)
    (habiOk : fi = 0 → (hdrBv &&& 0xFF) = 6 ∧ ¬ (hdrBv >>> 8 &&& 0xFF).toNat < 6)
    (hTailIff : validFnsTail (encodeBytesU8 progBs) 2 totalWBv.toNat numFnsBv.toNat true ↔
      validFnsTail (encodeBytesU8 progBs) wordIdx.toNat totalWBv.toNat
        (numFnsBv.toNat - fi.toNat) (fi == 0)) :
    numFnsBv.toNat - (fi + (1 : BitVec 64)).toNat < numFnsBv.toNat - fi.toNat ∧
    (fi + (1 : BitVec 64)).toNat ≤ numFnsBv.toNat ∧
    (wordIdx + (1 : BitVec 64) + hdrBv >>> 32).toNat ≤ totalWBv.toNat ∧
    (validFnsTail (encodeBytesU8 progBs) 2 totalWBv.toNat numFnsBv.toNat true ↔
      validFnsTail (encodeBytesU8 progBs)
        (wordIdx + (1 : BitVec 64) + hdrBv >>> 32).toNat totalWBv.toNat
        (numFnsBv.toNat - (fi + (1 : BitVec 64)).toNat)
        ((fi + (1 : BitVec 64)) == 0)) := by
  have hfiNext : (fi + (1 : BitVec 64)).toNat = fi.toNat + 1 := by
    rw [BitVec.toNat_add, show (1 : BitVec 64).toNat = 1 from rfl,
      Nat.mod_eq_of_lt (by have := numFnsBv.isLt; omega)]
  have hclLe : (hdrBv >>> 32).toNat ≤ totalWBv.toNat - (wordIdx.toNat + 1) := by
    have hsub : (totalWBv - (wordIdx + 1)).toNat = totalWBv.toNat - (wordIdx.toNat + 1) := by
      have h1 : (wordIdx + (1 : BitVec 64)).toNat = wordIdx.toNat + 1 := by
        rw [BitVec.toNat_add, show (1 : BitVec 64).toNat = 1 from rfl,
          Nat.mod_eq_of_lt (by dsimp only [maxArenaLen] at hlenLt; omega)]
      rw [BitVec.toNat_sub, h1]; omega
    omega
  have hwiNext : (wordIdx + (1 : BitVec 64) + hdrBv >>> 32).toNat =
      wordIdx.toNat + 1 + (hdrBv >>> 32).toNat := by
    rw [BitVec.toNat_add, BitVec.toNat_add, show (1 : BitVec 64).toNat = 1 from rfl,
      Nat.mod_eq_of_lt (by dsimp only [maxArenaLen] at hlenLt; omega),
      Nat.mod_eq_of_lt (by dsimp only [maxArenaLen] at hlenLt; omega)]
  have hfiNextBeqF : ((fi + (1 : BitVec 64)) == 0) = false := by
    have hne : fi + (1 : BitVec 64) ≠ 0 := by
      intro h; have h0 := congrArg BitVec.toNat h
      rw [hfiNext] at h0; change fi.toNat + 1 = 0 at h0; omega
    exact Bool.eq_false_iff.mpr (mt beq_iff_eq.mp hne)
  have hstep := validate_step_ok_of_hdr hwiLt hfiLt hbd8 hhdrDef hrsv hclLe hnaNr
    (fun hneed => habiOk (beq_iff_eq.mp hneed))
  refine ⟨by rw [hfiNext]; omega, by rw [hfiNext]; omega, by rw [hwiNext]; omega, ?_⟩
  rw [hwiNext, hfiNext, hfiNextBeqF]
  exact hTailIff.trans hstep

theorem jit_validate_header_mod_wp (Γ : Env)
    (hLoad : Γ.Has "jit_load_le64" jitLoadLe64Spec) :
    ∀ xs m Q X, jitValidateHeaderModSpec xs m Q X →
      Func.wp Γ jit_validate_header_mod_body xs m Q X := by
  rintro ⟨modPtr, modLen, ⟨⟩⟩ m Q X ⟨progBs, R, hlen, hm, hQ1, hQ0⟩
  unfold Func.wp jit_validate_header_mod_body
  have hfit : progBs.length ≤ 2 ^ 64 := hlen ▸ Nat.le_of_lt modLen.isLt
  c0_hfast_nogrp_nobound
  · apply hQ0; intro m0 hv
    have hlt := hv.1; dsimp only [maxArenaLen] at hlt
    have hge : (268435456 : BitVec 64).toNat ≤ modLen.toNat := by assumption
    change 268435456 ≤ modLen.toNat at hge; omega
  · apply hQ0; intro m0 hv
    obtain ⟨hmod8, _, _, _, _, _, _⟩ := CoreVM.decodeMod0_encodeBytesU8_unpack hv.1 hv.2.1
    have h7 : (modLen &&& 7).toNat = progBs.length % 8 := by rw [hlen]; exact bv64_and7_toNat modLen
    have hne : (modLen &&& 7) ≠ 0 := by assumption
    apply hne; apply BitVec.eq_of_toNat_eq; rw [h7, hmod8]; rfl
  · apply hQ0; intro m0 hv
    obtain ⟨_, hge2, _, _, _, _, _⟩ := CoreVM.decodeMod0_encodeBytesU8_unpack hv.1 hv.2.1
    have hdiv : (modLen >>> 3).toNat = progBs.length / 8 := by
      rw [hlen]; exact bv64_lshr3_toNat modLen
    have hlt2 : (modLen >>> 3).toNat < (2 : BitVec 64).toNat := by assumption
    rw [hdiv] at hlt2; change progBs.length / 8 < 2 at hlt2; omega
  · have hlenLt : progBs.length < maxArenaLen := by
      have hnge : ¬ (268435456 : BitVec 64).toNat ≤ modLen.toNat := by assumption
      change ¬ 268435456 ≤ modLen.toNat at hnge; dsimp only [maxArenaLen]; omega
    have hmod8 : progBs.length % 8 = 0 := by
      have h0 : modLen &&& 7 = 0 := by assumption
      have h7 := bv64_and7_toNat modLen; rw [h0] at h7
      change 0 = modLen.toNat % 8 at h7; omega
    have htot : (modLen >>> 3).toNat = progBs.length / 8 := by
      rw [hlen]; exact bv64_lshr3_toNat modLen
    have hge2 : 2 ≤ progBs.length / 8 := by
      have hnl : ¬ (modLen >>> 3).toNat < (2 : BitVec 64).toNat := by assumption
      rw [htot] at hnl; change ¬ (progBs.length / 8 < 2) at hnl; omega
    have hlenGe16 : 16 ≤ progBs.length := by omega
    refine wp_call_jit_load_le64 hLoad progBs R modPtr 0 rfl rfl hfit (by omega) hm
      fun w0Bv hw0Def => ?_
    refine wp_call_jit_load_le64 hLoad progBs R modPtr 8 rfl rfl hfit (by omega) hm
      fun w1Bv hw1Def => ?_
    have hw0Eq : readWord64 (encodeBytesU8 progBs) 0 = w0Bv.toNat := by
      rw [hw0Def]; exact readWord64_progBs progBs 0 (by omega)
    have hw1Eq : readWord64 (encodeBytesU8 progBs) 1 = w1Bv.toNat := by
      rw [hw1Def]; exact readWord64_progBs progBs 1 (by omega)
    c0_hfast_nogrp_nobound
    · exact hQ0 (jit_validate_bad_magic hw0Eq (by assumption))
    · exact hQ0 (jit_validate_bad_nf0 hw0Eq (by assumption))
    · exact hQ0 (jit_validate_bad_out hw1Eq (by assumption))
    · exact hQ0 (jit_validate_bad_md hw1Eq (by assumption))
    · have hnfNe0 : ¬ (w0Bv >>> 32 = 0) := by assumption
      have hmagEq : (w0Bv &&& 0xFFFFFFFF) = 0x4142514C := by assumption
      have houtNg : ¬ ((134217728 : BitVec 64).toNat < (w1Bv &&& 0xFFFFFFFF).toNat) := by
        assumption
      have hmdNg : ¬ ((256 : BitVec 64).toNat < (w1Bv >>> 32).toNat) := by assumption
      generalize htotDef : (modLen >>> 3) = totalWBv
      generalize hnfDef : (w0Bv >>> 32) = numFnsBv
      have htotEq : totalWBv.toNat = progBs.length / 8 := by
        rw [← htotDef, hlen]; exact bv64_lshr3_toNat modLen
      have hmagOk : readWord64 (encodeBytesU8 progBs) 0 % u32Mod = lqb0Magic := by
        have h := congrArg BitVec.toNat hmagEq; rwa [bv64_and_u32_toNat, ← hw0Eq] at h
      have hnfEq : numFnsBv.toNat =
          (Nat.shiftRight (readWord64 (encodeBytesU8 progBs) 0) 32) % u32Mod := by
        rw [← hnfDef, bv64_lshr32_toNat, hw0Eq]
      have hnfNe : (Nat.shiftRight (readWord64 (encodeBytesU8 progBs) 0) 32) % u32Mod ≠ 0 := by
        intro h0; apply hnfNe0; apply BitVec.eq_of_toNat_eq; rw [hnfDef, hnfEq, h0]; rfl
      have houtOk : readWord64 (encodeBytesU8 progBs) 1 % u32Mod ≤ maxBufLen := by
        rw [bv64_and_u32_toNat, ← hw1Eq] at houtNg
        change ¬ (maxBufLen < readWord64 (encodeBytesU8 progBs) 1 % u32Mod) at houtNg; omega
      have hmdOk : (Nat.shiftRight (readWord64 (encodeBytesU8 progBs) 1) 32) % u32Mod ≤
          maxAllowedDepth := by
        rw [bv64_lshr32_toNat, ← hw1Eq] at hmdNg
        change ¬ (maxAllowedDepth <
          (Nat.shiftRight (readWord64 (encodeBytesU8 progBs) 1) 32) % u32Mod) at hmdNg; omega
      have hnfPos : numFnsBv.toNat ≠ 0 := by rw [hnfEq]; exact hnfNe
      try clear htotDef
      try clear hnfDef
      try clear hw0Eq
      try clear hw1Eq
      try clear hw0Def
      try clear hw1Def
      try clear hnfNe0
      try clear hmagEq
      try clear houtNg
      try clear hmdNg
      let Inv : Tup Val [i64, i64] → Mem 64 → Prop := fun (wordIdx, fi, ()) m' =>
        fi.toNat ≤ numFnsBv.toNat ∧ wordIdx.toNat ≤ totalWBv.toNat ∧
        (validFnsTail (encodeBytesU8 progBs) 2 totalWBv.toNat numFnsBv.toNat true ↔
          validFnsTail (encodeBytesU8 progBs) wordIdx.toNat totalWBv.toNat
            (numFnsBv.toNat - fi.toNat) (fi == 0)) ∧ m' = m
      refine wp_loop_inv Inv (fun (_, fi, ()) _ => numFnsBv.toNat - fi.toNat)
        (fun J hJ => ?_) (fun J (wordIdx, fi, ()) m' hInv ih => ?_)
      · c0_hfast_nogrp_nobound
        apply hJ; refine ⟨Nat.zero_le _,
          by rw [show (2 : BitVec 64).toNat = 2 from rfl, htotEq]; exact hge2, ?_, rfl⟩
        rw [show (0 : BitVec 64).toNat = 0 from rfl, Nat.sub_zero,
          show ((0 : BitVec 64) == 0) = true from rfl, show (2 : BitVec 64).toNat = 2 from rfl]
      · rcases hInv with ⟨hfiLe, hwiLe, hTailIff, hmEq⟩; subst hmEq; rw [Blocks.get_here]
        c0_hfast_nogrp_nobound
        · have hfiLt : fi.toNat < numFnsBv.toNat := by clear hTailIff Inv ih; assumption
          have hgeW : totalWBv.toNat ≤ wordIdx.toNat := by clear hTailIff Inv ih; assumption
          apply hQ0; refine validate_tail_not_mod hlenLt hmod8 hge2 htotEq hnfEq hTailIff ?_
          rw [show numFnsBv.toNat - fi.toNat = (numFnsBv.toNat - (fi.toNat + 1)) + 1 by omega]
          exact validFnsTail_succ_oob hgeW
        · have hfiLt : fi.toNat < numFnsBv.toNat := by clear hTailIff Inv ih; assumption
          have hwiLt : wordIdx.toNat < totalWBv.toNat := by
            have hc : ¬ totalWBv.toNat ≤ wordIdx.toNat := by clear hTailIff Inv ih; assumption
            omega
          have hmul8 : (wordIdx * 8).toNat = 8 * wordIdx.toNat := by
            rw [BitVec.toNat_mul, show (8 : BitVec 64).toNat = 8 from rfl, Nat.mul_comm,
              Nat.mod_eq_of_lt (by dsimp only [maxArenaLen] at hlenLt; omega)]
          have hbd8 : 8 * wordIdx.toNat + 8 ≤ progBs.length := by omega
          refine wp_call_jit_load_le64 hLoad progBs R modPtr (8 * wordIdx.toNat) rfl hmul8
            hfit hbd8 hm fun hdrBv hhdrDef => ?_
          c0_hfast_nogrp_nobound
          · exact hQ0 (validate_tail_not_mod hlenLt hmod8 hge2 htotEq hnfEq hTailIff
              (validate_step_fail_of_hdr hwiLt hfiLt hbd8 hhdrDef
                (Or.inl (by clear hTailIff Inv ih; assumption))))
          · have hgt : (totalWBv - (wordIdx + 1)).toNat < (hdrBv >>> 32).toNat := by
              clear hTailIff Inv ih; assumption
            have hsub : (totalWBv - (wordIdx + 1)).toNat =
                totalWBv.toNat - (wordIdx.toNat + 1) := by
              have h1 : (wordIdx + (1 : BitVec 64)).toNat = wordIdx.toNat + 1 := by
                rw [BitVec.toNat_add, show (1 : BitVec 64).toNat = 1 from rfl,
                  Nat.mod_eq_of_lt (by dsimp only [maxArenaLen] at hlenLt; omega)]
              rw [BitVec.toNat_sub, h1]; omega
            rw [hsub] at hgt
            exact hQ0 (validate_tail_not_mod hlenLt hmod8 hge2 htotEq hnfEq hTailIff
              (validate_step_fail_of_hdr hwiLt hfiLt hbd8 hhdrDef (Or.inr (Or.inl hgt))))
          · exact hQ0 (validate_tail_not_mod hlenLt hmod8 hge2 htotEq hnfEq hTailIff
              (validate_step_fail_of_hdr hwiLt hfiLt hbd8 hhdrDef
                (Or.inr (Or.inr (Or.inl (by clear hTailIff Inv ih; assumption))))))
          · exfalso
            have hgt : (255 : BitVec 64).toNat < (hdrBv >>> 8 &&& (255 : BitVec 64)).toNat := by
              clear hTailIff Inv ih; assumption
            change 255 < (hdrBv >>> 8 &&& 0xFF).toNat at hgt
            have h256 : (hdrBv >>> 8 &&& 0xFF).toNat < 256 := by
              rw [bv64_shr8_u8_toNat]; exact Nat.mod_lt _ (by decide)
            omega
          · let PJoin : Tup Val [] → Mem 64 → Prop := fun _ m'' =>
              (fi = 0 → (hdrBv &&& 0xFF) = 6 ∧ ¬ (hdrBv >>> 8 &&& 0xFF).toNat < 6) ∧ m'' = m'
            refine wp_join_group PJoin (fun J2 _ m'' hJ2 => ?_) (fun J2 hJ2 => ?_)
            · rcases hJ2 with ⟨habiOk, hmEq2⟩; subst hmEq2; rw [Blocks.get_here]
              c0_hfast_nogrp_nobound
              have hs := jit_validate_step_inv hlenLt htotEq hnfPos hfiLt hwiLt hbd8 hhdrDef
                (by clear hTailIff Inv ih; assumption)
                (by clear hTailIff Inv ih; assumption)
                (by clear hTailIff Inv ih; assumption) habiOk hTailIff
              exact ih _ _ hs.1 ⟨hs.2.1, hs.2.2.1, hs.2.2.2, rfl⟩
            · clear Inv ih hLoad hmagOk hnfNe houtOk hmdOk hnfPos hfiLe hwiLe
              c0_hfast_nogrp_nobound
              · have hfi0 : fi = 0 := by clear hTailIff htotEq hnfEq; assumption
                have hbad : (hdrBv &&& 0xFF) ≠ 6 := by clear hTailIff htotEq hnfEq; assumption
                exact hQ0 (validate_tail_not_mod hlenLt hmod8 hge2 htotEq hnfEq hTailIff
                  (validate_step_fail_of_hdr hwiLt hfiLt hbd8 hhdrDef
                    (Or.inr (Or.inr (Or.inr ⟨by rw [hfi0]; rfl, Or.inl hbad⟩)))))
              · have hfi0 : fi = 0 := by clear hTailIff htotEq hnfEq; assumption
                have hbad : (hdrBv >>> 8 &&& 0xFF).toNat < 6 := by
                  clear hTailIff htotEq hnfEq; assumption
                exact hQ0 (validate_tail_not_mod hlenLt hmod8 hge2 htotEq hnfEq hTailIff
                  (validate_step_fail_of_hdr hwiLt hfiLt hbd8 hhdrDef
                    (Or.inr (Or.inr (Or.inr ⟨by rw [hfi0]; rfl, Or.inr hbad⟩)))))
              · have h6a : (hdrBv &&& 0xFF) = 6 := by clear hTailIff htotEq hnfEq; assumption
                have h6r : ¬ (hdrBv >>> 8 &&& 0xFF).toNat < 6 := by
                  clear hTailIff htotEq hnfEq; assumption
                clear hTailIff htotEq hnfEq
                exact hJ2 () m' ⟨fun _ => ⟨h6a, h6r⟩, rfl⟩
              · have hne0 : fi ≠ 0 := by clear hTailIff htotEq hnfEq; assumption
                clear hTailIff htotEq hnfEq
                exact hJ2 () m' ⟨fun h => absurd h hne0, rfl⟩
        · exact hQ0 (jit_validate_exit_bad hlenLt hmod8 hge2 htotEq hnfEq hnfPos hTailIff
            hfiLe (by clear hTailIff Inv ih; assumption)
            (by clear hTailIff Inv ih; assumption))
        · obtain ⟨m0, hm0⟩ := jit_validate_exit_ok hlenLt hmod8 hge2 htotEq hmagOk hnfEq hnfNe
            houtOk hmdOk hnfPos hTailIff hfiLe (by clear hTailIff Inv ih; assumption)
            (by clear hTailIff Inv ih; assumption)
          exact hQ1 m0 hm0

theorem jit_find_fn_wp (Γ : Env) (hLoad : Γ.Has "jit_load_le64" jitLoadLe64Spec) :
    ∀ xs m Q X, jitFindFnSpec xs m Q X → Func.wp Γ jit_find_fn_body xs m Q X := by
  rintro ⟨modPtr, targetIdx, ⟨⟩⟩ m Q X ⟨progBs, m0, R, hv, hlt, hm, hQ⟩
  unfold Func.wp jit_find_fn_body
  have hv' := (validHeaderMod_eq_coreVM progBs m0).mp hv
  obtain ⟨hlenLt, _, _, _, _, _, _, _, _, _, _⟩ := CoreVM.validModBytes_props hv'
  have hfit : progBs.length ≤ 2 ^ 64 := by dsimp only [maxArenaLen] at hlenLt; omega
  let Inv : Tup Val [i64, i64] → Mem 64 → Prop := fun (wordIdx, fi, ()) m' =>
    fi.toNat ≤ targetIdx.toNat ∧ wordIdx.toNat = fnWordOff m0.fns fi.toNat ∧ m' = m
  sym =>
    fsteps
    ftactic =>
      refine wp_loop_inv Inv (fun (_, fi, ()) _ => targetIdx.toNat - fi.toNat)
        (fun J hJ => ?_) (fun J (wordIdx, fi, ()) m' hInv ih => ?_)
    · fsteps; tactic => exact ⟨Nat.zero_le _, by
        rw [show (0 : BitVec 64).toNat = 0 from rfl, fnWordOff_eq_coreVM, CoreVM.fnWordOff_zero]
        rfl, rfl⟩
    · ftactic => rename_i hfiLe hwiEq hmEq; subst hmEq; rw [Blocks.get_here]
      fstep; fstep
      · fstep; ftactic =>
          have hfiLt : fi.toNat < targetIdx.toNat := by bv_omega
          obtain ⟨fn, hfn⟩ := CoreVM.getFn?_exists_of_lt (by omega : fi.toNat < m0.fns.length)
          obtain ⟨_, _, hoffLe, _, _, hcl, _⟩ := CoreVM.validModBytes_fn_props hv' hfn
          rw [← fnWordOff_eq_coreVM] at hoffLe
          have hmul8 : (wordIdx * 8).toNat = 8 * fnWordOff m0.fns fi.toNat := by
            rw [← hwiEq]; dsimp only [maxArenaLen] at *; bv_omega
          have hbd8 : 8 * fnWordOff m0.fns fi.toNat + 8 ≤ progBs.length := by omega
          refine wp_call_jit_load_le64 hLoad progBs R modPtr (8 * fnWordOff m0.fns fi.toNat)
            rfl hmul8 hfit hbd8 hm fun hdrBv hhdrDef => ?_
        fsteps
        · tactic => bv_omega
        · tactic =>
            have hclVal : (hdrBv >>> 32).toNat = fn.code.length := by
              rw [bv64_lshr32_toNat, hhdrDef, ← bytesToNats_eq_coreVM]
              rw [fnWordOff_eq_coreVM]; exact hcl
            have hnextFi : (fi + 1).toNat = fi.toNat + 1 := by bv_omega
            refine ⟨by omega, ?_, rfl⟩
            rw [hnextFi, fnWordOff_eq_coreVM, CoreVM.fnWordOff_succ m0.fns fi.toNat fn hfn,
              ← fnWordOff_eq_coreVM, BitVec.toNat_add, BitVec.toNat_add, hwiEq, hclVal,
              show (1 : BitVec 64).toNat = 1 from rfl,
              Nat.mod_eq_of_lt (by dsimp only [maxArenaLen] at *; omega),
              Nat.mod_eq_of_lt (by dsimp only [maxArenaLen] at *; omega)]
      · fsteps; tactic =>
          have hfiEq : fi.toNat = targetIdx.toNat := by bv_omega
          have hbv : wordIdx = BitVec.ofNat 64 (fnWordOff m0.fns targetIdx.toNat) := by
            apply BitVec.eq_of_toNat_eq
            rw [hwiEq, hfiEq, BitVec.toNat_ofNat]
            obtain ⟨fn, hfn⟩ := CoreVM.getFn?_exists_of_lt hlt
            obtain ⟨_, _, hoffLe, _, _, _, _⟩ := CoreVM.validModBytes_fn_props hv' hfn
            rw [← fnWordOff_eq_coreVM] at hoffLe
            rw [Nat.mod_eq_of_lt (by dsimp only [maxArenaLen] at *; omega)]
          rw [hbv]; exact hQ

/-! ## 3. WP Proofs: `jit_instr_valid_raw`, `jit_is_guarded_op`, & `jit_mem_width` -/

private theorem nat_ble_false' {a b : Nat} (h : b < a) : Nat.ble a b = false :=
  Bool.eq_false_iff.mpr (mt Nat.ble_eq.mp (by omega))

private theorem opKind_of_gt22' {op : Nat} (h : 22 < op) :
    opKind op =
      match op - 23 with
      | 0 => .jmp
      | 1 => .jnz
      | 2 => .call
      | 3 => .ret
      | 4 => .checkMem
      | 5 => .checkDepth
      | 6 => .trap
      | _ => .bad := by
  unfold opKind
  simp only [nat_ble_false' (by omega : 2 < op), nat_ble_false' (by omega : 16 < op),
    nat_ble_false' (by omega : 19 < op), nat_ble_false' (by omega : 22 < op),
    Bool.false_eq_true, ↓reduceIte]
  rfl

private theorem instrValidRaw_true_of_cases {fns : List FlatFn0} {fn : FlatFn0} {ins : Instr0}
    (h : (ins.op ≤ 1 ∧ ins.dst < fn.numRegs) ∨
         (ins.op = 2 ∧ ins.dst < fn.numRegs ∧ ins.src1 < fn.numRegs) ∨
         (3 ≤ ins.op ∧ ins.op ≤ 16 ∧ ins.dst < fn.numRegs ∧
           ins.src1 < fn.numRegs ∧ ins.src2 < fn.numRegs) ∨
         (17 ≤ ins.op ∧ ins.op ≤ 19 ∧ ins.dst < fn.numRegs ∧ ins.src1 < fn.numRegs) ∨
         (20 ≤ ins.op ∧ ins.op ≤ 22 ∧ ins.src1 < fn.numRegs ∧ ins.src2 < fn.numRegs) ∨
         (ins.op = 23 ∧ ins.imm < fn.code.length) ∨
         (ins.op = 24 ∧ ins.src1 < fn.numRegs ∧ ins.imm < fn.code.length) ∨
         ((ins.op = 26 ∨ ins.op = 27) ∧ ins.src1 < fn.numRegs) ∨
         (ins.op = 28 ∨ ins.op = 29)) :
    instrValidRaw fns fn ins = true := by
  have h1 : ∀ a b : Nat, a < b → Nat.ble (a + 1) b = true := fun _ _ hab => Nat.ble_eq.mpr hab
  rcases h with ⟨hop, hd⟩ | ⟨hop, hd, hs1⟩ | ⟨h3, h16, hd, hs1, hs2⟩ |
      ⟨h17, h19, hd, hs1⟩ | ⟨h20, h22, hs1, hs2⟩ | ⟨hop, him⟩ |
      ⟨hop, hs1, him⟩ | ⟨hop, hs1⟩ | hop
  · rcases (by omega : ins.op = 0 ∨ ins.op = 1) with h0 | h1_
    · simp [instrValidRaw, opKind, h0, h1 _ _ hd]
    · simp [instrValidRaw, opKind, h1_, h1 _ _ hd]
  · simp [instrValidRaw, opKind, hop, h1 _ _ hd, h1 _ _ hs1]
  · simp [instrValidRaw, opKind, nat_ble_false' (by omega : 2 < ins.op),
      Nat.ble_eq.mpr h16, h1 _ _ hd, h1 _ _ hs1, h1 _ _ hs2]
  · simp [instrValidRaw, opKind, nat_ble_false' (by omega : 2 < ins.op),
      nat_ble_false' (by omega : 16 < ins.op), Nat.ble_eq.mpr h19, h1 _ _ hd, h1 _ _ hs1]
  · simp [instrValidRaw, opKind, nat_ble_false' (by omega : 2 < ins.op),
      nat_ble_false' (by omega : 16 < ins.op), nat_ble_false' (by omega : 19 < ins.op),
      Nat.ble_eq.mpr h22, h1 _ _ hs1, h1 _ _ hs2]
  · rw [instrValidRaw, opKind_of_gt22' (by omega), hop]; simp [h1 _ _ him]
  · rw [instrValidRaw, opKind_of_gt22' (by omega), hop]; simp [h1 _ _ hs1, h1 _ _ him]
  · rcases hop with h26 | h27
    · rw [instrValidRaw, opKind_of_gt22' (by omega), h26]; simp [h1 _ _ hs1]
    · rw [instrValidRaw, opKind_of_gt22' (by omega), h27]; simp [h1 _ _ hs1]
  · rcases hop with h28 | h29
    · rw [instrValidRaw, opKind_of_gt22' (by omega), h28]; rfl
    · rw [instrValidRaw, opKind_of_gt22' (by omega), h29]; rfl

private theorem instrValidRaw_false_of_cases {fns : List FlatFn0} {fn : FlatFn0} {ins : Instr0}
    (h : (ins.op ≤ 1 ∧ ¬ ins.dst < fn.numRegs) ∨
         (ins.op = 2 ∧ ¬ (ins.dst < fn.numRegs ∧ ins.src1 < fn.numRegs)) ∨
         (3 ≤ ins.op ∧ ins.op ≤ 16 ∧
           ¬ (ins.dst < fn.numRegs ∧ ins.src1 < fn.numRegs ∧ ins.src2 < fn.numRegs)) ∨
         (17 ≤ ins.op ∧ ins.op ≤ 19 ∧ ¬ (ins.dst < fn.numRegs ∧ ins.src1 < fn.numRegs)) ∨
         (20 ≤ ins.op ∧ ins.op ≤ 22 ∧ ¬ (ins.src1 < fn.numRegs ∧ ins.src2 < fn.numRegs)) ∨
         (ins.op = 23 ∧ ¬ ins.imm < fn.code.length) ∨
         (ins.op = 24 ∧ ¬ (ins.src1 < fn.numRegs ∧ ins.imm < fn.code.length)) ∨
         (ins.op = 25 ∧ (¬ ins.dst < fn.numRegs ∨ ¬ ins.imm < fns.length)) ∨
         ((ins.op = 26 ∨ ins.op = 27) ∧ ¬ ins.src1 < fn.numRegs) ∨
         30 ≤ ins.op) :
    instrValidRaw fns fn ins = false := by
  have h0 : ∀ a b : Nat, ¬ a < b → Nat.ble (a + 1) b = false := fun _ _ _ =>
    nat_ble_false' (by omega)
  rcases h with ⟨hop, hd⟩ | ⟨hop, hnot⟩ | ⟨h3, h16, hnot⟩ | ⟨h17, h19, hnot⟩ |
      ⟨h20, h22, hnot⟩ | ⟨hop, him⟩ | ⟨hop, hnot⟩ | ⟨hop, hcall⟩ | ⟨hop, hs1⟩ | h30
  · rcases (by omega : ins.op = 0 ∨ ins.op = 1) with hop0 | hop1
    · simp [instrValidRaw, opKind, hop0, h0 _ _ hd]
    · simp [instrValidRaw, opKind, hop1, h0 _ _ hd]
  · simp only [instrValidRaw, opKind, hop]
    by_cases hd : ins.dst < fn.numRegs
    · simp [Nat.ble_eq.mpr hd, h0 _ _ (by omega : ¬ ins.src1 < fn.numRegs)]
    · simp [h0 _ _ hd]
  · simp only [instrValidRaw, opKind, nat_ble_false' (by omega : 2 < ins.op), Nat.ble_eq.mpr h16]
    by_cases hd : ins.dst < fn.numRegs
    · by_cases hs1 : ins.src1 < fn.numRegs
      · simp [Nat.ble_eq.mpr hd, Nat.ble_eq.mpr hs1, h0 _ _ (by omega : ¬ ins.src2 < fn.numRegs)]
      · simp [Nat.ble_eq.mpr hd, h0 _ _ hs1]
    · simp [h0 _ _ hd]
  · simp only [instrValidRaw, opKind, nat_ble_false' (by omega : 2 < ins.op),
      nat_ble_false' (by omega : 16 < ins.op), Nat.ble_eq.mpr h19]
    by_cases hd : ins.dst < fn.numRegs
    · simp [Nat.ble_eq.mpr hd, h0 _ _ (by omega : ¬ ins.src1 < fn.numRegs)]
    · simp [h0 _ _ hd]
  · simp only [instrValidRaw, opKind, nat_ble_false' (by omega : 2 < ins.op),
      nat_ble_false' (by omega : 16 < ins.op), nat_ble_false' (by omega : 19 < ins.op),
      Nat.ble_eq.mpr h22]
    by_cases hs1 : ins.src1 < fn.numRegs
    · simp [Nat.ble_eq.mpr hs1, h0 _ _ (by omega : ¬ ins.src2 < fn.numRegs)]
    · simp [h0 _ _ hs1]
  · rw [instrValidRaw, opKind_of_gt22' (by omega), hop]; simp [h0 _ _ him]
  · rw [instrValidRaw, opKind_of_gt22' (by omega), hop]; simp only []
    by_cases hs1 : ins.src1 < fn.numRegs
    · simp [Nat.ble_eq.mpr hs1, h0 _ _ (by omega : ¬ ins.imm < fn.code.length)]
    · simp [h0 _ _ hs1]
  · rw [instrValidRaw, opKind_of_gt22' (by omega), hop]; simp only []
    rcases hcall with hd | him
    · simp [h0 _ _ hd]
    · have hnone : getFn? fns ins.imm = none := CoreVM.getFn?_none_of_ge (by omega)
      by_cases hd : ins.dst < fn.numRegs
      · simp [Nat.ble_eq.mpr hd, hnone]
      · simp [h0 _ _ hd]
  · rcases hop with h26 | h27
    · rw [instrValidRaw, opKind_of_gt22' (by omega), h26]; simp [h0 _ _ hs1]
    · rw [instrValidRaw, opKind_of_gt22' (by omega), h27]; simp [h0 _ _ hs1]
  · obtain ⟨k, hk⟩ : ∃ k, ins.op - 23 = k + 7 := ⟨ins.op - 30, by omega⟩
    rw [instrValidRaw, opKind_of_gt22' (by omega), hk]; rfl

private theorem op_eq_nat {w : BitVec 64} {op k : Nat} (hk : k < 256)
    (h : (w &&& 0xFF) = BitVec.ofNat 64 k) (hop : (w &&& 0xFF).toNat = op) : op = k := by
  have := hop ▸ congrArg BitVec.toNat h
  rwa [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at this

private theorem op_ne_nat {w : BitVec 64} {op k : Nat} (hk : k < 256)
    (h : (w &&& 0xFF) ≠ BitVec.ofNat 64 k) (hop : (w &&& 0xFF).toNat = op) : op ≠ k :=
  fun heq => h (BitVec.eq_of_toNat_eq
    (by rw [hop, heq, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]))

private theorem op_le_nat {w : BitVec 64} {op k : Nat} (hk : k < 256)
    (h : (w &&& 0xFF).toNat ≤ (BitVec.ofNat 64 k).toNat) (hop : (w &&& 0xFF).toNat = op) :
    op ≤ k := by
  rw [hop, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at h; exact h

private theorem op_not_le_nat {w : BitVec 64} {op k : Nat} (hk : k < 256)
    (h : ¬ (w &&& 0xFF).toNat ≤ (BitVec.ofNat 64 k).toNat) (hop : (w &&& 0xFF).toNat = op) :
    ¬ op ≤ k := by
  rw [hop, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at h; exact h

theorem jit_instr_valid_raw_wp (Γ : Env)
    (hFind : Γ.Has "jit_find_fn" jitFindFnSpec)
    (hLoad : Γ.Has "jit_load_le64" jitLoadLe64Spec) :
    ∀ xs m Q X, jitInstrValidRawSpec xs m Q X →
      Func.wp Γ jit_instr_valid_raw_body xs m Q X := by
  rintro ⟨modPtr, numFns, nr, codeLen, w, ⟨⟩⟩ m Q X
    ⟨progBs, p, fn, R, hv, hnr64, hcl64, hnfEq, hnrEq, hclEq, hm, hQ⟩
  unfold Func.wp jit_instr_valid_raw_body
  have hv' := (validHeaderMod_eq_coreVM progBs p).mp hv
  have hvp := CoreVM.validModBytes_props hv'
  have hlenLt : progBs.length < maxArenaLen := hvp.1
  have hnf32 : p.fns.length < u32Mod := hvp.2.2.2.2.2.2.2.2.1
  have hnfNat : numFns.toNat = p.fns.length := by
    rw [hnfEq, BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by dsimp only [u32Mod] at hnf32; omega)
  have hnrNat : nr.toNat = fn.numRegs := by
    rw [hnrEq, BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt hnr64
  have hclNat : codeLen.toNat = fn.code.length := by
    rw [hclEq, BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt hcl64
  have hfit : progBs.length ≤ 2 ^ 64 := by dsimp only [maxArenaLen] at hlenLt; omega
  have hcallCtx :
      Γ.Has "jit_find_fn" jitFindFnSpec ∧ Γ.Has "jit_load_le64" jitLoadLe64Spec ∧
      ValidHeaderMod progBs p ∧ CoreVM.ValidModBytes progBs p ∧
      progBs.length < maxArenaLen ∧ progBs.length ≤ 2 ^ 64 ∧ (Eq (progBs.At modPtr) ⋆ R) m :=
    ⟨hFind, hLoad, hv, hv', hlenLt, hfit, hm⟩
  have hop : (w &&& 0xFF).toNat = (decodeInstr0 w.toNat).op := bv64_and_u8_toNat w
  have hdst : ((w >>> 8) &&& 0xFF).toNat = (decodeInstr0 w.toNat).dst := bv64_shr8_u8_toNat w
  have hs1 : ((w >>> 16) &&& 0xFF).toNat = (decodeInstr0 w.toNat).src1 := bv64_shr16_u8_toNat w
  have hs2 : ((w >>> 24) &&& 0xFF).toNat = (decodeInstr0 w.toNat).src2 := bv64_shr24_u8_toNat w
  have himm : (w >>> 32).toNat = (decodeInstr0 w.toNat).imm := by rw [bv64_lshr32_toNat]; rfl
  have hdstLt : (decodeInstr0 w.toNat).dst < 256 := Nat.mod_lt _ (by decide)
  have hs1Lt : (decodeInstr0 w.toNat).src1 < 256 := Nat.mod_lt _ (by decide)
  have hs2Lt : (decodeInstr0 w.toNat).src2 < 256 := Nat.mod_lt _ (by decide)
  generalize decodeInstr0 w.toNat = ins at hop hdst hs1 hs2 himm hdstLt hs1Lt hs2Lt hQ
  clear hFind hLoad hv hv' hvp hlenLt hnf32 hm hfit hnfEq hnrEq hclEq hnr64 hcl64
  c0_hfast_nogrp_nobound
  iterate 22
    focus
      first
      | (
        change Q (1#64, ()) m
        have htrue : instrValidRaw p.fns fn ins = true := by
          try clear hJ; try clear J
          clear hQ Q X hcallCtx modPtr m R progBs hdstLt hs1Lt hs2Lt
          first
          | have := op_le_nat (k := 1) (by decide) (by assumption) hop
          | have := op_eq_nat (k := 2) (by decide) (by assumption) hop
          | (have := op_not_le_nat (k := 1) (by decide) (by assumption) hop
             have := op_ne_nat (k := 2) (by decide) (by assumption) hop
             have := op_le_nat (k := 16) (by decide) (by assumption) hop)
          | (have := op_not_le_nat (k := 16) (by decide) (by assumption) hop
             have := op_le_nat (k := 19) (by decide) (by assumption) hop)
          | (have := op_not_le_nat (k := 19) (by decide) (by assumption) hop
             have := op_le_nat (k := 22) (by decide) (by assumption) hop)
          | have := op_eq_nat (k := 23) (by decide) (by assumption) hop
          | have := op_eq_nat (k := 24) (by decide) (by assumption) hop
          | have := op_eq_nat (k := 26) (by decide) (by assumption) hop
          | have := op_eq_nat (k := 27) (by decide) (by assumption) hop
          | have := op_eq_nat (k := 28) (by decide) (by assumption) hop
          | have := op_eq_nat (k := 29) (by decide) (by assumption) hop
          try (have : ((w >>> 8) &&& 0xFF).toNat < nr.toNat := by assumption
               rw [hdst, hnrNat] at this)
          try (have : ((w >>> 16) &&& 0xFF).toNat < nr.toNat := by assumption
               rw [hs1, hnrNat] at this)
          try (have : ((w >>> 24) &&& 0xFF).toNat < nr.toNat := by assumption
               rw [hs2, hnrNat] at this)
          try (have : (w >>> 32).toNat < codeLen.toNat := by assumption
               rw [himm, hclNat] at this)
          apply instrValidRaw_true_of_cases; omega
        simp only [htrue, ↓reduceIte] at hQ; exact hQ)
      | (
        change Q (0#64, ()) m
        have hfalse : instrValidRaw p.fns fn ins = false := by
          try clear hJ; try clear J
          clear hQ Q X hcallCtx modPtr m R progBs hdstLt hs1Lt hs2Lt
          first
          | have := op_le_nat (k := 1) (by decide) (by assumption) hop
          | have := op_eq_nat (k := 2) (by decide) (by assumption) hop
          | (have := op_not_le_nat (k := 1) (by decide) (by assumption) hop
             have := op_ne_nat (k := 2) (by decide) (by assumption) hop
             have := op_le_nat (k := 16) (by decide) (by assumption) hop)
          | (have := op_not_le_nat (k := 16) (by decide) (by assumption) hop
             have := op_le_nat (k := 19) (by decide) (by assumption) hop)
          | (have := op_not_le_nat (k := 19) (by decide) (by assumption) hop
             have := op_le_nat (k := 22) (by decide) (by assumption) hop)
          | have := op_eq_nat (k := 23) (by decide) (by assumption) hop
          | have := op_eq_nat (k := 24) (by decide) (by assumption) hop
          | have := op_eq_nat (k := 25) (by decide) (by assumption) hop
          | have := op_eq_nat (k := 26) (by decide) (by assumption) hop
          | have := op_eq_nat (k := 27) (by decide) (by assumption) hop
          | (have := op_not_le_nat (k := 22) (by decide) (by assumption) hop
             have := op_ne_nat (k := 23) (by decide) (by assumption) hop
             have := op_ne_nat (k := 24) (by decide) (by assumption) hop
             have := op_ne_nat (k := 25) (by decide) (by assumption) hop
             have := op_ne_nat (k := 26) (by decide) (by assumption) hop
             have := op_ne_nat (k := 27) (by decide) (by assumption) hop
             have := op_ne_nat (k := 28) (by decide) (by assumption) hop
             have := op_ne_nat (k := 29) (by decide) (by assumption) hop)
          try (have : ¬ ((w >>> 8) &&& 0xFF).toNat < nr.toNat := by assumption
               rw [hdst, hnrNat] at this)
          try (have : nr.toNat ≤ ((w >>> 8) &&& 0xFF).toNat := by assumption
               rw [hdst, hnrNat] at this)
          try (have : ((w >>> 8) &&& 0xFF).toNat < nr.toNat := by assumption
               rw [hdst, hnrNat] at this)
          try (have : ¬ ((w >>> 16) &&& 0xFF).toNat < nr.toNat := by assumption
               rw [hs1, hnrNat] at this)
          try (have : ((w >>> 16) &&& 0xFF).toNat < nr.toNat := by assumption
               rw [hs1, hnrNat] at this)
          try (have : ¬ ((w >>> 24) &&& 0xFF).toNat < nr.toNat := by assumption
               rw [hs2, hnrNat] at this)
          try (have : ((w >>> 24) &&& 0xFF).toNat < nr.toNat := by assumption
               rw [hs2, hnrNat] at this)
          try (have : ¬ (w >>> 32).toNat < codeLen.toNat := by assumption
               rw [himm, hclNat] at this)
          try (have : ¬ (w >>> 32).toNat < numFns.toNat := by assumption
               rw [himm, hnfNat] at this)
          try (have : numFns.toNat ≤ (w >>> 32).toNat := by assumption
               rw [himm, hnfNat] at this)
          apply instrValidRaw_false_of_cases; omega
        simp only [hfalse, Bool.false_eq_true, ↓reduceIte] at hQ; exact hQ)
  · rcases hcallCtx with ⟨hFind, hLoad, hv, hv', hlenLt, hfit, hm⟩
    have hop25 : ins.op = 25 := op_eq_nat (k := 25) (by decide) (by assumption) hop
    have hk : opKind ins.op = .call := by rw [opKind_of_gt22' (by omega), hop25]; rfl
    have himmLt : ins.imm < p.fns.length := by
      have h : ¬ numFns.toNat ≤ (w >>> 32).toNat := by
        clear hQ Q X modPtr m R progBs hFind hLoad hv hv' hlenLt hfit hm
        assumption
      rw [himm, hnfNat] at h; omega
    obtain ⟨callee, hcal⟩ := CoreVM.getFn?_exists_of_lt himmLt
    obtain ⟨_, _, hoffLe, hna, _, _, _⟩ := CoreVM.validModBytes_fn_props hv' hcal
    rw [← fnWordOff_eq_coreVM] at hoffLe hna
    have himm' : (w >>> 32).toNat = ins.imm := himm
    refine wp_call_jit_find_fn hFind progBs p R modPtr ins.imm rfl himm' hv himmLt hm ?_
    sym => fsteps; ftactic =>
    have hmul8 : (BitVec.ofNat 64 (fnWordOff p.fns ins.imm) * 8).toNat =
        8 * fnWordOff p.fns ins.imm := by
      rw [BitVec.toNat_mul, BitVec.toNat_ofNat, show (8 : BitVec 64).toNat = 8 from rfl]
      change progBs.length < 268435456 at hlenLt
      rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), Nat.mul_comm]
    refine wp_call_jit_load_le64 hLoad progBs R modPtr (8 * fnWordOff p.fns ins.imm)
      rfl hmul8 hfit (by omega) hm fun hdrBv hhdrDef => ?_
    have hnaBv : (hdrBv &&& 0xFF).toNat = callee.numArgs := by
      rw [bv64_and_u8_toNat, hhdrDef]; exact hna
    have hdnr : ins.dst + 1 ≤ fn.numRegs := by
      have h : ¬ nr.toNat ≤ ((w >>> 8) &&& (255 : BitVec 64)).toNat := by assumption
      rw [hdst, hnrNat] at h; omega
    have haddEq :
        ((w >>> 16 &&& (255 : BitVec 64)) + (w >>> 24 &&& (255 : BitVec 64))).toNat =
          ins.src1 + ins.src2 := by
      rw [BitVec.toNat_add]
      have h16 : (w >>> 16 &&& (255 : BitVec 64)).toNat = ins.src1 := hs1
      have h24 : (w >>> 24 &&& (255 : BitVec 64)).toNat = ins.src2 := hs2
      rw [h16, h24, Nat.mod_eq_of_lt (by omega)]
    sym =>
      fsteps
      all_goals tactic =>
        first
        | (change Q (1#64, ()) m
           have hs2Eq : ((w >>> 24) &&& (255 : BitVec 64)) = (hdrBv &&& (255 : BitVec 64)) := by
             first | assumption | (symm; assumption)
           have hs2EqN := congrArg BitVec.toNat hs2Eq
           have h24 : (w >>> 24 &&& (255 : BitVec 64)).toNat = ins.src2 := hs2
           rw [h24, hnaBv] at hs2EqN
           have hleSum : ins.src1 + ins.src2 ≤ fn.numRegs := by
             first
             | (have h : ((w >>> 16 &&& (255 : BitVec 64)) +
                    (w >>> 24 &&& (255 : BitVec 64))).toNat ≤ nr.toNat := by assumption
                rw [haddEq, hnrNat] at h; exact h)
             | (have hng : ¬ nr.toNat < ((w >>> 16 &&& (255 : BitVec 64)) +
                    (w >>> 24 &&& (255 : BitVec 64))).toNat := by assumption
                rw [haddEq, hnrNat] at hng; omega)
           have htrue : instrValidRaw p.fns fn ins = true := by
             simp only [instrValidRaw, hk, Nat.ble_eq.mpr hdnr, ↓reduceIte, hcal,
               Bool.and_eq_true, Nat.beq_eq, Nat.ble_eq]
             exact ⟨hs2EqN, hleSum⟩
           simp only [htrue, ↓reduceIte] at hQ; exact hQ)
        | (change Q (0#64, ()) m
           have hfalse : instrValidRaw p.fns fn ins = false := by
             apply Bool.eq_false_iff.mpr
             intro htrue
             simp only [instrValidRaw, hk, Nat.ble_eq.mpr hdnr, ↓reduceIte, hcal,
               Bool.and_eq_true, Nat.beq_eq, Nat.ble_eq] at htrue
             rcases htrue with ⟨heq, hle⟩
             have h24 : (w >>> 24 &&& (255 : BitVec 64)).toNat = ins.src2 := hs2
             first
             | (have hne : ((w >>> 24) &&& (255 : BitVec 64)) ≠
                    (hdrBv &&& (255 : BitVec 64)) := by assumption
                apply hne; apply BitVec.eq_of_toNat_eq; rw [h24, hnaBv, heq])
             | (have hne : (hdrBv &&& (255 : BitVec 64)) ≠
                    ((w >>> 24) &&& (255 : BitVec 64)) := by assumption
                apply hne; apply BitVec.eq_of_toNat_eq; rw [h24, hnaBv, heq])
             | (have hgt : nr.toNat < ((w >>> 16 &&& (255 : BitVec 64)) +
                    (w >>> 24 &&& (255 : BitVec 64))).toNat := by assumption
                rw [haddEq, hnrNat] at hgt; omega)
             | (have hngt : ¬ ((w >>> 16 &&& (255 : BitVec 64)) +
                    (w >>> 24 &&& (255 : BitVec 64))).toNat ≤ nr.toNat := by assumption
                rw [haddEq, hnrNat] at hngt; omega)
           simp only [hfalse, Bool.false_eq_true, ↓reduceIte] at hQ; exact hQ)
  · clear hcallCtx
    refine wp_join_group (fun _ m' => m' = m ∧ (ins.op = 26 ∨ ins.op = 27))
      (fun J _ m' hJ => ?_) (fun J hJ => ?_)
    · rcases hJ with ⟨hmEq, h2627⟩; subst hmEq
      c0_hfast_nogrp_nobound
      · have hlt : ((w >>> 16) &&& (255 : BitVec 64)).toNat < nr.toNat := by assumption
        rw [hs1, hnrNat] at hlt
        have htrue : instrValidRaw p.fns fn ins = true :=
          instrValidRaw_true_of_cases (Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <|
            Or.inr <| Or.inl ⟨h2627, hlt⟩)
        simp only [htrue, ↓reduceIte] at hQ; exact hQ
      · have hge : ¬ ((w >>> 16) &&& (255 : BitVec 64)).toNat < nr.toNat := by assumption
        rw [hs1, hnrNat] at hge
        have hfalse : instrValidRaw p.fns fn ins = false :=
          instrValidRaw_false_of_cases (Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <|
            Or.inr <| Or.inr <| Or.inr <| Or.inl ⟨h2627, hge⟩)
        simp only [hfalse, Bool.false_eq_true, ↓reduceIte] at hQ; exact hQ
    · c0_hfast_nogrp_nobound
      · exact hJ () m ⟨rfl, Or.inl (op_eq_nat (k := 26) (by decide) (by assumption) hop)⟩
      · exact hJ () m ⟨rfl, Or.inr (op_eq_nat (k := 27) (by decide) (by assumption) hop)⟩
      · have h28 := op_eq_nat (k := 28) (by decide) (by assumption) hop
        have htrue : instrValidRaw p.fns fn ins = true :=
          instrValidRaw_true_of_cases (Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <|
            Or.inr <| Or.inr (Or.inl h28))
        simp only [htrue, ↓reduceIte] at hQ; exact hQ
      · have h29 := op_eq_nat (k := 29) (by decide) (by assumption) hop
        have htrue : instrValidRaw p.fns fn ins = true :=
          instrValidRaw_true_of_cases (Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <|
            Or.inr <| Or.inr (Or.inr h29))
        simp only [htrue, ↓reduceIte] at hQ; exact hQ
      · have hne26 := op_ne_nat (k := 26) (by decide) (by assumption) hop
        have hne27 := op_ne_nat (k := 27) (by decide) (by assumption) hop
        have hne28 := op_ne_nat (k := 28) (by decide) (by assumption) hop
        have hne29 := op_ne_nat (k := 29) (by decide) (by assumption) hop
        have h30 : 30 ≤ ins.op := by
          have := op_not_le_nat (k := 22) (by decide) (by assumption) hop
          have := op_ne_nat (k := 23) (by decide) (by assumption) hop
          have := op_ne_nat (k := 24) (by decide) (by assumption) hop
          have := op_ne_nat (k := 25) (by decide) (by assumption) hop
          omega
        have hfalse : instrValidRaw p.fns fn ins = false :=
          instrValidRaw_false_of_cases (Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <|
            Or.inr <| Or.inr <| Or.inr <| Or.inr h30)
        simp only [hfalse, Bool.false_eq_true, ↓reduceIte] at hQ; exact hQ

private theorem isGuardedOp_iff (op : Nat) :
    isGuardedOp op = true ↔ (17 ≤ op ∧ op ≤ 22) ∨ op = 25 := by
  unfold isGuardedOp opKind
  by_cases h2 : op ≤ 2
  · simp [Nat.ble_eq.mpr h2]
    rcases (by omega : op = 0 ∨ op = 1 ∨ op = 2) with rfl | rfl | rfl <;> simp
  · have h2f : Nat.ble op 2 = false := nat_ble_false' (by omega)
    by_cases h16 : op ≤ 16
    · simp [h2f, Nat.ble_eq.mpr h16]; omega
    · have h16f : Nat.ble op 16 = false := nat_ble_false' (by omega)
      by_cases h19 : op ≤ 19
      · simp [h2f, h16f, Nat.ble_eq.mpr h19]; omega
      · have h19f : Nat.ble op 19 = false := nat_ble_false' (by omega)
        by_cases h22 : op ≤ 22
        · simp [h2f, h16f, h19f, Nat.ble_eq.mpr h22]; omega
        · have h22f : Nat.ble op 22 = false := nat_ble_false' (by omega)
          simp only [h2f, h16f, h19f, h22f, Bool.false_eq_true, ↓reduceIte]
          by_cases h25 : op = 25
          · subst h25; simp
          · rcases (by omega : op = 23 ∨ op = 24 ∨ 26 ≤ op) with h | h | h
            · simp [h]
            · simp [h]
            · obtain ⟨k, hk⟩ : ∃ k, op - 23 = k + 3 := ⟨op - 26, by omega⟩
              simp [hk]; rcases k with _ | _ | _ | _ | _ <;> simp <;> omega

theorem jit_is_guarded_op_wp (Γ : Env) :
    ∀ xs m Q X, jitIsGuardedOpSpec xs m Q X →
      Func.wp Γ jit_is_guarded_op_body xs m Q X := by
  rintro ⟨op, ⟨⟩⟩ m Q X hQ
  unfold Func.wp jit_is_guarded_op_body
  c0_hfast_nogrp_nobound
  refine wp_join_group (fun _ m' => m' = m ∧ ¬ (17 ≤ op.toNat ∧ op.toNat ≤ 22))
    (fun J _ m' hJ => ?_) (fun J hJ => ?_)
  · rcases hJ with ⟨rfl, hnot⟩
    c0_hfast_nogrp_nobound
    · have h : isGuardedOp op.toNat = true := (isGuardedOp_iff _).mpr (Or.inr (by bv_omega))
      simpa [jitIsGuardedOpSpec, h] using hQ
    · have hf : isGuardedOp op.toNat = false :=
        Bool.eq_false_iff.mpr (mt (isGuardedOp_iff _).mp (by bv_omega))
      simpa [jitIsGuardedOpSpec, hf] using hQ
  · c0_hfast_nogrp_nobound
    · have h : isGuardedOp op.toNat = true :=
        (isGuardedOp_iff _).mpr (Or.inl ⟨by bv_omega, by bv_omega⟩)
      simpa [jitIsGuardedOpSpec, h] using hQ
    · exact hJ () m ⟨rfl, by bv_omega⟩
    · exact hJ () m ⟨rfl, by bv_omega⟩

theorem jit_mem_width_wp (Γ : Env) :
    ∀ xs m Q X, jitMemWidthSpec xs m Q X → Func.wp Γ jit_mem_width_body xs m Q X := by
  rintro ⟨op, ⟨⟩⟩ m Q X hQ
  unfold Func.wp jit_mem_width_body
  dsimp only [jitMemWidthSpec] at hQ
  have h1 : ∀ h : op.toNat = 17 ∨ op.toNat = 20, memOpWidth op.toNat = 1 := by
    rintro (h | h) <;> simp [memOpWidth, h]
  have h4 : ∀ h : op.toNat = 18 ∨ op.toNat = 21, memOpWidth op.toNat = 4 := by
    rintro (h | h) <;> simp [memOpWidth, h]
  have h8 : ∀ h : op.toNat = 19 ∨ op.toNat = 22, memOpWidth op.toNat = 8 := by
    rintro (h | h) <;> simp [memOpWidth, h]
  c0_hfast_nogrp_nobound
  · have hm := h1 (Or.inl (by bv_omega)); simpa [hm] using hQ
  · have hm := h1 (Or.inr (by bv_omega)); simpa [hm] using hQ
  · have hm := h4 (Or.inl (by bv_omega)); simpa [hm] using hQ
  · have hm := h4 (Or.inr (by bv_omega)); simpa [hm] using hQ
  · have hm := h8 (Or.inl (by bv_omega)); simpa [hm] using hQ
  · have hm := h8 (Or.inr (by bv_omega)); simpa [hm] using hQ
  · have hf : memOpWidth op.toNat = 0 := by
      unfold memOpWidth; split <;> (try exfalso; bv_omega) <;> rfl
    simpa [hf] using hQ

/-! ## 4. WP Proof: `jit_is_module_ok` -/

theorem wp_call_jit_instr_valid_raw {Γ : Env}
    (hIV : Γ.Has "jit_instr_valid_raw" jitInstrValidRawSpec)
    {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {aMod aNf aNr aCl aW : Arg Val i64} {k : Tup Val [i64] → Expr Val Cont rs}
    (progBs : List UInt8) (p : FlatMod0) (fn : FlatFn0) (R : Mem 64 → Prop)
    (hv : ValidHeaderMod progBs p) (hnr64 : fn.numRegs < 2 ^ 64)
    (hcl64 : fn.code.length < 2 ^ 64)
    (hnfEq : aNf.val = BitVec.ofNat 64 p.fns.length)
    (hnrEq : aNr.val = BitVec.ofNat 64 fn.numRegs)
    (hclEq : aCl.val = BitVec.ofNat 64 fn.code.length)
    (hm : (Eq (progBs.At aMod.val) ⋆ R) m)
    (hk : wp Γ Q X (k (if instrValidRaw p.fns fn (decodeInstr0 aW.val.toNat) = true
        then 1#64 else 0#64, ())) m) :
    wp Γ Q X (.call (as := [i64, i64, i64, i64, i64])
      "jit_instr_valid_raw" (aMod, aNf, aNr, aCl, aW, ()) k) m :=
  Exists.intro (fun r m' => wp Γ Q X (k r) m')
    (Exists.intro X
      ⟨hIV _ m _ X ⟨progBs, p, fn, R, hv, hnr64, hcl64, hnfEq, hnrEq, hclEq, hm, hk⟩,
        fun _ _ h => h, fun _ _ _ _ h => h⟩)

theorem wp_call_jit_is_guarded_op {Γ : Env}
    (hGO : Γ.Has "jit_is_guarded_op" jitIsGuardedOpSpec)
    {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {aOp : Arg Val i64} {k : Tup Val [i64] → Expr Val Cont rs}
    (hk : wp Γ Q X (k (if isGuardedOp aOp.val.toNat = true then 1#64 else 0#64, ())) m) :
    wp Γ Q X (.call (as := [i64]) "jit_is_guarded_op" (aOp, ()) k) m :=
  Exists.intro (fun r m' => wp Γ Q X (k r) m')
    (Exists.intro X ⟨hGO _ m _ X hk, fun _ _ h => h, fun _ _ _ _ h => h⟩)

theorem wp_call_jit_mem_width {Γ : Env}
    (hMW : Γ.Has "jit_mem_width" jitMemWidthSpec)
    {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {aOp : Arg Val i64} {k : Tup Val [i64] → Expr Val Cont rs}
    (hk : wp Γ Q X (k (BitVec.ofNat 64 (memOpWidth aOp.val.toNat), ())) m) :
    wp Γ Q X (.call (as := [i64]) "jit_mem_width" (aOp, ()) k) m :=
  Exists.intro (fun r m' => wp Γ Q X (k r) m')
    (Exists.intro X ⟨hMW _ m _ X hk, fun _ _ h => h, fun _ _ _ _ h => h⟩)

private theorem fnsOkBool_cons (allFns : List FlatFn0) (fn : FlatFn0) (rest : List FlatFn0) :
    fnsOkBool allFns (fn :: rest) = (fnOkBool allFns fn && fnsOkBool allFns rest) := by
  unfold fnsOkBool; cases rest <;> rfl

private theorem codeOkAux_cons (fns : List FlatFn0) (fn : FlatFn0) (pc : Nat) (ins : Instr0)
    (rest : List Instr0) :
    codeOkAux fns fn pc (ins :: rest) =
      (instrValidRaw fns fn ins && guardAtOk fn.code pc ins &&
        jumpTargetOk fn.code ins && codeOkAux fns fn (pc + 1) rest) := by
  unfold codeOkAux; cases rest <;> rfl

private theorem isTerminatorOp_iff (op : Nat) :
    isTerminatorOp op = true ↔ op = 23 ∨ op = 26 ∨ op = 29 := by
  by_cases h22 : op ≤ 22
  · have hf : isTerminatorOp op = false := by
      by_cases h2 : op ≤ 2
      · rcases (by omega : op = 0 ∨ op = 1 ∨ op = 2) with rfl | rfl | rfl <;> rfl
      · by_cases h16 : op ≤ 16
        · simp [isTerminatorOp, opKind, nat_ble_false' (by omega : 2 < op), Nat.ble_eq.mpr h16]
        · by_cases h19 : op ≤ 19
          · simp [isTerminatorOp, opKind, nat_ble_false' (by omega : 2 < op),
              nat_ble_false' (by omega : 16 < op), Nat.ble_eq.mpr h19]
          · simp [isTerminatorOp, opKind, nat_ble_false' (by omega : 2 < op),
              nat_ble_false' (by omega : 16 < op), nat_ble_false' (by omega : 19 < op),
              Nat.ble_eq.mpr h22]
    rw [hf]; constructor <;> intro h <;> simp_all <;> omega
  · rw [isTerminatorOp, opKind_of_gt22' (by omega)]
    rcases (by omega : op = 23 ∨ op = 24 ∨ op = 25 ∨ op = 26 ∨ op = 27 ∨
        op = 28 ∨ op = 29 ∨ 30 ≤ op) with h | h | h | h | h | h | h | h
    · simp [h]
    · simp [h]
    · simp [h]
    · simp [h]
    · simp [h]
    · simp [h]
    · simp [h]
    · obtain ⟨k, hk⟩ : ∃ k, op - 23 = k + 7 := ⟨op - 30, by omega⟩
      rw [hk]; simp; omega

private theorem u64_reconstruct (w : Nat) (hw : w < 2 ^ 64) :
    w = w % 256 + 256 * ((w / 256) % 256) + 65536 * ((w / 65536) % 256) +
      16777216 * ((w / 16777216) % 256) + 4294967296 * (w / 4294967296) := by
  have h1 := Nat.div_add_mod w 256
  have h2 := Nat.div_add_mod (w / 256) 256
  have h3 := Nat.div_add_mod (w / 65536) 256
  have h4 := Nat.div_add_mod (w / 16777216) 256
  have hd2 : (w / 256) / 256 = w / 65536 := by rw [Nat.div_div_eq_div_mul]
  have hd3 : (w / 65536) / 256 = w / 16777216 := by rw [Nat.div_div_eq_div_mul]
  have hd4 : (w / 16777216) / 256 = w / 4294967296 := by rw [Nat.div_div_eq_div_mul]
  have _ := hw; omega

private theorem decodeInstr0_eq_mkSfiCheckDepth (w : BitVec 64) :
    decodeInstr0 w.toNat = mkSfiCheckDepth ↔ w = 28#64 := by
  have shr_fn : ∀ x k : Nat, x.shiftRight k = x / 2 ^ k := Nat.shiftRight_eq_div_pow
  constructor
  · intro h
    have h1 := congrArg Instr0.op h; have h2 := congrArg Instr0.dst h
    have h3 := congrArg Instr0.src1 h; have h4 := congrArg Instr0.src2 h
    have h5 := congrArg Instr0.imm h
    dsimp only [decodeInstr0, mkSfiCheckDepth, mkInstr0, opSfiCheckDepth, u32Mod] at h1 h2 h3 h4 h5
    rw [shr_fn] at h2 h3 h4 h5
    simp only [Nat.reducePow] at h2 h3 h4 h5
    have hrec := u64_reconstruct w.toNat w.isLt
    have hw4 : w.toNat / 4294967296 < 4294967296 := by have := w.isLt; omega
    rw [Nat.mod_eq_of_lt hw4] at h5
    apply BitVec.eq_of_toNat_eq; change w.toNat = 28; omega
  · rintro rfl; decide

private theorem nat_lor_mul_pow2 {a b s : Nat} (ha : a < 2 ^ s) :
    (a ||| (b <<< s)) = a + b * 2 ^ s := by
  apply Nat.eq_of_testBit_eq; intro k
  rw [Nat.testBit_or, Nat.testBit_shiftLeft]
  have htb : ∀ x i : Nat, x.testBit i = decide (x / 2 ^ i % 2 = 1) := by
    intro x i
    rw [Nat.testBit, Nat.and_comm, Nat.and_one_is_mod, Nat.shiftRight_eq_div_pow]
    cases Nat.mod_two_eq_zero_or_one (x / 2 ^ i) <;> simp_all
  rw [htb, htb, htb]
  by_cases hk : k < s
  · have hb : decide (s ≤ k) = false := decide_eq_false (by omega)
    rw [hb, Bool.false_and, Bool.or_false]
    have hpow : 2 ^ s = 2 ^ k * 2 ^ (s - k) := by rw [← Nat.pow_add, Nat.add_sub_of_le (by omega)]
    have hpow2 : 2 ^ (s - k) = 2 * 2 ^ (s - k - 1) := by
      rw [← Nat.pow_succ']; exact congrArg (2 ^ ·) (by omega)
    have hdiv : (a + b * 2 ^ s) / 2 ^ k = a / 2 ^ k + 2 * (b * 2 ^ (s - k - 1)) := by
      rw [hpow, hpow2, ← Nat.mul_assoc, Nat.mul_right_comm b (2 ^ k),
        Nat.add_mul_div_right _ _ (Nat.two_pow_pos k), Nat.mul_left_comm b 2 _]
    rw [hdiv, Nat.add_mul_mod_self_left]
  · have hb : decide (s ≤ k) = true := decide_eq_true (by omega)
    have hpow : 2 ^ k = 2 ^ s * 2 ^ (k - s) := by rw [← Nat.pow_add, Nat.add_sub_of_le (by omega)]
    have hlt0 : a / 2 ^ k = 0 :=
      Nat.div_eq_of_lt (Nat.lt_of_lt_of_le ha (Nat.pow_le_pow_right (by omega) (by omega)))
    have hdiv : (a + b * 2 ^ s) / 2 ^ k = b / 2 ^ (k - s) := by
      rw [hpow, ← Nat.div_div_eq_div_mul, Nat.add_mul_div_right _ _ (Nat.two_pow_pos s),
        Nat.div_eq_of_lt ha, Nat.zero_add]
    rw [hb, Bool.true_and, hlt0, hdiv]; simp

private theorem decodeInstr0_eq_mkSfiCheckMem (w : BitVec 64) {s m : Nat}
    (hs : s < 256) (hm : m < 2 ^ 32) :
    decodeInstr0 w.toNat = mkSfiCheckMem s m ↔
      w = ((27#64 ||| (BitVec.ofNat 64 s <<< 16)) ||| (BitVec.ofNat 64 m <<< 32)) := by
  have shr_fn : ∀ x k : Nat, x.shiftRight k = x / 2 ^ k := Nat.shiftRight_eq_div_pow
  have hval : ((27#64 ||| (BitVec.ofNat 64 s <<< 16)) ||| (BitVec.ofNat 64 m <<< 32)).toNat =
      27 + s * 65536 + m * 4294967296 := by
    simp only [BitVec.toNat_or, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat]
    rw [Nat.mod_eq_of_lt (by omega : s < 2 ^ 64), Nat.mod_eq_of_lt (by omega : m < 2 ^ 64)]
    have h16 : (s <<< 16) < 2 ^ 64 := by rw [Nat.shiftLeft_eq]; omega
    have h32 : (m <<< 32) < 2 ^ 64 := by rw [Nat.shiftLeft_eq]; omega
    rw [Nat.mod_eq_of_lt h16, Nat.mod_eq_of_lt h32,
      nat_lor_mul_pow2 (a := 27) (b := s) (s := 16) (by decide),
      nat_lor_mul_pow2 (a := 27 + s * 2 ^ 16) (b := m) (s := 32) (by omega)]
  constructor
  · intro h
    have h1 := congrArg Instr0.op h; have h2 := congrArg Instr0.dst h
    have h3 := congrArg Instr0.src1 h; have h4 := congrArg Instr0.src2 h
    have h5 := congrArg Instr0.imm h
    dsimp only [decodeInstr0, mkSfiCheckMem, mkInstr0, opSfiCheckMem, u32Mod] at h1 h2 h3 h4 h5
    rw [shr_fn] at h2 h3 h4 h5
    simp only [Nat.reducePow] at h2 h3 h4 h5
    have hrec := u64_reconstruct w.toNat w.isLt
    have hw4 : w.toNat / 4294967296 < 4294967296 := by have := w.isLt; omega
    rw [Nat.mod_eq_of_lt hw4] at h5
    apply BitVec.eq_of_toNat_eq; rw [hval]; omega
  · intro h; subst h
    simp only [decodeInstr0, mkSfiCheckMem, mkInstr0, opSfiCheckMem, u32Mod, hval]
    rw [shr_fn, shr_fn, shr_fn, shr_fn]
    simp only [Nat.reducePow]
    congr 1 <;> omega

private theorem drop_eq_getElem_cons {xs : List FlatFn0} {i : Nat} {x : FlatFn0}
    (hx : getFn? xs i = some x) : xs.drop i = x :: xs.drop (i + 1) := by
  induction xs generalizing i with
  | nil => simp [getFn?] at hx
  | cons y rest ih =>
    cases i with
    | zero => dsimp only [getFn?] at hx; cases hx; rfl
    | succ k => dsimp only [getFn?] at hx; exact ih hx

private theorem instrDrop_eq_getInstr_cons {code : List Instr0} {pc : Nat} {ins : Instr0}
    (hi : getInstr? code pc = some ins) : code.drop pc = ins :: code.drop (pc + 1) := by
  induction code generalizing pc with
  | nil => dsimp only [getInstr?] at hi; cases hi
  | cons y rest ih =>
    cases pc with
    | zero => dsimp only [getInstr?] at hi; cases hi; rfl
    | succ k => dsimp only [getInstr?] at hi; exact ih hi

private theorem instrValidRaw_jump_imm_lt {fns : List FlatFn0} {fn : FlatFn0} {ins : Instr0}
    (hv : instrValidRaw fns fn ins = true) (hj : ins.op = 23 ∨ ins.op = 24) :
    ins.imm < fn.code.length := by
  rcases hj with h23 | h24
  · rw [instrValidRaw, opKind_of_gt22' (by omega), h23] at hv
    exact Nat.ble_eq.mp hv
  · rw [instrValidRaw, opKind_of_gt22' (by omega), h24] at hv
    have h' : Nat.ble (ins.src1 + 1) fn.numRegs = true ∧
        Nat.ble (ins.imm + 1) fn.code.length = true := by
      simpa [Bool.and_eq_true] using hv
    exact Nat.ble_eq.mp h'.2

private theorem guardAtOk_false_of_unguarded_zero {code : List Instr0} {ins : Instr0}
    (hg : isGuardedOp ins.op = true) : guardAtOk code 0 ins = false := by
  have hk := (isGuardedOp_iff ins.op).mp hg
  rcases hk with ⟨h17, h22⟩ | h25
  · have hls : opKind ins.op = .load ∨ opKind ins.op = .store := by
      simp only [opKind, nat_ble_false' (by omega : 2 < ins.op),
        nat_ble_false' (by omega : 16 < ins.op), Nat.ble_eq.mpr h22,
        Bool.false_eq_true, ↓reduceIte]
      cases Nat.ble ins.op 19 <;> simp
    rcases hls with hk | hk <;> simp [guardAtOk, hk]
  · have hk : opKind ins.op = .call := by rw [opKind_of_gt22' (by omega), h25]; rfl
    simp [guardAtOk, hk]

private theorem guardAtOk_not_guarded {code : List Instr0} {pc : Nat} {ins : Instr0}
    (hg : isGuardedOp ins.op = false) : guardAtOk code pc ins = true := by
  have hnot := Bool.eq_false_iff.mp hg
  have hk : opKind ins.op ≠ .load ∧ opKind ins.op ≠ .store ∧ opKind ins.op ≠ .call := by
    have hnot' := mt (isGuardedOp_iff ins.op).mpr hnot
    by_cases h2 : ins.op ≤ 2
    · simp [opKind, Nat.ble_eq.mpr h2]
      rcases (by omega : ins.op = 0 ∨ ins.op = 1 ∨ ins.op = 2) with h | h | h <;> simp [h]
    · by_cases h16 : ins.op ≤ 16
      · simp [opKind, nat_ble_false' (by omega : 2 < ins.op), Nat.ble_eq.mpr h16]
      · by_cases h22 : ins.op ≤ 22
        · exfalso; exact hnot' (Or.inl ⟨by omega, by omega⟩)
        · have hgt : 22 < ins.op := by omega
          have h25 : ins.op ≠ 25 := by omega
          rw [opKind_of_gt22' hgt]
          rcases (by omega : ins.op = 23 ∨ ins.op = 24 ∨ 26 ≤ ins.op) with h | h | h
          · simp [h]
          · simp [h]
          · obtain ⟨k, hk⟩ : ∃ k, ins.op - 23 = k + 3 := ⟨ins.op - 26, by omega⟩
            rw [hk]; rcases k with _ | _ | _ | _ | _ <;> simp
  unfold guardAtOk; cases hkd : opKind ins.op <;> simp_all

private theorem jumpTargetOk_not_jump {code : List Instr0} {ins : Instr0}
    (hnj : ins.op ≠ 23 ∧ ins.op ≠ 24) : jumpTargetOk code ins = true := by
  have hk : opKind ins.op ≠ .jmp ∧ opKind ins.op ≠ .jnz := by
    by_cases h2 : ins.op ≤ 2
    · simp [opKind, Nat.ble_eq.mpr h2]
      rcases (by omega : ins.op = 0 ∨ ins.op = 1 ∨ ins.op = 2) with h | h | h <;> simp [h]
    · by_cases h16 : ins.op ≤ 16
      · simp [opKind, nat_ble_false' (by omega : 2 < ins.op), Nat.ble_eq.mpr h16]
      · by_cases h19 : ins.op ≤ 19
        · simp [opKind, nat_ble_false' (by omega : 2 < ins.op),
            nat_ble_false' (by omega : 16 < ins.op), Nat.ble_eq.mpr h19]
        · by_cases h22 : ins.op ≤ 22
          · simp [opKind, nat_ble_false' (by omega : 2 < ins.op),
              nat_ble_false' (by omega : 16 < ins.op),
              nat_ble_false' (by omega : 19 < ins.op), Nat.ble_eq.mpr h22]
          · rw [opKind_of_gt22' (by omega)]
            obtain ⟨k, hk⟩ : ∃ k, ins.op - 23 = k + 2 := ⟨ins.op - 25, by omega⟩
            rw [hk]; rcases k with _ | _ | _ | _ | _ | _ <;> simp
  unfold jumpTargetOk; cases hkd : opKind ins.op <;> simp_all

private theorem jumpTargetOk_jump_eq {code : List Instr0} {ins tgt : Instr0}
    (hj : ins.op = 23 ∨ ins.op = 24) (htgt : getInstr? code ins.imm = some tgt) :
    jumpTargetOk code ins = !isGuardedOp tgt.op := by
  rcases hj with h23 | h24
  · rw [jumpTargetOk, opKind_of_gt22' (by omega), h23]; simp [htgt]
  · rw [jumpTargetOk, opKind_of_gt22' (by omega), h24]; simp [htgt]

private theorem opKind_load_or_store_of_mem {op : Nat} (h : 17 ≤ op ∧ op ≤ 22) :
    opKind op = .load ∨ opKind op = .store := by
  simp only [opKind, nat_ble_false' (by omega : 2 < op),
    nat_ble_false' (by omega : 16 < op), Nat.ble_eq.mpr h.2,
    Bool.false_eq_true, ↓reduceIte]
  cases Nat.ble op 19 <;> simp

private theorem fnsOk_false_of_fn_false {fns : List FlatFn0} {fi : Nat} {fn : FlatFn0}
    (hOkIff : fnsOkBool fns fns = true ↔ fnsOkBool fns (fns.drop fi) = true)
    (hdropFn : fns.drop fi = fn :: fns.drop (fi + 1))
    (hfnBad : fnOkBool fns fn = false) : fnsOkBool fns fns = false := by
  apply Bool.eq_false_iff.mpr; intro ht
  have ht' := hOkIff.mp ht
  rw [hdropFn, fnsOkBool_cons, hfnBad, Bool.false_and] at ht'
  cases ht'

private theorem fnsOk_false_of_code_false {fns : List FlatFn0} {fi pc : Nat}
    {fn : FlatFn0} {ins : Instr0}
    (hOkIff : fnsOkBool fns fns = true ↔ fnsOkBool fns (fns.drop fi) = true)
    (hdropFn : fns.drop fi = fn :: fns.drop (fi + 1))
    (hcodeIff : codeOkAux fns fn 0 fn.code = true ↔
      codeOkAux fns fn pc (fn.code.drop pc) = true)
    (hdropIns : fn.code.drop pc = ins :: fn.code.drop (pc + 1))
    (hbad : (instrValidRaw fns fn ins && guardAtOk fn.code pc ins &&
      jumpTargetOk fn.code ins) = false) :
    fnsOkBool fns fns = false := by
  apply Bool.eq_false_iff.mpr; intro ht
  have ht' := hOkIff.mp ht
  rw [hdropFn, fnsOkBool_cons, Bool.and_eq_true] at ht'
  have hfnT := ht'.1; simp only [fnOkBool, Bool.and_eq_true] at hfnT
  have hcT := hcodeIff.mp hfnT.2
  rw [hdropIns, codeOkAux_cons, hbad, Bool.false_and] at hcT
  cases hcT

theorem jit_is_module_ok_wp (Γ : Env)
    (hLoad : Γ.Has "jit_load_le64" jitLoadLe64Spec)
    (hIV : Γ.Has "jit_instr_valid_raw" jitInstrValidRawSpec)
    (hGO : Γ.Has "jit_is_guarded_op" jitIsGuardedOpSpec)
    (hMW : Γ.Has "jit_mem_width" jitMemWidthSpec) :
    ∀ xs m Q X, jitIsModuleOkSpec xs m Q X →
      Func.wp Γ jit_is_module_ok_body xs m Q X := by
  rintro ⟨modPtr, numFns, ⟨⟩⟩ m Q X ⟨progBs, p, R, hv, hnfEq, hm, hQ⟩
  unfold Func.wp jit_is_module_ok_body
  have hv' := (validHeaderMod_eq_coreVM progBs p).mp hv
  have hvp := CoreVM.validModBytes_props hv'
  have hlenLt : progBs.length < 268435456 := hvp.1
  have hnf32 : p.fns.length < u32Mod := hvp.2.2.2.2.2.2.2.2.1
  have hfit : progBs.length ≤ 2 ^ 64 := by omega
  have hnfNat : numFns.toNat = p.fns.length := by
    rw [hnfEq, BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by dsimp only [u32Mod] at hnf32; omega)
  have hhdrOk : headerOk p = true := hv.2.2
  have hmodOkIff : moduleOkBool p = fnsOkBool p.fns p.fns := by
    simp [moduleOkBool, hhdrOk]
  rw [hmodOkIff] at hQ
  let InvOut : Tup Val [i64, i64] → Mem 64 → Prop := fun (wordIdx, fi, ()) m' =>
    fi.toNat ≤ p.fns.length ∧ wordIdx.toNat = fnWordOff p.fns fi.toNat ∧
    (fnsOkBool p.fns p.fns = true ↔ fnsOkBool p.fns (p.fns.drop fi.toNat) = true) ∧ m' = m
  refine wp_loop_inv InvOut (fun (_, fi, ()) _ => p.fns.length - fi.toNat)
    (fun J hJ => ?_) (fun J (wordIdx, fi, ()) m' hInv ih => ?_)
  · c0_hfast_nogrp_nobound
    apply hJ; refine ⟨Nat.zero_le _, ?_, ?_, rfl⟩
    · rw [show (2 : BitVec 64).toNat = 2 from rfl, show (0 : BitVec 64).toNat = 0 from rfl,
        fnWordOff_eq_coreVM, CoreVM.fnWordOff_zero]
    · rw [show (0 : BitVec 64).toNat = 0 from rfl, List.drop_zero]
  · rcases hInv with ⟨hfiLe, hwiEq, hOkIff, hmEq⟩; cases hmEq; rw [Blocks.get_here]
    c0_hfast_nogrp_nobound
    · have hfiLt : fi.toNat < p.fns.length := by
        have hc : fi.toNat < numFns.toNat := by clear hOkIff InvOut ih; assumption
        omega
      obtain ⟨fn, hfn⟩ := CoreVM.getFn?_exists_of_lt hfiLt
      have hdropFn : p.fns.drop fi.toNat = fn :: p.fns.drop (fi.toNat + 1) :=
        drop_eq_getElem_cons hfn
      have hfnProps := CoreVM.validModBytes_fn_props hv' hfn
      obtain ⟨hnaNr, hnrMax, hoffLe, hna, hnr, hcl, hcode⟩ := hfnProps
      rw [← fnWordOff_eq_coreVM] at hoffLe hna hnr hcl hcode
      rw [bytesToNats_eq_coreVM] at hna hnr hcl hcode
      have hnr256 : fn.numRegs < 256 := by dsimp only [maxRegs] at hnrMax; omega
      have hnr64 : fn.numRegs < 2 ^ 64 := by omega
      have hcl64 : fn.code.length < 2 ^ 64 := by omega
      have hmul8 : (wordIdx * 8).toNat = 8 * fnWordOff p.fns fi.toNat := by
        rw [BitVec.toNat_mul, hwiEq, show (8 : BitVec 64).toNat = 8 from rfl, Nat.mul_comm]
        exact Nat.mod_eq_of_lt (by omega)
      have hbd8 : 8 * fnWordOff p.fns fi.toNat + 8 ≤ progBs.length := by omega
      refine wp_call_jit_load_le64 hLoad progBs R modPtr (8 * fnWordOff p.fns fi.toNat)
        rfl hmul8 hfit hbd8 hm fun hdrBv hhdrDef => by
        have hnrVal : (hdrBv >>> 8 &&& 0xFF).toNat = fn.numRegs := by
          rw [bv64_shr8_u8_toNat, hhdrDef]; exact hnr
        have hnrBv : (hdrBv >>> 8 &&& 0xFF) = BitVec.ofNat 64 fn.numRegs := by
          apply BitVec.eq_of_toNat_eq; rw [hnrVal, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hnr64]
        have hclVal : (hdrBv >>> 32).toNat = fn.code.length := by
          rw [bv64_lshr32_toNat, hhdrDef]; exact hcl
        have hclBv : (hdrBv >>> 32) = BitVec.ofNat 64 fn.code.length := by
          apply BitVec.eq_of_toNat_eq; rw [hclVal, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hcl64]
        c0_hfast_nogrp_nobound
        · have hcl0 : fn.code.length = 0 := by
            have h0 : (hdrBv >>> 32) = 0 := by clear hOkIff InvOut ih; assumption
            have h0n := congrArg BitVec.toNat h0; rw [hclVal] at h0n; exact h0n
          have hfnBad : fnOkBool p.fns fn = false := by
            simp [fnOkBool, hcl0]
          have hfalse : fnsOkBool p.fns p.fns = false := by
            apply Bool.eq_false_iff.mpr; intro ht
            have ht' := hOkIff.mp ht
            rw [hdropFn, fnsOkBool_cons, hfnBad, Bool.false_and] at ht'
            cases ht'
          simp only [hfalse, Bool.false_eq_true, ↓reduceIte] at hQ; exact hQ
        · have hclPos : 1 ≤ fn.code.length := by
            have hnz : (hdrBv >>> 32) ≠ 0 := by clear hOkIff InvOut ih; assumption
            exact Nat.pos_of_ne_zero fun h0 =>
              hnz (BitVec.eq_of_toNat_eq (by rw [hclVal]; exact h0))
          let codeStart := wordIdx + 1
          have hcsEq : codeStart.toNat = fnWordOff p.fns fi.toNat + 1 := by
            dsimp only [codeStart]
            rw [BitVec.toNat_add, hwiEq, show (1 : BitVec 64).toNat = 1 from rfl]
            exact Nat.mod_eq_of_lt (by omega)
          have hlastIdx : ((codeStart + (hdrBv >>> 32) - 1) * 8).toNat =
              8 * (fnWordOff p.fns fi.toNat + 1 + (fn.code.length - 1)) := by
            rw [BitVec.toNat_mul, show (8 : BitVec 64).toNat = 8 from rfl, Nat.mul_comm]
            have ha0 : (codeStart + (hdrBv >>> 32)).toNat =
                fnWordOff p.fns fi.toNat + 1 + fn.code.length := by
              rw [BitVec.toNat_add, hcsEq, hclVal]
              exact Nat.mod_eq_of_lt (by omega)
            have ha1 : (codeStart + (hdrBv >>> 32) - 1).toNat =
                fnWordOff p.fns fi.toNat + 1 + (fn.code.length - 1) := by
              rw [BitVec.toNat_sub_of_le (by
                change (1 : BitVec 64).toNat ≤ (codeStart + (hdrBv >>> 32)).toNat
                rw [ha0, show (1 : BitVec 64).toNat = 1 from rfl]; omega)]
              rw [ha0, show (1 : BitVec 64).toNat = 1 from rfl]; omega
            rw [ha1]; exact Nat.mod_eq_of_lt (by omega)
          have hlastBd : 8 * (fnWordOff p.fns fi.toNat + 1 + (fn.code.length - 1)) + 8 ≤
              progBs.length := by omega
          refine wp_call_jit_load_le64 hLoad progBs R modPtr
            (8 * (fnWordOff p.fns fi.toNat + 1 + (fn.code.length - 1)))
            rfl hlastIdx hfit hlastBd hm fun lastBv hlastDef => ?_
          obtain ⟨lastIns, hlastSome⟩ := CoreVM.getInstr?_exists_of_lt
            (by omega : fn.code.length - 1 < fn.code.length)
          have hlastDec : decodeInstr0 lastBv.toNat = lastIns := by
            rw [hlastDef]; exact (hcode (fn.code.length - 1) lastIns hlastSome).2
          have hlastOp : (lastBv &&& 0xFF).toNat = lastIns.op := by
            rw [bv64_and_u8_toNat, ← hlastDec]; rfl
          let PTerm : Tup Val [] → Mem 64 → Prop := fun _ m'' =>
            (lastIns.op = 23 ∨ lastIns.op = 26 ∨ lastIns.op = 29) ∧ m'' = m
          refine wp_join_group PTerm (fun J1 _ m'' hJ1 => ?_) (fun J1 hJ1 => ?_)
          · rcases hJ1 with ⟨hterm, hmEq2⟩; cases hmEq2; rw [Blocks.get_here]
            have htermBool : isTerminatorOp lastIns.op = true :=
              (isTerminatorOp_iff lastIns.op).mpr hterm
            let InvIn : Tup Val [i64] → Mem 64 → Prop := fun (pc, ()) m3 =>
              pc.toNat ≤ fn.code.length ∧
              (codeOkAux p.fns fn 0 fn.code = true ↔
                codeOkAux p.fns fn pc.toNat (fn.code.drop pc.toNat) = true) ∧ m3 = m
            sym => fsteps; ftactic =>
            refine wp_loop_inv InvIn (fun (pc, ()) _ => fn.code.length - pc.toNat)
              (fun J2 hJ2 => ?_) (fun J2 (pc, ()) m3 hInvIn ihIn => ?_)
            · apply hJ2; refine ⟨Nat.zero_le _, ?_, rfl⟩
              change codeOkAux p.fns fn 0 fn.code = true ↔
                codeOkAux p.fns fn 0 (fn.code.drop 0) = true
              rw [List.drop_zero]
            · rcases hInvIn with ⟨hpcLe, hcodeIff, hmEq3⟩; cases hmEq3; rw [Blocks.get_here]
              c0_hfast_nogrp_nobound
              · have hpcLt : pc.toNat < fn.code.length := by
                  have hc : pc.toNat < (hdrBv >>> 32).toNat := by
                    clear hOkIff hcodeIff InvOut ih InvIn ihIn; assumption
                  omega
                obtain ⟨ins, hins⟩ := CoreVM.getInstr?_exists_of_lt hpcLt
                have hdropIns : fn.code.drop pc.toNat = ins :: fn.code.drop (pc.toNat + 1) :=
                  instrDrop_eq_getInstr_cons hins
                have hwIdx : ((codeStart + pc) * 8).toNat =
                    8 * (fnWordOff p.fns fi.toNat + 1 + pc.toNat) := by
                  rw [BitVec.toNat_mul, show (8 : BitVec 64).toNat = 8 from rfl, Nat.mul_comm]
                  have ha : (codeStart + pc).toNat = fnWordOff p.fns fi.toNat + 1 + pc.toNat := by
                    rw [BitVec.toNat_add, hcsEq]; exact Nat.mod_eq_of_lt (by omega)
                  rw [ha]; exact Nat.mod_eq_of_lt (by omega)
                have hwBd : 8 * (fnWordOff p.fns fi.toNat + 1 + pc.toNat) + 8 ≤ progBs.length := by
                  omega
                refine wp_call_jit_load_le64 hLoad progBs R modPtr
                  (8 * (fnWordOff p.fns fi.toNat + 1 + pc.toNat))
                  rfl hwIdx hfit hwBd hm fun wBv hwDef => ?_
                have hwDec : decodeInstr0 wBv.toNat = ins := by
                  rw [hwDef]; exact (hcode pc.toNat ins hins).2
                refine wp_call_jit_instr_valid_raw hIV progBs p fn R hv hnr64 hcl64
                  hnfEq hnrBv hclBv hm ?_
                by_cases hvalid : instrValidRaw p.fns fn ins = true
                · have hvalidW : instrValidRaw p.fns fn (decodeInstr0 wBv.toNat) = true := by
                    rw [hwDec]; exact hvalid
                  simp only [Arg.val, hvalidW, ↓reduceIte]
                  have hop : (wBv &&& 0xFF).toNat = ins.op := by
                    rw [bv64_and_u8_toNat, ← hwDec]; rfl
                  have hs1 : (wBv >>> 16 &&& 0xFF).toNat = ins.src1 := by
                    rw [bv64_shr16_u8_toNat, ← hwDec]; rfl
                  have hs1Lt : ins.src1 < 256 := by
                    rw [← hwDec]; exact Nat.mod_lt _ (by decide)
                  have himm : (wBv >>> 32).toNat = ins.imm := by
                    rw [bv64_lshr32_toNat, ← hwDec]; rfl
                  c0_hfast_nogrp_nobound
                  · exact absurd (by assumption : (1 : BitVec 64) = 0) (by decide)
                  let PGuard : Tup Val [] → Mem 64 → Prop := fun _ m4 =>
                    guardAtOk fn.code pc.toNat ins = true ∧ m4 = m
                  refine wp_join_group PGuard (fun Jg _ m4 hJg => ?_) (fun Jg hJg => ?_)
                  · rcases hJg with ⟨hgOk, hmEq4⟩; cases hmEq4; rw [Blocks.get_here]
                    let PJmp : Tup Val [] → Mem 64 → Prop := fun _ m5 =>
                      jumpTargetOk fn.code ins = true ∧ m5 = m
                    refine wp_join_group PJmp (fun Jj _ m5 hJj => ?_) (fun Jj hJj => ?_)
                    · rcases hJj with ⟨hjOk, hmEq5⟩; cases hmEq5; rw [Blocks.get_here]
                      c0_hfast_nogrp_nobound
                      have hpcNext : (pc + (1 : BitVec 64)).toNat = pc.toNat + 1 := by
                        rw [BitVec.toNat_add, show (1 : BitVec 64).toNat = 1 from rfl]
                        exact Nat.mod_eq_of_lt (by omega)
                      refine ihIn _ _ (by dsimp only; rw [hpcNext]; omega) ⟨by rw [hpcNext]; omega,
                        ?_, rfl⟩
                      rw [hpcNext]
                      have hstep : codeOkAux p.fns fn pc.toNat (fn.code.drop pc.toNat) =
                          codeOkAux p.fns fn (pc.toNat + 1) (fn.code.drop (pc.toNat + 1)) := by
                        rw [hdropIns, codeOkAux_cons, hvalid, hgOk, hjOk]; rfl
                      rw [hstep] at hcodeIff; exact hcodeIff
                    · refine wp_join_group (fun _ m5 => m5 = m ∧ (ins.op = 23 ∨ ins.op = 24))
                        (fun Jc _ m5 hJc => ?_) (fun Jc hJc => ?_)
                      · rcases hJc with ⟨hmEq5, hj⟩; cases hmEq5
                        have himmLt := instrValidRaw_jump_imm_lt hvalid hj
                        obtain ⟨tgt, htgt⟩ := CoreVM.getInstr?_exists_of_lt himmLt
                        have htwIdx : ((codeStart + (wBv >>> 32)) * 8).toNat =
                            8 * (fnWordOff p.fns fi.toNat + 1 + ins.imm) := by
                          rw [BitVec.toNat_mul, show (8 : BitVec 64).toNat = 8 from rfl,
                            Nat.mul_comm]
                          have ha : (codeStart + (wBv >>> 32)).toNat =
                              fnWordOff p.fns fi.toNat + 1 + ins.imm := by
                            rw [BitVec.toNat_add, hcsEq, himm]; exact Nat.mod_eq_of_lt (by omega)
                          rw [ha]; exact Nat.mod_eq_of_lt (by omega)
                        have htwBd : 8 * (fnWordOff p.fns fi.toNat + 1 + ins.imm) + 8 ≤
                            progBs.length := by omega
                        refine wp_call_jit_load_le64 hLoad progBs R modPtr
                          (8 * (fnWordOff p.fns fi.toNat + 1 + ins.imm))
                          rfl htwIdx hfit htwBd hm fun twBv htwDef => ?_
                        have htwDec : decodeInstr0 twBv.toNat = tgt := by
                          rw [htwDef]; exact (hcode ins.imm tgt htgt).2
                        have htop : (twBv &&& 0xFF).toNat = tgt.op := by
                          rw [bv64_and_u8_toNat, ← htwDec]; rfl
                        sym => fsteps; ftactic =>
                        refine wp_call_jit_is_guarded_op hGO ?_
                        by_cases hgT : isGuardedOp tgt.op = true
                        · have hgTW : isGuardedOp (twBv &&& 0xFF).toNat = true := by
                            rw [htop]; exact hgT
                          simp only [Arg.val, hgTW, ↓reduceIte]
                          c0_hfast_nogrp_nobound
                          · have hjBad : jumpTargetOk fn.code ins = false := by
                              rw [jumpTargetOk_jump_eq hj htgt, hgT]; rfl
                            have hfalse : fnsOkBool p.fns p.fns = false := by
                              apply Bool.eq_false_iff.mpr; intro ht
                              have ht' := hOkIff.mp ht
                              rw [hdropFn, fnsOkBool_cons, Bool.and_eq_true] at ht'
                              have hfnT := ht'.1; simp only [fnOkBool, Bool.and_eq_true] at hfnT
                              have hcT := hcodeIff.mp hfnT.2
                              rw [hdropIns, codeOkAux_cons, hjBad] at hcT
                              simp at hcT
                            simp only [hfalse, Bool.false_eq_true, ↓reduceIte] at hQ; exact hQ
                          · exact absurd (by assumption : (1 : BitVec 64) = 0) (by decide)
                        · have hgTf : isGuardedOp tgt.op = false := Bool.eq_false_iff.mpr hgT
                          have hgTWf : isGuardedOp (twBv &&& 0xFF).toNat = false := by
                            rw [htop]; exact hgTf
                          simp only [Arg.val, hgTWf, Bool.false_eq_true, ↓reduceIte]
                          c0_hfast_nogrp_nobound
                          · exact absurd rfl (by assumption : (0 : BitVec 64) ≠ 0)
                          · exact hJj () m ⟨by rw [jumpTargetOk_jump_eq hj htgt, hgTf]; rfl, rfl⟩
                      · c0_hfast_nogrp_nobound
                        · have h23 : ins.op = 23 :=
                            op_eq_nat (k := 23) (by decide) (by assumption) hop
                          exact hJc () m ⟨rfl, Or.inl h23⟩
                        · have h24 : ins.op = 24 :=
                            op_eq_nat (k := 24) (by decide) (by assumption) hop
                          exact hJc () m ⟨rfl, Or.inr h24⟩
                        · have h23n := op_ne_nat (k := 23) (by decide) (by assumption) hop
                          have h24n := op_ne_nat (k := 24) (by decide) (by assumption) hop
                          exact hJj () m ⟨jumpTargetOk_not_jump ⟨h23n, h24n⟩, rfl⟩
                  · c0_hfast_nogrp_nobound
                    refine wp_call_jit_is_guarded_op hGO ?_
                    by_cases hgI : isGuardedOp ins.op = true
                    · have hgIW : isGuardedOp (wBv &&& 0xFF).toNat = true := by
                        rw [hop]; exact hgI
                      simp only [Arg.val, hgIW, ↓reduceIte]
                      c0_hfast_nogrp_nobound
                      · have hpc0 : pc.toNat = 0 := by
                          have hp0 : pc = 0 := by
                            clear hOkIff hcodeIff InvOut ih InvIn ihIn; assumption
                          rw [hp0]; rfl
                        have hgBad : guardAtOk fn.code pc.toNat ins = false := by
                          rw [hpc0]; exact guardAtOk_false_of_unguarded_zero hgI
                        have hfalse : fnsOkBool p.fns p.fns = false := by
                          apply Bool.eq_false_iff.mpr; intro ht
                          have ht' := hOkIff.mp ht
                          rw [hdropFn, fnsOkBool_cons, Bool.and_eq_true] at ht'
                          have hfnT := ht'.1; simp only [fnOkBool, Bool.and_eq_true] at hfnT
                          have hcT := hcodeIff.mp hfnT.2
                          rw [hdropIns, codeOkAux_cons, hgBad] at hcT
                          simp at hcT
                        simp only [hfalse, Bool.false_eq_true, ↓reduceIte] at hQ; exact hQ
                      · have hpcPos : 0 < pc.toNat := by
                          have hpne : pc ≠ 0 := by
                            clear hOkIff hcodeIff InvOut ih InvIn ihIn; assumption
                          exact Nat.pos_of_ne_zero fun h0 => hpne (BitVec.eq_of_toNat_eq h0)
                        obtain ⟨prevIns, hprev⟩ := CoreVM.getInstr?_exists_of_lt
                          (by omega : pc.toNat - 1 < fn.code.length)
                        have hpwIdx : ((codeStart + pc - 1) * 8).toNat =
                            8 * (fnWordOff p.fns fi.toNat + 1 + (pc.toNat - 1)) := by
                          rw [BitVec.toNat_mul, show (8 : BitVec 64).toNat = 8 from rfl,
                            Nat.mul_comm]
                          have ha0 : (codeStart + pc).toNat =
                              fnWordOff p.fns fi.toNat + 1 + pc.toNat := by
                            rw [BitVec.toNat_add, hcsEq]; exact Nat.mod_eq_of_lt (by omega)
                          have ha : (codeStart + pc - 1).toNat =
                              fnWordOff p.fns fi.toNat + 1 + (pc.toNat - 1) := by
                            rw [BitVec.toNat_sub_of_le (by
                              change (1 : BitVec 64).toNat ≤ (codeStart + pc).toNat
                              rw [ha0, show (1 : BitVec 64).toNat = 1 from rfl]; omega)]
                            rw [ha0, show (1 : BitVec 64).toNat = 1 from rfl]; omega
                          rw [ha]; exact Nat.mod_eq_of_lt (by omega)
                        have hpwBd : 8 * (fnWordOff p.fns fi.toNat + 1 + (pc.toNat - 1)) + 8 ≤
                            progBs.length := by omega
                        refine wp_call_jit_load_le64 hLoad progBs R modPtr
                          (8 * (fnWordOff p.fns fi.toNat + 1 + (pc.toNat - 1)))
                          rfl hpwIdx hfit hpwBd hm fun pwBv hpwDef => ?_
                        have hpwDec : decodeInstr0 pwBv.toNat = prevIns := by
                          rw [hpwDef]; exact (hcode (pc.toNat - 1) prevIns hprev).2
                        refine wp_join_group PGuard
                          (fun _ _ m4 h => by
                            rcases h with ⟨hgOk, hm4⟩; cases hm4; rw [Blocks.get_here]
                            exact hJg () m ⟨hgOk, rfl⟩)
                          (fun Js hJs => ?_)
                        c0_hfast_nogrp_nobound
                        · have h25 : ins.op = 25 :=
                            op_eq_nat (k := 25) (by decide) (by assumption) hop
                          have hne28 : pwBv ≠ 28#64 := by
                            clear hOkIff hcodeIff InvOut ih InvIn ihIn; assumption
                          have hgBad : guardAtOk fn.code pc.toNat ins = false := by
                            have hk25 : opKind ins.op = .call := by
                              rw [opKind_of_gt22' (by omega), h25]; rfl
                            have hpm : pc.toNat = (pc.toNat - 1).succ := by omega
                            unfold guardAtOk; rw [hk25, hpm]; dsimp only; rw [hprev]
                            simp only [decide_eq_false_iff_not]
                            intro hEq; rw [← hpwDec, decodeInstr0_eq_mkSfiCheckDepth] at hEq
                            exact hne28 hEq
                          have hfalse := fnsOk_false_of_code_false hOkIff hdropFn hcodeIff hdropIns
                            (by simp [hgBad])
                          simp only [hfalse, Bool.false_eq_true, ↓reduceIte] at hQ; exact hQ
                        · have h25 : ins.op = 25 :=
                            op_eq_nat (k := 25) (by decide) (by assumption) hop
                          have heq28 : pwBv = 28#64 := by
                            clear hOkIff hcodeIff InvOut ih InvIn ihIn; assumption
                          have hk25 : opKind ins.op = .call := by
                            rw [opKind_of_gt22' (by omega), h25]; rfl
                          have hpm : pc.toNat = (pc.toNat - 1).succ := by omega
                          have hgOk : guardAtOk fn.code pc.toNat ins = true := by
                            unfold guardAtOk; rw [hk25, hpm]; dsimp only
                            rw [hprev, ← hpwDec, (decodeInstr0_eq_mkSfiCheckDepth pwBv).mpr heq28]
                            simp
                          exact hJs () m ⟨hgOk, rfl⟩
                        · refine wp_call_jit_mem_width hMW ?_
                          have h25n := op_ne_nat (k := 25) (by decide) (by assumption) hop
                          have hmem : (17 ≤ ins.op ∧ ins.op ≤ 22) := by
                            rcases (isGuardedOp_iff ins.op).mp hgI with h | h
                            · exact h
                            · exact absurd h h25n
                          have hmwLt : memOpWidth (wBv &&& 0xFF).toNat < 2 ^ 32 := by
                            rw [hop]; unfold memOpWidth; split <;> decide
                          have heqMem : ∀ exp, exp = ((27#64 ||| ((wBv >>> 16 &&& 0xFF) <<< 16)) |||
                              (BitVec.ofNat 64 (memOpWidth (wBv &&& 0xFF).toNat) <<< 32)) →
                              (decodeInstr0 pwBv.toNat =
                                  mkSfiCheckMem ins.src1 (memOpWidth ins.op) ↔
                                pwBv = exp) := by
                            intro exp hexp; subst hexp
                            have hsEq : (wBv >>> 16 &&& 0xFF) = BitVec.ofNat 64 ins.src1 := by
                              apply BitVec.eq_of_toNat_eq
                              rw [hs1, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
                            rw [hsEq, hop]
                            exact decodeInstr0_eq_mkSfiCheckMem pwBv hs1Lt
                              (by rw [← hop]; exact hmwLt)
                          c0_hfast_nogrp_nobound
                          · have hneExp : pwBv ≠ ((27#64 ||| ((wBv >>> 16 &&& 0xFF) <<< 16)) |||
                                (BitVec.ofNat 64 (memOpWidth (wBv &&& 0xFF).toNat) <<< 32)) := by
                              clear hOkIff hcodeIff InvOut ih InvIn ihIn; assumption
                            have hiff := heqMem _ rfl
                            have hgBad : guardAtOk fn.code pc.toNat ins = false := by
                              have hpm : pc.toNat = (pc.toNat - 1).succ := by omega
                              rcases opKind_load_or_store_of_mem hmem with hkd | hkd <;>
                              · unfold guardAtOk; rw [hkd, hpm]; dsimp only; rw [hprev]
                                simp only [decide_eq_false_iff_not]
                                intro hEq; rw [← hpwDec, hiff] at hEq; exact hneExp hEq
                            have hfalse := fnsOk_false_of_code_false hOkIff hdropFn
                              hcodeIff hdropIns (by simp [hgBad])
                            simp only [hfalse, Bool.false_eq_true, ↓reduceIte] at hQ; exact hQ
                          · have heqExp : pwBv = ((27#64 ||| ((wBv >>> 16 &&& 0xFF) <<< 16)) |||
                                (BitVec.ofNat 64 (memOpWidth (wBv &&& 0xFF).toNat) <<< 32)) := by
                              clear hOkIff hcodeIff InvOut ih InvIn ihIn; assumption
                            have hiff := heqMem _ rfl
                            have hprevEq :
                                prevIns = mkSfiCheckMem ins.src1 (memOpWidth ins.op) := by
                              rw [← hpwDec, hiff]; exact heqExp
                            have hgOk : guardAtOk fn.code pc.toNat ins = true := by
                              have hpm : pc.toNat = (pc.toNat - 1).succ := by omega
                              rcases opKind_load_or_store_of_mem hmem with hkd | hkd <;>
                              · unfold guardAtOk; rw [hkd, hpm]; dsimp only
                                rw [hprev, hprevEq]; simp
                            exact hJs () m ⟨hgOk, rfl⟩
                      · exact absurd (by assumption : (1 : BitVec 64) = 0) (by decide)
                    · have hgIf : isGuardedOp ins.op = false := Bool.eq_false_iff.mpr hgI
                      have hgIWf : isGuardedOp (wBv &&& 0xFF).toNat = false := by
                        rw [hop]; exact hgIf
                      simp only [Arg.val, hgIWf, Bool.false_eq_true, ↓reduceIte]
                      c0_hfast_nogrp_nobound
                      · exact absurd rfl (by assumption : (0 : BitVec 64) ≠ 0)
                      · exact absurd rfl (by assumption : (0 : BitVec 64) ≠ 0)
                      · exact hJg () m ⟨guardAtOk_not_guarded hgIf, rfl⟩
                · have hvf : instrValidRaw p.fns fn ins = false := Bool.eq_false_iff.mpr hvalid
                  have hvfW : instrValidRaw p.fns fn (decodeInstr0 wBv.toNat) = false := by
                    rw [hwDec]; exact hvf
                  simp only [Arg.val, hvfW, Bool.false_eq_true, ↓reduceIte]
                  c0_hfast_nogrp_nobound
                  · have hfalse : fnsOkBool p.fns p.fns = false := by
                      apply Bool.eq_false_iff.mpr; intro ht
                      have ht' := hOkIff.mp ht
                      rw [hdropFn, fnsOkBool_cons, Bool.and_eq_true] at ht'
                      have hfnT := ht'.1; simp only [fnOkBool, Bool.and_eq_true] at hfnT
                      have hcT := hcodeIff.mp hfnT.2
                      rw [hdropIns, codeOkAux_cons, hvf] at hcT
                      simp at hcT
                    simp only [hfalse, Bool.false_eq_true, ↓reduceIte] at hQ; exact hQ
                  · exact absurd rfl (by assumption : (0 : BitVec 64) ≠ 0)
              · have hpcEq : pc.toNat = fn.code.length := by
                  have hnl : ¬ pc.toNat < (hdrBv >>> 32).toNat := by
                    clear hOkIff hcodeIff InvOut ih InvIn ihIn; assumption
                  omega
                have hcodeOk : codeOkAux p.fns fn 0 fn.code = true := by
                  apply hcodeIff.mpr; rw [hpcEq, List.drop_length]; rfl
                have hfnOk : fnOkBool p.fns fn = true := by
                  simp [fnOkBool, Nat.ble_eq.mpr hclPos, hlastSome, htermBool, hcodeOk]
                have hfiNext : (fi + (1 : BitVec 64)).toNat = fi.toNat + 1 := by
                  rw [BitVec.toNat_add, show (1 : BitVec 64).toNat = 1 from rfl]
                  exact Nat.mod_eq_of_lt (by omega)
                have hwiNext : (codeStart + (hdrBv >>> 32)).toNat =
                    fnWordOff p.fns (fi.toNat + 1) := by
                  rw [BitVec.toNat_add, hcsEq, hclVal, Nat.mod_eq_of_lt (by omega)]
                  simp only [fnWordOff_eq_coreVM, CoreVM.fnWordOff_succ p.fns fi.toNat fn hfn]
                refine ih _ _ (by dsimp only; rw [hfiNext]; omega)
                  ⟨by rw [hfiNext]; omega, by rw [hfiNext, hwiNext], ?_, rfl⟩
                rw [hfiNext]; rw [hdropFn, fnsOkBool_cons, hfnOk, Bool.true_and] at hOkIff
                exact hOkIff
          · clear InvOut ih
            c0_hfast_nogrp_nobound
            · have h23 := op_ne_nat (k := 23) (by decide) (by assumption) hlastOp
              have h26 := op_ne_nat (k := 26) (by decide) (by assumption) hlastOp
              have h29 := op_ne_nat (k := 29) (by decide) (by assumption) hlastOp
              have htermBad : isTerminatorOp lastIns.op = false :=
                Bool.eq_false_iff.mpr (mt (isTerminatorOp_iff lastIns.op).mp (by omega))
              have hfnBad : fnOkBool p.fns fn = false := by
                simp [fnOkBool, Nat.ble_eq.mpr hclPos, hlastSome, htermBad]
              have hfalse : fnsOkBool p.fns p.fns = false := by
                apply Bool.eq_false_iff.mpr; intro ht
                have ht' := hOkIff.mp ht
                rw [hdropFn, fnsOkBool_cons, hfnBad, Bool.false_and] at ht'
                cases ht'
              simp only [hfalse, Bool.false_eq_true, ↓reduceIte] at hQ; exact hQ
            · exact hJ1 () m
                ⟨Or.inr (Or.inr (op_eq_nat (k := 29) (by decide) (by assumption) hlastOp)), rfl⟩
            · exact hJ1 () m
                ⟨Or.inr (Or.inl (op_eq_nat (k := 26) (by decide) (by assumption) hlastOp)), rfl⟩
            · exact hJ1 () m ⟨Or.inl (op_eq_nat (k := 23) (by decide) (by assumption) hlastOp), rfl⟩
    · have hfiEq : fi.toNat = p.fns.length := by
        have hnl : ¬ fi.toNat < numFns.toNat := by clear hOkIff InvOut ih; assumption
        omega
      have htrue : fnsOkBool p.fns p.fns = true := by
        apply hOkIff.mpr; rw [hfiEq, List.drop_length]; rfl
      simp only [htrue, ↓reduceIte] at hQ; exact hQ

end

end LeanQbe.T.Examples.LeanKernel.Accel.JitX64.EmitC0
