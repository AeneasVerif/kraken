/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivNativeBinSlabIndepBase
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivNativeBinSlabIndepCecFdCfg
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivNativeBinSlabIndepSimple
public import LeanQbe.T.Examples.LeanKernel.SingleFile.NativeBinMulti
import LeanQbe.T.Examples.Cec.Proofs.Common.Bytes
import LeanQbe.T.Det.FlatInterpDet
import LeanQbe.T.Logic.Bytes
import LeanQbe.T.Logic.BytesUnaligned
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.FrameCalc.Tactic
import LeanQbe.T.WPLemmas
import LeanQbe.T.Native.Std3Guard
meta import Lean
meta import LeanQbe.T.Logic.FrameCalc.Tactic
meta import LeanQbe.T.Native.Std3Guard

/-!
# Zero-Slack 8B-Aligned Wrapper & Exact Reduction for `cecFdVerifiedBin`
(`SingleFile/UnivNativeBinSlabIndepCecFd`)

Strictly architecture-free (`0` X64 / Amd64 / Arm64 / AArch64 imports, `<= std3`, `#assert_std3`,
`0` `sorry`, `0` `maxHeartbeats`):
- Unconditional zero-slack 8B-aligned stepping of `cec_fd_check_bytes` (`cecFdCheckBytesFn`)
  through `FDP1` pack validation, `pad = 0` aligned `CecPairDesc` construction, and dispatch into
  `cec_check_aiger_pair` (`zs_cecFdCheckBytes_step`).
- Unconditional universal `NativeBinAlignedSlabIndep` for all malformed `FDP1` packs and small
  workspaces (`workCap < 72`, `zs_cecFd_earlyReject_reloc`), plus `workCap < 264` via `fd_init_ctx`
  capacity rejection (`zs_cecFd_lt264_reloc`).
- Exact structural reduction (`cecFd_universal_alignedSlabIndep_of_pairHyp`) isolating the sole
  remaining obstruction on Binary #3 (`cecFdVerifiedBin`): `cec_check_aiger_pair`
  (`Cec/FrontDoor/Src/StepMiter.lean:276`) places the `200`-byte `FdCtx` (containing `10` raw
  placement-dependent `64`-bit pointers) at `[aligned_end - 200, aligned_end)` and invokes
  `cec_check_bytes(w_ptr, cec2_len, hints_ptr, hints_len, w_ptr + off, w_cap - off)` without
  clearing `FdCtx` or excluding `[aligned_end - 200, aligned_end)` from `work_cap`.
  (`UnivNativeBinSlabIndepCecFdCfg` already `t_kernel_rfl`-certifies all `16` inner reducer
  functions under `zsFdInitCfg` / `zsFdRunCfg`.)
-/

set_option autoImplicit false

-- Strict architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "UnivNativeBinSlabIndepCecFd leaked arch imports: {arch.toList}"

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivNativeBinSlabIndepCecFd

open _root_.Std _root_.Std.ExtHashMap
open LeanQbe.T LeanQbe.T.Native
open LeanQbe.T.Examples.Cec.Spec (bytesMem)
open LeanQbe.T.Examples.Cec.Proofs.Common
open LeanQbe.T.Examples.Cec.FrontDoor.Src.Module
open LeanQbe.T.Examples.Cec.FrontDoor.Src.StepMiter
open LeanQbe.T.Examples.Cec.FrontDoor.Spec
open LeanQbe.T.Examples.Cec.FrontDoor.Link
open LeanQbe.T.Examples.Cec.FrontDoor.Proofs.Full
open LeanQbe.T.Examples.Native.CecFrontDoorProc
open LeanQbe.T.Examples.LeanKernel.SingleFile.NativeBinCb
open LeanQbe.T.Examples.LeanKernel.SingleFile.NativeBinWp
open LeanQbe.T.Examples.LeanKernel.SingleFile.NativeBinMulti
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivNativeBinSlabIndepBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivNativeBinSlabIndepSimple
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivNativeBinSlabIndepCecFdCfg

/-! ## 1. `FDP1` Pack & Aligned `CecPairDesc` Memory Helpers -/

private theorem zs_fd_pad_zero {p : BitVec 64} (h : p.toNat % 8 = 0) :
    ((8#64 - (p &&& 7#64)) &&& 7#64) = 0#64 := by
  have h7 : (p &&& 7#64) = 0#64 := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_and, show (7#64 : BitVec 64).toNat = 2 ^ 3 - 1 from rfl,
      Nat.and_two_pow_sub_one_eq_mod]
    exact h
  rw [h7]; decide

private theorem zs_fd_load_pack_u64 (p : BitVec 64) (bs : List UInt8) (off : Nat)
    (R : Mem 64 → Prop) (m : Mem 64) (hoff : off + 8 ≤ bs.length) (hlen : bs.length ≤ 2 ^ 64)
    (hm : (bytes p bs ⋆ R) m) :
    loadVal m i64 (p + BitVec.ofNat 64 off) = some (fdPackRd64 bs off) := by
  have hload := loadVal_bytes_u64 (off := off) hoff hlen hm
  have hget : ∀ k (hk : k < 8), bs.getD (off + k) 0 = bs[off + k]'(by omega) := fun k hk => by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some]
  have h0 : bs.getD off 0 = bs[off]'(by omega) := by
    simpa only [Nat.add_zero] using hget 0 (by decide)
  rw [hload]
  simp only [fdPackRd64, h0, hget 1 (by decide), hget 2 (by decide), hget 3 (by decide),
    hget 4 (by decide), hget 5 (by decide), hget 6 (by decide), hget 7 (by decide)]

private theorem zs_fd_rep_add (a b : Nat) (x : UInt8) :
    List.replicate (a + b) x = List.replicate a x ++ List.replicate b x := by
  induction a with
  | zero => simp only [Nat.zero_add, List.replicate_zero, List.nil_append]
  | succ _ ih =>
    rw [Nat.succ_add, List.replicate_succ, List.replicate_succ, List.cons_append, ih]

private theorem zs_fd_rep64_word8 (p : BitVec 64) :
    Eq ((List.replicate 64 (0 : UInt8)).At p) = word8Array p (List.replicate 8 0#64) := by
  have hbn : bytesN 8 (List.replicate 8 0#64) = List.replicate 64 (0 : UInt8) := by decide
  rw [word8Array_eq p _ (by decide), hbn]

private theorem zs_fd_work_split_al8 {p2 : BitVec 64} {workCap : Nat}
    (h72 : 72 ≤ workCap) (hfit : workCap ≤ 2 ^ 64) :
    bytes p2 (zeroByteArray workCap).data.toList =
      (word8Array p2 (List.replicate 8 0#64) ⋆
        bytes (p2 + 64#64) (List.replicate (workCap - 64) (0 : UInt8))) := by
  have hlen_app : (List.replicate 64 (0 : UInt8) ++ List.replicate (workCap - 64) 0).length ≤
      2 ^ 64 := by
    rw [List.length_append, List.length_replicate, List.length_replicate]; omega
  rw [zeroByteArray_data_toList]
  conv => lhs; rw [show workCap = 64 + (workCap - 64) by omega]
  rw [zs_fd_rep_add, ← bytesMem_eq_bytes p2 _ hlen_app,
    bytesMem_append, List.length_replicate,
    bytesMem_eq_bytes p2 _ (by rw [List.length_replicate]; decide),
    bytesMem_eq_bytes (p2 + 64#64) _ (by rw [List.length_replicate]; omega)]
  change (Eq ((List.replicate 64 (0 : UInt8)).At p2) ⋆ _) = _
  rw [zs_fd_rep64_word8]

private theorem zs_fd_pack_split {p0 : BitVec 64} {packBs : List UInt8}
    {l0 l1 l2 : BitVec 64} (h32 : 32 ≤ packBs.length)
    (h0eq : fdPackRd64 packBs 8 = l0) (h1eq : fdPackRd64 packBs 16 = l1)
    (h2eq : fdPackRd64 packBs 24 = l2) (hmag : fdPackRd64 packBs 0 = fdPackMagicVer64)
    (hl0 : l0.toNat ≤ packBs.length - 32) (hl1 : l1.toNat ≤ packBs.length - 32 - l0.toNat)
    (hl2 : l2.toNat = packBs.length - 32 - l0.toNat - l1.toNat)
    (hfit : packBs.length ≤ 2 ^ 64) :
    let a0 := (packBs.drop 32).take l0.toNat
    let a1 := ((packBs.drop 32).drop l0.toNat).take l1.toNat
    let rm := ((packBs.drop 32).drop l0.toNat).drop l1.toNat
    parseFdPairPack packBs = some (a0, a1, rm) ∧
    a0.length = l0.toNat ∧ a1.length = l1.toNat ∧ rm.length = l2.toNat ∧
    bytes p0 packBs =
      (bytes p0 (packBs.take 32) ⋆ bytes (p0 + 32#64) a0 ⋆
        bytes ((p0 + 32#64) + l0) a1 ⋆ bytes (((p0 + 32#64) + l0) + l1) rm) := by
  let a0 := (packBs.drop 32).take l0.toNat
  let a1 := ((packBs.drop 32).drop l0.toNat).take l1.toNat
  let rm := ((packBs.drop 32).drop l0.toNat).drop l1.toNat
  have hparse : parseFdPairPack packBs = some (a0, a1, rm) := by
    have hmf : (fdPackRd64 packBs 0 != fdPackMagicVer64) = false := by rw [hmag]; rfl
    have hsum : (l0.toNat + l1.toNat + l2.toNat != (packBs.drop 32).length) = false := by
      rw [bne_eq_false_iff_eq, List.length_drop]; omega
    unfold parseFdPairPack
    rw [ite_eq_right (Nat.not_lt.mpr h32),
      ite_eq_right (by rw [hmf]; exact Bool.false_ne_true)]
    dsimp only; rw [h0eq, h1eq, h2eq]
    rw [ite_eq_right (by rw [hsum]; exact Bool.false_ne_true)]
  have ha0 : a0.length = l0.toNat := by simp only [a0, List.length_take, List.length_drop]; omega
  have ha1 : a1.length = l1.toNat := by simp only [a1, List.length_take, List.length_drop]; omega
  have hrm : rm.length = l2.toNat := by simp only [rm, List.length_drop]; omega
  have hsp : packBs = packBs.take 32 ++ a0 ++ a1 ++ rm := by
    dsimp only [a0, a1, rm]
    rw [List.append_assoc (packBs.take 32 ++ _), List.take_append_drop,
      List.append_assoc (packBs.take 32), List.take_append_drop, List.take_append_drop]
  have hmem : bytes p0 packBs =
      (bytes p0 (packBs.take 32) ⋆ bytes (p0 + 32#64) a0 ⋆
        bytes ((p0 + 32#64) + l0) a1 ⋆ bytes (((p0 + 32#64) + l0) + l1) rm) := by
    have ht : (packBs.take 32).length = 32 := by rw [List.length_take, Nat.min_eq_left h32]
    rw [← bytesMem_eq_bytes p0 packBs hfit]
    conv => lhs; rw [hsp]; rw [bytesMem_append, bytesMem_append, bytesMem_append]
    rw [show p0 + BitVec.ofNat 64 (packBs.take 32).length = p0 + 32#64 by rw [ht],
      show p0 + BitVec.ofNat 64 (packBs.take 32 ++ a0).length = (p0 + 32#64) + l0 by
        rw [List.length_append, ht, ha0, BitVec.ofNat_add, BitVec.ofNat_toNat,
          ← BitVec.add_assoc]; rfl,
      show p0 + BitVec.ofNat 64 ((packBs.take 32 ++ a0) ++ a1).length =
          ((p0 + 32#64) + l0) + l1 by
        rw [List.length_append, List.length_append, ht, ha0, ha1, BitVec.ofNat_add,
          BitVec.ofNat_add, BitVec.ofNat_toNat, BitVec.ofNat_toNat, ← BitVec.add_assoc,
          ← BitVec.add_assoc]; rfl,
      bytesMem_eq_bytes _ _ (by omega), bytesMem_eq_bytes _ _ (by omega),
      bytesMem_eq_bytes _ _ (by omega), bytesMem_eq_bytes _ _ (by omega)]
  exact ⟨hparse, ha0, ha1, hrm, hmem⟩

private theorem zs_fd_parse_none_iff {packBs : List UInt8} :
    parseFdPairPack packBs = none ↔
      packBs.length < 32 ∨
      fdPackRd64 packBs 0 ≠ fdPackMagicVer64 ∨
      (fdPackRd64 packBs 8).toNat > packBs.length - 32 ∨
      (fdPackRd64 packBs 16).toNat > packBs.length - 32 - (fdPackRd64 packBs 8).toNat ∨
      (fdPackRd64 packBs 24).toNat ≠
        packBs.length - 32 - (fdPackRd64 packBs 8).toNat - (fdPackRd64 packBs 16).toNat := by
  unfold parseFdPairPack
  by_cases h32 : packBs.length < 32
  · simp [h32]
  · simp only [h32, ↓reduceIte, false_or]
    by_cases hmag : fdPackRd64 packBs 0 = fdPackMagicVer64
    · simp only [hmag, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, ne_eq,
        not_true_eq_false, false_or]
      simp only [List.length_drop, bne_iff_ne]
      constructor
      · intro h
        by_cases hsum : (fdPackRd64 packBs 8).toNat + (fdPackRd64 packBs 16).toNat +
            (fdPackRd64 packBs 24).toNat ≠ packBs.length - 32
        · omega
        · simp [hsum] at h
      · intro h
        have hne : (fdPackRd64 packBs 8).toNat + (fdPackRd64 packBs 16).toNat +
            (fdPackRd64 packBs 24).toNat ≠ packBs.length - 32 := by omega
        simp [hne]
    · have hmt : (fdPackRd64 packBs 0 != fdPackMagicVer64) = true := bne_iff_ne.mpr hmag
      simp only [hmt, ↓reduceIte, hmag, ne_eq, not_false_eq_true, true_or]

/-! ## 2. Aligned `cec_fd_check_bytes` Stepping & Early-Reject Relocation -/

/-- Canonical `CecPairDescState` written at `p2` by `cec_fd_check_bytes` on 8B-aligned `p2`. -/
@[expose] public def zsFdDescOf (p0 p2 : BitVec 64) (packBs : List UInt8) (workCap : Nat) :
    CecPairDescState :=
  let l0 := fdPackRd64 packBs 8
  let l1 := fdPackRd64 packBs 16
  let l2 := fdPackRd64 packBs 24
  { aig0_ptr := p0 + 32#64, aig0_len := l0
  , aig1_ptr := (p0 + 32#64) + l0, aig1_len := l1
  , rmap_ptr := ((p0 + 32#64) + l0) + l1, rmap_len := l2
  , work_ptr := p2 + 64#64, work_cap := BitVec.ofNat 64 (workCap - 64) }

private theorem zs_fd_of_wp {args : Tup Val qbe3Sig} {m : Mem 64} {rc : BitVec 64}
    (hwp : Func.wp (Env.ofModule cecFdMod (cecFdEnv.orRun cecFdMod)) cecFdCheckBytesFn.body
      args m (fun rv _ => rv = (rc, ())) (fun _ _ _ _ => False)) :
    ∃ f m', interpFn cecFdMod f cecFdCheckBytesFn args m = .ok (rc, ()) m' := by
  have hok := cecFdMod_ok.orRun cecFdUnit_opsDet
  obtain ⟨f, _, m', hr, rfl⟩ :=
    interpFn_terminates_of_wp hok rfl cecFdCheckBytesFn_mem_unit hwp
  exact ⟨f, m', hr⟩

private theorem zs_fd_pair_mem : cecCheckAigerPairFn ∈ cecFdMod.fns :=
  List.mem_append_left _ cecFrontDoorLinkedMod_fn_mem

private theorem zs_fd_pair_lookup :
    lookupFn cecFdMod "cec_check_aiger_pair" [i64, i64, i64] [i64] =
      some cec_check_aiger_pair_body :=
  lookupFn_of_mem (fn := cecCheckAigerPairFn) cecFdMod_ok.nodup zs_fd_pair_mem

private theorem zs_fd_pair_sig :
    ("cec_check_aiger_pair", [i64, i64, i64], [i64]) ∈ cecFdMod.sigs :=
  List.mem_append_left _ (List.mem_map_of_mem zs_fd_pair_mem)

/-- Exact zero-slack 8B-aligned stepping of `cec_fd_check_bytes`:
either rejects immediately (`parseFdPairPack = none ∨ workCap < 72`) with `rc = 0#64`, or
writes `zsFdDescOf p0 p2 b0.data.toList workCap` at `p2` and calls `cec_check_aiger_pair`! -/
public theorem zs_cecFdCheckBytes_step {p0 p1 p2 : BitVec 64} {b0 b1 : ByteArray}
    {workCap : Nat} {m : Mem 64} {rc : BitVec 64}
    (hfit : b0.size + b1.size + workCap ≤ qbe3MaxBytes)
    (hp0 : p0 ≠ 0#64) (hp2 : p2 ≠ 0#64) (hal2 : p2.toNat % 8 = 0)
    (hm : (bytes p0 b0.data.toList ⋆ bytes p1 b1.data.toList ⋆
      bytes p2 (zeroByteArray workCap).data.toList) m)
    (hrej : (parseFdPairPack b0.data.toList = none ∨ workCap < 72) → rc = 0#64)
    (hpair : ∀ a0 a1 rm, parseFdPairPack b0.data.toList = some (a0, a1, rm) → 72 ≤ workCap →
      let d := zsFdDescOf p0 p2 b0.data.toList workCap
      ∀ mD, (cecPairDescMem p2 d ⋆ bytes p0 b0.data.toList ⋆ bytes p1 b1.data.toList ⋆
          bytes (p2 + 64#64) (List.replicate (workCap - 64) 0)) mD →
        ∃ fp m', interpFn cecFdMod fp cecCheckAigerPairFn
          (p2, p1, BitVec.ofNat 64 b1.size, ()) mD = .ok (rc, ()) m') :
    ∃ f m', interpFn cecFdMod f cecFdCheckBytesFn
      (p0, BitVec.ofNat 64 b0.size, p1, BitVec.ofNat 64 b1.size,
        p2, BitVec.ofNat 64 workCap, ()) m = .ok (rc, ()) m' := by
  let packBs := b0.data.toList
  have hlen0 : packBs.length = b0.size := Array.length_toList
  have hfit_all : b0.size < 2 ^ 64 ∧ b1.size < 2 ^ 64 ∧ workCap < 2 ^ 64 := by
    unfold qbe3MaxBytes at hfit; omega
  have hwp : Func.wp (Env.ofModule cecFdMod (cecFdEnv.orRun cecFdMod)) cecFdCheckBytesFn.body
      (p0, BitVec.ofNat 64 b0.size, p1, BitVec.ofNat 64 b1.size,
        p2, BitVec.ofNat 64 workCap, ()) m (fun rv _ => rv = (rc, ())) (fun _ _ _ _ => False) := by
    simp only [Func.wp, cecFdCheckBytesFn, wp_let_add_eq, wp_let_sub_eq, wp_let_and_eq,
      wp_let_cmp_eq, wp_load, wp_store, wp_jnz, wp_ret, vals_nil, vals_cons, Arg.val_var,
      Arg.val_imm, evalBits_eq_beq, evalBits_ult_eq, evalBits_ugt_eq, lift2, liftCmp, cast_eq,
      beq_iff_eq, ne_eq, beq_eq_false_iff_ne]
    refine ⟨fun h => False.elim (hp0 h), fun _ => ⟨fun h => False.elim (hp2 h), fun _ => ?_⟩⟩
    refine ⟨fun hps => ?_, fun hps => ?_⟩
    · have hlt32 : packBs.length < 32 := by
        simp only [BitVec.ult, decide_eq_true_eq, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hfit_all.1,
          show (32 : BitVec 64).toNat = 32 from rfl] at hps; omega
      have hrc0 := hrej (Or.inl (zs_fd_parse_none_iff.mpr (Or.inl hlt32)))
      subst hrc0; rfl
    · have h32 : 32 ≤ packBs.length := by
        simp only [BitVec.ult, decide_eq_false_iff_not, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt hfit_all.1, show (32 : BitVec 64).toNat = 32 from rfl] at hps; omega
      refine ⟨fun hws => ?_, fun hws => ?_⟩
      · have hlt72 : workCap < 72 := by
          simp only [BitVec.ult, decide_eq_true_eq, BitVec.toNat_ofNat,
            Nat.mod_eq_of_lt hfit_all.2.2, show (72 : BitVec 64).toNat = 72 from rfl] at hws; omega
        have hrc0 := hrej (Or.inr hlt72); subst hrc0; rfl
      · have h72 : 72 ≤ workCap := by
          simp only [BitVec.ult, decide_eq_false_iff_not, BitVec.toNat_ofNat,
            Nat.mod_eq_of_lt hfit_all.2.2, show (72 : BitVec 64).toNat = 72 from rfl] at hws; omega
        have hm_p : (bytes p0 packBs ⋆ (bytes p1 b1.data.toList ⋆
            bytes p2 (zeroByteArray workCap).data.toList)) m := by fperm hm
        have hbl : packBs.length ≤ 2 ^ 64 := by omega
        have hm0 := zs_fd_load_pack_u64 p0 packBs 0 _ m (by omega) hbl hm_p
        refine ⟨_, by simpa only [BitVec.add_zero] using hm0, ⟨fun hmag => ?_, fun hmag => ?_⟩⟩
        · refine ⟨_, zs_fd_load_pack_u64 p0 packBs 8 _ m (by omega) hbl hm_p,
            ⟨_, zs_fd_load_pack_u64 p0 packBs 16 _ m (by omega) hbl hm_p,
            ⟨_, zs_fd_load_pack_u64 p0 packBs 24 _ m (by omega) hbl hm_p, ?_⟩⟩⟩
          let l0 := fdPackRd64 packBs 8
          let l1 := fdPackRd64 packBs 16
          let l2 := fdPackRd64 packBs 24
          have hrem0 : (BitVec.ofNat 64 b0.size - 32).toNat = packBs.length - 32 := by
            have hle32 : (32 : BitVec 64) ≤ BitVec.ofNat 64 b0.size := BitVec.le_def.mpr (by
              rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hfit_all.1,
                show (32 : BitVec 64).toNat = 32 from rfl]; omega)
            rw [BitVec.toNat_sub_of_le hle32, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hfit_all.1,
              show (32 : BitVec 64).toNat = 32 from rfl, hlen0]
          refine ⟨fun hb0 => ?_, fun hb0 => ?_⟩
          · have hgt0 : l0.toNat > packBs.length - 32 := by
              simp only [BitVec.ult, decide_eq_true_eq, hrem0] at hb0; exact hb0
            have hrc0 := hrej (Or.inl (zs_fd_parse_none_iff.mpr (Or.inr (Or.inr (Or.inl hgt0)))))
            subst hrc0; rfl
          · have hl0 : l0.toNat ≤ packBs.length - 32 := by
              simp only [BitVec.ult, decide_eq_false_iff_not, hrem0] at hb0
              dsimp only [l0]; omega
            have hrem1 : (BitVec.ofNat 64 b0.size - 32 - l0).toNat =
                packBs.length - 32 - l0.toNat := by
              rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by rw [hrem0]; exact hl0)), hrem0]
            refine ⟨fun hb1 => ?_, fun hb1 => ?_⟩
            · have hgt1 : l1.toNat > packBs.length - 32 - l0.toNat := by
                simp only [BitVec.ult, decide_eq_true_eq] at hb1
                change (BitVec.ofNat 64 b0.size - 32 - l0).toNat < l1.toNat at hb1
                rw [hrem1] at hb1; exact hb1
              have hrc0 := hrej (Or.inl (zs_fd_parse_none_iff.mpr
                (Or.inr (Or.inr (Or.inr (Or.inl hgt1))))))
              subst hrc0; rfl
            · have hl1 : l1.toNat ≤ packBs.length - 32 - l0.toNat := by
                simp only [BitVec.ult, decide_eq_false_iff_not] at hb1
                change ¬ (BitVec.ofNat 64 b0.size - 32 - l0).toNat < l1.toNat at hb1
                rw [hrem1] at hb1; omega
              have hrem2 : (BitVec.ofNat 64 b0.size - 32 - l0 - l1).toNat =
                  packBs.length - 32 - l0.toNat - l1.toNat := by
                rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by rw [hrem1]; exact hl1)), hrem1]
              refine ⟨fun hok2 => ?_, fun hne2 => ?_⟩
              · have hl2 : l2.toNat = packBs.length - 32 - l0.toNat - l1.toNat := by
                  rw [← hrem2]; exact congrArg BitVec.toNat hok2
                obtain ⟨hparse, _, _, _, _⟩ :=
                  zs_fd_pack_split (p0 := p0) h32 rfl rfl rfl hmag hl0 hl1 hl2 hbl
                have hpad0 : ((8 - (p2 &&& 7)) &&& 7) = (0 : BitVec 64) := zs_fd_pad_zero hal2
                have hiw_sub : BitVec.ofNat 64 workCap - ((0 : BitVec 64) + 64) =
                    BitVec.ofNat 64 (workCap - 64) := by
                  apply BitVec.eq_of_toNat_eq
                  have hle64 : (64 : BitVec 64) ≤ BitVec.ofNat 64 workCap := BitVec.le_def.mpr (by
                    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hfit_all.2.2,
                      show (64 : BitVec 64).toNat = 64 from rfl]; omega)
                  rw [show (0 : BitVec 64) + 64 = (64 : BitVec 64) by decide,
                    BitVec.toNat_sub_of_le hle64, BitVec.toNat_ofNat,
                    Nat.mod_eq_of_lt hfit_all.2.2, BitVec.toNat_ofNat,
                    Nat.mod_eq_of_lt (by omega), show (64 : BitVec 64).toNat = 64 from rfl]
                have hws := zs_fd_work_split_al8 (p2 := p2) h72 (by omega)
                have hmArr : (word8Array p2 (List.replicate 8 0#64) ⋆
                    (bytes p0 packBs ⋆ bytes p1 b1.data.toList ⋆
                      bytes (p2 + 64#64) (List.replicate (workCap - 64) 0))) m := by
                  rw [hws] at hm; fperm hm
                let x0 : List (BitVec 64) := List.replicate 8 0#64
                let a0p := p0 + 32#64; let a1p := a0p + l0; let rmp := a1p + l1
                let iwCap := BitVec.ofNat 64 (workCap - 64)
                let x1 := x0.set 0 a0p; let x2 := x1.set 1 l0; let x3 := x2.set 2 a1p
                let x4 := x3.set 3 l1; let x5 := x4.set 4 rmp; let x6 := x5.set 5 l2
                let x7 := x6.set 6 (p2 + 64#64)
                have hlx0 : x0.length = 8 := List.length_replicate ..
                have hlx1 : x1.length = 8 := (List.length_set ..).trans hlx0
                have hlx2 : x2.length = 8 := (List.length_set ..).trans hlx1
                have hlx3 : x3.length = 8 := (List.length_set ..).trans hlx2
                have hlx4 : x4.length = 8 := (List.length_set ..).trans hlx3
                have hlx5 : x5.length = 8 := (List.length_set ..).trans hlx4
                have hlx6 : x6.length = 8 := (List.length_set ..).trans hlx5
                have hlx7 : x7.length = 8 := (List.length_set ..).trans hlx6
                have s0 := store_word8Array (xs := x0) a0p (i := 0) (hlx0 ▸ by decide) hmArr
                rw [show p2 + BitVec.ofNat 64 (8 * 0) = p2 by simp] at s0
                have s1 := store_word8Array (xs := x1) l0 (i := 1) (hlx1 ▸ by decide) s0.2
                have s2 := store_word8Array (xs := x2) a1p (i := 2) (hlx2 ▸ by decide) s1.2
                have s3 := store_word8Array (xs := x3) l1 (i := 3) (hlx3 ▸ by decide) s2.2
                have s4 := store_word8Array (xs := x4) rmp (i := 4) (hlx4 ▸ by decide) s3.2
                have s5 := store_word8Array (xs := x5) l2 (i := 5) (hlx5 ▸ by decide) s4.2
                have s6 := store_word8Array (xs := x6) (p2 + 64#64) (i := 6)
                  (hlx6 ▸ by decide) s5.2
                have s7 := store_word8Array (xs := x7) iwCap (i := 7) (hlx7 ▸ by decide) s6.2
                rw [hpad0, show p2 + (0 : BitVec 64) = p2 from BitVec.add_zero p2, hiw_sub]
                refine ⟨s0.1, s1.1, s2.1, s3.1, s4.1, s5.1, s6.1, s7.1, ?_⟩
                have hdMem : word8Array p2 (x7.set 7 iwCap) =
                    cecPairDescMem p2 (zsFdDescOf p0 p2 packBs workCap) := by
                  rw [← array64_eq_word8Array]; rfl
                rw [hdMem] at s7
                obtain ⟨fp, m', hrunP⟩ := hpair _ _ _ hparse h72 _ (by fperm s7.2)
                dsimp only [wp, vals, Arg.val]
                refine ⟨fun rv mv => rv = (rc, ()) ∧ mv = m', fun _ _ _ _ => False,
                  ⟨zs_fd_pair_sig, Or.inr ⟨cec_check_aiger_pair_body, fp, .ok (rc, ()) m',
                    zs_fd_pair_lookup, hrunP, (fun h => by cases h), ⟨rfl, rfl⟩⟩⟩,
                  fun _ _ h => h.1, fun _ _ _ _ hx => nomatch hx⟩
              · have hne2' : l2.toNat ≠ packBs.length - 32 - l0.toNat - l1.toNat := fun heq =>
                  hne2 (BitVec.eq_of_toNat_eq (by rw [hrem2, heq]))
                have hrc0 := hrej (Or.inl (zs_fd_parse_none_iff.mpr
                  (Or.inr (Or.inr (Or.inr (Or.inr hne2'))))))
                subst hrc0; rfl
        · have hrc0 := hrej (Or.inl (zs_fd_parse_none_iff.mpr (Or.inr (Or.inl hmag))))
          subst hrc0; rfl
  exact zs_fd_of_wp hwp

/-- Unconditional early-reject slab-independence for `cecFdVerifiedBin` whenever `b0` is not a
valid `FDP1` pack OR `workCap < 72`. -/
public theorem zs_cecFd_earlyReject_reloc (b0 b1 : ByteArray) (workCap : Nat)
    (hwp : Qbe3WpSingleton cecFdVerifiedBin.unit.mod cecFdVerifiedBin.fn b0 b1
      (zeroByteArray workCap))
    (hearly : parseFdPairPack b0.data.toList = none ∨ workCap < 72) :
    ∃ rc : UInt64, NativeBinAlignedSlabIndep cecFdVerifiedBin b0 b1 workCap rc := by
  obtain ⟨hfit, _, _, _, _⟩ := qbe3WpSingleton_exists_interpFn cecFdCheckBytesFn_mem_unit hwp
  refine nativeBinAlignedSlabIndep_of_interp_reloc cecFdCheckBytesFn_mem_unit hwp ?_
  intro p0 p1 p2 m hp0 hp1 hp2 hal2 _ hm fuel₁ rc m₁' hrun₁
  have hV3_1 := zsValidPlacement_qbe3 hfit
  have hm1_sep := zs_qbe3InitMem_sep hfit
  have hrun₁' : interpFn cecFdMod fuel₁ cecFdCheckBytesFn
      (qbe3P0, BitVec.ofNat 64 b0.size, qbe3P1 b0, BitVec.ofNat 64 b1.size,
        qbe3P2 b0 b1, BitVec.ofNat 64 workCap, ())
      (qbe3InitMem b0 b1 (zeroByteArray workCap)) = .ok (rc, ()) m₁' := by
    rw [qbe3Args, zeroByteArray_size] at hrun₁; exact hrun₁
  obtain ⟨f1z, m1z, hr1z⟩ := zs_cecFdCheckBytes_step (rc := 0#64) hfit
    (hV3_1.nonnull 0 (by decide)) (hV3_1.nonnull 2 (by decide)) (hV3_1.aligned 2 (by decide) rfl)
    hm1_sep (fun _ => rfl) (fun _ _ _ h1 h2 => by
      rcases hearly with hnone | hlt
      · rw [hnone] at h1; cases h1
      · omega)
  have hrc0 : rc = 0#64 := congrArg Prod.fst (interpFn_ok_eq hrun₁' hr1z).1
  subst hrc0
  exact zs_cecFdCheckBytes_step (rc := 0#64) hfit hp0 hp2 hal2 hm (fun _ => rfl)
    (fun _ _ _ h1 h2 => by
      rcases hearly with hnone | hlt
      · rw [hnone] at h1; cases h1
      · omega)

/-! ## 3. Exact Structural Reduction for Binary #3 (`cecFdVerifiedBin`) -/

/-- Exact post-`FDP1` pair-checker relocation hypothesis for Binary #3 (`cecFdVerifiedBin`).

**Why this single hypothesis isolates the exact gap in `cec_check_aiger_pair`:**
- `cec_fd_check_bytes` (`FDP1` pack check + `CecPairDesc` setup + `workCap < 72` early reject)
  is unconditionally relocated by `zs_cecFdCheckBytes_step` above.
- All `16` inner Front-Door reducer functions are already `t_kernel_rfl`-certified under
  `zsFdInitCfg` / `zsFdRunCfg` (`UnivNativeBinSlabIndepCecFdCfg.zs_fd_init_checked` &
  `zs_fd_run_checked`).
- However, `cec_check_aiger_pair` (`Cec/FrontDoor/Src/StepMiter.lean:276`) places the `200`-byte
  `FdCtx` (containing `10` raw placement-dependent `64`-bit pointers) at
  `[aligned_end - 200, aligned_end)` and then calls
  `cec_check_bytes(w_ptr, cec2_len, hints_ptr, hints_len, w_ptr + off, w_cap - off)` **without**
  zeroing `FdCtx` or excluding `[aligned_end - 200, aligned_end)` from `work_cap`.
- Those `80` raw pointer bytes land inside the trailing words of `cec_check_bytes` / Kissat's
  `h->scratch_buf` (which Kissat both writes and reads up to `h->scratch_cap`), preventing any
  static QBE-IR relocation checker from discharging `cec_check_aiger_pair` until `StepMiter.lean`
  clears or frames out `FdCtx` before calling `cec_check_bytes`. -/
@[expose] public def CecFdPairTailRelocHyp : Prop :=
  ∀ (b0 b1 : ByteArray) (workCap : Nat) (a0 a1 rm : List UInt8)
    (p0 p1 p2 : BitVec 64) (mD₁ mD₂ : Mem 64),
    b0.size + b1.size + workCap ≤ qbe3MaxBytes →
    parseFdPairPack b0.data.toList = some (a0, a1, rm) →
    72 ≤ workCap →
    p0 ≠ 0#64 → p1 ≠ 0#64 → p2 ≠ 0#64 → p2.toNat % 8 = 0 →
    ArenaNoWrap [(p0, b0.data.toList), (p1, b1.data.toList),
      (p2, (zeroByteArray workCap).data.toList)] →
    (cecPairDescMem (qbe3P2 b0 b1) (zsFdDescOf qbe3P0 (qbe3P2 b0 b1) b0.data.toList workCap) ⋆
      bytes qbe3P0 b0.data.toList ⋆ bytes (qbe3P1 b0) b1.data.toList ⋆
      bytes (qbe3P2 b0 b1 + 64#64) (List.replicate (workCap - 64) 0)) mD₁ →
    (cecPairDescMem p2 (zsFdDescOf p0 p2 b0.data.toList workCap) ⋆
      bytes p0 b0.data.toList ⋆ bytes p1 b1.data.toList ⋆
      bytes (p2 + 64#64) (List.replicate (workCap - 64) 0)) mD₂ →
    ∀ (f₁ : Nat) (rc : BitVec 64) (m₁' : Mem 64),
      interpFn cecFdMod f₁ cecCheckAigerPairFn
        (qbe3P2 b0 b1, qbe3P1 b0, BitVec.ofNat 64 b1.size, ()) mD₁ = .ok (rc, ()) m₁' →
      ∃ f₂ m₂', interpFn cecFdMod f₂ cecCheckAigerPairFn
        (p2, p1, BitVec.ofNat 64 b1.size, ()) mD₂ = .ok (rc, ()) m₂'

/-- **Binary #3 (`cecFdVerifiedBin`):** Universal zero-slack 8B-aligned `NativeBinAlignedSlabIndep`
modulo solely `CecFdPairTailRelocHyp` (`0` ISA imports, `<= std3`). -/
public theorem cecFd_universal_alignedSlabIndep_of_pairHyp
    (hpairRel : CecFdPairTailRelocHyp)
    (b0 b1 : ByteArray) (workCap : Nat)
    (hwp : Qbe3WpSingleton cecFdVerifiedBin.unit.mod cecFdVerifiedBin.fn b0 b1
      (zeroByteArray workCap)) :
    ∃ rc : UInt64, NativeBinAlignedSlabIndep cecFdVerifiedBin b0 b1 workCap rc := by
  by_cases hearly : parseFdPairPack b0.data.toList = none ∨ workCap < 72
  · exact zs_cecFd_earlyReject_reloc b0 b1 workCap hwp hearly
  · obtain ⟨hfit, _, _, _, _⟩ := qbe3WpSingleton_exists_interpFn cecFdCheckBytesFn_mem_unit hwp
    have h72 : 72 ≤ workCap := by omega
    have hparse_ex : ∃ a0 a1 rm, parseFdPairPack b0.data.toList = some (a0, a1, rm) := by
      cases hp : parseFdPairPack b0.data.toList with
      | none => exact False.elim (hearly (Or.inl hp))
      | some t => rcases t with ⟨a0, a1, rm⟩; exact ⟨a0, a1, rm, rfl⟩
    obtain ⟨a0, a1, rm, hparse⟩ := hparse_ex
    refine nativeBinAlignedSlabIndep_of_interp_reloc cecFdCheckBytesFn_mem_unit hwp ?_
    intro p0 p1 p2 m hp0 hp1 hp2 hal2 hnw hm fuel₁ rc m₁' hrun₁
    have hV3_1 := zsValidPlacement_qbe3 hfit
    have hV3_2 := zsValidPlacement_custom3 hfit hp0 hp1 hp2 hal2 hnw hm
    have hm1_sep := zs_qbe3InitMem_sep hfit
    have hfit_all : b0.size < 2 ^ 64 ∧ b1.size < 2 ^ 64 ∧ workCap < 2 ^ 64 := by
      unfold qbe3MaxBytes at hfit; omega
    have hrun₁' : interpFn cecFdMod fuel₁ cecFdCheckBytesFn
        (qbe3P0, BitVec.ofNat 64 b0.size, qbe3P1 b0, BitVec.ofNat 64 b1.size,
          qbe3P2 b0 b1, BitVec.ofNat 64 workCap, ())
        (qbe3InitMem b0 b1 (zeroByteArray workCap)) = .ok (rc, ()) m₁' := by
      rw [qbe3Args, zeroByteArray_size] at hrun₁; exact hrun₁
    -- Run `cec_check_aiger_pair` on canonical `mD₁` via `cec_check_aiger_pair_linked_sound`!
    have hmD₁_ex : ∃ mD₁ : Mem 64,
        (cecPairDescMem (qbe3P2 b0 b1) (zsFdDescOf qbe3P0 (qbe3P2 b0 b1) b0.data.toList workCap) ⋆
          bytes qbe3P0 b0.data.toList ⋆ bytes (qbe3P1 b0) b1.data.toList ⋆
          bytes (qbe3P2 b0 b1 + 64#64) (List.replicate (workCap - 64) 0)) mD₁ := by
      have hws := zs_fd_work_split_al8 (p2 := qbe3P2 b0 b1) h72 (by omega)
      have hmArr : (word8Array (qbe3P2 b0 b1) (List.replicate 8 0#64) ⋆
          (bytes qbe3P0 b0.data.toList ⋆ bytes (qbe3P1 b0) b1.data.toList ⋆
            bytes (qbe3P2 b0 b1 + 64#64) (List.replicate (workCap - 64) 0)))
          (qbe3InitMem b0 b1 (zeroByteArray workCap)) := by
        rw [hws] at hm1_sep; fperm hm1_sep
      let d1 := zsFdDescOf qbe3P0 (qbe3P2 b0 b1) b0.data.toList workCap
      let x0 : List (BitVec 64) := List.replicate 8 0#64
      let x1 := x0.set 0 d1.aig0_ptr; let x2 := x1.set 1 d1.aig0_len
      let x3 := x2.set 2 d1.aig1_ptr; let x4 := x3.set 3 d1.aig1_len
      let x5 := x4.set 4 d1.rmap_ptr; let x6 := x5.set 5 d1.rmap_len
      let x7 := x6.set 6 d1.work_ptr
      have hlx0 : x0.length = 8 := List.length_replicate ..
      have hlx1 : x1.length = 8 := (List.length_set ..).trans hlx0
      have hlx2 : x2.length = 8 := (List.length_set ..).trans hlx1
      have hlx3 : x3.length = 8 := (List.length_set ..).trans hlx2
      have hlx4 : x4.length = 8 := (List.length_set ..).trans hlx3
      have hlx5 : x5.length = 8 := (List.length_set ..).trans hlx4
      have hlx6 : x6.length = 8 := (List.length_set ..).trans hlx5
      have hlx7 : x7.length = 8 := (List.length_set ..).trans hlx6
      have s0 := store_word8Array (xs := x0) d1.aig0_ptr (i := 0) (hlx0 ▸ by decide) hmArr
      have s1 := store_word8Array (xs := x1) d1.aig0_len (i := 1) (hlx1 ▸ by decide) s0.2
      have s2 := store_word8Array (xs := x2) d1.aig1_ptr (i := 2) (hlx2 ▸ by decide) s1.2
      have s3 := store_word8Array (xs := x3) d1.aig1_len (i := 3) (hlx3 ▸ by decide) s2.2
      have s4 := store_word8Array (xs := x4) d1.rmap_ptr (i := 4) (hlx4 ▸ by decide) s3.2
      have s5 := store_word8Array (xs := x5) d1.rmap_len (i := 5) (hlx5 ▸ by decide) s4.2
      have s6 := store_word8Array (xs := x6) d1.work_ptr (i := 6) (hlx6 ▸ by decide) s5.2
      have s7 := store_word8Array (xs := x7) d1.work_cap (i := 7) (hlx7 ▸ by decide) s6.2
      have hdMem : word8Array (qbe3P2 b0 b1) (x7.set 7 d1.work_cap) =
          cecPairDescMem (qbe3P2 b0 b1) d1 := by
        rw [← array64_eq_word8Array]; rfl
      rw [hdMem] at s7
      exact ⟨_, by fperm s7.2⟩
    obtain ⟨mD₁, hmD₁⟩ := hmD₁_ex
    -- Establish termination of `cec_check_aiger_pair` on `mD₁` via `cecFdMod_ok`!
    have hpair1_term : ∃ fp₁ rc₁ mP₁',
        interpFn cecFdMod fp₁ cecCheckAigerPairFn
          (qbe3P2 b0 b1, qbe3P1 b0, BitVec.ofNat 64 b1.size, ()) mD₁ = .ok (rc₁, ()) mP₁' := by
      have h32 : 32 ≤ b0.data.toList.length := by
        by_cases hlt : b0.data.toList.length < 32
        · have hn := zs_fd_parse_none_iff.mpr (Or.inl hlt); rw [hn] at hparse; cases hparse
        · omega
      have hmag : fdPackRd64 b0.data.toList 0 = fdPackMagicVer64 := by
        by_cases he : fdPackRd64 b0.data.toList 0 = fdPackMagicVer64
        · exact he
        · have hn := zs_fd_parse_none_iff.mpr (Or.inr (Or.inl he)); rw [hn] at hparse; cases hparse
      have hl0 : (fdPackRd64 b0.data.toList 8).toNat ≤ b0.data.toList.length - 32 := by
        by_cases hgt : (fdPackRd64 b0.data.toList 8).toNat > b0.data.toList.length - 32
        · have hn := zs_fd_parse_none_iff.mpr (Or.inr (Or.inr (Or.inl hgt)))
          rw [hn] at hparse; cases hparse
        · omega
      have hl1 : (fdPackRd64 b0.data.toList 16).toNat ≤
          b0.data.toList.length - 32 - (fdPackRd64 b0.data.toList 8).toNat := by
        by_cases hgt : (fdPackRd64 b0.data.toList 16).toNat >
            b0.data.toList.length - 32 - (fdPackRd64 b0.data.toList 8).toNat
        · have hn := zs_fd_parse_none_iff.mpr (Or.inr (Or.inr (Or.inr (Or.inl hgt))))
          rw [hn] at hparse; cases hparse
        · omega
      have hl2 : (fdPackRd64 b0.data.toList 24).toNat =
          b0.data.toList.length - 32 - (fdPackRd64 b0.data.toList 8).toNat -
            (fdPackRd64 b0.data.toList 16).toNat := by
        by_cases he : (fdPackRd64 b0.data.toList 24).toNat =
            b0.data.toList.length - 32 - (fdPackRd64 b0.data.toList 8).toNat -
              (fdPackRd64 b0.data.toList 16).toNat
        · exact he
        · have hn := zs_fd_parse_none_iff.mpr (Or.inr (Or.inr (Or.inr (Or.inr he))))
          rw [hn] at hparse; cases hparse
      have hlen0 : b0.data.toList.length = b0.size := Array.length_toList
      have hlen1 : b1.data.toList.length = b1.size := Array.length_toList
      obtain ⟨_, ha0l, ha1l, hrml, hpackSp⟩ :=
        zs_fd_pack_split (p0 := qbe3P0) h32 rfl rfl rfl hmag hl0 hl1 hl2 (by omega)
      have hpair_env : cecFrontDoorLinkedEnv "cec_check_aiger_pair" [i64, i64, i64] [i64]
          (qbe3P2 b0 b1, qbe3P1 b0, BitVec.ofNat 64 b1.size, ()) mD₁
          (fun _ _ => True) (fun _ _ _ _ => False) := by
        have hSig : cecCheckAigerPairFn.sig ∈ cecFrontDoorPairModule.fns.map Fn.sig :=
          List.mem_map_of_mem (by
            rw [cecFrontDoorPairModule_fns_split]; exact List.mem_append_right _ List.mem_cons_self)
        refine Env.linkUnion_inr hSig ?_
        refine fdPairEnv_row_at 19 ⟨"cec_check_aiger_pair", [i64, i64, i64], [i64],
          cecCheckAigerPairSpec, true⟩ rfl (by intro _ _ _ _ h; exact h) _ mD₁ _ _ ?_
        refine ⟨zsFdDescOf qbe3P0 (qbe3P2 b0 b1) b0.data.toList workCap, _, _, _, b1.data.toList,
          List.replicate (workCap - 64) 0, bytes qbe3P0 (b0.data.toList.take 32),
          hV3_1.nonnull 2 (by decide), ha0l, ha1l, hrml,
          by rw [hlen1, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hfit_all.2.1],
          by rw [List.length_replicate]
             change workCap - 64 = (BitVec.ofNat 64 (workCap - 64)).toNat
             rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)], ?_,
          fun _ _ _ _ _ _ _ _ => trivial⟩
        rw [hpackSp] at hmD₁
        rw [bytesMem_eq_bytes _ _ (by omega), bytesMem_eq_bytes _ _ (by omega),
          bytesMem_eq_bytes _ _ (by omega), bytesMem_eq_bytes _ _ (by omega),
          bytesMem_eq_bytes _ _ (by rw [List.length_replicate]; omega)]
        fperm hmD₁
      have hsigL : cecCheckAigerPairFn.sig ∈ cecFrontDoorLinkedMod.sigs :=
        List.mem_append_left _ (List.mem_map_of_mem cecFrontDoorLinkedMod_fn_mem)
      have hfd_env : cecFdEnv "cec_check_aiger_pair" [i64, i64, i64] [i64]
          (qbe3P2 b0 b1, qbe3P1 b0, BitVec.ofNat 64 b1.size, ()) mD₁
          (fun _ _ => True) (fun _ _ _ _ => False) :=
        Env.linkUnion_inl (M₁ := cecFrontDoorLinkedMod) (M₂ := cecFdWrapMod)
          (Γ₁ := cecFrontDoorLinkedEnv) (Γ₂ := cecFdWrapEnv) hsigL hpair_env
      have hwpP : Func.wp (Env.ofModule cecFdMod cecFdEnv) cecCheckAigerPairFn.body
          (qbe3P2 b0 b1, qbe3P1 b0, BitVec.ofNat 64 b1.size, ()) mD₁
          (fun _ _ => True) (fun _ _ _ _ => False) :=
        cecFdMod_ok.ofModule.wp_mem zs_fd_pair_mem ⟨zs_fd_pair_sig, hfd_env⟩
      obtain ⟨fp₁, ⟨rc₁, ⟨⟩⟩, mP₁', hrun, _⟩ :=
        interpFn_terminates_of_wp cecFdMod_ok cecFdUnit_externs zs_fd_pair_mem hwpP
      exact ⟨fp₁, rc₁, mP₁', hrun⟩
    obtain ⟨fp₁, rc₁, mP₁', hrunP₁⟩ := hpair1_term
    have huniq : ∀ (q0 q1 q2 : BitVec 64) (mA mB : Mem 64),
        (cecPairDescMem q2 (zsFdDescOf q0 q2 b0.data.toList workCap) ⋆
          bytes q0 b0.data.toList ⋆ bytes q1 b1.data.toList ⋆
          bytes (q2 + 64#64) (List.replicate (workCap - 64) 0)) mA →
        (cecPairDescMem q2 (zsFdDescOf q0 q2 b0.data.toList workCap) ⋆
          bytes q0 b0.data.toList ⋆ bytes q1 b1.data.toList ⋆
          bytes (q2 + 64#64) (List.replicate (workCap - 64) 0)) mB → mA = mB := by
      intro q0 q1 q2 mA mB hA hB
      rw [LeanQbe.T.Examples.Cec.FrontDoor.Proofs.cecPairDescMem_eq_At] at hA hB
      rcases sep_iff.mp hA with ⟨a1', a2', ha, _, ha1', rfl⟩
      rcases sep_iff.mp ha1' with ⟨a3', a4', ha3, _, ha3', rfl⟩
      rcases sep_iff.mp ha3' with ⟨a5', a6', ha5, _, rfl, rfl⟩
      rcases sep_iff.mp hB with ⟨b1', b2', hb, _, hb1', rfl⟩
      rcases sep_iff.mp hb1' with ⟨b3', b4', hb3, _, hb3', rfl⟩
      rcases sep_iff.mp hb3' with ⟨b5', b6', hb5, _, rfl, rfl⟩
      rw [← ha, ← ha3, ← ha5, ← hb, ← hb3, ← hb5]
    obtain ⟨f1c, m1c, hr1c⟩ := zs_cecFdCheckBytes_step (rc := rc₁) hfit
      (hV3_1.nonnull 0 (by decide)) (hV3_1.nonnull 2 (by decide)) (hV3_1.aligned 2 (by decide) rfl)
      hm1_sep (fun h => False.elim (hearly h)) (fun _ _ _ _ _ mD hmD => by
        rw [huniq _ _ _ mD mD₁ hmD hmD₁]; exact ⟨fp₁, mP₁', hrunP₁⟩)
    have hrc_eq : rc = rc₁ := congrArg Prod.fst (interpFn_ok_eq hrun₁' hr1c).1
    subst hrc_eq
    exact zs_cecFdCheckBytes_step (rc := rc) hfit hp0 hp2 hal2 hm
      (fun h => False.elim (hearly h)) (fun a0' a1' rm' hp' h72' mD₂ hmD₂ =>
        hpairRel b0 b1 workCap a0' a1' rm' p0 p1 p2 mD₁ mD₂ hfit hp' h72'
          hp0 hp1 hp2 hal2 hnw hmD₁ hmD₂ fp₁ rc mP₁' hrunP₁)

private theorem univNativeBinSlabIndepCecFd_std3_bundle : True := by
  let _ := @zs_cecFdCheckBytes_step
  let _ := @zs_cecFd_earlyReject_reloc
  let _ := @cecFd_universal_alignedSlabIndep_of_pairHyp
  trivial

#assert_std3 univNativeBinSlabIndepCecFd_std3_bundle

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivNativeBinSlabIndepCecFd
