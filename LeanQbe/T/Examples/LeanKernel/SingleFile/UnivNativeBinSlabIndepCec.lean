/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivNativeBinSlabIndepCecMem
import LeanQbe.T.Examples.Cec.Proofs.Common.Bytes
import LeanQbe.T.Examples.Cec.Proofs.Common.Ctx
import LeanQbe.T.Examples.Cec.Proofs.Common.Arena
import LeanQbe.T.Det.FlatInterpDet
import LeanQbe.T.Logic.Bytes
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Native.Std3Guard
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# Universal Zero-Slack 8B-Aligned `NativeBinAlignedSlabIndep` for `cecVerifiedBin`
(`SingleFile/UnivNativeBinSlabIndepCec`)

Strictly architecture-free (`0` X64 / Amd64 / Arm64 / AArch64 imports, `<= std3`, `#assert_std3`,
`0` `sorry`, `0` `maxHeartbeats`):
- Mode-dispatched outer `ZSCecOuterInv` + `ZSMemRel` / `ZSCecPreKittenRel` builders (`noKissat`,
  `kissatOnly`, `withKitten`).
- Run-phase `cec_init_kitten` + `cec_run_ctx` lock-step chaining across `ρ₁ → ρm → ρ₂` via
  `zs_cecInitKitten_512k_ignore_slot19`, `zs_cecInitKitten_preKitten_reloc`,
  `zs_cecInitKitten_outer_lockstep`, `zs_cecRunCtx_lockstep`, and `zs_cecRunCtx_no_ub_of_safe`.
- Binary #2 capstone `cec_universal_alignedSlabIndep`!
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
    throwError "UnivNativeBinSlabIndepCec leaked arch imports: {arch.toList}"

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivNativeBinSlabIndepCec

open _root_.Std _root_.Std.ExtHashMap
open LeanQbe.T LeanQbe.T.FC LeanQbe.T.Native
open scoped LeanQbe.T.FC
open LeanQbe.T.Examples.Bitblast.Ref
open LeanQbe.T.Examples.Cec.Ref
open LeanQbe.T.Examples.Cec.Model
open LeanQbe.T.Examples.Cec.Src.Module
open LeanQbe.T.Examples.Cec.Src.ConeSat
open LeanQbe.T.Examples.Cec.Src.Driver
open LeanQbe.T.Examples.Cec.Spec
open LeanQbe.T.Examples.Cec.Spec.Header
open LeanQbe.T.Examples.Cec.Spec.ConeSat
open LeanQbe.T.Examples.Cec.Spec.Driver
open LeanQbe.T.Examples.Cec.Proofs.Common
open LeanQbe.T.Examples.Cec.Proofs.Full (cecCheckBytesFn)
open LeanQbe.T.Examples.Cec.KissatLink
open LeanQbe.T.Examples.LeanKernel.SingleFile.NativeBinCb
open LeanQbe.T.Examples.LeanKernel.SingleFile.NativeBinWp
open LeanQbe.T.Examples.LeanKernel.SingleFile.NativeBinMulti
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivNativeBinSlabIndepBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivNativeBinSlabIndepCheck
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivNativeBinSlabIndepMem
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivNativeBinSlabIndepLockstep
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivNativeBinSlabIndepSimple
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivNativeBinSlabIndepCecCfg
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivNativeBinSlabIndepCecOuterCfg
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivNativeBinSlabIndepCecKissat
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivNativeBinSlabIndepCecCheckBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivNativeBinSlabIndepCecCheck
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivNativeBinSlabIndepCecPlan
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivNativeBinSlabIndepCecNoUb
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivNativeBinSlabIndepCecInit
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivNativeBinSlabIndepCecKitten512
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivNativeBinSlabIndepCecMem

/-! ## 1. Mode-Dispatched Outer `ZSCecOuterInv` & `ZSMemRel` / `ZSCecPreKittenRel` Builders -/

private theorem zs_cecOuter_struct2 (mode : ZSCecMode) (wh : Bool) :
    (zsCecOuterCfg mode wh).struct? 2 = some (zsCecOuterCtxDesc mode wh) := by
  cases mode <;> cases wh <;> rfl

private theorem zs_cecOuter_isScal2 (mode : ZSCecMode) (wh : Bool) (o : Nat) :
    (zsCecOuterCfg mode wh).isScalarByte 2 o = (zsCecOuterCtxDesc mode wh).isScalarByte o := by
  unfold ZSCfg.isScalarByte; rw [zs_cecOuter_struct2]

private theorem zs_cecRun_struct2_wk (wh : Bool) :
    (zsCecRunCfg .withKitten wh).struct? 2 = some (zsCecRunCtxDesc .withKitten wh) := by
  cases wh <;> rfl

private theorem zs_cecRun_isScal2_wk (wh : Bool) (o : Nat) :
    (zsCecRunCfg .withKitten wh).isScalarByte 2 o =
      (zsCecRunCtxDesc .withKitten wh).isScalarByte o := by
  unfold ZSCfg.isScalarByte; rw [zs_cecRun_struct2_wk]

private theorem zs_cecRun_eq_outer_nk (wh : Bool) :
    zsCecRunCtxDesc .noKissat wh = zsCecOuterCtxDesc .noKissat wh := by
  cases wh <;> rfl

private theorem zs_cecOuterRelocState_congr (mode : ZSCecMode) (wh : Bool)
    {s₁ s₂ : CecCtxState} {ρ : Placement} {dataSz : Nat}
    (hpos : s₁.pos_ptr.toNat - s₁.prob_ptr.toNat = s₂.pos_ptr.toNat - s₂.prob_ptr.toNat)
    (h1 : s₁.n_pi = s₂.n_pi) (h2 : s₁.n_gates = s₂.n_gates) (h3 : s₁.orig_len = s₂.orig_len)
    (h4 : s₁.n_out = s₂.n_out) (h5 : s₁.n_ops = s₂.n_ops) (h6 : s₁.cur = s₂.cur)
    (h7 : s₁.new_len = s₂.new_len) (h8 : s₁.new_cap = s₂.new_cap) (h9 : s₁.ht_cap = s₂.ht_cap)
    (h10 : s₁.dimacs_cap = s₂.dimacs_cap) (h11 : s₁.kitten_ok = s₂.kitten_ok)
    (h12 : s₁.kitten_max_v = s₂.kitten_max_v) (h13 : s₁.out_ok = s₂.out_ok)
    (h14 : s₁.cex_found = s₂.cex_found) (h15 : s₁.vm_ctx = s₂.vm_ctx)
    (h16 : s₁.wasm_fuel = s₂.wasm_fuel) (h17 : s₁.sat_fuel = s₂.sat_fuel)
    (h18 : s₁.kissat_hdr = s₂.kissat_hdr) :
    zsCecOuterRelocState mode wh s₁ ρ dataSz = zsCecOuterRelocState mode wh s₂ ρ dataSz := by
  unfold zsCecOuterRelocState
  rw [hpos, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18]

private theorem zs_cecOuter_ctx_ptrSlots (mode : ZSCecMode) (wh : Bool)
    {ρa ρb : Placement} (hvp : ZSValidPair (zsCecOuterCfg mode wh) ρa ρb)
    (h8h : wh = true → 8 ≤ ρa.size 1)
    {s₁ : CecCtxState} {b₁ : CecBufs} {Ra Rb : Mem 64 → Prop} {dataSz : Nat} {ma mb : Mem 64}
    (hlay : CecLayoutInv s₁ b₁)
    (hpos_hi : s₁.pos_ptr.toNat - s₁.prob_ptr.toNat ≤ ρa.size 0)
    (hdata_eq : dataSz = 8 * s₁.orig_len.toNat + 8 * s₁.new_cap.toNat + 4 * s₁.orig_len.toNat +
      b₁.subPad.length + 4 * s₁.ht_cap.toNat + 8 * s₁.n_out.toNat + 12 * s₁.new_cap.toNat +
      16 + s₁.dimacs_cap.toNat)
    (hdata_le3 : dataSz ≤ ρa.size 3)
    (hmode_bd : match mode with | .withKitten => 524288 ≤ ρa.size 4 | _ => True)
    (hca : (cecCtxMem (ρa.base 2) { zsCecOuterRelocState mode wh s₁ ρa dataSz with
        kissat_hdr := match mode with
          | .withKitten => ρa.base 4 + 2304#64
          | _ => s₁.kissat_hdr } ⋆ Ra) ma)
    (hcb : (cecCtxMem (ρb.base 2) { zsCecOuterRelocState mode wh s₁ ρb dataSz with
        kissat_hdr := match mode with
          | .withKitten => ρb.base 4 + 2304#64
          | _ => s₁.kissat_hdr } ⋆ Rb) mb)
    {q : Nat} (hq : q < 20) (hne : (zsCecOuterCtxDesc mode wh).slotKind q ≠ .scal)
    {v₁ v₂ : BitVec 64}
    (hl1 : loadVal ma i64 (ρa.base 2 + BitVec.ofNat 64 (8 * q)) = some v₁)
    (hl2 : loadVal mb i64 (ρb.base 2 + BitVec.ofNat 64 (8 * q)) = some v₂) :
    ZSValRel (zsCecOuterCfg mode wh) ρa ρb
      (.ofCellKind ((zsCecOuterCtxDesc mode wh).slotKind q)) i64 v₁ v₂ := by
  rcases hlay with ⟨_, _, _, _, hpad, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    _, _, _, _, _, _, _, _, _, _⟩
  have h0_lt : 0 < (zsCecOuterCfg mode wh).numRegions := by cases mode <;> cases wh <;> decide
  have h1_lt : 1 < (zsCecOuterCfg mode wh).numRegions := by cases mode <;> cases wh <;> decide
  have h2_lt : 2 < (zsCecOuterCfg mode wh).numRegions := by cases mode <;> cases wh <;> decide
  have h3_lt : 3 < (zsCecOuterCfg mode wh).numRegions := by cases mode <;> cases wh <;> decide
  have hsz0 : ρb.size 0 = ρa.size 0 := (hvp.sameSize 0 h0_lt).symm
  have hsz1 : ρb.size 1 = ρa.size 1 := (hvp.sameSize 1 h1_lt).symm
  have hsz3 : ρb.size 3 = ρa.size 3 := (hvp.sameSize 3 h3_lt).symm
  have hv1 := Option.some.inj (hl1.symm.trans (zs_cecCtx_load_u64 q (by omega) hca))
  have hv2 := Option.some.inj (hl2.symm.trans (zs_cecCtx_load_u64 q (by omega) hcb))
  subst hv1; subst hv2
  match q with
  | 0 =>
    exact ⟨h2_lt, 0, Nat.zero_le _, Nat.zero_le _,
      by change ρa.base 2 = ρa.base 2 + BitVec.ofNat 64 0; simp,
      by change ρb.base 2 = ρb.base 2 + BitVec.ofNat 64 0; simp⟩
  | 1 =>
    cases mode with
    | noKissat =>
      exact ⟨h3_lt, ρa.size 3, Nat.zero_le _, Nat.le_refl _, rfl,
        by change ρb.base 3 + BitVec.ofNat 64 (ρb.size 3) = _; rw [hsz3]⟩
    | kissatOnly =>
      have h4_lt : 4 < (zsCecOuterCfg .kissatOnly wh).numRegions := by cases wh <;> decide
      have hsz4 : ρb.size 4 = ρa.size 4 := (hvp.sameSize 4 h4_lt).symm
      exact ⟨h4_lt, ρa.size 4, Nat.zero_le _, Nat.le_refl _, rfl,
        by change ρb.base 4 + BitVec.ofNat 64 (ρb.size 4) = _; rw [hsz4]⟩
    | withKitten =>
      have h4_lt : 4 < (zsCecOuterCfg .withKitten wh).numRegions := by cases wh <;> decide
      have hsz4 : ρb.size 4 = ρa.size 4 := (hvp.sameSize 4 h4_lt).symm
      exact ⟨h4_lt, ρa.size 4, Nat.zero_le _, Nat.le_refl _, rfl,
        by change ρb.base 4 + BitVec.ofNat 64 (ρb.size 4) = _; rw [hsz4]⟩
  | 2 =>
    exact ⟨h0_lt, 0, Nat.zero_le _, Nat.zero_le _,
      by change ρa.base 0 = ρa.base 0 + BitVec.ofNat 64 0; simp,
      by change ρb.base 0 = ρb.base 0 + BitVec.ofNat 64 0; simp⟩
  | 3 =>
    exact ⟨h0_lt, s₁.pos_ptr.toNat - s₁.prob_ptr.toNat, Nat.zero_le _, hpos_hi, rfl, rfl⟩
  | 4 =>
    exact ⟨h0_lt, ρa.size 0, Nat.zero_le _, Nat.le_refl _, rfl,
      by change ρb.base 0 + BitVec.ofNat 64 (ρb.size 0) = _; rw [hsz0]⟩
  | 5 =>
    cases wh with
    | false => exact False.elim (hne (by cases mode <;> rfl))
    | true =>
      exact ⟨h1_lt, 0, Nat.zero_le _, Nat.zero_le _,
        by change ρa.base 1 = ρa.base 1 + BitVec.ofNat 64 0; simp,
        by change ρb.base 1 = ρb.base 1 + BitVec.ofNat 64 0; simp⟩
  | 6 =>
    cases wh with
    | false => exact False.elim (hne (by cases mode <;> rfl))
    | true => have h8 := h8h rfl; exact ⟨h1_lt, 8, Nat.zero_le _, h8, rfl, rfl⟩
  | 7 =>
    cases wh with
    | false => exact False.elim (hne (by cases mode <;> rfl))
    | true =>
      exact ⟨h1_lt, ρa.size 1, Nat.zero_le _, Nat.le_refl _, rfl,
        by change ρb.base 1 + BitVec.ofNat 64 (ρb.size 1) = _; rw [hsz1]⟩
  | 8 =>
    exact ⟨h3_lt, 0, Nat.zero_le _, Nat.zero_le _,
      by change ρa.base 3 = ρa.base 3 + BitVec.ofNat 64 0; simp,
      by change ρb.base 3 = ρb.base 3 + BitVec.ofNat 64 0; simp⟩
  | 9 => exact ⟨h3_lt, _, Nat.zero_le _, by omega, rfl, rfl⟩
  | 10 => exact ⟨h3_lt, _, Nat.zero_le _, by omega, rfl, rfl⟩
  | 11 => exact ⟨h3_lt, _, Nat.zero_le _, by omega, rfl, rfl⟩
  | 12 => exact ⟨h3_lt, _, Nat.zero_le _, by omega, rfl, rfl⟩
  | 13 => exact ⟨h3_lt, _, Nat.zero_le _, by omega, rfl, rfl⟩
  | 14 => exact ⟨h3_lt, _, Nat.zero_le _, by omega, rfl, rfl⟩
  | 15 => exact ⟨h3_lt, _, Nat.zero_le _, by omega, rfl, rfl⟩
  | 16 => exact ⟨h3_lt, _, Nat.zero_le _, by omega, rfl, rfl⟩
  | 17 => exact ⟨h3_lt, _, Nat.zero_le _, by omega, rfl, rfl⟩
  | 18 =>
    cases mode with
    | noKissat => exact ⟨h3_lt, dataSz, Nat.zero_le _, hdata_le3, rfl, rfl⟩
    | kissatOnly =>
      have h4_lt : 4 < (zsCecOuterCfg .kissatOnly wh).numRegions := by cases wh <;> decide
      exact ⟨h4_lt, 0, Nat.le_refl _, Nat.le_refl _, by simp, Nat.zero_le _,
        by change ρa.base 4 = ρa.base 4 + BitVec.ofNat 64 0; simp,
        by change ρb.base 4 = ρb.base 4 + BitVec.ofNat 64 0; simp⟩
    | withKitten =>
      have h4_lt : 4 < (zsCecOuterCfg .withKitten wh).numRegions := by cases wh <;> decide
      exact ⟨h4_lt, 0, Nat.le_refl _, Nat.le_refl _, by simp, Nat.zero_le _,
        by change ρa.base 4 = ρa.base 4 + BitVec.ofNat 64 0; simp,
        by change ρb.base 4 = ρb.base 4 + BitVec.ofNat 64 0; simp⟩
  | 19 =>
    cases mode with
    | noKissat | kissatOnly => exact False.elim (hne rfl)
    | withKitten =>
      have h4_lt : 4 < (zsCecOuterCfg .withKitten wh).numRegions := by cases wh <;> decide
      exact ⟨h4_lt, 2304, Nat.le_refl _, Nat.le_refl _, by simp, by omega, rfl, rfl⟩
  | _ + 20 => omega

private theorem zs_cecOuter_build_noKissat (wh : Bool)
    {ρa ρb : Placement} (hvp : ZSValidPair (zsCecOuterCfg .noKissat wh) ρa ρb)
    (hsz2a : ρa.size 2 = 240) (h8h : wh = true → 8 ≤ ρa.size 1)
    {s₁ : CecCtxState} {b₁ : CecBufs} {probBs hintsBs dataBs subBs : List UInt8}
    {dataSz : Nat} {ma mb : Mem 64}
    (hlay : CecLayoutInv s₁ b₁)
    (hpos_hi : s₁.pos_ptr.toNat - s₁.prob_ptr.toNat ≤ ρa.size 0)
    (hkok0 : s₁.kitten_ok = 0#32)
    (hdata_eq : dataSz = 8 * s₁.orig_len.toNat + 8 * s₁.new_cap.toNat + 4 * s₁.orig_len.toNat +
      b₁.subPad.length + 4 * s₁.ht_cap.toNat + 8 * s₁.n_out.toNat + 12 * s₁.new_cap.toNat +
      16 + s₁.dimacs_cap.toNat)
    (hdata_len : dataBs.length = dataSz) (hsub_len : subBs.length = ρa.size 3 - dataSz)
    (hdata_le_r3 : dataSz ≤ ρa.size 3) (hmode_bd : ρa.size 3 - dataSz < 3456)
    (hl0 : probBs.length = ρa.size 0) (hl1 : hintsBs.length = ρa.size 1)
    (hma : (bytes (ρa.base 0) probBs ⋆ bytes (ρa.base 1) hintsBs ⋆
        cecCtxMem (ρa.base 2) (zsCecOuterRelocState .noKissat wh s₁ ρa dataSz) ⋆
        bytes (ρa.base 3) (dataBs ++ subBs)) ma)
    (hmb : (bytes (ρb.base 0) probBs ⋆ bytes (ρb.base 1) hintsBs ⋆
        cecCtxMem (ρb.base 2) (zsCecOuterRelocState .noKissat wh s₁ ρb dataSz) ⋆
        bytes (ρb.base 3) (dataBs ++ subBs)) mb) :
    let dimOff := dataSz - s₁.dimacs_cap.toNat
    ZSCecOuterInv .noKissat wh dimOff s₁.dimacs_cap.toNat ρa ρb ma mb ∧
    ZSMemRel (zsCecOuterCfg .noKissat wh) ρa ρb ma mb := by
  let sa : CecCtxState := zsCecOuterRelocState .noKissat wh s₁ ρa dataSz
  let sb : CecCtxState := zsCecOuterRelocState .noKissat wh s₁ ρb dataSz
  let dimOff := dataSz - s₁.dimacs_cap.toNat
  have hlay' := hlay
  rcases hlay with ⟨_, hnew2, hht2, hdim8, hpad, _, _, _, _, _, _, _, _, _, _, _, _, _,
    hdim_lo, _, _, _, _, _, _, _, _, _, _, _⟩
  have hdim_lt32 : s₁.dimacs_cap.toNat < 2 ^ 32 := s₁.dimacs_cap.isLt
  have hdata8 : dataSz % 8 = 0 := by omega
  have h0_lt : 0 < (zsCecOuterCfg .noKissat wh).numRegions := by cases wh <;> decide
  have h1_lt : 1 < (zsCecOuterCfg .noKissat wh).numRegions := by cases wh <;> decide
  have h2_lt : 2 < (zsCecOuterCfg .noKissat wh).numRegions := by cases wh <;> decide
  have h3_lt : 3 < (zsCecOuterCfg .noKissat wh).numRegions := by cases wh <;> decide
  have hsz0 : ρb.size 0 = ρa.size 0 := (hvp.sameSize 0 h0_lt).symm
  have hsz1 : ρb.size 1 = ρa.size 1 := (hvp.sameSize 1 h1_lt).symm
  have hsz2b : ρb.size 2 = 240 := (hvp.sameSize 2 h2_lt).symm.trans hsz2a
  have hsz3 : ρb.size 3 = ρa.size 3 := (hvp.sameSize 3 h3_lt).symm
  have hlt2a : (toCecCtx sa).toBytes.length = 240 := toCecCtx_toBytes_len sa
  have hlt2b : (toCecCtx sb).toBytes.length = 240 := toCecCtx_toBytes_len sb
  have hca : (cecCtxMem (ρa.base 2) sa ⋆
      (bytes (ρa.base 0) probBs ⋆ bytes (ρa.base 1) hintsBs ⋆ bytes (ρa.base 3) (dataBs ++ subBs)))
      ma := by fperm hma
  have hcb : (cecCtxMem (ρb.base 2) sb ⋆
      (bytes (ρb.base 0) probBs ⋆ bytes (ρb.base 1) hintsBs ⋆ bytes (ρb.base 3) (dataBs ++ subBs)))
      mb := by fperm hmb
  have hld_dim_a : loadVal ma i64 (ρa.base 2 + 136#64) =
      some (ρa.base 3 + BitVec.ofNat 64 dimOff) := by
    have h := zs_cecCtx_load_u64 17 (by decide) hca
    change loadVal ma i64 (ρa.base 2 + 136#64) = some sa.dimacs_buf at h
    rw [h]; dsimp only [sa, zsCecOuterRelocState, dimOff]; congr 3; omega
  have hld_dim_b : loadVal mb i64 (ρb.base 2 + 136#64) =
      some (ρb.base 3 + BitVec.ofNat 64 dimOff) := by
    have h := zs_cecCtx_load_u64 17 (by decide) hcb
    change loadVal mb i64 (ρb.base 2 + 136#64) = some sb.dimacs_buf at h
    rw [h]; dsimp only [sb, zsCecOuterRelocState, dimOff]; congr 3; omega
  have hld_dcap_a : loadVal ma i32 (ρa.base 2 + 220#64) =
      some (BitVec.ofNat 32 s₁.dimacs_cap.toNat) := by
    have h := zs_cecCtx_load_u32 9 (by decide) hca
    change loadVal ma i32 (ρa.base 2 + 220#64) = some s₁.dimacs_cap at h
    simpa [BitVec.ofNat_toNat] using h
  have hld_dcap_b : loadVal mb i32 (ρb.base 2 + 220#64) =
      some (BitVec.ofNat 32 s₁.dimacs_cap.toNat) := by
    have h := zs_cecCtx_load_u32 9 (by decide) hcb
    change loadVal mb i32 (ρb.base 2 + 220#64) = some s₁.dimacs_cap at h
    simpa [BitVec.ofNat_toNat] using h
  have hfr_a := zs_cecOuter_fieldRangesOk .noKissat wh (ρ := ρa) (s := sa)
    (fun hw => by simp [sa, zsCecOuterRelocState, hw]) (fun _ => hkok0) hca
  have hfr_b := zs_cecOuter_fieldRangesOk .noKissat wh (ρ := ρb) (s := sb)
    (fun hw => by simp [sb, zsCecOuterRelocState, hw]) (fun _ => hkok0) hcb
  have hma_b : (bytes (ρa.base 0) probBs ⋆ bytes (ρa.base 1) hintsBs ⋆
      bytes (ρa.base 2) (toCecCtx sa).toBytes ⋆ bytes (ρa.base 3) (dataBs ++ subBs)) ma := by
    rwa [cecCtxMem_eq_bytes] at hma
  have hmb_b : (bytes (ρb.base 0) probBs ⋆ bytes (ρb.base 1) hintsBs ⋆
      bytes (ρb.base 2) (toCecCtx sb).toBytes ⋆ bytes (ρb.base 3) (dataBs ++ subBs)) mb := by
    rwa [cecCtxMem_eq_bytes] at hmb
  have hds_len : (dataBs ++ subBs).length = ρa.size 3 := by
    rw [List.length_append, hdata_len, hsub_len]; omega
  obtain ⟨hda, ga0, ga1, ga2, ga3⟩ := zs_cec_sep4_get?_iff
    (by have := hvp.valid₁.fits 0 h0_lt; omega) (by have := hvp.valid₁.fits 1 h1_lt; omega)
    (by have := hvp.valid₁.fits 2 h2_lt; omega) (by have := hvp.valid₁.fits 3 h3_lt; omega) hma_b
  obtain ⟨hdb, gb0, gb1, gb2, gb3⟩ := zs_cec_sep4_get?_iff
    (by have := hvp.valid₂.fits 0 h0_lt; omega) (by have := hvp.valid₂.fits 1 h1_lt; omega)
    (by have := hvp.valid₂.fits 2 h2_lt; omega) (by have := hvp.valid₂.fits 3 h3_lt; omega) hmb_b
  have hfull1 : ∀ p, zsInDom (zsCecOuterCfg .noKissat wh) ρa p → (ma.get? p).isSome = true := by
    rintro p ⟨r, hr, o, ho, rfl⟩
    match r with
    | 0 => rw [ga0 o (by omega)]; rfl
    | 1 => rw [ga1 o (by omega)]; rfl
    | 2 => rw [ga2 o (by omega)]; rfl
    | 3 => rw [ga3 o (by omega)]; rfl
    | _ + 4 => simp [zsCecOuterCfg, zsCecRunCfg, ZSCfg.numRegions] at hr; omega
  have hwe_a : loadVal ma i64 (ρa.base 2 + 8#64) =
      some (ρa.base 3 + BitVec.ofNat 64 (ρa.size 3)) := zs_cecCtx_load_u64 1 (by decide) hca
  have hwe_b : loadVal mb i64 (ρb.base 2 + 8#64) =
      some (ρb.base 3 + BitVec.ofNat 64 (ρa.size 3)) := by
    have h := zs_cecCtx_load_u64 1 (by decide) hcb
    change loadVal mb i64 (ρb.base 2 + 8#64) = some (ρb.base 3 + BitVec.ofNat 64 (ρb.size 3)) at h
    rwa [hsz3] at h
  have hsw_a : loadVal ma i64 (ρa.base 2 + 144#64) =
      some (ρa.base 3 + BitVec.ofNat 64 dataSz) := zs_cecCtx_load_u64 18 (by decide) hca
  have hsw_b : loadVal mb i64 (ρb.base 2 + 144#64) =
      some (ρb.base 3 + BitVec.ofNat 64 dataSz) := zs_cecCtx_load_u64 18 (by decide) hcb
  refine ⟨⟨hfull1, ⟨hdim_lo, hdim_lt32, by omega,
      hld_dim_a, hld_dim_b, hld_dcap_a, hld_dcap_b⟩,
    ⟨dataSz, hdata8, hdata_le_r3, hmode_bd, hwe_a, hwe_b, hsw_a, hsw_b⟩⟩,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro p hp
    rcases hda p hp with ⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩
    · exact ⟨0, h0_lt, i, by omega, rfl⟩
    · exact ⟨1, h1_lt, i, by omega, rfl⟩
    · exact ⟨2, h2_lt, i, by omega, rfl⟩
    · exact ⟨3, h3_lt, i, by omega, rfl⟩
  · intro p hp
    rcases hdb p hp with ⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩
    · exact ⟨0, h0_lt, i, by omega, rfl⟩
    · exact ⟨1, h1_lt, i, by omega, rfl⟩
    · exact ⟨2, h2_lt, i, by omega, rfl⟩
    · exact ⟨3, h3_lt, i, by omega, rfl⟩
  · intro r hr off hoff
    match r with
    | 0 => rw [ga0 off (by omega), gb0 off (by omega)]
    | 1 => rw [ga1 off (by omega), gb1 off (by omega)]
    | 2 => rw [ga2 off (by omega), gb2 off (by omega)]; simp only [Option.isSome_some]
    | 3 => rw [ga3 off (by omega), gb3 off (by omega)]
    | _ + 4 => simp [zsCecOuterCfg, zsCecRunCfg, ZSCfg.numRegions] at hr; omega
  · intro r hr off hoff hsc
    match r with
    | 0 => rw [ga0 off (by omega), gb0 off (by omega)]
    | 1 => rw [ga1 off (by omega), gb1 off (by omega)]
    | 2 =>
      rw [ga2 off (by omega), gb2 off (by omega)]
      have hsc' : (zsCecOuterCtxDesc .noKissat wh).isScalarByte off = true := by
        rwa [zs_cecOuter_isScal2 .noKissat wh off] at hsc
      exact congrArg some (zs_cecOuter_ctx_scalarBytes .noKissat wh (sa := sa) (sb := sb)
        rfl (fun _ => rfl) ⟨rfl, rfl, rfl⟩
        (fun hw => by
          simp only [sa, sb, zsCecOuterRelocState, hw, Bool.false_eq_true, ↓reduceIte, and_self])
        (by omega) hsc')
    | 3 => rw [ga3 off (by omega), gb3 off (by omega)]
    | _ + 4 => simp [zsCecOuterCfg, zsCecRunCfg, ZSCfg.numRegions] at hr; omega
  · intro r hr sd hsd q hq v₁ v₂ hl1 hl2
    match r with
    | 0 | 1 | 3 =>
      simp [zsCecOuterCfg, zsCecRunCfg, ZSCfg.struct?, ZSCfg.regionSpec, listGet?] at hsd
    | 2 =>
      rw [zs_cecOuter_struct2] at hsd; cases hsd
      have hq20 : q < 20 := by
        by_cases h : q < 20; · exact h
        · exfalso; apply hq
          by_cases h30 : q < 30
          · have hall : ∀ w, ((List.range 10).all fun k =>
                (zsCecOuterCtxDesc .noKissat w).slotKind (20 + k) == .scal) = true := by
              intro w; cases w <;> t_kernel_rfl
            have h1 := List.all_eq_true.mp (hall wh) (q - 20) (List.mem_range.mpr (by omega))
            rw [show 20 + (q - 20) = q by omega] at h1; exact beq_iff_eq.mp h1
          · unfold ZSStructDesc.slotKind zsCecOuterCtxDesc
            simp [show ¬ 8 * q + 8 ≤ 240 by omega]
      exact zs_cecOuter_ctx_ptrSlots .noKissat wh hvp h8h hlay' hpos_hi hdata_eq hdata_le_r3
        trivial hca hcb hq20 hq hl1 hl2
    | _ + 4 => simp [zsCecOuterCfg, zsCecRunCfg, ZSCfg.numRegions] at hr; omega
  · intro r hr sd hsd
    match r with
    | 0 | 1 | 3 =>
      simp [zsCecOuterCfg, zsCecRunCfg, ZSCfg.struct?, ZSCfg.regionSpec, listGet?] at hsd
    | 2 => rw [zs_cecOuter_struct2] at hsd; cases hsd; exact hfr_a
    | _ + 4 => simp [zsCecOuterCfg, zsCecRunCfg, ZSCfg.numRegions] at hr; omega
  · intro r hr sd hsd
    match r with
    | 0 | 1 | 3 =>
      simp [zsCecOuterCfg, zsCecRunCfg, ZSCfg.struct?, ZSCfg.regionSpec, listGet?] at hsd
    | 2 => rw [zs_cecOuter_struct2] at hsd; cases hsd; exact hfr_b
    | _ + 4 => simp [zsCecOuterCfg, zsCecRunCfg, ZSCfg.numRegions] at hr; omega

private theorem zs_cecOuter_build_kissatOnly (wh : Bool)
    {ρa ρb : Placement} (hvp : ZSValidPair (zsCecOuterCfg .kissatOnly wh) ρa ρb)
    (hsz2a : ρa.size 2 = 240) (h8h : wh = true → 8 ≤ ρa.size 1)
    {s₁ : CecCtxState} {b₁ : CecBufs} {probBs hintsBs dataBs subBs : List UInt8}
    {dataSz : Nat} {ma mb : Mem 64}
    (hlay : CecLayoutInv s₁ b₁)
    (hpos_hi : s₁.pos_ptr.toNat - s₁.prob_ptr.toNat ≤ ρa.size 0)
    (hkok0 : s₁.kitten_ok = 0#32)
    (hdata_eq : dataSz = 8 * s₁.orig_len.toNat + 8 * s₁.new_cap.toNat + 4 * s₁.orig_len.toNat +
      b₁.subPad.length + 4 * s₁.ht_cap.toNat + 8 * s₁.n_out.toNat + 12 * s₁.new_cap.toNat +
      16 + s₁.dimacs_cap.toNat)
    (hdata_len : dataBs.length = dataSz) (hsub_len : subBs.length = ρa.size 4)
    (hdata_eq_r3 : dataSz = ρa.size 3)
    (hmode_bd : 3456 ≤ ρa.size 4 ∧ ρa.size 4 < 524288)
    (hl0 : probBs.length = ρa.size 0) (hl1 : hintsBs.length = ρa.size 1)
    (hma : (bytes (ρa.base 0) probBs ⋆ bytes (ρa.base 1) hintsBs ⋆
        cecCtxMem (ρa.base 2) (zsCecOuterRelocState .kissatOnly wh s₁ ρa dataSz) ⋆
        bytes (ρa.base 3) dataBs ⋆ bytes (ρa.base 4) subBs) ma)
    (hmb : (bytes (ρb.base 0) probBs ⋆ bytes (ρb.base 1) hintsBs ⋆
        cecCtxMem (ρb.base 2) (zsCecOuterRelocState .kissatOnly wh s₁ ρb dataSz) ⋆
        bytes (ρb.base 3) dataBs ⋆ bytes (ρb.base 4) subBs) mb) :
    let dimOff := dataSz - s₁.dimacs_cap.toNat
    ZSCecOuterInv .kissatOnly wh dimOff s₁.dimacs_cap.toNat ρa ρb ma mb ∧
    ZSMemRel (zsCecOuterCfg .kissatOnly wh) ρa ρb ma mb := by
  let sa : CecCtxState := zsCecOuterRelocState .kissatOnly wh s₁ ρa dataSz
  let sb : CecCtxState := zsCecOuterRelocState .kissatOnly wh s₁ ρb dataSz
  let dimOff := dataSz - s₁.dimacs_cap.toNat
  have hlay' := hlay
  rcases hlay with ⟨_, _, _, _, hpad, _, _, _, _, _, _, _, _, _, _, _, _, _, hdim_lo, _,
    _, _, _, _, _, _, _, _, _, _⟩
  have hdim_lt32 : s₁.dimacs_cap.toNat < 2 ^ 32 := s₁.dimacs_cap.isLt
  have h0_lt : 0 < (zsCecOuterCfg .kissatOnly wh).numRegions := by cases wh <;> decide
  have h1_lt : 1 < (zsCecOuterCfg .kissatOnly wh).numRegions := by cases wh <;> decide
  have h2_lt : 2 < (zsCecOuterCfg .kissatOnly wh).numRegions := by cases wh <;> decide
  have h3_lt : 3 < (zsCecOuterCfg .kissatOnly wh).numRegions := by cases wh <;> decide
  have h4_lt : 4 < (zsCecOuterCfg .kissatOnly wh).numRegions := by cases wh <;> decide
  have hsz0 : ρb.size 0 = ρa.size 0 := (hvp.sameSize 0 h0_lt).symm
  have hsz1 : ρb.size 1 = ρa.size 1 := (hvp.sameSize 1 h1_lt).symm
  have hsz2b : ρb.size 2 = 240 := (hvp.sameSize 2 h2_lt).symm.trans hsz2a
  have hsz3 : ρb.size 3 = ρa.size 3 := (hvp.sameSize 3 h3_lt).symm
  have hsz4 : ρb.size 4 = ρa.size 4 := (hvp.sameSize 4 h4_lt).symm
  have hlt2a : (toCecCtx sa).toBytes.length = 240 := toCecCtx_toBytes_len sa
  have hlt2b : (toCecCtx sb).toBytes.length = 240 := toCecCtx_toBytes_len sb
  have hca : (cecCtxMem (ρa.base 2) sa ⋆
      (bytes (ρa.base 0) probBs ⋆ bytes (ρa.base 1) hintsBs ⋆ bytes (ρa.base 3) dataBs ⋆
        bytes (ρa.base 4) subBs)) ma := by fperm hma
  have hcb : (cecCtxMem (ρb.base 2) sb ⋆
      (bytes (ρb.base 0) probBs ⋆ bytes (ρb.base 1) hintsBs ⋆ bytes (ρb.base 3) dataBs ⋆
        bytes (ρb.base 4) subBs)) mb := by fperm hmb
  have hld_dim_a : loadVal ma i64 (ρa.base 2 + 136#64) =
      some (ρa.base 3 + BitVec.ofNat 64 dimOff) := by
    have h := zs_cecCtx_load_u64 17 (by decide) hca
    change loadVal ma i64 (ρa.base 2 + 136#64) = some sa.dimacs_buf at h
    rw [h]; dsimp only [sa, zsCecOuterRelocState, dimOff]; congr 3; omega
  have hld_dim_b : loadVal mb i64 (ρb.base 2 + 136#64) =
      some (ρb.base 3 + BitVec.ofNat 64 dimOff) := by
    have h := zs_cecCtx_load_u64 17 (by decide) hcb
    change loadVal mb i64 (ρb.base 2 + 136#64) = some sb.dimacs_buf at h
    rw [h]; dsimp only [sb, zsCecOuterRelocState, dimOff]; congr 3; omega
  have hld_dcap_a : loadVal ma i32 (ρa.base 2 + 220#64) =
      some (BitVec.ofNat 32 s₁.dimacs_cap.toNat) := by
    have h := zs_cecCtx_load_u32 9 (by decide) hca
    change loadVal ma i32 (ρa.base 2 + 220#64) = some s₁.dimacs_cap at h
    simpa [BitVec.ofNat_toNat] using h
  have hld_dcap_b : loadVal mb i32 (ρb.base 2 + 220#64) =
      some (BitVec.ofNat 32 s₁.dimacs_cap.toNat) := by
    have h := zs_cecCtx_load_u32 9 (by decide) hcb
    change loadVal mb i32 (ρb.base 2 + 220#64) = some s₁.dimacs_cap at h
    simpa [BitVec.ofNat_toNat] using h
  have hfr_a := zs_cecOuter_fieldRangesOk .kissatOnly wh (ρ := ρa) (s := sa)
    (fun hw => by simp [sa, zsCecOuterRelocState, hw]) (fun _ => hkok0) hca
  have hfr_b := zs_cecOuter_fieldRangesOk .kissatOnly wh (ρ := ρb) (s := sb)
    (fun hw => by simp [sb, zsCecOuterRelocState, hw]) (fun _ => hkok0) hcb
  have hma_b : (bytes (ρa.base 0) probBs ⋆ bytes (ρa.base 1) hintsBs ⋆
      bytes (ρa.base 2) (toCecCtx sa).toBytes ⋆ bytes (ρa.base 3) dataBs ⋆
      bytes (ρa.base 4) subBs) ma := by rwa [cecCtxMem_eq_bytes] at hma
  have hmb_b : (bytes (ρb.base 0) probBs ⋆ bytes (ρb.base 1) hintsBs ⋆
      bytes (ρb.base 2) (toCecCtx sb).toBytes ⋆ bytes (ρb.base 3) dataBs ⋆
      bytes (ρb.base 4) subBs) mb := by rwa [cecCtxMem_eq_bytes] at hmb
  obtain ⟨hda, ga0, ga1, ga2, ga3, ga4⟩ := zs_cec_sep5_get?_iff
    (by have := hvp.valid₁.fits 0 h0_lt; omega) (by have := hvp.valid₁.fits 1 h1_lt; omega)
    (by have := hvp.valid₁.fits 2 h2_lt; omega) (by have := hvp.valid₁.fits 3 h3_lt; omega)
    (by have := hvp.valid₁.fits 4 h4_lt; omega) hma_b
  obtain ⟨hdb, gb0, gb1, gb2, gb3, gb4⟩ := zs_cec_sep5_get?_iff
    (by have := hvp.valid₂.fits 0 h0_lt; omega) (by have := hvp.valid₂.fits 1 h1_lt; omega)
    (by have := hvp.valid₂.fits 2 h2_lt; omega) (by have := hvp.valid₂.fits 3 h3_lt; omega)
    (by have := hvp.valid₂.fits 4 h4_lt; omega) hmb_b
  have hfull1 : ∀ p, zsInDom (zsCecOuterCfg .kissatOnly wh) ρa p → (ma.get? p).isSome = true := by
    rintro p ⟨r, hr, o, ho, rfl⟩
    match r with
    | 0 => rw [ga0 o (by omega)]; rfl
    | 1 => rw [ga1 o (by omega)]; rfl
    | 2 => rw [ga2 o (by omega)]; rfl
    | 3 => rw [ga3 o (by omega)]; rfl
    | 4 => rw [ga4 o (by omega)]; rfl
    | _ + 5 => simp [zsCecOuterCfg, ZSCfg.numRegions] at hr; omega
  have hwe_a : loadVal ma i64 (ρa.base 2 + 8#64) =
      some (ρa.base 4 + BitVec.ofNat 64 (ρa.size 4)) := zs_cecCtx_load_u64 1 (by decide) hca
  have hwe_b : loadVal mb i64 (ρb.base 2 + 8#64) =
      some (ρb.base 4 + BitVec.ofNat 64 (ρa.size 4)) := by
    have h := zs_cecCtx_load_u64 1 (by decide) hcb
    change loadVal mb i64 (ρb.base 2 + 8#64) = some (ρb.base 4 + BitVec.ofNat 64 (ρb.size 4)) at h
    rwa [hsz4] at h
  have hsw_a : loadVal ma i64 (ρa.base 2 + 144#64) = some (ρa.base 4) :=
    zs_cecCtx_load_u64 18 (by decide) hca
  have hsw_b : loadVal mb i64 (ρb.base 2 + 144#64) = some (ρb.base 4) :=
    zs_cecCtx_load_u64 18 (by decide) hcb
  refine ⟨⟨hfull1, ⟨hdim_lo, hdim_lt32, by omega,
      hld_dim_a, hld_dim_b, hld_dcap_a, hld_dcap_b⟩,
    ⟨hmode_bd.1, hmode_bd.2, hwe_a, hwe_b, hsw_a, hsw_b⟩⟩,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro p hp
    rcases hda p hp with ⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩
    · exact ⟨0, h0_lt, i, by omega, rfl⟩
    · exact ⟨1, h1_lt, i, by omega, rfl⟩
    · exact ⟨2, h2_lt, i, by omega, rfl⟩
    · exact ⟨3, h3_lt, i, by omega, rfl⟩
    · exact ⟨4, h4_lt, i, by omega, rfl⟩
  · intro p hp
    rcases hdb p hp with ⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩
    · exact ⟨0, h0_lt, i, by omega, rfl⟩
    · exact ⟨1, h1_lt, i, by omega, rfl⟩
    · exact ⟨2, h2_lt, i, by omega, rfl⟩
    · exact ⟨3, h3_lt, i, by omega, rfl⟩
    · exact ⟨4, h4_lt, i, by omega, rfl⟩
  · intro r hr off hoff
    match r with
    | 0 => rw [ga0 off (by omega), gb0 off (by omega)]
    | 1 => rw [ga1 off (by omega), gb1 off (by omega)]
    | 2 => rw [ga2 off (by omega), gb2 off (by omega)]; simp only [Option.isSome_some]
    | 3 => rw [ga3 off (by omega), gb3 off (by omega)]
    | 4 => rw [ga4 off (by omega), gb4 off (by omega)]
    | _ + 5 => simp [zsCecOuterCfg, ZSCfg.numRegions] at hr; omega
  · intro r hr off hoff hsc
    match r with
    | 0 => rw [ga0 off (by omega), gb0 off (by omega)]
    | 1 => rw [ga1 off (by omega), gb1 off (by omega)]
    | 2 =>
      rw [ga2 off (by omega), gb2 off (by omega)]
      have hsc' : (zsCecOuterCtxDesc .kissatOnly wh).isScalarByte off = true := by
        rwa [zs_cecOuter_isScal2 .kissatOnly wh off] at hsc
      exact congrArg some (zs_cecOuter_ctx_scalarBytes .kissatOnly wh (sa := sa) (sb := sb)
        rfl (fun _ => rfl) ⟨rfl, rfl, rfl⟩
        (fun hw => by
          simp only [sa, sb, zsCecOuterRelocState, hw, Bool.false_eq_true, ↓reduceIte, and_self])
        (by omega) hsc')
    | 3 => rw [ga3 off (by omega), gb3 off (by omega)]
    | 4 => rw [ga4 off (by omega), gb4 off (by omega)]
    | _ + 5 => simp [zsCecOuterCfg, ZSCfg.numRegions] at hr; omega
  · intro r hr sd hsd q hq v₁ v₂ hl1 hl2
    match r with
    | 0 | 1 | 3 => simp [zsCecOuterCfg, ZSCfg.struct?, ZSCfg.regionSpec, listGet?] at hsd
    | 2 =>
      rw [zs_cecOuter_struct2] at hsd; cases hsd
      have hq20 : q < 20 := by
        by_cases h : q < 20; · exact h
        · exfalso; apply hq
          by_cases h30 : q < 30
          · have hall : ∀ w, ((List.range 10).all fun k =>
                (zsCecOuterCtxDesc .kissatOnly w).slotKind (20 + k) == .scal) = true := by
              intro w; cases w <;> t_kernel_rfl
            have h1 := List.all_eq_true.mp (hall wh) (q - 20) (List.mem_range.mpr (by omega))
            rw [show 20 + (q - 20) = q by omega] at h1; exact beq_iff_eq.mp h1
          · unfold ZSStructDesc.slotKind zsCecOuterCtxDesc
            simp [show ¬ 8 * q + 8 ≤ 240 by omega]
      exact zs_cecOuter_ctx_ptrSlots .kissatOnly wh hvp h8h hlay' hpos_hi hdata_eq (by omega)
        trivial hca hcb hq20 hq hl1 hl2
    | 4 =>
      simp only [zsCecOuterCfg, ZSCfg.struct?, ZSCfg.regionSpec, listGet?, Option.getD_some,
        Option.some.injEq] at hsd
      subst hsd
      have hq432 : q < 432 := by
        by_cases h : q < 432; · exact h
        · exfalso; apply hq
          change (if 8 * q + 8 ≤ 3456 then _ else ZSCellKind.scal) = ZSCellKind.scal
          simp only [show ¬ 8 * q + 8 ≤ 3456 by omega, ↓reduceIte]
      have hv_eq : v₁ = v₂ := zs_cec_loadVal_u64_eq
        (fun j hj => by rw [ga4 (8 * q + j) (by omega), gb4 (8 * q + j) (by omega)]) hl1 hl2
      subst hv_eq
      have hsk_opt : (zsCecOuterR4Desc true).slotKind q = .optPtrOff 3 ∨
          (zsCecOuterR4Desc true).slotKind q = .optPtrOff 4 := by
        have hall : ((List.range 432).all fun k =>
            match (zsCecOuterR4Desc true).slotKind k with
            | .scal | .optPtrOff 3 | .optPtrOff 4 => true | _ => false) = true := by t_kernel_rfl
        have h1 := List.all_eq_true.mp hall q (List.mem_range.mpr hq432)
        cases hk : (zsCecOuterR4Desc true).slotKind q with
        | scal => exact False.elim (hq hk)
        | optPtrOff r' =>
          rw [hk] at h1
          match r' with
          | 3 => exact Or.inl rfl
          | 4 => exact Or.inr rfl
          | 0 | 1 | 2 | _ + 5 => cases h1
        | _ => rw [hk] at h1; cases h1
      rcases hsk_opt with hsk | hsk <;> rw [hsk]
      · exact ⟨h3_lt, Or.inl rfl⟩
      · exact ⟨h4_lt, Or.inl rfl⟩
    | _ + 5 => simp [zsCecOuterCfg, ZSCfg.numRegions] at hr; omega
  · intro r hr sd hsd
    match r with
    | 0 | 1 | 3 => simp [zsCecOuterCfg, ZSCfg.struct?, ZSCfg.regionSpec, listGet?] at hsd
    | 2 =>
      simp only [zsCecOuterCfg, ZSCfg.struct?, ZSCfg.regionSpec, listGet?, Option.getD_some,
        Option.some.injEq] at hsd
      subst hsd; exact hfr_a
    | 4 =>
      simp only [zsCecOuterCfg, ZSCfg.struct?, ZSCfg.regionSpec, listGet?, Option.getD_some,
        Option.some.injEq] at hsd
      subst hsd; intro _ h; cases h
    | _ + 5 => simp [zsCecOuterCfg, ZSCfg.numRegions] at hr; omega
  · intro r hr sd hsd
    match r with
    | 0 | 1 | 3 => simp [zsCecOuterCfg, ZSCfg.struct?, ZSCfg.regionSpec, listGet?] at hsd
    | 2 =>
      simp only [zsCecOuterCfg, ZSCfg.struct?, ZSCfg.regionSpec, listGet?, Option.getD_some,
        Option.some.injEq] at hsd
      subst hsd; exact hfr_b
    | 4 =>
      simp only [zsCecOuterCfg, ZSCfg.struct?, ZSCfg.regionSpec, listGet?, Option.getD_some,
        Option.some.injEq] at hsd
      subst hsd; intro _ h; cases h
    | _ + 5 => simp [zsCecOuterCfg, ZSCfg.numRegions] at hr; omega

private theorem zs_cecOuter_build_withKitten (wh : Bool)
    {ρa ρb : Placement} (hvp : ZSValidPair (zsCecOuterCfg .withKitten wh) ρa ρb)
    (hsz2a : ρa.size 2 = 240) (h8h : wh = true → 8 ≤ ρa.size 1)
    {s₁ : CecCtxState} {b₁ : CecBufs} {probBs hintsBs dataBs subBs : List UInt8}
    {dataSz : Nat} {ma mb : Mem 64}
    (hlay : CecLayoutInv s₁ b₁)
    (hpos_hi : s₁.pos_ptr.toNat - s₁.prob_ptr.toNat ≤ ρa.size 0)
    (hkok0 : s₁.kitten_ok = 0#32)
    (hdata_eq : dataSz = 8 * s₁.orig_len.toNat + 8 * s₁.new_cap.toNat + 4 * s₁.orig_len.toNat +
      b₁.subPad.length + 4 * s₁.ht_cap.toNat + 8 * s₁.n_out.toNat + 12 * s₁.new_cap.toNat +
      16 + s₁.dimacs_cap.toNat)
    (hdata_len : dataBs.length = dataSz) (hsub_len : subBs.length = ρa.size 4)
    (hdata_eq_r3 : dataSz = ρa.size 3) (hmode_bd : 524288 ≤ ρa.size 4)
    (hl0 : probBs.length = ρa.size 0) (hl1 : hintsBs.length = ρa.size 1)
    (hma : (bytes (ρa.base 0) probBs ⋆ bytes (ρa.base 1) hintsBs ⋆
        cecCtxMem (ρa.base 2) { zsCecOuterRelocState .withKitten wh s₁ ρa dataSz with
          kissat_hdr := ρa.base 4 + 2304#64 } ⋆ bytes (ρa.base 3) dataBs ⋆
        bytes (ρa.base 4) subBs) ma)
    (hmb : (bytes (ρb.base 0) probBs ⋆ bytes (ρb.base 1) hintsBs ⋆
        cecCtxMem (ρb.base 2) { zsCecOuterRelocState .withKitten wh s₁ ρb dataSz with
          kissat_hdr := ρb.base 4 + 2304#64 } ⋆ bytes (ρb.base 3) dataBs ⋆
        bytes (ρb.base 4) subBs) mb) :
    let dimOff := dataSz - s₁.dimacs_cap.toNat
    ZSCecOuterInv .withKitten wh dimOff s₁.dimacs_cap.toNat ρa ρb ma mb ∧
    ZSCecPreKittenRel wh (zsCecTo6 ρa) (zsCecTo6 ρb) ma mb := by
  let sa : CecCtxState :=
    { zsCecOuterRelocState .withKitten wh s₁ ρa dataSz with kissat_hdr := ρa.base 4 + 2304#64 }
  let sb : CecCtxState :=
    { zsCecOuterRelocState .withKitten wh s₁ ρb dataSz with kissat_hdr := ρb.base 4 + 2304#64 }
  let dimOff := dataSz - s₁.dimacs_cap.toNat
  rcases hlay with ⟨_, _, _, _, hpad, _, _, _, _, _, _, _, _, _, _, _, _, _, hdim_lo, _,
    _, _, _, _, _, _, _, _, _, _⟩
  have hdim_lt32 : s₁.dimacs_cap.toNat < 2 ^ 32 := s₁.dimacs_cap.isLt
  have h0_lt : 0 < (zsCecOuterCfg .withKitten wh).numRegions := by cases wh <;> decide
  have h1_lt : 1 < (zsCecOuterCfg .withKitten wh).numRegions := by cases wh <;> decide
  have h2_lt : 2 < (zsCecOuterCfg .withKitten wh).numRegions := by cases wh <;> decide
  have h3_lt : 3 < (zsCecOuterCfg .withKitten wh).numRegions := by cases wh <;> decide
  have h4_lt : 4 < (zsCecOuterCfg .withKitten wh).numRegions := by cases wh <;> decide
  have hr0_lt : 0 < (zsCecRunCfg .withKitten wh).numRegions := by cases wh <;> decide
  have hr1_lt : 1 < (zsCecRunCfg .withKitten wh).numRegions := by cases wh <;> decide
  have hr2_lt : 2 < (zsCecRunCfg .withKitten wh).numRegions := by cases wh <;> decide
  have hr3_lt : 3 < (zsCecRunCfg .withKitten wh).numRegions := by cases wh <;> decide
  have hr4_lt : 4 < (zsCecRunCfg .withKitten wh).numRegions := by cases wh <;> decide
  have hr5_lt : 5 < (zsCecRunCfg .withKitten wh).numRegions := by cases wh <;> decide
  have hsz6_0a : (zsCecTo6 ρa).size 0 = ρa.size 0 := rfl
  have hsz6_1a : (zsCecTo6 ρa).size 1 = ρa.size 1 := rfl
  have hsz6_2a : (zsCecTo6 ρa).size 2 = ρa.size 2 := rfl
  have hsz6_3a : (zsCecTo6 ρa).size 3 = ρa.size 3 := rfl
  have hsz6_0b : (zsCecTo6 ρb).size 0 = ρb.size 0 := rfl
  have hsz6_1b : (zsCecTo6 ρb).size 1 = ρb.size 1 := rfl
  have hsz6_2b : (zsCecTo6 ρb).size 2 = ρb.size 2 := rfl
  have hsz6_3b : (zsCecTo6 ρb).size 3 = ρb.size 3 := rfl
  have hsz0 : ρb.size 0 = ρa.size 0 := (hvp.sameSize 0 h0_lt).symm
  have hsz1 : ρb.size 1 = ρa.size 1 := (hvp.sameSize 1 h1_lt).symm
  have hsz2b : ρb.size 2 = 240 := (hvp.sameSize 2 h2_lt).symm.trans hsz2a
  have hsz3 : ρb.size 3 = ρa.size 3 := (hvp.sameSize 3 h3_lt).symm
  have hsz4 : ρb.size 4 = ρa.size 4 := (hvp.sameSize 4 h4_lt).symm
  have hlt2a : (toCecCtx sa).toBytes.length = 240 := toCecCtx_toBytes_len sa
  have hlt2b : (toCecCtx sb).toBytes.length = 240 := toCecCtx_toBytes_len sb
  have hca : (cecCtxMem (ρa.base 2) sa ⋆
      (bytes (ρa.base 0) probBs ⋆ bytes (ρa.base 1) hintsBs ⋆ bytes (ρa.base 3) dataBs ⋆
        bytes (ρa.base 4) subBs)) ma := by fperm hma
  have hcb : (cecCtxMem (ρb.base 2) sb ⋆
      (bytes (ρb.base 0) probBs ⋆ bytes (ρb.base 1) hintsBs ⋆ bytes (ρb.base 3) dataBs ⋆
        bytes (ρb.base 4) subBs)) mb := by fperm hmb
  have hld_dim_a : loadVal ma i64 (ρa.base 2 + 136#64) =
      some (ρa.base 3 + BitVec.ofNat 64 dimOff) := by
    have h := zs_cecCtx_load_u64 17 (by decide) hca
    change loadVal ma i64 (ρa.base 2 + 136#64) = some sa.dimacs_buf at h
    rw [h]; dsimp only [sa, zsCecOuterRelocState, dimOff]; congr 3; omega
  have hld_dim_b : loadVal mb i64 (ρb.base 2 + 136#64) =
      some (ρb.base 3 + BitVec.ofNat 64 dimOff) := by
    have h := zs_cecCtx_load_u64 17 (by decide) hcb
    change loadVal mb i64 (ρb.base 2 + 136#64) = some sb.dimacs_buf at h
    rw [h]; dsimp only [sb, zsCecOuterRelocState, dimOff]; congr 3; omega
  have hld_dcap_a : loadVal ma i32 (ρa.base 2 + 220#64) =
      some (BitVec.ofNat 32 s₁.dimacs_cap.toNat) := by
    have h := zs_cecCtx_load_u32 9 (by decide) hca
    change loadVal ma i32 (ρa.base 2 + 220#64) = some s₁.dimacs_cap at h
    simpa [BitVec.ofNat_toNat] using h
  have hld_dcap_b : loadVal mb i32 (ρb.base 2 + 220#64) =
      some (BitVec.ofNat 32 s₁.dimacs_cap.toNat) := by
    have h := zs_cecCtx_load_u32 9 (by decide) hcb
    change loadVal mb i32 (ρb.base 2 + 220#64) = some s₁.dimacs_cap at h
    simpa [BitVec.ofNat_toNat] using h
  have hfr_a := zs_cecOuter_fieldRangesOk .withKitten wh (ρ := ρa) (s := sa)
    (fun hw => by simp [sa, zsCecOuterRelocState, hw]) (fun _ => hkok0) hca
  have hfr_b := zs_cecOuter_fieldRangesOk .withKitten wh (ρ := ρb) (s := sb)
    (fun hw => by simp [sb, zsCecOuterRelocState, hw]) (fun _ => hkok0) hcb
  have hma_b : (bytes (ρa.base 0) probBs ⋆ bytes (ρa.base 1) hintsBs ⋆
      bytes (ρa.base 2) (toCecCtx sa).toBytes ⋆ bytes (ρa.base 3) dataBs ⋆
      bytes (ρa.base 4) subBs) ma := by rwa [cecCtxMem_eq_bytes] at hma
  have hmb_b : (bytes (ρb.base 0) probBs ⋆ bytes (ρb.base 1) hintsBs ⋆
      bytes (ρb.base 2) (toCecCtx sb).toBytes ⋆ bytes (ρb.base 3) dataBs ⋆
      bytes (ρb.base 4) subBs) mb := by rwa [cecCtxMem_eq_bytes] at hmb
  obtain ⟨hda, ga0, ga1, ga2, ga3, ga4⟩ := zs_cec_sep5_get?_iff
    (by have := hvp.valid₁.fits 0 h0_lt; omega) (by have := hvp.valid₁.fits 1 h1_lt; omega)
    (by have := hvp.valid₁.fits 2 h2_lt; omega) (by have := hvp.valid₁.fits 3 h3_lt; omega)
    (by have := hvp.valid₁.fits 4 h4_lt; omega) hma_b
  obtain ⟨hdb, gb0, gb1, gb2, gb3, gb4⟩ := zs_cec_sep5_get?_iff
    (by have := hvp.valid₂.fits 0 h0_lt; omega) (by have := hvp.valid₂.fits 1 h1_lt; omega)
    (by have := hvp.valid₂.fits 2 h2_lt; omega) (by have := hvp.valid₂.fits 3 h3_lt; omega)
    (by have := hvp.valid₂.fits 4 h4_lt; omega) hmb_b
  have hfull1 : ∀ p, zsInDom (zsCecOuterCfg .withKitten wh) ρa p → (ma.get? p).isSome = true := by
    rintro p ⟨r, hr, o, ho, rfl⟩
    match r with
    | 0 => rw [ga0 o (by omega)]; rfl
    | 1 => rw [ga1 o (by omega)]; rfl
    | 2 => rw [ga2 o (by omega)]; rfl
    | 3 => rw [ga3 o (by omega)]; rfl
    | 4 => rw [ga4 o (by omega)]; rfl
    | _ + 5 => simp [zsCecOuterCfg, ZSCfg.numRegions] at hr; omega
  have hwe_a : loadVal ma i64 (ρa.base 2 + 8#64) =
      some (ρa.base 4 + BitVec.ofNat 64 (ρa.size 4)) := zs_cecCtx_load_u64 1 (by decide) hca
  have hwe_b : loadVal mb i64 (ρb.base 2 + 8#64) =
      some (ρb.base 4 + BitVec.ofNat 64 (ρa.size 4)) := by
    have h := zs_cecCtx_load_u64 1 (by decide) hcb
    change loadVal mb i64 (ρb.base 2 + 8#64) = some (ρb.base 4 + BitVec.ofNat 64 (ρb.size 4)) at h
    rwa [hsz4] at h
  have hsw_a : loadVal ma i64 (ρa.base 2 + 144#64) = some (ρa.base 4) :=
    zs_cecCtx_load_u64 18 (by decide) hca
  have hsw_b : loadVal mb i64 (ρb.base 2 + 144#64) = some (ρb.base 4) :=
    zs_cecCtx_load_u64 18 (by decide) hcb
  have hge3456_a : 3456 < (ρa.base 4 + 3456#64).toNat := by
    have hf4 := hvp.valid₁.fits 4 h4_lt
    have hnn4 := hvp.valid₁.nonnull 4 h4_lt
    have hpos4 : 0 < (ρa.base 4).toNat :=
      Nat.pos_of_ne_zero fun hz => hnn4 (BitVec.eq_of_toNat_eq hz)
    rw [BitVec.toNat_add, show (3456#64 : BitVec 64).toNat = 3456 from rfl,
      Nat.mod_eq_of_lt (by omega)]; omega
  have hge3456_b : 3456 < (ρb.base 4 + 3456#64).toNat := by
    have hf4 := hvp.valid₂.fits 4 h4_lt
    have hnn4 := hvp.valid₂.nonnull 4 h4_lt
    have hpos4 : 0 < (ρb.base 4).toNat :=
      Nat.pos_of_ne_zero fun hz => hnn4 (BitVec.eq_of_toNat_eq hz)
    rw [BitVec.toNat_add, show (3456#64 : BitVec 64).toNat = 3456 from rfl,
      Nat.mod_eq_of_lt (by omega)]; omega
  refine ⟨⟨hfull1, ⟨hdim_lo, hdim_lt32, by omega,
      hld_dim_a, hld_dim_b, hld_dcap_a, hld_dcap_b⟩,
    ⟨hmode_bd, hwe_a, hwe_b, hsw_a, hsw_b⟩⟩,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro p hp
    rcases hda p hp with ⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩
    · exact ⟨0, hr0_lt, i, by omega, rfl⟩
    · exact ⟨1, hr1_lt, i, by omega, rfl⟩
    · exact ⟨2, hr2_lt, i, by omega, rfl⟩
    · exact ⟨3, hr3_lt, i, by omega, rfl⟩
    · by_cases hi4 : i < 3456
      · exact ⟨4, hr4_lt, i, by change i < 3456; exact hi4, rfl⟩
      · exact ⟨5, hr5_lt, i - 3456, by change i - 3456 < ρa.size 4 - 3456; omega,
          by change ρa.base 4 + BitVec.ofNat 64 i =
              (ρa.base 4 + 3456#64) + BitVec.ofNat 64 (i - 3456)
             rw [show (3456#64 : BitVec 64) = BitVec.ofNat 64 3456 from rfl, ptr_add_ofNat_assoc,
               show 3456 + (i - 3456) = i by omega]⟩
  · intro p hp
    rcases hdb p hp with ⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩
    · exact ⟨0, hr0_lt, i, by omega, rfl⟩
    · exact ⟨1, hr1_lt, i, by omega, rfl⟩
    · exact ⟨2, hr2_lt, i, by omega, rfl⟩
    · exact ⟨3, hr3_lt, i, by omega, rfl⟩
    · by_cases hi4 : i < 3456
      · exact ⟨4, hr4_lt, i, by change i < 3456; exact hi4, rfl⟩
      · exact ⟨5, hr5_lt, i - 3456, by change i - 3456 < ρb.size 4 - 3456; omega,
          by change ρb.base 4 + BitVec.ofNat 64 i =
              (ρb.base 4 + 3456#64) + BitVec.ofNat 64 (i - 3456)
             rw [show (3456#64 : BitVec 64) = BitVec.ofNat 64 3456 from rfl, ptr_add_ofNat_assoc,
               show 3456 + (i - 3456) = i by omega]⟩
  · intro r hr off hoff
    match r, hr with
    | 0, _ =>
      simp only [zsCecTo6, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte] at hoff ⊢
      rw [ga0 off (by omega), gb0 off (by omega)]
    | 1, _ =>
      simp only [zsCecTo6, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte] at hoff ⊢
      rw [ga1 off (by omega), gb1 off (by omega)]
    | 2, _ =>
      simp only [zsCecTo6, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte] at hoff ⊢
      rw [ga2 off (by omega), gb2 off (by omega)]; simp only [Option.isSome_some]
    | 3, _ =>
      simp only [zsCecTo6, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte] at hoff ⊢
      rw [ga3 off (by omega), gb3 off (by omega)]
    | 4, _ =>
      simp only [zsCecTo6, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte] at hoff ⊢
      rw [ga4 off (by omega), gb4 off (by omega)]
    | 5, _ =>
      change off < ρa.size 4 - 3456 at hoff
      change (ma.get? ((ρa.base 4 + 3456#64) + BitVec.ofNat 64 off)).isSome = true ↔
        (mb.get? ((ρb.base 4 + 3456#64) + BitVec.ofNat 64 off)).isSome = true
      rw [show (3456#64 : BitVec 64) = BitVec.ofNat 64 3456 from rfl,
        ptr_add_ofNat_assoc, ptr_add_ofNat_assoc,
        ga4 (3456 + off) (by omega), gb4 (3456 + off) (by omega)]
    | k + 6, h6 => exact False.elim (Nat.not_lt.mpr (Nat.le_add_left 6 k) h6)
  · intro r hr off hoff hsc
    match r, hr with
    | 0, _ =>
      simp only [zsCecTo6, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte] at hoff ⊢
      rw [ga0 off (by omega), gb0 off (by omega)]
    | 1, _ =>
      simp only [zsCecTo6, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte] at hoff ⊢
      rw [ga1 off (by omega), gb1 off (by omega)]
    | 2, _ =>
      simp only [zsCecTo6, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte] at hoff ⊢
      rw [ga2 off (by omega), gb2 off (by omega)]
      have hsc' : (zsCecOuterCtxDesc .withKitten wh).isScalarByte off = true := by
        have hall : ∀ w, ((List.range 240).all fun k =>
            !(zsCecRunCtxDesc .withKitten w).isScalarByte k ||
              (zsCecOuterCtxDesc .withKitten w).isScalarByte k) = true := by
          intro w; cases w <;> t_kernel_rfl
        have h1 := List.all_eq_true.mp (hall wh) off (List.mem_range.mpr (by omega))
        have hsc0 : (zsCecRunCtxDesc .withKitten wh).isScalarByte off = true := by
          rwa [zs_cecRun_isScal2_wk wh off] at hsc
        rw [hsc0] at h1; simpa using h1
      exact congrArg some (zs_cecOuter_ctx_scalarBytes .withKitten wh (sa := sa) (sb := sb) rfl
        (fun h => False.elim (h rfl)) ⟨rfl, rfl, rfl⟩
        (fun hw => by
          simp only [sa, sb, zsCecOuterRelocState, hw, Bool.false_eq_true, ↓reduceIte, and_self])
        (by omega) hsc')
    | 3, _ =>
      simp only [zsCecTo6, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte] at hoff ⊢
      rw [ga3 off (by omega), gb3 off (by omega)]
    | 4, _ =>
      simp only [zsCecTo6, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte] at hoff ⊢
      rw [ga4 off (by omega), gb4 off (by omega)]
    | 5, _ =>
      change off < ρa.size 4 - 3456 at hoff
      change ma.get? ((ρa.base 4 + 3456#64) + BitVec.ofNat 64 off) =
        mb.get? ((ρb.base 4 + 3456#64) + BitVec.ofNat 64 off)
      rw [show (3456#64 : BitVec 64) = BitVec.ofNat 64 3456 from rfl,
        ptr_add_ofNat_assoc, ptr_add_ofNat_assoc,
        ga4 (3456 + off) (by omega), gb4 (3456 + off) (by omega)]
    | k + 6, h6 => exact False.elim (Nat.not_lt.mpr (Nat.le_add_left 6 k) h6)
  · intro q hq v₁ v₂ hl1 hl2
    have hq20 : q < 20 := by
      by_cases h : q < 20; · exact h
      · exfalso; apply hq
        by_cases h30 : q < 30
        · have hall : ∀ w, ((List.range 10).all fun k =>
              (zsCecRunCtxDesc .withKitten w).slotKind (20 + k) == .scal) = true := by
            intro w; cases w <;> t_kernel_rfl
          have h1 := List.all_eq_true.mp (hall wh) (q - 20) (List.mem_range.mpr (by omega))
          rw [show 20 + (q - 20) = q by omega] at h1; exact beq_iff_eq.mp h1
        · unfold ZSStructDesc.slotKind zsCecRunCtxDesc; simp [show ¬ 8 * q + 8 ≤ 240 by omega]
    have hv1 := Option.some.inj (hl1.symm.trans (zs_cecCtx_load_u64 q (by omega) hca))
    have hv2 := Option.some.inj (hl2.symm.trans (zs_cecCtx_load_u64 q (by omega) hcb))
    subst hv1; subst hv2
    match q with
    | 0 =>
      exact ⟨hr2_lt, 0, Nat.zero_le _, Nat.zero_le _,
        by change ρa.base 2 = ρa.base 2 + BitVec.ofNat 64 0; simp,
        by change ρb.base 2 = ρb.base 2 + BitVec.ofNat 64 0; simp⟩
    | 1 =>
      refine ⟨hr5_lt, ρa.size 4 - 3456, Nat.zero_le _, Nat.le_refl _, ?_, ?_⟩
      · change ρa.base 4 + BitVec.ofNat 64 (ρa.size 4) =
          (ρa.base 4 + 3456#64) + BitVec.ofNat 64 (ρa.size 4 - 3456)
        rw [show (3456#64 : BitVec 64) = BitVec.ofNat 64 3456 from rfl, ptr_add_ofNat_assoc,
          show 3456 + (ρa.size 4 - 3456) = ρa.size 4 by omega]
      · change ρb.base 4 + BitVec.ofNat 64 (ρb.size 4) =
          (ρb.base 4 + 3456#64) + BitVec.ofNat 64 (ρa.size 4 - 3456)
        rw [show (3456#64 : BitVec 64) = BitVec.ofNat 64 3456 from rfl, ptr_add_ofNat_assoc,
          show 3456 + (ρa.size 4 - 3456) = ρb.size 4 by omega]
    | 2 =>
      exact ⟨hr0_lt, 0, Nat.zero_le _, Nat.zero_le _,
        by change ρa.base 0 = ρa.base 0 + BitVec.ofNat 64 0; simp,
        by change ρb.base 0 = ρb.base 0 + BitVec.ofNat 64 0; simp⟩
    | 3 => exact ⟨hr0_lt, s₁.pos_ptr.toNat - s₁.prob_ptr.toNat, Nat.zero_le _, hpos_hi, rfl, rfl⟩
    | 4 =>
      exact ⟨hr0_lt, ρa.size 0, Nat.zero_le _, Nat.le_refl _, rfl,
        by change ρb.base 0 + BitVec.ofNat 64 (ρb.size 0) = ρb.base 0 + BitVec.ofNat 64 (ρa.size 0)
           rw [hsz0]⟩
    | 5 =>
      cases wh with
      | false => exact False.elim (hq rfl)
      | true =>
        exact ⟨hr1_lt, 0, Nat.zero_le _, Nat.zero_le _,
          by change ρa.base 1 = ρa.base 1 + BitVec.ofNat 64 0; simp,
          by change ρb.base 1 = ρb.base 1 + BitVec.ofNat 64 0; simp⟩
    | 6 =>
      cases wh with
      | false => exact False.elim (hq rfl)
      | true => have h8 := h8h rfl; exact ⟨hr1_lt, 8, Nat.zero_le _, h8, rfl, rfl⟩
    | 7 =>
      cases wh with
      | false => exact False.elim (hq rfl)
      | true =>
        exact ⟨hr1_lt, ρa.size 1, Nat.zero_le _, Nat.le_refl _, rfl,
          by change ρb.base 1 + BitVec.ofNat 64 (ρb.size 1) =
               ρb.base 1 + BitVec.ofNat 64 (ρa.size 1)
             rw [hsz1]⟩
    | 8 =>
      exact ⟨hr3_lt, 0, Nat.zero_le _, Nat.zero_le _,
        by change ρa.base 3 = ρa.base 3 + BitVec.ofNat 64 0; simp,
        by change ρb.base 3 = ρb.base 3 + BitVec.ofNat 64 0; simp⟩
    | 9 => exact ⟨hr3_lt, _, Nat.zero_le _, by omega, rfl, rfl⟩
    | 10 => exact ⟨hr3_lt, _, Nat.zero_le _, by omega, rfl, rfl⟩
    | 11 => exact ⟨hr3_lt, _, Nat.zero_le _, by omega, rfl, rfl⟩
    | 12 => exact ⟨hr3_lt, _, Nat.zero_le _, by omega, rfl, rfl⟩
    | 13 => exact ⟨hr3_lt, _, Nat.zero_le _, by omega, rfl, rfl⟩
    | 14 => exact ⟨hr3_lt, _, Nat.zero_le _, by omega, rfl, rfl⟩
    | 15 => exact ⟨hr3_lt, _, Nat.zero_le _, by omega, rfl, rfl⟩
    | 16 => exact ⟨hr3_lt, _, Nat.zero_le _, by omega, rfl, rfl⟩
    | 17 => exact ⟨hr3_lt, _, Nat.zero_le _, by omega, rfl, rfl⟩
    | 18 =>
      exact ⟨hr5_lt, hge3456_a, hge3456_b,
        (BitVec.add_sub_cancel (ρa.base 4) 3456#64).symm,
        (BitVec.add_sub_cancel (ρb.base 4) 3456#64).symm⟩
    | 19 =>
      exact ⟨hr4_lt, 2304, Nat.le_refl _, Nat.le_refl _, by simp,
        by change 2304 ≤ 3456; decide, rfl, rfl⟩
    | _ + 20 => omega
  · intro fr hfr hle bs hbs
    exact hfr_a fr (by
      unfold zsCecRunCtxDesc at hfr; unfold zsCecOuterCtxDesc; exact hfr) hle bs hbs
  · intro fr hfr hle bs hbs
    exact hfr_b fr (by
      unfold zsCecRunCtxDesc at hfr; unfold zsCecOuterCtxDesc; exact hfr) hle bs hbs

/-- Mode-dispatched `ZSCecOuterInv` + `ZSMemRel` / `ZSCecPreKittenRel` builder. -/
public theorem zs_cecOuter_build_rel (mode : ZSCecMode) (wh : Bool)
    {ρa ρb : Placement} (hvp : ZSValidPair (zsCecOuterCfg mode wh) ρa ρb)
    (hsz2a : ρa.size 2 = 240) (h8h : wh = true → 8 ≤ ρa.size 1)
    {s₁ : CecCtxState} {b₁ : CecBufs} {probBs hintsBs dataBs subBs : List UInt8}
    {dataSz : Nat} {ma mb : Mem 64}
    (hlay : CecLayoutInv s₁ b₁)
    (hpos_hi : s₁.pos_ptr.toNat - s₁.prob_ptr.toNat ≤ ρa.size 0)
    (hkok0 : s₁.kitten_ok = 0#32)
    (hdata_eq : dataSz = 8 * s₁.orig_len.toNat + 8 * s₁.new_cap.toNat + 4 * s₁.orig_len.toNat +
      b₁.subPad.length + 4 * s₁.ht_cap.toNat + 8 * s₁.n_out.toNat + 12 * s₁.new_cap.toNat +
      16 + s₁.dimacs_cap.toNat)
    (hdata_len : dataBs.length = dataSz)
    (hsub_len : subBs.length = match mode with | .noKissat => ρa.size 3 - dataSz | _ => ρa.size 4)
    (hdata_le_r3 : match mode with | .noKissat => dataSz ≤ ρa.size 3 | _ => dataSz = ρa.size 3)
    (hmode_bd : match mode with
      | .noKissat => ρa.size 3 - dataSz < 3456
      | .kissatOnly => 3456 ≤ ρa.size 4 ∧ ρa.size 4 < 524288
      | .withKitten => 524288 ≤ ρa.size 4)
    (hl0 : probBs.length = ρa.size 0) (hl1 : hintsBs.length = ρa.size 1)
    (hma : let sa := { zsCecOuterRelocState mode wh s₁ ρa dataSz with
        kissat_hdr := match mode with
          | .withKitten => ρa.base 4 + 2304#64
          | _ => s₁.kissat_hdr }
      match mode with
      | .noKissat =>
        (bytes (ρa.base 0) probBs ⋆ bytes (ρa.base 1) hintsBs ⋆
          cecCtxMem (ρa.base 2) sa ⋆ bytes (ρa.base 3) (dataBs ++ subBs)) ma
      | _ =>
        (bytes (ρa.base 0) probBs ⋆ bytes (ρa.base 1) hintsBs ⋆
          cecCtxMem (ρa.base 2) sa ⋆ bytes (ρa.base 3) dataBs ⋆ bytes (ρa.base 4) subBs) ma)
    (hmb : let sb := { zsCecOuterRelocState mode wh s₁ ρb dataSz with
        kissat_hdr := match mode with
          | .withKitten => ρb.base 4 + 2304#64
          | _ => s₁.kissat_hdr }
      match mode with
      | .noKissat =>
        (bytes (ρb.base 0) probBs ⋆ bytes (ρb.base 1) hintsBs ⋆
          cecCtxMem (ρb.base 2) sb ⋆ bytes (ρb.base 3) (dataBs ++ subBs)) mb
      | _ =>
        (bytes (ρb.base 0) probBs ⋆ bytes (ρb.base 1) hintsBs ⋆
          cecCtxMem (ρb.base 2) sb ⋆ bytes (ρb.base 3) dataBs ⋆ bytes (ρb.base 4) subBs) mb) :
    let dimOff := dataSz - s₁.dimacs_cap.toNat
    ZSCecOuterInv mode wh dimOff s₁.dimacs_cap.toNat ρa ρb ma mb ∧
    match mode with
    | .noKissat | .kissatOnly => ZSMemRel (zsCecOuterCfg mode wh) ρa ρb ma mb
    | .withKitten => ZSCecPreKittenRel wh (zsCecTo6 ρa) (zsCecTo6 ρb) ma mb := by
  cases mode with
  | noKissat =>
    exact zs_cecOuter_build_noKissat wh hvp hsz2a h8h hlay hpos_hi hkok0 hdata_eq
      hdata_len hsub_len hdata_le_r3 hmode_bd hl0 hl1 hma hmb
  | kissatOnly =>
    exact zs_cecOuter_build_kissatOnly wh hvp hsz2a h8h hlay hpos_hi hkok0 hdata_eq
      hdata_len hsub_len hdata_le_r3 hmode_bd hl0 hl1 hma hmb
  | withKitten =>
    exact zs_cecOuter_build_withKitten wh hvp hsz2a h8h hlay hpos_hi hkok0 hdata_eq
      hdata_len hsub_len hdata_le_r3 hmode_bd hl0 hl1 hma hmb

/-! ## 2. Post-Parse `cec_init_kitten` + `cec_run_ctx` Lock-Step Relocation -/

private theorem zs_cec_store_slot19 {cx : BitVec 64} {s : CecCtxState} {R : Mem 64 → Prop}
    {m : Mem 64} (v : BitVec 64) (hm : (cecCtxMem cx s ⋆ R) m) :
    (cecCtxMem cx { s with kissat_hdr := v } ⋆ R) (storeMem m i64 (cx + 152#64) v) := by
  unfold cecCtxMem at hm ⊢
  have hm' : (array64 cx s.u64s ⋆ (array (t := i32) (cx + 184#64) s.u32s ⋆ R)) m := by fperm hm
  have hst := (store_array64 (i := 19) v (by simp [CecCtxState.u64s]) hm').2
  have hset : s.u64s.set 19 v = ({ s with kissat_hdr := v } : CecCtxState).u64s := rfl
  rw [hset] at hst
  change (array64 cx ({ s with kissat_hdr := v }).u64s ⋆ _) (storeMem m i64 (cx + 152#64) v) at hst
  fperm hst

private theorem zs_cec_initKitten_spec_step {cx : BitVec 64} {s : CecCtxState} {b : CecBufs}
    {probBs hintsBs : List UInt8} {orig ng : Aig} {outs : List (UInt32 × UInt32)} {m : Mem 64}
    (hcx : cx = s.work_base) (hkok0 : s.kitten_ok = 0#32)
    (hsafe : CecSeparatedSafe s b probBs hintsBs orig ng outs)
    (hm : cecFullMem s b probBs hintsBs m) :
    ∃ (okK : Bool) (fk : Nat) (sK : CecCtxState) (dimBs' : List UInt8) (mK : Mem 64),
      interpFn cecLinkedMod fk zsCecFnInitKitten (cx, ()) m = .ok (okK, ()) mK ∧
      sK = { s with kissat_hdr := sK.kissat_hdr, kitten_ok := sK.kitten_ok,
                    kitten_max_v := sK.kitten_max_v } ∧
      dimBs'.length = s.dimacs_cap.toNat ∧
      CecSeparatedSafe sK { b with dimBs := dimBs' } probBs hintsBs orig ng outs ∧
      cecFullMem sK { b with dimBs := dimBs' } probBs hintsBs mK := by
  haveI : ModuleNoStackAlloc cecLinkedMod := ModuleNoStackAlloc.of_opsDet zs_cecLinkedMod_opsDet
  have hmem_ik : zsCecFnInitKitten ∈ cecLinkedMod.fns :=
    List.mem_append_right _ (zs_mem_cecCore_cone
      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
  have hhas_ik : ∀ xs m Q X, cecInitKittenSpec xs m Q X →
      zsCecLinkedOfMod "cec_init_kitten" [i64] [.bool] xs m Q X :=
    zs_cecLinked_row 13 _ rfl (List.mem_map_of_mem (zs_mem_cecCore_cone
      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
        (List.mem_cons_of_mem _ List.mem_cons_self)))))
  subst hcx
  let Rk := array64 s.orig_aig b.origW ⋆ array64 s.new_aig b.newW ⋆
    array (t := i32) s.subst b.sub ⋆
    bytesMem (s.subst + BitVec.ofNat 64 (4 * s.orig_len.toNat)) b.subPad ⋆
    array (t := i32) s.ht b.ht ⋆ array64 s.out_pairs b.outW ⋆
    array (t := i32) s.node_to_local b.n2l ⋆ array (t := i32) s.local_to_node b.l2n ⋆
    array (t := i32) s.cone_buf b.cone ⋆ array (t := i32) s.lits_buf b.lits ⋆
    bytesMem s.prob_ptr probBs ⋆ bytesMem s.hints_ptr hintsBs
  have hkb : (s.kitten_ok != 0#32) = false := by simp [hkok0]
  have hm_pre : (cecCtxMem s.work_base s ⋆ bytesMem s.dimacs_buf b.dimBs ⋆
      cecSubWorkRaw s.sub_work (s.work_end.toNat - s.sub_work.toNat) ⋆ Rk) m := by
    unfold cecFullMem cecArenaMem cecSubWorkMem at hm
    rw [hkb] at hm; simp only [Bool.false_eq_true, ↓reduceIte] at hm
    dsimp only [Rk]; fperm hm
  have hbuf := hsafe.2.2.2.2.2.2.1
  let Qk : Post [.bool] := fun (okK, ()) mK =>
    ∃ sK dimBs',
      sK = { s with kissat_hdr := sK.kissat_hdr, kitten_ok := sK.kitten_ok,
                    kitten_max_v := sK.kitten_max_v } ∧
      dimBs'.length = s.dimacs_cap.toNat ∧
      CecSeparatedSafe sK { b with dimBs := dimBs' } probBs hintsBs orig ng outs ∧
      cecFullMem sK { b with dimBs := dimBs' } probBs hintsBs mK
  have hwp := cecLinked_uninl_moduleOk.ofModule.wp_mem hmem_ik
    (hhas_ik (s.work_base, ()) m Qk (fun _ _ _ _ => False)
      ⟨s, b.dimBs, Rk, hbuf.2.2.2.1, hbuf.2.2.2.2.1, hbuf.2.2.2.2.2.1, hbuf.2.2.2.2.2.2,
        hkok0, hm_pre, fun okK sK dimBs' mK hsK hdl hmK _ _ => by
          refine ⟨sK, dimBs', hsK, hdl, ?_, ?_⟩
          · rcases hsafe with ⟨a1, a2, a3, a4, a5, a6, ab, a8, a9, a10⟩
            rw [hsK]; exact ⟨a1, a2, a3, a4, a5, a6,
              ⟨ab.1, ab.2.1, ab.2.2.1, ab.2.2.2.1, ab.2.2.2.2.1, hdl, ab.2.2.2.2.2.2⟩,
              a8, a9, a10⟩
          · unfold cecFullMem cecArenaMem
            rw [hsK] at hmK ⊢; dsimp only [Rk] at hmK ⊢; fperm hmK⟩)
  obtain ⟨fk, ⟨okK, ⟨⟩⟩, mK, hrik, sK, dimBs', hsK, hdl, hsafeK, hmK⟩ :=
    interpFn_terminates_of_wp cecLinked_uninl_moduleOk rfl hmem_ik hwp
  exact ⟨okK, fk, sK, dimBs', mK, hrik, hsK, hdl, hsafeK, hmK⟩

private theorem zs_cec_runCtx_spec_term {s : CecCtxState} {b : CecBufs}
    {probBs hintsBs : List UInt8} {orig ng : Aig} {outs : List (UInt32 × UInt32)} {m : Mem 64}
    (hex : CecExecInv s b probBs hintsBs orig ng outs)
    (hwb_le : s.work_base.toNat ≤ s.work_end.toNat)
    (hm : cecFullMem s b probBs hintsBs m) :
    ∃ (fr : Nat) (rc : BitVec 64) (mR : Mem 64),
      interpFn cecLinkedMod fr zsCecFnRunCtx (s.work_base, ()) m = .ok (rc, ()) mR := by
  haveI : ModuleNoStackAlloc cecLinkedMod := ModuleNoStackAlloc.of_opsDet zs_cecLinkedMod_opsDet
  have hmem_rc : zsCecFnRunCtx ∈ cecLinkedMod.fns :=
    List.mem_append_right _ (zs_mem_cecCore_drv
      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
        (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
          (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
            (List.mem_cons_of_mem _ List.mem_cons_self)))))))))))
  have hhas_rc : ∀ xs m Q X, cecRunCtxSpec xs m Q X →
      zsCecLinkedOfMod "cec_run_ctx" [i64] [i64] xs m Q X :=
    zs_cecLinked_row 37 _ rfl (List.mem_map_of_mem (zs_mem_cecCore_drv
      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
        (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
          (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
            (List.mem_cons_of_mem _ List.mem_cons_self))))))))))))
  have hwp := cecLinked_uninl_moduleOk.ofModule.wp_mem hmem_rc
    (hhas_rc (s.work_base, ()) m (fun _ _ => True) (fun _ _ _ _ => False)
      ⟨s, b, probBs, hintsBs, orig, ng, outs, emp, rfl, hex, hwb_le, by rwa [sep_emp],
        fun _ _ _ _ _ _ _ _ => trivial⟩)
  obtain ⟨fr, ⟨rc, ⟨⟩⟩, mR, hrr, _⟩ :=
    interpFn_terminates_of_wp cecLinked_uninl_moduleOk rfl hmem_rc hwp
  exact ⟨fr, rc, mR, hrr⟩

private theorem zs_cec_arena_split_bytes {s : CecCtxState} {b : CecBufs}
    {probBs hintsBs : List UInt8} {m : Mem 64}
    (hlay : CecLayoutInv s b) (hkok0 : s.kitten_ok = 0#32)
    (hfit_d : (zsCecDataBytes b).length ≤ 2 ^ 64)
    (hfit0 : probBs.length ≤ 2 ^ 64) (hfit1 : hintsBs.length ≤ 2 ^ 64)
    (hfit_sub : s.work_end.toNat - s.sub_work.toNat ≤ 2 ^ 64)
    (hm : (cecArenaMem s b ⋆ bytesMem s.prob_ptr probBs ⋆ bytesMem s.hints_ptr hintsBs) m) :
    ∃ subBs : List UInt8, subBs.length = s.work_end.toNat - s.sub_work.toNat ∧
      (bytes s.prob_ptr probBs ⋆ bytes s.hints_ptr hintsBs ⋆ cecCtxMem s.work_base s ⋆
        bytes s.orig_aig (zsCecDataBytes b) ⋆ bytes s.sub_work subBs) m := by
  have hdl : zsCecDataLayout s b := by
    rcases hlay with ⟨_, _, _, _, _, _, hnew, hsub, hht, hout, hn2l, hl2n, hcone, hlits,
      hdim, _, _, _, _, _, lo, ln, lsu, lht, lout, ln2l, ll2n, lcone, llits, ldim⟩
    exact ⟨hnew, hsub, hht, hout, hn2l, hl2n, hcone, hlits, hdim,
      lo, ln, lsu, lht, lout, ln2l, ll2n, lcone, llits, ldim⟩
  have hkb : (s.kitten_ok != 0#32) = false := by simp [hkok0]
  unfold cecArenaMem cecSubWorkMem at hm
  rw [hkb] at hm; simp only [Bool.false_eq_true, ↓reduceIte] at hm
  have hm1 : (cecSubWorkRaw s.sub_work (s.work_end.toNat - s.sub_work.toNat) ⋆
      (bytesMem s.prob_ptr probBs ⋆ bytesMem s.hints_ptr hintsBs ⋆ cecCtxMem s.work_base s ⋆
        (array64 s.orig_aig b.origW ⋆ array64 s.new_aig b.newW ⋆ array (t := i32) s.subst b.sub ⋆
          bytesMem (s.subst + BitVec.ofNat 64 (4 * s.orig_len.toNat)) b.subPad ⋆
          array (t := i32) s.ht b.ht ⋆ array64 s.out_pairs b.outW ⋆
          array (t := i32) s.node_to_local b.n2l ⋆ array (t := i32) s.local_to_node b.l2n ⋆
          array (t := i32) s.cone_buf b.cone ⋆ array (t := i32) s.lits_buf b.lits ⋆
          bytesMem s.dimacs_buf b.dimBs))) m := by fperm hm
  rw [zs_cecArenaData_eq_bytes hfit_d hdl, bytesMem_eq_bytes _ _ hfit0,
    bytesMem_eq_bytes _ _ hfit1] at hm1
  rcases sep_iff.mp hm1 with ⟨ma, mb, hu, hdj, ⟨subBs, hsl, hsb⟩, hmb⟩
  rw [bytesMem_eq_bytes _ _ (by omega)] at hsb
  refine ⟨subBs, hsl, ?_⟩
  have hm2 : (bytes s.sub_work subBs ⋆ (bytes s.prob_ptr probBs ⋆ bytes s.hints_ptr hintsBs ⋆
      cecCtxMem s.work_base s ⋆ bytes s.orig_aig (zsCecDataBytes b))) m :=
    sep_iff.mpr ⟨ma, mb, hu, hdj, hsb, hmb⟩
  fperm hm2

/-- Mode-dispatched post-`cec_init_kitten` `ZSMemRel` & `ZSCecOuterInv` across `ρ₁ → ρm → ρ₂`. -/
private theorem zs_cecInitKitten_post_rel (mode : ZSCecMode)
    {probBs hintsBs : List UInt8} {workCap dataSz subAvail : Nat}
    {q0 q1 q2 p0 p1 p2 : BitVec 64} {sP₁ sP₂ : CecCtxState} {bP₁ bP₂ : CecBufs}
    {orig₁ ng₁ orig₂ ng₂ : Aig} {outs₁ outs₂ : List (UInt32 × UInt32)}
    {dataBs₁ subBs₁ : List UInt8} {mP₁ mPm mP₂ mK₁ mKm mK₂ : Mem 64}
    {okK₁ okKm okK₂ : Bool} {fk₁ fkm fk₂ : Nat} {ρm : Placement}
    (hmode_eq : mode = zsCecOuterMode subAvail)
    (hfit_all : probBs.length < 2 ^ 64 ∧ hintsBs.length < 2 ^ 64 ∧ workCap < 2 ^ 64)
    (hdata_le_wc : dataSz ≤ workCap - 240)
    (hsub_avail_eq : subAvail = workCap - 240 - dataSz)
    (hdata_len : dataBs₁.length = dataSz) (hsub_len : subBs₁.length = subAvail)
    (h8h : (hintsBs.length != 0) = true → 8 ≤ hintsBs.length)
    (hlay1 : CecLayoutInv sP₁ bP₁)
    (hdata_eq1 : dataSz = 8 * sP₁.orig_len.toNat + 8 * sP₁.new_cap.toNat + 4 * sP₁.orig_len.toNat +
      bP₁.subPad.length + 4 * sP₁.ht_cap.toNat + 8 * sP₁.n_out.toNat + 12 * sP₁.new_cap.toNat +
      16 + sP₁.dimacs_cap.toNat)
    (hpos_hi : sP₁.pos_ptr.toNat - sP₁.prob_ptr.toNat ≤ probBs.length)
    (h1_wb : sP₁.work_base = q2) (h2_wb : sP₂.work_base = p2)
    (h1_kok : sP₁.kitten_ok = 0#32) (h2_kok : sP₂.kitten_ok = 0#32)
    (hsub1_eq : sP₁.work_end.toNat - sP₁.sub_work.toNat = subAvail)
    (hsub2_eq : sP₂.work_end.toNat - sP₂.sub_work.toNat = subAvail)
    (hsafe_1 : CecSeparatedSafe sP₁ bP₁ probBs hintsBs orig₁ ng₁ outs₁)
    (hsafe_m : CecSeparatedSafe (zsCecOuterRelocState mode (hintsBs.length != 0)
      sP₁ ρm dataSz) bP₁ probBs hintsBs orig₁ ng₁ outs₁)
    (hsafe_2 : CecSeparatedSafe sP₂ bP₂ probBs hintsBs orig₂ ng₂ outs₂)
    (hmP₁_full : cecFullMem sP₁ bP₁ probBs hintsBs mP₁)
    (hmPm_full : cecFullMem (zsCecOuterRelocState mode (hintsBs.length != 0)
      sP₁ ρm dataSz) bP₁ probBs hintsBs mPm)
    (hmP₂_full : cecFullMem sP₂ bP₂ probBs hintsBs mP₂)
    (hG1 : ZSGoodPair (zsCecOuterCfg mode (hintsBs.length != 0))
      (zsCecOuterPlacement mode q0 q1 q2 probBs.length hintsBs.length workCap dataSz) ρm)
    (hG2 : ZSGoodPair (zsCecOuterCfg mode (hintsBs.length != 0)) ρm
      (zsCecOuterPlacement mode p0 p1 p2 probBs.length hintsBs.length workCap dataSz))
    (hsz_m1 : ∀ r < (zsCecOuterCfg mode (hintsBs.length != 0)).numRegions,
      ρm.size r = (zsCecOuterPlacement mode q0 q1 q2
        probBs.length hintsBs.length workCap dataSz).size r)
    (hsP1_eq : zsCecOuterRelocState mode (hintsBs.length != 0) sP₁
      (zsCecOuterPlacement mode q0 q1 q2 probBs.length hintsBs.length workCap dataSz) dataSz = sP₁)
    (hsP2_eq : zsCecOuterRelocState mode (hintsBs.length != 0) sP₁
      (zsCecOuterPlacement mode p0 p1 p2 probBs.length hintsBs.length workCap dataSz) dataSz = sP₂)
    (hm1_5 : (bytes q0 probBs ⋆ bytes q1 hintsBs ⋆
      cecCtxMem q2 sP₁ ⋆ bytes (q2 + 240#64) dataBs₁ ⋆
      bytes ((q2 + 240#64) + BitVec.ofNat 64 dataSz) subBs₁) mP₁)
    (hm2_5 : (bytes p0 probBs ⋆ bytes p1 hintsBs ⋆
      cecCtxMem p2 sP₂ ⋆ bytes (p2 + 240#64) dataBs₁ ⋆
      bytes ((p2 + 240#64) + BitVec.ofNat 64 dataSz) subBs₁) mP₂)
    (hmPm : let sPm := zsCecOuterRelocState mode (hintsBs.length != 0) sP₁ ρm dataSz
      match mode with
      | .noKissat =>
        (bytes (ρm.base 0) probBs ⋆ bytes (ρm.base 1) hintsBs ⋆
          cecCtxMem (ρm.base 2) sPm ⋆ bytes (ρm.base 3) (dataBs₁ ++ subBs₁)) mPm
      | _ =>
        (bytes (ρm.base 0) probBs ⋆ bytes (ρm.base 1) hintsBs ⋆
          cecCtxMem (ρm.base 2) sPm ⋆ bytes (ρm.base 3) dataBs₁ ⋆ bytes (ρm.base 4) subBs₁) mPm)
    (hrik₁ : interpFn cecLinkedMod fk₁ zsCecFnInitKitten (q2, ()) mP₁ = .ok (okK₁, ()) mK₁)
    (hrikm : interpFn cecLinkedMod fkm zsCecFnInitKitten (ρm.base 2, ()) mPm = .ok (okKm, ()) mKm)
    (hrik₂ : interpFn cecLinkedMod fk₂ zsCecFnInitKitten (p2, ()) mP₂ = .ok (okK₂, ()) mK₂) :
    let wh := hintsBs.length != 0
    let dimOff := dataSz - sP₁.dimacs_cap.toNat
    let ρ₁ := zsCecOuterPlacement mode q0 q1 q2 probBs.length hintsBs.length workCap dataSz
    let ρ₂ := zsCecOuterPlacement mode p0 p1 p2 probBs.length hintsBs.length workCap dataSz
    ZSMemRel (zsCecOuterCfg mode wh) ρ₁ ρm mK₁ mKm ∧
    ZSCecOuterInv mode wh dimOff sP₁.dimacs_cap.toNat ρ₁ ρm mK₁ mKm ∧
    ZSMemRel (zsCecOuterCfg mode wh) ρm ρ₂ mKm mK₂ ∧
    ZSCecOuterInv mode wh dimOff sP₁.dimacs_cap.toNat ρm ρ₂ mKm mK₂ := by
  let wh := hintsBs.length != 0
  let dimOff := dataSz - sP₁.dimacs_cap.toNat
  have hlen0 : probBs.length = probBs.length := rfl
  have hlen1 : hintsBs.length = hintsBs.length := rfl
  cases mode with
  | noKissat =>
    let ρ₁ := zsCecOuterPlacement .noKissat q0 q1 q2 probBs.length hintsBs.length workCap dataSz
    let ρ₂ := zsCecOuterPlacement .noKissat p0 p1 p2 probBs.length hintsBs.length workCap dataSz
    have hbd : subAvail < 3456 := by
      dsimp only [zsCecOuterMode] at hmode_eq
      split at hmode_eq; · assumption
      · split at hmode_eq <;> cases hmode_eq
    have hm1_4 : (bytes (ρ₁.base 0) probBs ⋆ bytes (ρ₁.base 1) hintsBs ⋆
        cecCtxMem (ρ₁.base 2) (zsCecOuterRelocState .noKissat wh sP₁ ρ₁ dataSz) ⋆
        bytes (ρ₁.base 3) (dataBs₁ ++ subBs₁)) mP₁ := by
      rw [hsP1_eq, ← bytesMem_eq_bytes (ρ₁.base 3) (dataBs₁ ++ subBs₁)
          (by rw [List.length_append]; omega), bytesMem_append,
        hdata_len, bytesMem_eq_bytes (ρ₁.base 3) dataBs₁ (by omega),
        bytesMem_eq_bytes (ρ₁.base 3 + BitVec.ofNat 64 dataSz) subBs₁ (by omega)]
      fperm hm1_5
    have hm2_4 : (bytes (ρ₂.base 0) probBs ⋆ bytes (ρ₂.base 1) hintsBs ⋆
        cecCtxMem (ρ₂.base 2) (zsCecOuterRelocState .noKissat wh sP₁ ρ₂ dataSz) ⋆
        bytes (ρ₂.base 3) (dataBs₁ ++ subBs₁)) mP₂ := by
      rw [hsP2_eq, ← bytesMem_eq_bytes (ρ₂.base 3) (dataBs₁ ++ subBs₁)
          (by rw [List.length_append]; omega), bytesMem_append,
        hdata_len, bytesMem_eq_bytes (ρ₂.base 3) dataBs₁ (by omega),
        bytesMem_eq_bytes (ρ₂.base 3 + BitVec.ofNat 64 dataSz) subBs₁ (by omega)]
      fperm hm2_5
    have h0_lt : 0 < (zsCecOuterCfg .noKissat wh).numRegions := by cases wh <;> decide
    have h1_lt : 1 < (zsCecOuterCfg .noKissat wh).numRegions := by cases wh <;> decide
    have h2_lt : 2 < (zsCecOuterCfg .noKissat wh).numRegions := by cases wh <;> decide
    have h3_lt : 3 < (zsCecOuterCfg .noKissat wh).numRegions := by cases wh <;> decide
    have hsz3_1 : (zsCecOuterPlacement .noKissat q0 q1 q2
        probBs.length hintsBs.length workCap dataSz).size 3 = workCap - 240 := rfl
    obtain ⟨hi1m, hm1m⟩ := zs_cecOuter_build_rel .noKissat wh
      (dataBs := dataBs₁) (subBs := subBs₁) hG1.toValidPair rfl h8h hlay1
      hpos_hi h1_kok hdata_eq1 hdata_len (by dsimp only; rw [hsz3_1]; omega)
      (by dsimp only; rw [hsz3_1]; exact hdata_le_wc) (by dsimp only; rw [hsz3_1]; omega)
      hlen0 hlen1 hm1_4 hmPm
    obtain ⟨him2, hmm2⟩ := zs_cecOuter_build_rel .noKissat wh
      (dataBs := dataBs₁) (subBs := subBs₁) hG2.toValidPair
      (hsz_m1 2 h2_lt) (by rw [hsz_m1 1 h1_lt]; exact h8h) hlay1
      (by rw [hsz_m1 0 h0_lt]; exact hpos_hi) h1_kok hdata_eq1 hdata_len
      (by dsimp only; rw [hsz_m1 3 h3_lt, hsz3_1]; omega)
      (by dsimp only; rw [hsz_m1 3 h3_lt, hsz3_1]; exact hdata_le_wc)
      (by dsimp only; rw [hsz_m1 3 h3_lt, hsz3_1]; omega)
      (by rw [hsz_m1 0 h0_lt]; exact hlen0) (by rw [hsz_m1 1 h1_lt]; exact hlen1) hmPm hm2_4
    have ha1m : ZSTupValRel (zsCecOuterCfg .noKissat wh) ρ₁ ρm [zsCecCxPtr] [i64]
        (ρ₁.base 2, ()) (ρm.base 2, ()) :=
      ⟨⟨h2_lt, 0, Nat.le_refl _, Nat.le_refl _, by simp, Nat.zero_le _,
        (BitVec.add_zero _).symm, (BitVec.add_zero _).symm⟩, trivial⟩
    have ham2 : ZSTupValRel (zsCecOuterCfg .noKissat wh) ρm ρ₂ [zsCecCxPtr] [i64]
        (ρm.base 2, ()) (ρ₂.base 2, ()) :=
      ⟨⟨h2_lt, 0, Nat.le_refl _, Nat.le_refl _, by simp, Nat.zero_le _,
        (BitVec.add_zero _).symm, (BitVec.add_zero _).symm⟩, trivial⟩
    obtain ⟨_, _, mKm', hrm', _, hmk1m, hik1m⟩ :=
      zs_cecInitKitten_outer_lockstep .noKissat wh dimOff sP₁.dimacs_cap.toNat ρ₁ ρm hG1 fk₁
        (ρ₁.base 2, ()) (ρm.base 2, ()) mP₁ mPm (okK₁, ()) mK₁ ha1m hm1m hi1m hrik₁
        (zs_cec_interpFn_not_ub_of_ok hrikm)
    obtain ⟨_, rfl⟩ := interpFn_ok_eq hrikm hrm'
    obtain ⟨_, _, mK₂', hr2', _, hmkm2, hikm2⟩ :=
      zs_cecInitKitten_outer_lockstep .noKissat wh dimOff sP₁.dimacs_cap.toNat ρm ρ₂ hG2 fkm
        (ρm.base 2, ()) (ρ₂.base 2, ()) mPm mP₂ (okKm, ()) mKm ham2 hmm2 him2 hrikm
        (zs_cec_interpFn_not_ub_of_ok hrik₂)
    obtain ⟨_, rfl⟩ := interpFn_ok_eq hrik₂ hr2'
    exact ⟨hmk1m, hik1m, hmkm2, hikm2⟩
  | kissatOnly =>
    let ρ₁ := zsCecOuterPlacement .kissatOnly q0 q1 q2 probBs.length hintsBs.length workCap dataSz
    let ρ₂ := zsCecOuterPlacement .kissatOnly p0 p1 p2 probBs.length hintsBs.length workCap dataSz
    have hbd : 3456 ≤ subAvail ∧ subAvail < 524288 := by
      dsimp only [zsCecOuterMode] at hmode_eq
      split at hmode_eq; · cases hmode_eq
      · split at hmode_eq
        · omega
        · cases hmode_eq
    have hm1_5' : (bytes (ρ₁.base 0) probBs ⋆ bytes (ρ₁.base 1) hintsBs ⋆
        cecCtxMem (ρ₁.base 2) (zsCecOuterRelocState .kissatOnly wh sP₁ ρ₁ dataSz) ⋆
        bytes (ρ₁.base 3) dataBs₁ ⋆ bytes (ρ₁.base 4) subBs₁) mP₁ := by
      rw [hsP1_eq]; exact hm1_5
    have hm2_5' : (bytes (ρ₂.base 0) probBs ⋆ bytes (ρ₂.base 1) hintsBs ⋆
        cecCtxMem (ρ₂.base 2) (zsCecOuterRelocState .kissatOnly wh sP₁ ρ₂ dataSz) ⋆
        bytes (ρ₂.base 3) dataBs₁ ⋆ bytes (ρ₂.base 4) subBs₁) mP₂ := by
      rw [hsP2_eq]; exact hm2_5
    have h0_lt : 0 < (zsCecOuterCfg .kissatOnly wh).numRegions := by cases wh <;> decide
    have h1_lt : 1 < (zsCecOuterCfg .kissatOnly wh).numRegions := by cases wh <;> decide
    have h2_lt : 2 < (zsCecOuterCfg .kissatOnly wh).numRegions := by cases wh <;> decide
    have h3_lt : 3 < (zsCecOuterCfg .kissatOnly wh).numRegions := by cases wh <;> decide
    have h4_lt : 4 < (zsCecOuterCfg .kissatOnly wh).numRegions := by cases wh <;> decide
    have hsz3_1 : (zsCecOuterPlacement .kissatOnly q0 q1 q2
        probBs.length hintsBs.length workCap dataSz).size 3 = dataSz := rfl
    have hsz4_1 : (zsCecOuterPlacement .kissatOnly q0 q1 q2
        probBs.length hintsBs.length workCap dataSz).size 4 = workCap - 240 - dataSz := rfl
    obtain ⟨hi1m, hm1m⟩ := zs_cecOuter_build_rel .kissatOnly wh
      (dataBs := dataBs₁) (subBs := subBs₁) hG1.toValidPair rfl h8h hlay1
      hpos_hi h1_kok hdata_eq1 hdata_len (by dsimp only; rw [hsz4_1]; omega) hsz3_1.symm
      (by dsimp only; rw [hsz4_1]; omega) hlen0 hlen1 hm1_5' hmPm
    obtain ⟨him2, hmm2⟩ := zs_cecOuter_build_rel .kissatOnly wh
      (dataBs := dataBs₁) (subBs := subBs₁) hG2.toValidPair
      (hsz_m1 2 h2_lt) (by rw [hsz_m1 1 h1_lt]; exact h8h) hlay1
      (by rw [hsz_m1 0 h0_lt]; exact hpos_hi) h1_kok hdata_eq1 hdata_len
      (by dsimp only; rw [hsz_m1 4 h4_lt, hsz4_1]; omega)
      (by dsimp only; rw [hsz_m1 3 h3_lt, hsz3_1])
      (by dsimp only; rw [hsz_m1 4 h4_lt, hsz4_1]; omega)
      (by rw [hsz_m1 0 h0_lt]; exact hlen0) (by rw [hsz_m1 1 h1_lt]; exact hlen1) hmPm hm2_5'
    have ha1m : ZSTupValRel (zsCecOuterCfg .kissatOnly wh) ρ₁ ρm [zsCecCxPtr] [i64]
        (ρ₁.base 2, ()) (ρm.base 2, ()) :=
      ⟨⟨h2_lt, 0, Nat.le_refl _, Nat.le_refl _, by simp, Nat.zero_le _,
        (BitVec.add_zero _).symm, (BitVec.add_zero _).symm⟩, trivial⟩
    have ham2 : ZSTupValRel (zsCecOuterCfg .kissatOnly wh) ρm ρ₂ [zsCecCxPtr] [i64]
        (ρm.base 2, ()) (ρ₂.base 2, ()) :=
      ⟨⟨h2_lt, 0, Nat.le_refl _, Nat.le_refl _, by simp, Nat.zero_le _,
        (BitVec.add_zero _).symm, (BitVec.add_zero _).symm⟩, trivial⟩
    obtain ⟨_, _, mKm', hrm', _, hmk1m, hik1m⟩ :=
      zs_cecInitKitten_outer_lockstep .kissatOnly wh dimOff sP₁.dimacs_cap.toNat ρ₁ ρm hG1 fk₁
        (ρ₁.base 2, ()) (ρm.base 2, ()) mP₁ mPm (okK₁, ()) mK₁ ha1m hm1m hi1m hrik₁
        (zs_cec_interpFn_not_ub_of_ok hrikm)
    obtain ⟨_, rfl⟩ := interpFn_ok_eq hrikm hrm'
    obtain ⟨_, _, mK₂', hr2', _, hmkm2, hikm2⟩ :=
      zs_cecInitKitten_outer_lockstep .kissatOnly wh dimOff sP₁.dimacs_cap.toNat ρm ρ₂ hG2 fkm
        (ρm.base 2, ()) (ρ₂.base 2, ()) mPm mP₂ (okKm, ()) mKm ham2 hmm2 him2 hrikm
        (zs_cec_interpFn_not_ub_of_ok hrik₂)
    obtain ⟨_, rfl⟩ := interpFn_ok_eq hrik₂ hr2'
    exact ⟨hmk1m, hik1m, hmkm2, hikm2⟩
  | withKitten =>
    let ρ₁ := zsCecOuterPlacement .withKitten q0 q1 q2 probBs.length hintsBs.length workCap dataSz
    let ρ₂ := zsCecOuterPlacement .withKitten p0 p1 p2 probBs.length hintsBs.length workCap dataSz
    let sPm := zsCecOuterRelocState .withKitten wh sP₁ ρm dataSz
    have hVm := hG1.toValidPair.valid₂
    have hbd : 524288 ≤ subAvail := by
      dsimp only [zsCecOuterMode] at hmode_eq
      split at hmode_eq; · cases hmode_eq
      · split at hmode_eq
        · cases hmode_eq
        · omega
    have hik_perm : ∀ {s : CecCtxState} {b : CecBufs} {m : Mem 64},
        s.kitten_ok = 0#32 → cecFullMem s b probBs hintsBs m →
        ∃ R, (cecCtxMem s.work_base s ⋆ bytesMem s.dimacs_buf b.dimBs ⋆
          cecSubWorkRaw s.sub_work (s.work_end.toNat - s.sub_work.toNat) ⋆ R) m := by
      intro s b m hk hm
      unfold cecFullMem cecArenaMem cecSubWorkMem at hm
      rw [show (s.kitten_ok != 0#32) = false by simp [hk]] at hm
      simp only [Bool.false_eq_true, ↓reduceIte] at hm
      exact ⟨_, by fperm hm⟩
    obtain ⟨R1, hpm1⟩ := hik_perm h1_kok hmP₁_full
    obtain ⟨Rm, hpmm⟩ := hik_perm (by change sP₁.kitten_ok = 0#32; exact h1_kok) hmPm_full
    obtain ⟨R2, hpm2⟩ := hik_perm h2_kok hmP₂_full
    rw [h1_wb] at hpm1; rw [h2_wb] at hpm2
    have h0_lt : 0 < (zsCecOuterCfg .withKitten wh).numRegions := by cases wh <;> decide
    have h1_lt : 1 < (zsCecOuterCfg .withKitten wh).numRegions := by cases wh <;> decide
    have h2_lt : 2 < (zsCecOuterCfg .withKitten wh).numRegions := by cases wh <;> decide
    have h3_lt : 3 < (zsCecOuterCfg .withKitten wh).numRegions := by cases wh <;> decide
    have h4_lt : 4 < (zsCecOuterCfg .withKitten wh).numRegions := by cases wh <;> decide
    have hsz3_1 : (zsCecOuterPlacement .withKitten q0 q1 q2
        probBs.length hintsBs.length workCap dataSz).size 3 = dataSz := rfl
    have hsz4_1 : (zsCecOuterPlacement .withKitten q0 q1 q2
        probBs.length hintsBs.length workCap dataSz).size 4 = workCap - 240 - dataSz := rfl
    have hswm_eq : sPm.work_end.toNat - sPm.sub_work.toNat = subAvail := by
      have hs4 : ρm.size 4 = subAvail := by rw [hsz_m1 4 h4_lt, hsz4_1]; omega
      change (ρm.base 4 + BitVec.ofNat 64 (ρm.size 4)).toNat - (ρm.base 4).toNat = subAvail
      rw [hVm.add_ofNat_toNat h4_lt (Nat.le_refl _), hs4]; omega
    obtain ⟨_, _, _, hr1a, hr1b⟩ := zs_cecInitKitten_512k_ignore_slot19
      (ρ₁.base 4 + 2304#64) (by omega) hsafe_1.2.2.2.2.2.2.1.2.2.2.1
      hsafe_1.2.2.2.2.2.2.1.2.2.2.2.1 hsafe_1.2.2.2.2.2.2.1.2.2.2.2.2.1
      hsafe_1.2.2.2.2.2.2.1.2.2.2.2.2.2 hpm1
    obtain ⟨_, _, _, hrma, hrmb⟩ := zs_cecInitKitten_512k_ignore_slot19
      (ρm.base 4 + 2304#64) (by change 524288 ≤ sPm.work_end.toNat - sPm.sub_work.toNat; omega)
      hsafe_m.2.2.2.2.2.2.1.2.2.2.1
      hsafe_m.2.2.2.2.2.2.1.2.2.2.2.1 hsafe_m.2.2.2.2.2.2.1.2.2.2.2.2.1
      hsafe_m.2.2.2.2.2.2.1.2.2.2.2.2.2 hpmm
    obtain ⟨_, _, _, hr2a, hr2b⟩ := zs_cecInitKitten_512k_ignore_slot19
      (ρ₂.base 4 + 2304#64) (by omega) hsafe_2.2.2.2.2.2.2.1.2.2.2.1
      hsafe_2.2.2.2.2.2.2.1.2.2.2.2.1 hsafe_2.2.2.2.2.2.2.1.2.2.2.2.2.1
      hsafe_2.2.2.2.2.2.2.1.2.2.2.2.2.2 hpm2
    obtain ⟨_, hmK1_eq⟩ := interpFn_ok_eq hrik₁ hr1a
    obtain ⟨_, hmKm_eq⟩ := interpFn_ok_eq hrikm hrma
    obtain ⟨_, hmK2_eq⟩ := interpFn_ok_eq hrik₂ hr2a
    rw [← hmK1_eq] at hr1b; rw [← hmKm_eq] at hrmb; rw [← hmK2_eq] at hr2b
    let mP₁_f := storeMem mP₁ i64 (ρ₁.base 2 + 152#64) (ρ₁.base 4 + 2304#64)
    let mPm_f := storeMem mPm i64 (ρm.base 2 + 152#64) (ρm.base 4 + 2304#64)
    let mP₂_f := storeMem mP₂ i64 (ρ₂.base 2 + 152#64) (ρ₂.base 4 + 2304#64)
    have hm1_f : (bytes (ρ₁.base 0) probBs ⋆ bytes (ρ₁.base 1) hintsBs ⋆
        cecCtxMem (ρ₁.base 2) { zsCecOuterRelocState .withKitten wh sP₁ ρ₁ dataSz with
          kissat_hdr := ρ₁.base 4 + 2304#64 } ⋆
        bytes (ρ₁.base 3) dataBs₁ ⋆ bytes (ρ₁.base 4) subBs₁) mP₁_f := by
      have h1 : (cecCtxMem (ρ₁.base 2) sP₁ ⋆ (bytes (ρ₁.base 0) probBs ⋆
          bytes (ρ₁.base 1) hintsBs ⋆ bytes (ρ₁.base 3) dataBs₁ ⋆ bytes (ρ₁.base 4) subBs₁))
          mP₁ := by fperm hm1_5
      have hst := zs_cec_store_slot19 (ρ₁.base 4 + 2304#64) h1
      rw [← hsP1_eq] at hst; fperm hst
    have hm2_f : (bytes (ρ₂.base 0) probBs ⋆ bytes (ρ₂.base 1) hintsBs ⋆
        cecCtxMem (ρ₂.base 2) { zsCecOuterRelocState .withKitten wh sP₁ ρ₂ dataSz with
          kissat_hdr := ρ₂.base 4 + 2304#64 } ⋆
        bytes (ρ₂.base 3) dataBs₁ ⋆ bytes (ρ₂.base 4) subBs₁) mP₂_f := by
      have h2 : (cecCtxMem (ρ₂.base 2) sP₂ ⋆ (bytes (ρ₂.base 0) probBs ⋆
          bytes (ρ₂.base 1) hintsBs ⋆ bytes (ρ₂.base 3) dataBs₁ ⋆ bytes (ρ₂.base 4) subBs₁))
          mP₂ := by fperm hm2_5
      have hst := zs_cec_store_slot19 (ρ₂.base 4 + 2304#64) h2
      rw [← hsP2_eq] at hst; fperm hst
    have hmm_f : (bytes (ρm.base 0) probBs ⋆ bytes (ρm.base 1) hintsBs ⋆
        cecCtxMem (ρm.base 2) { zsCecOuterRelocState .withKitten wh sP₁ ρm dataSz with
          kissat_hdr := ρm.base 4 + 2304#64 } ⋆
        bytes (ρm.base 3) dataBs₁ ⋆ bytes (ρm.base 4) subBs₁) mPm_f := by
      dsimp only at hmPm
      have h1 : (cecCtxMem (ρm.base 2) sPm ⋆ (bytes (ρm.base 0) probBs ⋆
          bytes (ρm.base 1) hintsBs ⋆ bytes (ρm.base 3) dataBs₁ ⋆ bytes (ρm.base 4) subBs₁))
          mPm := by fperm hmPm
      have hst := zs_cec_store_slot19 (ρm.base 4 + 2304#64) h1
      fperm hst
    obtain ⟨hi1m, hpk1m⟩ := zs_cecOuter_build_rel .withKitten wh
      (dataBs := dataBs₁) (subBs := subBs₁) hG1.toValidPair rfl h8h hlay1
      hpos_hi h1_kok hdata_eq1 hdata_len (by dsimp only; rw [hsz4_1]; omega) hsz3_1.symm
      (by dsimp only; rw [hsz4_1]; omega) hlen0 hlen1 hm1_f hmm_f
    obtain ⟨him2, hpkm2⟩ := zs_cecOuter_build_rel .withKitten wh
      (dataBs := dataBs₁) (subBs := subBs₁) hG2.toValidPair
      (hsz_m1 2 h2_lt) (by rw [hsz_m1 1 h1_lt]; exact h8h) hlay1
      (by rw [hsz_m1 0 h0_lt]; exact hpos_hi) h1_kok hdata_eq1 hdata_len
      (by dsimp only; rw [hsz_m1 4 h4_lt, hsz4_1]; omega)
      (by dsimp only; rw [hsz_m1 3 h3_lt, hsz3_1])
      (by dsimp only; rw [hsz_m1 4 h4_lt, hsz4_1]; omega)
      (by rw [hsz_m1 0 h0_lt]; exact hlen0) (by rw [hsz_m1 1 h1_lt]; exact hlen1) hmm_f hm2_f
    obtain ⟨_, mKm', hrm', hmk1m, hik1m⟩ :=
      zs_cecInitKitten_preKitten_reloc hG1 hpk1m hi1m hr1b (zs_cec_interpFn_not_ub_of_ok hrmb)
    obtain ⟨_, rfl⟩ := interpFn_ok_eq hrmb hrm'
    obtain ⟨_, mK₂', hr2', hmkm2, hikm2⟩ :=
      zs_cecInitKitten_preKitten_reloc hG2 hpkm2 him2 hrmb (zs_cec_interpFn_not_ub_of_ok hr2b)
    obtain ⟨_, rfl⟩ := interpFn_ok_eq hr2b hr2'
    exact ⟨hmk1m, hik1m, hmkm2, hikm2⟩

private theorem zs_cec_dataSub_eq_of_scal3 {q0a q1a q2a q0b q1b q2b : BitVec 64}
    {probBs hintsBs dataBs₁ subBs₁ dataBs₂ subBs₂ : List UInt8}
    {sP₁ sP₂ : CecCtxState} {workCap dataSz : Nat} {mP₁ mP₂ : Mem 64}
    (h240 : 240 ≤ workCap)
    (hfa0 : q0a.toNat + probBs.length < 2 ^ 64) (hfa1 : q1a.toNat + hintsBs.length < 2 ^ 64)
    (hfa2 : q2a.toNat + workCap < 2 ^ 64)
    (hfb0 : q0b.toNat + probBs.length < 2 ^ 64) (hfb1 : q1b.toNat + hintsBs.length < 2 ^ 64)
    (hfb2 : q2b.toNat + workCap < 2 ^ 64)
    (hd1 : dataBs₁.length = dataSz) (hd2 : dataBs₂.length = dataSz)
    (hs1 : subBs₁.length = workCap - 240 - dataSz) (hs2 : subBs₂.length = workCap - 240 - dataSz)
    (hle : dataSz ≤ workCap - 240)
    (hscal3 : ∀ o < workCap - 240,
      mP₁.get? (q2a + 240#64 + BitVec.ofNat 64 o) = mP₂.get? (q2b + 240#64 + BitVec.ofNat 64 o))
    (hm1 : (bytes q0a probBs ⋆ bytes q1a hintsBs ⋆ cecCtxMem q2a sP₁ ⋆
      bytes (q2a + 240#64) dataBs₁ ⋆ bytes (q2a + 240#64 + BitVec.ofNat 64 dataSz) subBs₁) mP₁)
    (hm2 : (bytes q0b probBs ⋆ bytes q1b hintsBs ⋆ cecCtxMem q2b sP₂ ⋆
      bytes (q2b + 240#64) dataBs₂ ⋆ bytes (q2b + 240#64 + BitVec.ofNat 64 dataSz) subBs₂) mP₂) :
    dataBs₁ = dataBs₂ ∧ subBs₁ = subBs₂ := by
  have h240a : (q2a + 240#64).toNat = q2a.toNat + 240 := by
    rw [BitVec.toNat_add, show (240#64 : BitVec 64).toNat = 240 from rfl,
      Nat.mod_eq_of_lt (by omega)]
  have h240b : (q2b + 240#64).toNat = q2b.toNat + 240 := by
    rw [BitVec.toNat_add, show (240#64 : BitVec 64).toNat = 240 from rfl,
      Nat.mod_eq_of_lt (by omega)]
  have hm1_4 : (bytes q0a probBs ⋆ bytes q1a hintsBs ⋆ bytes q2a (toCecCtx sP₁).toBytes ⋆
      bytes (q2a + 240#64) (dataBs₁ ++ subBs₁)) mP₁ := by
    rw [← bytesMem_eq_bytes (q2a + 240#64) (dataBs₁ ++ subBs₁) (by rw [List.length_append]; omega),
      bytesMem_append, hd1, bytesMem_eq_bytes (q2a + 240#64) dataBs₁ (by omega),
      bytesMem_eq_bytes (q2a + 240#64 + BitVec.ofNat 64 dataSz) subBs₁ (by omega),
      ← cecCtxMem_eq_bytes]
    fperm hm1
  have hm2_4 : (bytes q0b probBs ⋆ bytes q1b hintsBs ⋆ bytes q2b (toCecCtx sP₂).toBytes ⋆
      bytes (q2b + 240#64) (dataBs₂ ++ subBs₂)) mP₂ := by
    rw [← bytesMem_eq_bytes (q2b + 240#64) (dataBs₂ ++ subBs₂) (by rw [List.length_append]; omega),
      bytesMem_append, hd2, bytesMem_eq_bytes (q2b + 240#64) dataBs₂ (by omega),
      bytesMem_eq_bytes (q2b + 240#64 + BitVec.ofNat 64 dataSz) subBs₂ (by omega),
      ← cecCtxMem_eq_bytes]
    fperm hm2
  have hg1 := (zs_cec_sep4_get?_iff hfa0 hfa1
    (by rw [toCecCtx_toBytes_len]; unfold cecCtxBytesNat; omega)
    (by rw [List.length_append]; omega) hm1_4).2.2.2.2
  have hg2 := (zs_cec_sep4_get?_iff hfb0 hfb1
    (by rw [toCecCtx_toBytes_len]; unfold cecCtxBytesNat; omega)
    (by rw [List.length_append]; omega) hm2_4).2.2.2.2
  have happ : dataBs₁ ++ subBs₁ = dataBs₂ ++ subBs₂ := by
    apply List.ext_getElem (by rw [List.length_append, List.length_append]; omega)
    intro i hi _
    have hi_w : i < workCap - 240 := by rw [List.length_append] at hi; omega
    have hs := hscal3 i hi_w
    rw [hg1 i hi, hg2 i (by rw [List.length_append]; omega)] at hs
    exact Option.some.inj hs
  have hd := congrArg (List.take dataSz) happ
  have hs := congrArg (List.drop dataSz) happ
  rw [List.take_append_of_le_length (by omega), List.take_of_length_le (by omega),
    List.take_append_of_le_length (by omega), List.take_of_length_le (by omega)] at hd
  rw [List.drop_append, List.drop_append, hd1, hd2, Nat.sub_self, List.drop_zero,
    List.drop_of_length_le (by omega), List.nil_append,
    List.drop_of_length_le (by omega), List.nil_append] at hs
  exact ⟨hd, hs⟩

/-- Post-parse scalar field equality (`u32s`, `vm_ctx`, `wasm_fuel`, `sat_fuel`) and flattened
5-way byte decomposition (`dataBs₁`, `subBs₁`) agreeing across `mP₁` and `mP₂`. -/
private theorem zs_cecPostParse_eq_bufs {probBs hintsBs : List UInt8} {workCap : Nat}
    {q0 q1 q2 p0 p1 p2 : BitVec 64} {mP₁ mP₂ : Mem 64}
    (hfit : probBs.length + hintsBs.length + workCap ≤ qbe3MaxBytes) (h240 : 240 ≤ workCap)
    (hV3_1 : ZSValidPlacement zsScalar3Cfg
      (zsCustom3Placement q0 q1 q2 probBs.length hintsBs.length workCap))
    (hV3_2 : ZSValidPlacement zsScalar3Cfg
      (zsCustom3Placement p0 p1 p2 probBs.length hintsBs.length workCap))
    {sP₁ sP₂ : CecCtxState} {bP₁ bP₂ : CecBufs}
    (hscal2 : ∀ o < 240, (zsCecInitCtxDesc (hintsBs.length != 0)).isScalarByte o = true →
      mP₁.get? (q2 + BitVec.ofNat 64 o) = mP₂.get? (p2 + BitVec.ofNat 64 o))
    (hscal3 : ∀ o < workCap - 240,
      mP₁.get? (q2 + 240#64 + BitVec.ofNat 64 o) =
      mP₂.get? (p2 + 240#64 + BitVec.ofNat 64 o))
    (h1_wb : sP₁.work_base = q2)
    (h1_we : sP₁.work_end = q2 + BitVec.ofNat 64 workCap)
    (h1_pp : sP₁.prob_ptr = q0)
    (h1_hp : sP₁.hints_ptr = if hintsBs.length != 0 then q1 else 0#64)
    (h1_kok : sP₁.kitten_ok = 0#32) (hlay1 : CecLayoutInv sP₁ bP₁)
    (hmP₁ : (cecArenaMem sP₁ bP₁ ⋆ bytesMem q0 probBs ⋆ bytesMem q1 hintsBs) mP₁)
    (h2_wb : sP₂.work_base = p2)
    (h2_we : sP₂.work_end = p2 + BitVec.ofNat 64 workCap)
    (h2_pp : sP₂.prob_ptr = p0)
    (h2_hp : sP₂.hints_ptr = if hintsBs.length != 0 then p1 else 0#64)
    (h2_kok : sP₂.kitten_ok = 0#32) (hlay2 : CecLayoutInv sP₂ bP₂)
    (hmP₂ : (cecArenaMem sP₂ bP₂ ⋆ bytesMem p0 probBs ⋆ bytesMem p1 hintsBs) mP₂) :
    ∃ (subBs₁ : List UInt8) (dataSz subAvail : Nat),
      let dataBs₁ := zsCecDataBytes bP₁
      dataBs₁.length = dataSz ∧ subBs₁.length = subAvail ∧
      dataSz ≤ workCap - 240 ∧ dataSz % 8 = 0 ∧ subAvail = workCap - 240 - dataSz ∧
      sP₁.work_end.toNat = q2.toNat + workCap ∧
      sP₁.work_end.toNat - sP₁.sub_work.toNat = subAvail ∧
      sP₂.work_end.toNat - sP₂.sub_work.toNat = subAvail ∧
      dataSz = 8 * sP₁.orig_len.toNat + 8 * sP₁.new_cap.toNat + 4 * sP₁.orig_len.toNat +
        bP₁.subPad.length + 4 * sP₁.ht_cap.toNat + 8 * sP₁.n_out.toNat + 12 * sP₁.new_cap.toNat +
        16 + sP₁.dimacs_cap.toNat ∧
      dataSz = 8 * sP₂.orig_len.toNat + 8 * sP₂.new_cap.toNat + 4 * sP₂.orig_len.toNat +
        bP₂.subPad.length + 4 * sP₂.ht_cap.toNat + 8 * sP₂.n_out.toNat + 12 * sP₂.new_cap.toNat +
        16 + sP₂.dimacs_cap.toNat ∧
      (sP₁.n_pi = sP₂.n_pi ∧ sP₁.n_gates = sP₂.n_gates ∧ sP₁.orig_len = sP₂.orig_len ∧
        sP₁.n_out = sP₂.n_out ∧ sP₁.n_ops = sP₂.n_ops ∧ sP₁.cur = sP₂.cur ∧
        sP₁.new_len = sP₂.new_len ∧ sP₁.new_cap = sP₂.new_cap ∧ sP₁.ht_cap = sP₂.ht_cap ∧
        sP₁.dimacs_cap = sP₂.dimacs_cap ∧ sP₁.kitten_max_v = sP₂.kitten_max_v ∧
        sP₁.out_ok = sP₂.out_ok ∧ sP₁.cex_found = sP₂.cex_found ∧
        sP₁.vm_ctx = sP₂.vm_ctx ∧ sP₁.wasm_fuel = sP₂.wasm_fuel ∧
        sP₁.sat_fuel = sP₂.sat_fuel) ∧
      cecFullMem sP₁ bP₁ probBs hintsBs mP₁ ∧
      cecFullMem sP₂ bP₂ probBs hintsBs mP₂ ∧
      (bytes q0 probBs ⋆ bytes q1 hintsBs ⋆
        cecCtxMem q2 sP₁ ⋆ bytes (q2 + 240#64) dataBs₁ ⋆
        bytes ((q2 + 240#64) + BitVec.ofNat 64 dataSz) subBs₁) mP₁ ∧
      (bytes p0 probBs ⋆ bytes p1 hintsBs ⋆
        cecCtxMem p2 sP₂ ⋆ bytes (p2 + 240#64) dataBs₁ ⋆
        bytes ((p2 + 240#64) + BitVec.ofNat 64 dataSz) subBs₁) mP₂ := by
  let wh := hintsBs.length != 0
  have hfit_all : probBs.length < 2 ^ 64 ∧ hintsBs.length < 2 ^ 64 ∧ workCap < 2 ^ 64 := by
    unfold qbe3MaxBytes at hfit; omega
  have hf1_0 : q0.toNat + probBs.length < 2 ^ 64 := hV3_1.fits 0 (by decide)
  have hf1_1 : q1.toNat + hintsBs.length < 2 ^ 64 := hV3_1.fits 1 (by decide)
  have hf1_2 : q2.toNat + workCap < 2 ^ 64 := hV3_1.fits 2 (by decide)
  have hf2_0 : p0.toNat + probBs.length < 2 ^ 64 := hV3_2.fits 0 (by decide)
  have hf2_1 : p1.toNat + hintsBs.length < 2 ^ 64 := hV3_2.fits 1 (by decide)
  have hf2_2 : p2.toNat + workCap < 2 ^ 64 := hV3_2.fits 2 (by decide)
  have hca1 := by
    unfold cecArenaMem at hmP₁; rw [h1_wb] at hmP₁; repeat rw [sep_assoc] at hmP₁
    exact hmP₁
  have hca2 := by
    unfold cecArenaMem at hmP₂; rw [h2_wb] at hmP₂; repeat rw [sep_assoc] at hmP₂
    exact hmP₂
  have hu32_eq : ∀ j (hj : j < 14), sP₁.u32s[j]'hj = sP₂.u32s[j]'hj := by
    intro j hj
    have hsc_184 : ∀ k < 4, (zsCecInitCtxDesc wh).isScalarByte (184 + 4 * j + k) = true := by
      intro k hk
      have hall : ∀ w, ((List.range 56).all fun t =>
          (zsCecInitCtxDesc w).isScalarByte (184 + t)) = true := by
        intro w; cases w <;> t_kernel_rfl
      have h1 := List.all_eq_true.mp (hall wh) (4 * j + k) (List.mem_range.mpr (by omega))
      rwa [show 184 + (4 * j + k) = 184 + 4 * j + k by omega] at h1
    exact zs_cec_loadVal_u32_eq (fun k hk => hscal2 (184 + 4 * j + k) (by omega) (hsc_184 k hk))
      (zs_cecCtx_load_u32 j hj hca1) (zs_cecCtx_load_u32 j hj hca2)
  have h_npi := hu32_eq 0 (by decide); have h_ng := hu32_eq 1 (by decide)
  have h_ol := hu32_eq 2 (by decide); have h_no := hu32_eq 3 (by decide)
  have h_nops := hu32_eq 4 (by decide); have h_cur := hu32_eq 5 (by decide)
  have h_nl := hu32_eq 6 (by decide); have h_nc := hu32_eq 7 (by decide)
  have h_htc := hu32_eq 8 (by decide); have h_dc := hu32_eq 9 (by decide)
  have h_kmv := hu32_eq 11 (by decide); have h_oo := hu32_eq 12 (by decide)
  have h_cf := hu32_eq 13 (by decide)
  simp only [CecCtxState.u32s, List.getElem_cons_zero, List.getElem_cons_succ] at h_npi h_ng h_ol
  simp only [CecCtxState.u32s, List.getElem_cons_zero, List.getElem_cons_succ] at h_no h_nops h_cur
  simp only [CecCtxState.u32s, List.getElem_cons_zero, List.getElem_cons_succ] at h_nl h_nc h_htc
  simp only [CecCtxState.u32s, List.getElem_cons_zero, List.getElem_cons_succ] at h_dc h_kmv h_oo
  simp only [CecCtxState.u32s, List.getElem_cons_zero, List.getElem_cons_succ] at h_cf
  have hvm_eq : sP₁.vm_ctx = sP₂.vm_ctx ∧ sP₁.wasm_fuel = sP₂.wasm_fuel ∧
      sP₁.sat_fuel = sP₂.sat_fuel := by
    have hsc_160 : ∀ q, 20 ≤ q → q < 23 → ∀ k < 8,
        (zsCecInitCtxDesc wh).isScalarByte (8 * q + k) = true := by
      intro q hq1 hq2 k hk
      have hall : ∀ w, ((List.range 24).all fun t =>
          (zsCecInitCtxDesc w).isScalarByte (160 + t)) = true := by
        intro w; cases w <;> t_kernel_rfl
      have h1 := List.all_eq_true.mp (hall wh) (8 * (q - 20) + k) (List.mem_range.mpr (by omega))
      rwa [show 160 + (8 * (q - 20) + k) = 8 * q + k by omega] at h1
    refine ⟨zs_cec_loadVal_u64_eq
        (fun k hk => hscal2 _ (by omega) (hsc_160 20 (by decide) (by decide) k hk))
        (zs_cecCtx_load_u64 20 (by decide) hca1) (zs_cecCtx_load_u64 20 (by decide) hca2),
      zs_cec_loadVal_u64_eq
        (fun k hk => hscal2 _ (by omega) (hsc_160 21 (by decide) (by decide) k hk))
        (zs_cecCtx_load_u64 21 (by decide) hca1) (zs_cecCtx_load_u64 21 (by decide) hca2),
      zs_cec_loadVal_u64_eq
        (fun k hk => hscal2 _ (by omega) (hsc_160 22 (by decide) (by decide) k hk))
        (zs_cecCtx_load_u64 22 (by decide) hca1) (zs_cecCtx_load_u64 22 (by decide) hca2)⟩
  let dataBs₁ := zsCecDataBytes bP₁
  let dataBs₂ := zsCecDataBytes bP₂
  let dataSz := dataBs₁.length
  have hdata_eq1 : dataSz = 8 * sP₁.orig_len.toNat + 8 * sP₁.new_cap.toNat +
      4 * sP₁.orig_len.toNat + bP₁.subPad.length + 4 * sP₁.ht_cap.toNat + 8 * sP₁.n_out.toNat +
      12 * sP₁.new_cap.toNat + 16 + sP₁.dimacs_cap.toNat := by
    dsimp only [dataSz, dataBs₁]; rw [zsCecDataBytes_length]
    rcases hlay1 with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
      l1, l2, l3, l4, l5, l6, l7, l8, l9, l10⟩
    rw [l1, l2, l3, l4, l5, l6, l7, l8, l9, l10]; omega
  have hdata_eq2' : dataSz = 8 * sP₂.orig_len.toNat + 8 * sP₂.new_cap.toNat +
      4 * sP₂.orig_len.toNat + bP₂.subPad.length + 4 * sP₂.ht_cap.toNat +
      8 * sP₂.n_out.toNat + 12 * sP₂.new_cap.toNat + 16 + sP₂.dimacs_cap.toNat := by
    rcases hlay1 with ⟨_, _, _, _, hp1, _⟩
    rcases hlay2 with ⟨_, _, _, _, hp2, _⟩
    rw [hdata_eq1, hp1, hp2, h_ol, h_nc, h_htc, h_no, h_dc]
  have hdata_eq2 : dataBs₂.length = dataSz := by
    dsimp only [dataBs₂]; rw [zsCecDataBytes_length, hdata_eq2']
    rcases hlay2 with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
      l1, l2, l3, l4, l5, l6, l7, l8, l9, l10⟩
    rw [l1, l2, l3, l4, l5, l6, l7, l8, l9, l10]; omega
  have hwe1_tn : sP₁.work_end.toNat = q2.toNat + workCap := by
    rw [h1_we, BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
      Nat.mod_eq_of_lt (by omega)]
  have hwe2_tn : sP₂.work_end.toNat = p2.toNat + workCap := by
    rw [h2_we, BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
      Nat.mod_eq_of_lt (by omega)]
  have hsw1_tn : sP₁.sub_work.toNat = q2.toNat + 240 + dataSz := by
    have := hlay1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    rw [h1_wb] at this; unfold cecCtxBytesNat at this; omega
  have hsw2_tn : sP₂.sub_work.toNat = p2.toNat + 240 + dataSz := by
    have := hlay2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    rw [h2_wb] at this; unfold cecCtxBytesNat at this; omega
  have hsw1_lt : sP₁.sub_work.toNat < sP₁.work_end.toNat :=
    hlay1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hdata_le_wc : dataSz ≤ workCap - 240 := by omega
  have hdata8 : dataSz % 8 = 0 := by
    rcases hlay1 with ⟨_, hnc2, hht2, hdm8, hp1, _⟩; omega
  let subAvail := workCap - 240 - dataSz
  have hsub1_eq : sP₁.work_end.toNat - sP₁.sub_work.toNat = subAvail := by omega
  have hsub2_eq : sP₂.work_end.toNat - sP₂.sub_work.toNat = subAvail := by omega
  have hhints_mem1 : bytesMem sP₁.hints_ptr hintsBs = bytesMem q1 hintsBs := by
    by_cases h0 : hintsBs.length = 0
    · have hemp : hintsBs = [] := List.eq_nil_of_length_eq_zero h0
      rw [hemp, bytesMem_nil, bytesMem_nil]
    · have ht : (hintsBs.length != 0) = true := by simp [h0]
      rw [h1_hp, ht]; rfl
  have hhints_mem2 : bytesMem sP₂.hints_ptr hintsBs = bytesMem p1 hintsBs := by
    by_cases h0 : hintsBs.length = 0
    · have hemp : hintsBs = [] := List.eq_nil_of_length_eq_zero h0
      rw [hemp, bytesMem_nil, bytesMem_nil]
    · have ht : (hintsBs.length != 0) = true := by simp [h0]
      rw [h2_hp, ht]; rfl
  have hmP₁_full : cecFullMem sP₁ bP₁ probBs hintsBs mP₁ := by
    unfold cecFullMem; rw [h1_pp, hhints_mem1]; exact hmP₁
  have hmP₂_full : cecFullMem sP₂ bP₂ probBs hintsBs mP₂ := by
    unfold cecFullMem; rw [h2_pp, hhints_mem2]; exact hmP₂
  obtain ⟨subBs₁, hsub1_len, hm1_5⟩ := zs_cec_arena_split_bytes hlay1 h1_kok
    (by change dataSz ≤ 2 ^ 64; omega) (by omega) (by omega) (by omega) hmP₁_full
  obtain ⟨subBs₂, hsub2_len, hm2_5⟩ := zs_cec_arena_split_bytes hlay2 h2_kok
    (by change dataBs₂.length ≤ 2 ^ 64; omega) (by omega) (by omega) (by omega) hmP₂_full
  have hhints_b1 : bytes sP₁.hints_ptr hintsBs = bytes q1 hintsBs := by
    rw [← bytesMem_eq_bytes _ _ (by omega), hhints_mem1, bytesMem_eq_bytes _ _ (by omega)]
  have hhints_b2 : bytes sP₂.hints_ptr hintsBs = bytes p1 hintsBs := by
    rw [← bytesMem_eq_bytes _ _ (by omega), hhints_mem2, bytesMem_eq_bytes _ _ (by omega)]
  have horig1 : sP₁.orig_aig = q2 + 240#64 := by rw [hlay1.2.2.2.2.2.1, h1_wb]; rfl
  have horig2 : sP₂.orig_aig = p2 + 240#64 := by rw [hlay2.2.2.2.2.2.1, h2_wb]; rfl
  have hsw1_add : sP₁.sub_work = (q2 + 240#64) + BitVec.ofNat 64 dataSz := by
    apply BitVec.eq_of_toNat_eq
    rw [hsw1_tn, BitVec.toNat_add, BitVec.toNat_add, show (240#64 : BitVec 64).toNat = 240 from rfl,
      BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega),
      Nat.mod_eq_of_lt (by omega)]
  have hsw2_add : sP₂.sub_work = (p2 + 240#64) + BitVec.ofNat 64 dataSz := by
    apply BitVec.eq_of_toNat_eq
    rw [hsw2_tn, BitVec.toNat_add, BitVec.toNat_add, show (240#64 : BitVec 64).toNat = 240 from rfl,
      BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega),
      Nat.mod_eq_of_lt (by omega)]
  rw [h1_pp, hhints_b1, h1_wb, horig1, hsw1_add] at hm1_5
  rw [h2_pp, hhints_b2, h2_wb, horig2, hsw2_add] at hm2_5
  obtain ⟨hd_eq, hs_eq⟩ := zs_cec_dataSub_eq_of_scal3 h240 (by omega) (by omega) hf1_2
    (by omega) (by omega) hf2_2 rfl hdata_eq2 (by omega) (by omega) hdata_le_wc hscal3 hm1_5 hm2_5
  change (bytes p0 probBs ⋆ bytes p1 hintsBs ⋆ cecCtxMem p2 sP₂ ⋆
    bytes (p2 + 240#64) dataBs₂ ⋆
    bytes ((p2 + 240#64) + BitVec.ofNat 64 dataSz) subBs₂) mP₂ at hm2_5
  rw [← hd_eq, ← hs_eq] at hm2_5
  exact ⟨subBs₁, dataSz, subAvail, rfl, by omega, hdata_le_wc, hdata8, rfl, hwe1_tn, hsub1_eq,
    hsub2_eq, hdata_eq1, hdata_eq2',
    ⟨h_npi, h_ng, h_ol, h_no, h_nops, h_cur, h_nl, h_nc, h_htc, h_dc, h_kmv, h_oo, h_cf,
      hvm_eq.1, hvm_eq.2.1, hvm_eq.2.2⟩, hmP₁_full, hmP₂_full, hm1_5, hm2_5⟩

/-- Chains `cec_init_kitten` + `cec_run_ctx` across `ρ₁ → ρm → ρ₂` for all 3 workspace modes
(`.noKissat`, `.kissatOnly`, `.withKitten`). -/
private theorem zs_cecInitKitten_and_runCtx_reloc {probBs hintsBs : List UInt8} {workCap : Nat}
    {q0 q1 q2 p0 p1 p2 : BitVec 64} {mP₁ mP₂ : Mem 64}
    (hfit : probBs.length + hintsBs.length + workCap ≤ qbe3MaxBytes) (h240 : 240 ≤ workCap)
    (hV3_1 : ZSValidPlacement zsScalar3Cfg
      (zsCustom3Placement q0 q1 q2 probBs.length hintsBs.length workCap))
    (hV3_2 : ZSValidPlacement zsScalar3Cfg
      (zsCustom3Placement p0 p1 p2 probBs.length hintsBs.length workCap))
    (hhintsOk : hintsBs.length = 0 ∨
      (8 ≤ hintsBs.length ∧ (rd32At hintsBs 0).toBitVec = 843597123#32))
    {sP₁ sP₂ : CecCtxState} {bP₁ bP₂ : CecBufs} {orig₁ ng₁ orig₂ ng₂ : Aig}
    {outs₁ outs₂ : List (UInt32 × UInt32)}
    (hscal2 : ∀ o < 240, (zsCecInitCtxDesc (hintsBs.length != 0)).isScalarByte o = true →
      mP₁.get? (q2 + BitVec.ofNat 64 o) = mP₂.get? (p2 + BitVec.ofNat 64 o))
    (hscal3 : ∀ o < workCap - 240,
      mP₁.get? (q2 + 240#64 + BitVec.ofNat 64 o) =
      mP₂.get? (p2 + 240#64 + BitVec.ofNat 64 o))
    (hpos_eq : sP₁.pos_ptr.toNat - sP₁.prob_ptr.toNat = sP₂.pos_ptr.toNat - sP₂.prob_ptr.toNat ∧
      sP₁.prob_ptr.toNat ≤ sP₁.pos_ptr.toNat ∧ sP₁.pos_ptr.toNat ≤ sP₁.prob_end.toNat ∧
      sP₂.prob_ptr.toNat ≤ sP₂.pos_ptr.toNat)
    (h1_wb : sP₁.work_base = q2)
    (h1_we : sP₁.work_end = q2 + BitVec.ofNat 64 workCap)
    (h1_pp : sP₁.prob_ptr = q0)
    (h1_pe : sP₁.prob_end = q0 + BitVec.ofNat 64 probBs.length)
    (h1_hp : sP₁.hints_ptr = if hintsBs.length != 0 then q1 else 0#64)
    (h1_hpos : sP₁.hints_pos = if hintsBs.length != 0 then q1 + 8#64 else 0#64)
    (h1_he : sP₁.hints_end =
      if hintsBs.length != 0 then q1 + BitVec.ofNat 64 hintsBs.length else 0#64)
    (h_kh : sP₁.kissat_hdr = sP₂.kissat_hdr) (h1_kok : sP₁.kitten_ok = 0#32)
    (h1_oo : sP₁.out_ok = 0#32) (h1_cf : sP₁.cex_found = 0#32)
    (h1_mi : CecModelInv sP₁ bP₁ orig₁ ng₁ outs₁)
    (h1_sok : SubstOk orig₁ ng₁ (bP₁.sub.map UInt32.ofBitVec).toArray sP₁.cur.toNat)
    (h1_pr : parseCecProb probBs = some ⟨orig₁, outs₁⟩)
    (h1_le : sP₁.orig_len.toNat ≤ sP₁.new_cap.toNat)
    (hmP₁ : (cecArenaMem sP₁ bP₁ ⋆ bytesMem q0 probBs ⋆ bytesMem q1 hintsBs) mP₁)
    (h2_wb : sP₂.work_base = p2)
    (h2_we : sP₂.work_end = p2 + BitVec.ofNat 64 workCap)
    (h2_pp : sP₂.prob_ptr = p0)
    (h2_pe : sP₂.prob_end = p0 + BitVec.ofNat 64 probBs.length)
    (h2_hp : sP₂.hints_ptr = if hintsBs.length != 0 then p1 else 0#64)
    (h2_hpos : sP₂.hints_pos = if hintsBs.length != 0 then p1 + 8#64 else 0#64)
    (h2_he : sP₂.hints_end =
      if hintsBs.length != 0 then p1 + BitVec.ofNat 64 hintsBs.length else 0#64)
    (h2_kok : sP₂.kitten_ok = 0#32)
    (h2_mi : CecModelInv sP₂ bP₂ orig₂ ng₂ outs₂)
    (h2_sok : SubstOk orig₂ ng₂ (bP₂.sub.map UInt32.ofBitVec).toArray sP₂.cur.toNat)
    (h2_le : sP₂.orig_len.toNat ≤ sP₂.new_cap.toNat)
    (hmP₂ : (cecArenaMem sP₂ bP₂ ⋆ bytesMem p0 probBs ⋆ bytesMem p1 hintsBs) mP₂) :
    ∃ (okK₁ okK₂ : Bool) (fk₁ fk₂ fr₁ fr₂ : Nat) (rc : BitVec 64)
      (mK₁ mK₂ mR₁ mR₂ : Mem 64),
      interpFn cecLinkedMod fk₁ zsCecFnInitKitten (q2, ()) mP₁ = .ok (okK₁, ()) mK₁ ∧
      interpFn cecLinkedMod fr₁ zsCecFnRunCtx (q2, ()) mK₁ = .ok (rc, ()) mR₁ ∧
      interpFn cecLinkedMod fk₂ zsCecFnInitKitten (p2, ()) mP₂ = .ok (okK₂, ()) mK₂ ∧
      interpFn cecLinkedMod fr₂ zsCecFnRunCtx (p2, ()) mK₂ = .ok (rc, ()) mR₂ := by
  let wh := hintsBs.length != 0
  have hlen0 : probBs.length = probBs.length := rfl
  have hlen1 : hintsBs.length = hintsBs.length := rfl
  have hfit_all : probBs.length < 2 ^ 64 ∧ hintsBs.length < 2 ^ 64 ∧ workCap < 2 ^ 64 := by
    unfold qbe3MaxBytes at hfit; omega
  have h8h : wh = true → 8 ≤ hintsBs.length := by
    intro hw; rcases hhintsOk with hz | ⟨h8, _⟩
    · simp [wh, hz] at hw
    · exact h8
  have hwh_emp : hintsBs.isEmpty = !wh := by
    by_cases h : hintsBs.length = 0
    · have hemp : hintsBs = [] := List.eq_nil_of_length_eq_zero h
      simp [hemp, wh]
    · have hne : hintsBs ≠ [] := fun he => h (by rw [he]; rfl)
      have hne' : hintsBs.isEmpty = false := by
        cases hh : hintsBs with
        | nil => exact False.elim (hne hh)
        | cons _ _ => rfl
      simp [hne', wh, h]
  have hf1_0 : q0.toNat + probBs.length < 2 ^ 64 := hV3_1.fits 0 (by decide)
  have hf1_2 : q2.toNat + workCap < 2 ^ 64 := hV3_1.fits 2 (by decide)
  have hlay1 := h1_mi.1
  have hlay2 := h2_mi.1
  let dataBs₁ := zsCecDataBytes bP₁
  obtain ⟨subBs₁, dataSz, subAvail, hdata_len, hsub1_len, hdata_le_wc, hdata8, hsub_avail_eq,
      hwe1_tn, hsub1_eq, hsub2_eq, hdata_eq1, hdata_eq2',
      ⟨h_npi, h_ng, h_ol, h_no, h_nops, h_cur, h_nl, h_nc, h_htc, h_dc, h_kmv, h_oo, h_cf,
        h_vm, h_wf, h_sf⟩, hmP₁_full, hmP₂_full, hm1_5, hm2_5⟩ :=
    zs_cecPostParse_eq_bufs hfit h240 hV3_1 hV3_2 hscal2 hscal3 h1_wb h1_we h1_pp h1_hp h1_kok
      hlay1 hmP₁ h2_wb h2_we h2_pp h2_hp h2_kok hlay2 hmP₂
  have hdl : dataBs₁.length = dataSz := hdata_len
  -- Select mode & build 4/5-region outer placements `ρ₁`, `ρ₂`, and mid `ρm`.
  obtain ⟨mode, hmode_eq⟩ : ∃ m : ZSCecMode, m = zsCecOuterMode subAvail := ⟨_, rfl⟩
  let dimOff := dataSz - sP₁.dimacs_cap.toNat
  let ρ₁ := zsCecOuterPlacement mode q0 q1 q2 probBs.length hintsBs.length workCap dataSz
  let ρ₂ := zsCecOuterPlacement mode p0 p1 p2 probBs.length hintsBs.length workCap dataSz
  have hmode_sz :
      (fun m0 => match m0 with | .noKissat => True | _ => 3456 ≤ workCap - 240 - dataSz) mode := by
    cases mode with
    | noKissat => trivial
    | kissatOnly =>
      dsimp only [zsCecOuterMode] at hmode_eq
      split at hmode_eq; · cases hmode_eq
      · omega
    | withKitten =>
      dsimp only [zsCecOuterMode] at hmode_eq
      split at hmode_eq; · cases hmode_eq
      · omega
  have hV₁ := zsCecOuterPlacement_valid mode wh h240 hdata_le_wc hdata8 hmode_sz hV3_1
  have hV₂ := zsCecOuterPlacement_valid mode wh h240 hdata_le_wc hdata8 hmode_sz hV3_2
  have hnum_le : (zsCecOuterCfg mode wh).numRegions ≤ 16 := by cases mode <;> cases wh <;> decide
  have hsz12 : ∀ r < (zsCecOuterCfg mode wh).numRegions, ρ₁.size r = ρ₂.size r := fun r hr => by
    match r, hr with
    | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ => rfl
    | k + 5, hr =>
      have h5 : (zsCecOuterCfg mode wh).numRegions ≤ 5 := by cases mode <;> cases wh <;> decide
      exact False.elim (Nat.not_lt.mpr (Nat.le_trans h5 (Nat.le_add_left 5 k)) hr)
  obtain ⟨ρm, hVm, hsz_m1, _, _, _, _, _, hG1, hG2⟩ :=
    ZSGoodPair.exists_mid hnum_le hV₁ hV₂ hsz12
  have hsz_1m : ∀ r < (zsCecOuterCfg mode wh).numRegions, ρ₁.size r = ρm.size r :=
    fun r hr => (hsz_m1 r hr).symm
  have h0_lt : 0 < (zsCecOuterCfg mode wh).numRegions := by cases mode <;> cases wh <;> decide
  have h1_lt : 1 < (zsCecOuterCfg mode wh).numRegions := by cases mode <;> cases wh <;> decide
  have h2_lt : 2 < (zsCecOuterCfg mode wh).numRegions := by cases mode <;> cases wh <;> decide
  have h3_lt : 3 < (zsCecOuterCfg mode wh).numRegions := by cases mode <;> cases wh <;> decide
  -- Build relocated `sPm` and `mPm` on `ρm`!
  let sPm := zsCecOuterRelocState mode wh sP₁ ρm dataSz
  let midPred : ZSCecMode → Mem 64 → Prop := fun m0 mPm =>
    let s0 := zsCecOuterRelocState m0 wh sP₁ ρm dataSz
    match m0 with
    | .noKissat =>
      (bytes (ρm.base 0) probBs ⋆ bytes (ρm.base 1) hintsBs ⋆
        cecCtxMem (ρm.base 2) s0 ⋆ bytes (ρm.base 3) (dataBs₁ ++ subBs₁)) mPm
    | _ =>
      (bytes (ρm.base 0) probBs ⋆ bytes (ρm.base 1) hintsBs ⋆
        cecCtxMem (ρm.base 2) s0 ⋆ bytes (ρm.base 3) dataBs₁ ⋆ bytes (ρm.base 4) subBs₁) mPm
  have hmPm_ex : ∃ mPm : Mem 64,
      midPred mode mPm ∧
      (bytes (ρm.base 0) probBs ⋆ bytes (ρm.base 1) hintsBs ⋆
        cecCtxMem (ρm.base 2) sPm ⋆ bytes sPm.orig_aig dataBs₁ ⋆ bytes sPm.sub_work subBs₁) mPm ∧
      sPm.work_end.toNat - sPm.sub_work.toNat = subAvail := by
    cases mode with
    | noKissat =>
      have hs3 : ρm.size 3 = workCap - 240 := by
        rw [← hsz_1m 3 h3_lt]; rfl
      obtain ⟨mPm, hmPm⟩ := zs_cec_mk_sep4 hVm (by cases wh <;> decide)
        (l0 := probBs) (l1 := hintsBs) (l2 := (toCecCtx sPm).toBytes) (l3 := dataBs₁ ++ subBs₁)
        (by rw [← hsz_1m 0 h0_lt]; exact hlen0)
        (by rw [← hsz_1m 1 h1_lt]; exact hlen1)
        (by rw [← hsz_1m 2 h2_lt]; exact toCecCtx_toBytes_len sPm)
        (by rw [hs3, List.length_append, hdl]; omega)
      have hmPm_c : (bytes (ρm.base 0) probBs ⋆ bytes (ρm.base 1) hintsBs ⋆
          cecCtxMem (ρm.base 2) sPm ⋆ bytes (ρm.base 3) (dataBs₁ ++ subBs₁)) mPm := by
        rwa [cecCtxMem_eq_bytes]
      refine ⟨mPm, hmPm_c, ?_, ?_⟩
      · change (bytes (ρm.base 0) probBs ⋆ bytes (ρm.base 1) hintsBs ⋆ cecCtxMem (ρm.base 2) sPm ⋆
          bytes (ρm.base 3) dataBs₁ ⋆ bytes (ρm.base 3 + BitVec.ofNat 64 dataSz) subBs₁) mPm
        rw [← bytesMem_eq_bytes (ρm.base 3) (dataBs₁ ++ subBs₁)
            (by rw [List.length_append, hdl]; omega),
          bytesMem_append, hdl, bytesMem_eq_bytes (ρm.base 3) dataBs₁ (by rw [hdl]; omega),
          bytesMem_eq_bytes (ρm.base 3 + BitVec.ofNat 64 dataSz) subBs₁ (by omega)] at hmPm_c
        fperm hmPm_c
      · change (ρm.base 3 + BitVec.ofNat 64 (ρm.size 3)).toNat -
            (ρm.base 3 + BitVec.ofNat 64 dataSz).toNat = subAvail
        rw [hVm.add_ofNat_toNat h3_lt (Nat.le_refl _),
          hVm.add_ofNat_toNat h3_lt (by omega), hs3]; omega
    | kissatOnly =>
      have h4_lt : 4 < (zsCecOuterCfg .kissatOnly wh).numRegions := by cases wh <;> decide
      have hs3 : ρm.size 3 = dataSz := by rw [← hsz_1m 3 h3_lt]; rfl
      have hs4 : ρm.size 4 = subAvail := by
        rw [← hsz_1m 4 h4_lt]; change workCap - 240 - dataSz = subAvail; omega
      obtain ⟨mPm, hmPm⟩ := zs_cec_mk_sep5 hVm (by cases wh <;> decide)
        (l0 := probBs) (l1 := hintsBs) (l2 := (toCecCtx sPm).toBytes) (l3 := dataBs₁) (l4 := subBs₁)
        (by rw [← hsz_1m 0 h0_lt]; exact hlen0)
        (by rw [← hsz_1m 1 h1_lt]; exact hlen1)
        (by rw [← hsz_1m 2 h2_lt]; exact toCecCtx_toBytes_len sPm)
        (by rw [hs3]; exact hdl)
        (by rw [hs4]; exact hsub1_len)
      have hmPm_c : (bytes (ρm.base 0) probBs ⋆ bytes (ρm.base 1) hintsBs ⋆
          cecCtxMem (ρm.base 2) sPm ⋆ bytes (ρm.base 3) dataBs₁ ⋆
          bytes (ρm.base 4) subBs₁) mPm := by
        rwa [cecCtxMem_eq_bytes]
      refine ⟨mPm, hmPm_c, hmPm_c, ?_⟩
      change (ρm.base 4 + BitVec.ofNat 64 (ρm.size 4)).toNat - (ρm.base 4).toNat = subAvail
      rw [hVm.add_ofNat_toNat h4_lt (Nat.le_refl _), hs4]; omega
    | withKitten =>
      have h4_lt : 4 < (zsCecOuterCfg .withKitten wh).numRegions := by cases wh <;> decide
      have hs3 : ρm.size 3 = dataSz := by rw [← hsz_1m 3 h3_lt]; rfl
      have hs4 : ρm.size 4 = subAvail := by
        rw [← hsz_1m 4 h4_lt]; change workCap - 240 - dataSz = subAvail; omega
      obtain ⟨mPm, hmPm⟩ := zs_cec_mk_sep5 hVm (by cases wh <;> decide)
        (l0 := probBs) (l1 := hintsBs) (l2 := (toCecCtx sPm).toBytes) (l3 := dataBs₁) (l4 := subBs₁)
        (by rw [← hsz_1m 0 h0_lt]; exact hlen0)
        (by rw [← hsz_1m 1 h1_lt]; exact hlen1)
        (by rw [← hsz_1m 2 h2_lt]; exact toCecCtx_toBytes_len sPm)
        (by rw [hs3]; exact hdl)
        (by rw [hs4]; exact hsub1_len)
      have hmPm_c : (bytes (ρm.base 0) probBs ⋆ bytes (ρm.base 1) hintsBs ⋆
          cecCtxMem (ρm.base 2) sPm ⋆ bytes (ρm.base 3) dataBs₁ ⋆
          bytes (ρm.base 4) subBs₁) mPm := by
        rwa [cecCtxMem_eq_bytes]
      refine ⟨mPm, hmPm_c, hmPm_c, ?_⟩
      change (ρm.base 4 + BitVec.ofNat 64 (ρm.size 4)).toNat - (ρm.base 4).toNat = subAvail
      rw [hVm.add_ofNat_toNat h4_lt (Nat.le_refl _), hs4]; omega
  obtain ⟨mPm, hmPm, hmPm_5, hswm_eq⟩ := hmPm_ex
  -- Reconstruct `cecFullMem sPm bP₁ probBs hintsBs mPm` and `CecSeparatedSafe` on `mPm`!
  have hdata_le_r3_1 : dataSz ≤ ρ₁.size 3 := by
    cases mode with
    | noKissat => exact hdata_le_wc
    | kissatOnly | withKitten => exact Nat.le_refl _
  have hsafe_m : CecSeparatedSafe sPm bP₁ probBs hintsBs orig₁ ng₁ outs₁ :=
    zsCecOuterRelocState_sepSafe mode wh hVm (by rw [← hsz_1m 1 h1_lt]; exact hlen1) hwh_emp
      (by rw [← hsz_1m 1 h1_lt]; exact h8h)
      (by rw [← hsz_1m 3 h3_lt]; exact hdata_le_r3_1) hdata_eq1 h1_mi h1_sok h1_le
  have hmPm_full : cecFullMem sPm bP₁ probBs hintsBs mPm := by
    have hdlm := zsCecOuterRelocState_dataLayout mode wh (ρ := ρm) (dataSz := dataSz) hlay1
    have hkb : (sPm.kitten_ok != 0#32) = false := by
      change (sP₁.kitten_ok != 0#32) = false; simp [h1_kok]
    have hhm : bytesMem sPm.hints_ptr hintsBs = bytesMem (ρm.base 1) hintsBs := by
      by_cases h0 : hintsBs.length = 0
      · have hemp : hintsBs = [] := List.eq_nil_of_length_eq_zero h0
        rw [hemp, bytesMem_nil, bytesMem_nil]
      · have ht : wh = true := by simp [wh, h0]
        change bytesMem (if wh then ρm.base 1 else 0#64) hintsBs = _; rw [ht]; rfl
    unfold cecFullMem cecArenaMem cecSubWorkMem
    rw [hkb]; simp only [Bool.false_eq_true, ↓reduceIte]
    rw [show sPm.work_base = ρm.base 2 from rfl, show sPm.prob_ptr = ρm.base 0 from rfl, hhm,
      bytesMem_eq_bytes (ρm.base 0) probBs (by omega),
      bytesMem_eq_bytes (ρm.base 1) hintsBs (by omega)]
    have hraw : ∀ m', bytes sPm.sub_work subBs₁ m' →
        cecSubWorkRaw sPm.sub_work (sPm.work_end.toNat - sPm.sub_work.toNat) m' := fun _ hm' =>
      ⟨subBs₁, by omega, by rwa [bytesMem_eq_bytes sPm.sub_work subBs₁ (by omega)]⟩
    have hmPm_d : ((array64 sPm.orig_aig bP₁.origW ⋆ array64 sPm.new_aig bP₁.newW ⋆
        array (t := i32) sPm.subst bP₁.sub ⋆
        bytesMem (sPm.subst + BitVec.ofNat 64 (4 * sPm.orig_len.toNat)) bP₁.subPad ⋆
        array (t := i32) sPm.ht bP₁.ht ⋆ array64 sPm.out_pairs bP₁.outW ⋆
        array (t := i32) sPm.node_to_local bP₁.n2l ⋆ array (t := i32) sPm.local_to_node bP₁.l2n ⋆
        array (t := i32) sPm.cone_buf bP₁.cone ⋆ array (t := i32) sPm.lits_buf bP₁.lits ⋆
        bytesMem sPm.dimacs_buf bP₁.dimBs) ⋆
        (bytes (ρm.base 0) probBs ⋆ bytes (ρm.base 1) hintsBs ⋆ cecCtxMem (ρm.base 2) sPm ⋆
          bytes sPm.sub_work subBs₁)) mPm := by
      rw [zs_cecArenaData_eq_bytes (by omega) hdlm]; fperm hmPm_5
    have hmPm_raw : (cecSubWorkRaw sPm.sub_work (sPm.work_end.toNat - sPm.sub_work.toNat) ⋆
        (cecCtxMem (ρm.base 2) sPm ⋆ array64 sPm.orig_aig bP₁.origW ⋆
          array64 sPm.new_aig bP₁.newW ⋆ array (t := i32) sPm.subst bP₁.sub ⋆
          bytesMem (sPm.subst + BitVec.ofNat 64 (4 * sPm.orig_len.toNat)) bP₁.subPad ⋆
          array (t := i32) sPm.ht bP₁.ht ⋆ array64 sPm.out_pairs bP₁.outW ⋆
          array (t := i32) sPm.node_to_local bP₁.n2l ⋆ array (t := i32) sPm.local_to_node bP₁.l2n ⋆
          array (t := i32) sPm.cone_buf bP₁.cone ⋆ array (t := i32) sPm.lits_buf bP₁.lits ⋆
          bytesMem sPm.dimacs_buf bP₁.dimBs ⋆ bytes (ρm.base 0) probBs ⋆
          bytes (ρm.base 1) hintsBs)) mPm :=
      sep_mono hraw (by fperm hmPm_d)
    fperm hmPm_raw
  -- `CecSeparatedSafe` on `mP₁` and `mP₂` + `cec_init_kitten` spec runs on all three!
  have hsafe_1 : CecSeparatedSafe sP₁ bP₁ probBs hintsBs orig₁ ng₁ outs₁ := by
    have hs := zsCecOuterRelocState_sepSafe mode wh (probBs := probBs) hV₁ hlen1 hwh_emp h8h
      hdata_le_r3_1 hdata_eq1 h1_mi h1_sok h1_le
    rwa [zsCecOuterRelocState_eq_self mode wh h240 hdata_le_wc hlay1 h1_wb h1_we h1_pp
      hpos_eq.2.1 h1_pe h1_hp h1_hpos h1_he hdata_eq1] at hs
  have hsafe_2 : CecSeparatedSafe sP₂ bP₂ probBs hintsBs orig₂ ng₂ outs₂ := by
    have hs := zsCecOuterRelocState_sepSafe mode wh (probBs := probBs) hV₂ hlen1 hwh_emp h8h
      (by rw [← hsz12 3 h3_lt]; exact hdata_le_r3_1) hdata_eq2' h2_mi h2_sok h2_le
    rwa [zsCecOuterRelocState_eq_self mode wh h240 hdata_le_wc hlay2 h2_wb h2_we h2_pp
      hpos_eq.2.2.2 h2_pe h2_hp h2_hpos h2_he hdata_eq2'] at hs
  obtain ⟨okK₁, fk₁, sK₁, dimBs₁', mK₁, hrik₁, hsK₁, hdl₁', hsafeK₁, hmK₁⟩ :=
    zs_cec_initKitten_spec_step h1_wb.symm h1_kok hsafe_1 hmP₁_full
  obtain ⟨okKm, fkm, sKm, dimBsm', mKm, hrikm, hsKm, hdlm', hsafeKm, hmKm⟩ :=
    zs_cec_initKitten_spec_step rfl (by change sP₁.kitten_ok = 0#32; exact h1_kok) hsafe_m hmPm_full
  obtain ⟨okK₂, fk₂, sK₂, dimBs₂', mK₂, hrik₂, hsK₂, hdl₂', hsafeK₂, hmK₂⟩ :=
    zs_cec_initKitten_spec_step h2_wb.symm h2_kok hsafe_2 hmP₂_full
  -- `sP₁` and `sP₂` match `zsCecOuterRelocState` on `ρ₁` and `ρ₂`!
  have hsP1_eq : zsCecOuterRelocState mode wh sP₁ ρ₁ dataSz = sP₁ :=
    zsCecOuterRelocState_eq_self mode wh h240 hdata_le_wc hlay1 h1_wb h1_we h1_pp
      hpos_eq.2.1 h1_pe h1_hp h1_hpos h1_he hdata_eq1
  have hsP2_eq : zsCecOuterRelocState mode wh sP₁ ρ₂ dataSz = sP₂ := by
    have h2s := zsCecOuterRelocState_eq_self mode wh h240 hdata_le_wc hlay2 h2_wb h2_we h2_pp
      hpos_eq.2.2.2 h2_pe h2_hp h2_hpos h2_he hdata_eq2'
    rw [← h2s]
    exact zs_cecOuterRelocState_congr mode wh hpos_eq.1 h_npi h_ng h_ol h_no h_nops h_cur h_nl
      h_nc h_htc h_dc (h1_kok.trans h2_kok.symm) h_kmv h_oo h_cf h_vm h_wf h_sf h_kh
  -- Obtain post-kitten `ZSMemRel` & `ZSCecOuterInv` on `(mK₁, mKm)` and `(mKm, mK₂)`!
  have hpos_hi : sP₁.pos_ptr.toNat - sP₁.prob_ptr.toNat ≤ probBs.length := by
    have hpe1 : sP₁.prob_end.toNat = q0.toNat + probBs.length := by
      rw [h1_pe, BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
        Nat.mod_eq_of_lt (by omega)]
    have hle1 := hpos_eq.2.2.1
    rw [h1_pp]; rw [hpe1] at hle1; omega
  obtain ⟨hmk1m, hik1m, hmkm2, hikm2⟩ := zs_cecInitKitten_post_rel mode hmode_eq hfit_all
    hdata_le_wc hsub_avail_eq hdata_len hsub1_len h8h hlay1 hdata_eq1 hpos_hi h1_wb h2_wb
    h1_kok h2_kok hsub1_eq hsub2_eq hsafe_1 hsafe_m hsafe_2 hmP₁_full hmPm_full hmP₂_full
    hG1 hG2 hsz_m1 hsP1_eq hsP2_eq hm1_5 hm2_5 hmPm hrik₁ hrikm hrik₂
  -- Terminating `cec_run_ctx` on `mK₁` via `cecRunCtxSpec`, and no-UB on `mKm` and `mK₂`!
  have hexK₁ : CecExecInv sK₁ { bP₁ with dimBs := dimBs₁' } probBs hintsBs orig₁ ng₁ outs₁ := by
    have hlayK₁ : CecLayoutInv sK₁ { bP₁ with dimBs := dimBs₁' } := by
      rw [hsK₁]; exact ⟨hlay1.1, hlay1.2.1, hlay1.2.2.1, hlay1.2.2.2.1, hlay1.2.2.2.2.1,
        hlay1.2.2.2.2.2.1, hlay1.2.2.2.2.2.2.1, hlay1.2.2.2.2.2.2.2.1, hlay1.2.2.2.2.2.2.2.2.1,
        hlay1.2.2.2.2.2.2.2.2.2.1, hlay1.2.2.2.2.2.2.2.2.2.2.1, hlay1.2.2.2.2.2.2.2.2.2.2.2.1,
        hlay1.2.2.2.2.2.2.2.2.2.2.2.2.1, hlay1.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
        hlay1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hlay1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
        hlay1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hlay1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
        hlay1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hlay1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
        hlay1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
        hlay1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
        hlay1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
        hlay1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
        hlay1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
        hlay1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
        hlay1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
        hlay1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
        hlay1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hdl₁'⟩
    have hpe1 : sK₁.prob_ptr.toNat + probBs.length = sK₁.prob_end.toNat := by
      rw [hsK₁]; dsimp only; rw [h1_pp, h1_pe, BitVec.toNat_add, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
    exact ⟨⟨hlayK₁, hsafeK₁.1, hsafeK₁.2.1, hsafeK₁.2.2.1, hsafeK₁.2.2.2.1,
        hsafeK₁.2.2.2.2.1, hsafeK₁.2.2.2.2.2.1⟩,
      hsafeK₁.2.2.2.2.2.2.2.1, h1_pr, hpe1, hsafeK₁.2.2.2.2.2.2.2.2.1,
      fun h => False.elim (h (by rw [hsK₁]; exact h1_oo)),
      fun h => False.elim (h (by rw [hsK₁]; exact h1_cf)), hsafeK₁.2.2.2.2.2.2.2.2.2⟩
  obtain ⟨fr₁, rc₁, mR₁, hrr₁⟩ := zs_cec_runCtx_spec_term hexK₁
    (by rw [hsK₁]; dsimp only; rw [h1_wb, hwe1_tn]; omega) hmK₁
  rw [show sK₁.work_base = q2 by rw [hsK₁]; exact h1_wb] at hrr₁
  have hne_rm : ∀ f, interpFn cecLinkedMod f zsCecFnRunCtx (ρm.base 2, ()) mKm ≠ .ub :=
    zs_cecRunCtx_no_ub_of_safe (by rw [hsKm]; rfl) hsafeKm (by rwa [sep_emp])
  have hne_r2 : ∀ f, interpFn cecLinkedMod f zsCecFnRunCtx (p2, ()) mK₂ ≠ .ub :=
    zs_cecRunCtx_no_ub_of_safe (by rw [hsK₂]; exact h2_wb.symm) hsafeK₂ (by rwa [sep_emp])
  have har1m : ZSTupValRel (zsCecOuterCfg mode wh) ρ₁ ρm [zsCecCxPtr] [i64]
      (ρ₁.base 2, ()) (ρm.base 2, ()) :=
    ⟨⟨h2_lt, 0, Nat.le_refl _, Nat.le_refl _, by simp, Nat.zero_le _,
      (BitVec.add_zero _).symm, (BitVec.add_zero _).symm⟩, trivial⟩
  have harm2 : ZSTupValRel (zsCecOuterCfg mode wh) ρm ρ₂ [zsCecCxPtr] [i64]
      (ρm.base 2, ()) (ρ₂.base 2, ()) :=
    ⟨⟨h2_lt, 0, Nat.le_refl _, Nat.le_refl _, by simp, Nat.zero_le _,
      (BitVec.add_zero _).symm, (BitVec.add_zero _).symm⟩, trivial⟩
  obtain ⟨frm, ⟨rcm, ⟨⟩⟩, mRm, hrrm, ⟨⟨hrc1m, _⟩, _⟩, _, _⟩ :=
    zs_cecRunCtx_lockstep mode wh dimOff sP₁.dimacs_cap.toNat ρ₁ ρm hG1 fr₁
      (ρ₁.base 2, ()) (ρm.base 2, ()) mK₁ mKm (rc₁, ()) mR₁ har1m hmk1m hik1m hrr₁ hne_rm
  obtain ⟨fr₂, ⟨rc₂, ⟨⟩⟩, mR₂, hrr₂, ⟨⟨hrcm2, _⟩, _⟩, _, _⟩ :=
    zs_cecRunCtx_lockstep mode wh dimOff sP₁.dimacs_cap.toNat ρm ρ₂ hG2 frm
      (ρm.base 2, ()) (ρ₂.base 2, ()) mKm mK₂ (rcm, ()) mRm harm2 hmkm2 hikm2 hrrm hne_r2
  rw [← hrcm2, ← hrc1m] at hrr₂
  exact ⟨okK₁, okK₂, fk₁, fk₂, fr₁, fr₂, rc₁, mK₁, mK₂, mR₁, mR₂, hrik₁, hrr₁, hrik₂, hrr₂⟩

/-! ## 3. General Arbitrary-Buffer Relocation & Binary #2 Capstone -/

/-- General zero-slack 8B-aligned relocation for `cec_check_bytes` (`cecLinkedMod`) on ANY
identical byte buffers `(probBs, hintsBs, workBs)` across ANY two valid 8B-aligned placements
`(q0, q1, q2)` and `(p0, p1, p2)` (`0` ISA imports, `<= std3`)! -/
public theorem cec_check_bytes_arb_reloc {probBs hintsBs workBs : List UInt8}
    {q0 q1 q2 p0 p1 p2 : BitVec 64} {m₁ m₂ : Mem 64}
    (hfit : probBs.length + hintsBs.length + workBs.length ≤ qbe3MaxBytes)
    (hV3_1 : ZSValidPlacement zsScalar3Cfg
      (zsCustom3Placement q0 q1 q2 probBs.length hintsBs.length workBs.length))
    (hV3_2 : ZSValidPlacement zsScalar3Cfg
      (zsCustom3Placement p0 p1 p2 probBs.length hintsBs.length workBs.length))
    (hm₁ : (bytes q0 probBs ⋆ bytes q1 hintsBs ⋆ bytes q2 workBs) m₁)
    (hm₂ : (bytes p0 probBs ⋆ bytes p1 hintsBs ⋆ bytes p2 workBs) m₂)
    {f₁ : Nat} {rc : BitVec 64} {m₁' : Mem 64}
    (hrun₁ : interpFn cecLinkedMod f₁ cecCheckBytesFn
      (q0, BitVec.ofNat 64 probBs.length, q1, BitVec.ofNat 64 hintsBs.length,
        q2, BitVec.ofNat 64 workBs.length, ()) m₁ = .ok (rc, ()) m₁') :
    ∃ f₂ m₂', interpFn cecLinkedMod f₂ cecCheckBytesFn
      (p0, BitVec.ofNat 64 probBs.length, p1, BitVec.ofNat 64 hintsBs.length,
        p2, BitVec.ofNat 64 workBs.length, ()) m₂ = .ok (rc, ()) m₂' := by
  let workCap := workBs.length
  have hfit_all : probBs.length < 2 ^ 64 ∧ hintsBs.length < 2 ^ 64 ∧ workCap < 2 ^ 64 := by
    unfold qbe3MaxBytes at hfit; dsimp only [workCap]; omega
  have h1_nn0 := hV3_1.nonnull 0 (by decide)
  have h1_nn1 := hV3_1.nonnull 1 (by decide)
  have h1_nn2 := hV3_1.nonnull 2 (by decide)
  have h1_al2 := hV3_1.aligned 2 (by decide) rfl
  have h1_f0 : q0.toNat + probBs.length < 2 ^ 64 := hV3_1.fits 0 (by decide)
  have h1_f1 : q1.toNat + hintsBs.length < 2 ^ 64 := hV3_1.fits 1 (by decide)
  have h1_f2 : q2.toNat + workCap < 2 ^ 64 := hV3_1.fits 2 (by decide)
  have hp0 := hV3_2.nonnull 0 (by decide)
  have hp1 := hV3_2.nonnull 1 (by decide)
  have hp2 := hV3_2.nonnull 2 (by decide)
  have hal2 := hV3_2.aligned 2 (by decide) rfl
  have h2_f0 : p0.toNat + probBs.length < 2 ^ 64 := hV3_2.fits 0 (by decide)
  have h2_f1 : p1.toNat + hintsBs.length < 2 ^ 64 := hV3_2.fits 1 (by decide)
  have h2_f2 : p2.toNat + workCap < 2 ^ 64 := hV3_2.fits 2 (by decide)
  by_cases h240 : workCap < 240
  · obtain ⟨f1z, m1z, hr1z⟩ := zs_cecCheckBytes_lt240 (p0 := q0) (p1 := q1) (p2 := q2)
      (probLen := probBs.length) (hintsLen := hintsBs.length) (m := m₁) h240
    have hrc0 : rc = 0#64 := congrArg Prod.fst (interpFn_ok_eq hrun₁ hr1z).1
    subst hrc0
    exact zs_cecCheckBytes_lt240 (p0 := p0) (p1 := p1) (p2 := p2)
      (probLen := probBs.length) (hintsLen := hintsBs.length) (m := m₂) h240
  · have h240' : 240 ≤ workCap := Nat.le_of_not_lt h240
    by_cases hbad : 0 < hintsBs.length ∧
        (hintsBs.length < 4 ∨ (rd32At hintsBs 0).toBitVec ≠ 843597123#32 ∨ hintsBs.length < 8)
    · obtain ⟨f1b, m1b, hr1b⟩ := zs_cecCheckBytes_badHints_arb hfit h240' h1_nn0 h1_nn1 h1_nn2
        h1_al2 h1_f0 h1_f1 h1_f2 hm₁ hbad.1 hbad.2
      have hrc0 : rc = 0#64 := congrArg Prod.fst (interpFn_ok_eq hrun₁ hr1b).1
      subst hrc0
      exact zs_cecCheckBytes_badHints_arb hfit h240' hp0 hp1 hp2 hal2 h2_f0 h2_f1 h2_f2 hm₂
        hbad.1 hbad.2
    · have hhintsOk : hintsBs.length = 0 ∨
          (8 ≤ hintsBs.length ∧ (rd32At hintsBs 0).toBitVec = 843597123#32) := by
        by_cases h0 : hintsBs.length = 0
        · exact Or.inl h0
        · right
          have hpos : 0 < hintsBs.length := Nat.pos_of_ne_zero h0
          by_cases h8 : hintsBs.length < 8
          · exact False.elim (hbad ⟨hpos, Or.inr (Or.inr h8)⟩)
          · refine ⟨by omega, ?_⟩
            by_cases hm32 : (rd32At hintsBs 0).toBitVec = 843597123#32
            · exact hm32
            · exact False.elim (hbad ⟨hpos, Or.inr (Or.inl hm32)⟩)
      obtain ⟨s0, hs0⟩ := zs_exists_cecCtxState_of_bytes (bs := workBs.take 240)
        (by rw [List.length_take]; omega)
      let nOps := if hintsBs.length = 0 then 0#32 else (rd32At hintsBs 4).toBitVec
      let sJ₁ := zsCecInitStateOf s0 q0 q1 q2 probBs.length hintsBs.length workCap nOps
      let sJ₂ := zsCecInitStateOf s0 p0 p1 p2 probBs.length hintsBs.length workCap nOps
      let tailBs := workBs.drop 240
      have hV1_4 := zsCecOuterPlacement_valid .noKissat (hintsBs.length != 0) h240' (Nat.zero_le _)
        rfl trivial hV3_1
      have hV2_4 := zsCecOuterPlacement_valid .noKissat (hintsBs.length != 0) h240' (Nat.zero_le _)
        rfl trivial hV3_2
      obtain ⟨mJ₁, hmJ₁_b⟩ := zs_cec_mk_sep4 hV1_4 (by cases (hintsBs.length != 0) <;> decide)
        (l0 := probBs) (l1 := hintsBs) (l2 := (toCecCtx sJ₁).toBytes) (l3 := tailBs)
        rfl rfl (toCecCtx_toBytes_len sJ₁) List.length_drop
      obtain ⟨mJ₂, hmJ₂_b⟩ := zs_cec_mk_sep4 hV2_4 (by cases (hintsBs.length != 0) <;> decide)
        (l0 := probBs) (l1 := hintsBs) (l2 := (toCecCtx sJ₂).toBytes) (l3 := tailBs)
        rfl rfl (toCecCtx_toBytes_len sJ₂) List.length_drop
      have hmJ₁ : (cecCtxMem q2 sJ₁ ⋆ bytesMem (q2 + 240#64) tailBs ⋆
          bytesMem q0 probBs ⋆ bytesMem q1 hintsBs) mJ₁ := by
        rw [cecCtxMem_eq_bytes, bytesMem_eq_bytes _ _ (by rw [List.length_drop]; omega),
          bytesMem_eq_bytes _ _ (by omega), bytesMem_eq_bytes _ _ (by omega)]
        fperm hmJ₁_b
      have hmJ₂ : (cecCtxMem p2 sJ₂ ⋆ bytesMem (p2 + 240#64) tailBs ⋆
          bytesMem p0 probBs ⋆ bytesMem p1 hintsBs) mJ₂ := by
        rw [cecCtxMem_eq_bytes, bytesMem_eq_bytes _ _ (by rw [List.length_drop]; omega),
          bytesMem_eq_bytes _ _ (by omega), bytesMem_eq_bytes _ _ (by omega)]
        fperm hmJ₂_b
      have huniq : ∀ (r0 r1 r2 : BitVec 64) (sJ : CecCtxState) (mA mB : Mem 64),
          (cecCtxMem r2 sJ ⋆ bytesMem (r2 + 240#64) tailBs ⋆
            bytesMem r0 probBs ⋆ bytesMem r1 hintsBs) mA →
          (cecCtxMem r2 sJ ⋆ bytesMem (r2 + 240#64) tailBs ⋆
            bytesMem r0 probBs ⋆ bytesMem r1 hintsBs) mB → mA = mB := by
        intro r0 r1 r2 sJ mA mB hA hB
        rw [cecCtxMem_eq_bytes, bytesMem_eq_bytes _ _ (by rw [List.length_drop]; omega),
          bytesMem_eq_bytes _ _ (by omega), bytesMem_eq_bytes _ _ (by omega)] at hA hB
        rcases sep_iff.mp hA with ⟨a1, a2, ha, _, ha1, rfl⟩
        rcases sep_iff.mp ha1 with ⟨a3, a4, ha3, _, ha3', rfl⟩
        rcases sep_iff.mp ha3' with ⟨a5, a6, ha5, _, rfl, rfl⟩
        rcases sep_iff.mp hB with ⟨b1', b2, hb, _, hb1, rfl⟩
        rcases sep_iff.mp hb1 with ⟨b3, b4, hb3, _, hb3', rfl⟩
        rcases sep_iff.mp hb3' with ⟨b5, b6, hb5, _, rfl, rfl⟩
        rw [← ha, ← ha3, ← ha5, ← hb, ← hb3, ← hb5]
      obtain ⟨okP, fp₁, fp₂, mP₁, mP₂, hrp₁, hrp₂, hsc2, hsc3, hpos_rel, hpostP⟩ :=
        zs_cecParseProblem_reloc_arb hfit h240' hV3_1 hV3_2 hhintsOk hmJ₁ hmJ₂
      cases okP with
      | false =>
        obtain ⟨f1f, m1f, hr1f⟩ := zs_cecCheckBytes_of_chain_arb hfit h240' h1_nn0 h1_nn1 h1_nn2
          h1_al2 h1_f0 h1_f1 h1_f2 hs0 hm₁ hhintsOk (rc := 0#64) (fun mJ hmJ => by
            rw [huniq _ _ _ _ mJ mJ₁ hmJ hmJ₁]; exact Or.inl ⟨fp₁, mP₁, hrp₁, rfl⟩)
        have hrc0 : rc = 0#64 := congrArg Prod.fst (interpFn_ok_eq hrun₁ hr1f).1
        subst hrc0
        exact zs_cecCheckBytes_of_chain_arb hfit h240' hp0 hp1 hp2 hal2 h2_f0 h2_f1 h2_f2 hs0 hm₂
          hhintsOk (rc := 0#64) (fun mJ hmJ => by
            rw [huniq _ _ _ _ mJ mJ₂ hmJ hmJ₂]; exact Or.inl ⟨fp₂, mP₂, hrp₂, rfl⟩)
      | true =>
        obtain ⟨sP₁, bP₁, orig₁, ng₁, outs₁, sP₂, bP₂, orig₂, ng₂, outs₂,
          a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18, a19,
          a20, a21,
          c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13, c14, c15, c16, c17, c18, c19,
          c20, c21⟩ := hpostP rfl
        have hhp1 : sP₁.hints_ptr = if hintsBs.length != 0 then q1 else 0#64 := by
          rw [a5]; dsimp only [sJ₁, zsCecInitStateOf]
          by_cases h0 : hintsBs.length = 0 <;> simp [h0]
        have hhpos1 : sP₁.hints_pos = if hintsBs.length != 0 then q1 + 8#64 else 0#64 := by
          rw [a6]; dsimp only [sJ₁, zsCecInitStateOf]
          by_cases h0 : hintsBs.length = 0 <;> simp [h0]
        have hhe1 : sP₁.hints_end =
            if hintsBs.length != 0 then q1 + BitVec.ofNat 64 hintsBs.length else 0#64 := by
          rw [a7]; dsimp only [sJ₁, zsCecInitStateOf]
          by_cases h0 : hintsBs.length = 0 <;> simp [h0]
        have hhp2 : sP₂.hints_ptr = if hintsBs.length != 0 then p1 else 0#64 := by
          rw [c5]; dsimp only [sJ₂, zsCecInitStateOf]
          by_cases h0 : hintsBs.length = 0 <;> simp [h0]
        have hhpos2 : sP₂.hints_pos = if hintsBs.length != 0 then p1 + 8#64 else 0#64 := by
          rw [c6]; dsimp only [sJ₂, zsCecInitStateOf]
          by_cases h0 : hintsBs.length = 0 <;> simp [h0]
        have hhe2 : sP₂.hints_end =
            if hintsBs.length != 0 then p1 + BitVec.ofNat 64 hintsBs.length else 0#64 := by
          rw [c7]; dsimp only [sJ₂, zsCecInitStateOf]
          by_cases h0 : hintsBs.length = 0 <;> simp [h0]
        obtain ⟨okK₁, okK₂, fk₁, fk₂, fr₁, fr₂, rc₁, mK₁, mK₂, mR₁, mR₂,
            hrik₁, hrr₁, hrik₂, hrr₂⟩ :=
          zs_cecInitKitten_and_runCtx_reloc hfit h240' hV3_1 hV3_2 hhintsOk hsc2 hsc3
            (hpos_rel sP₁ sP₂ a1 a3 a4 (by rw [sep_assoc] at a21; exact a21)
              c1 c3 c4 (by rw [sep_assoc] at c21; exact c21))
            a1 a2 a3 a4 hhp1 hhpos1 hhe1 (a9.trans c9.symm) a10 a12 a13 a17 a18 a19 a20 a21
            c1 c2 c3 c4 hhp2 hhpos2 hhe2 c10 c17 c18 c20 c21
        obtain ⟨f1t, m1t, hr1t⟩ := zs_cecCheckBytes_of_chain_arb hfit h240' h1_nn0 h1_nn1 h1_nn2
          h1_al2 h1_f0 h1_f1 h1_f2 hs0 hm₁ hhintsOk (rc := rc₁) (fun mJ hmJ => by
            rw [huniq _ _ _ _ mJ mJ₁ hmJ hmJ₁]
            exact Or.inr ⟨fp₁, fk₁, fr₁, okK₁, mP₁, mK₁, mR₁, hrp₁, hrik₁, hrr₁⟩)
        have hrc_eq : rc = rc₁ := congrArg Prod.fst (interpFn_ok_eq hrun₁ hr1t).1
        subst hrc_eq
        exact zs_cecCheckBytes_of_chain_arb hfit h240' hp0 hp1 hp2 hal2 h2_f0 h2_f1 h2_f2 hs0 hm₂
          hhintsOk (rc := rc) (fun mJ hmJ => by
            rw [huniq _ _ _ _ mJ mJ₂ hmJ hmJ₂]
            exact Or.inr ⟨fp₂, fk₂, fr₂, okK₂, mP₂, mK₂, mR₂, hrp₂, hrik₂, hrr₂⟩)

/-- **Binary #2 (`cecVerifiedBin`):** Universal zero-slack 8B-aligned slab-independence for
`cec_check_bytes` (`418` Kissat + `7` Bitblast + `39` CEC fns, `0` ISA imports, `<= std3`)! -/
public theorem cec_universal_alignedSlabIndep (b0 b1 : ByteArray) (workCap : Nat)
    (hwp : Qbe3WpSingleton cecVerifiedBin.unit.mod cecVerifiedBin.fn b0 b1
      (zeroByteArray workCap)) :
    ∃ rc : UInt64, NativeBinAlignedSlabIndep cecVerifiedBin b0 b1 workCap rc := by
  obtain ⟨hfit, _, _, _, _⟩ := qbe3WpSingleton_exists_interpFn cecCheckBytesFn_mem_unit hwp
  refine nativeBinAlignedSlabIndep_of_interp_reloc cecCheckBytesFn_mem_unit hwp ?_
  intro p0 p1 p2 m hp0 hp1 hp2 hal2 hnw hm fuel₁ rc m₁' hrun₁
  have hV3_1 := zsValidPlacement_qbe3 hfit
  have hV3_2 := zsValidPlacement_custom3 hfit hp0 hp1 hp2 hal2 hnw hm
  have hm1_sep := zs_qbe3InitMem_sep hfit
  have hfit_all : b0.size < 2 ^ 64 ∧ b1.size < 2 ^ 64 ∧ workCap < 2 ^ 64 := by
    unfold qbe3MaxBytes at hfit; omega
  have hspec1 : cecCheckBytesSpec (qbe3Args b0 b1 (zeroByteArray workCap))
      (qbe3InitMem b0 b1 (zeroByteArray workCap)) (fun _ _ => True) (fun _ _ _ _ => False) := by
    have hb0l : b0.data.toList.length = b0.size := Array.length_toList
    have hb1l : b1.data.toList.length = b1.size := Array.length_toList
    dsimp only [qbe3Args]
    refine ⟨b0.data.toList, b1.data.toList, (zeroByteArray workCap).data.toList, emp,
      by rw [hb0l, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)],
      by rw [hb1l, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)],
      by rw [zeroByteArray_data_toList, List.length_replicate, zeroByteArray_size,
        BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)], ?_, fun _ _ _ _ _ _ _ _ => trivial⟩
    rw [sep_emp, bytesMem_eq_bytes _ _ (by omega), bytesMem_eq_bytes _ _ (by omega),
      bytesMem_eq_bytes _ _ (by rw [zeroByteArray_data_toList, List.length_replicate]; omega)]
    exact hm1_sep
  obtain ⟨f1_u, hrun₁_u⟩ := zs_cecLinked_of_cecPlanLinked hspec1 hrun₁
  have hl0 : b0.data.toList.length = b0.size := Array.length_toList
  have hl1 : b1.data.toList.length = b1.size := Array.length_toList
  have hl2 : (zeroByteArray workCap).data.toList.length = workCap := by
    rw [zeroByteArray_data_toList, List.length_replicate]
  have hrun₁_u' : interpFn cecLinkedMod f1_u cecCheckBytesFn
      (qbe3P0, BitVec.ofNat 64 b0.data.toList.length,
       qbe3P1 b0, BitVec.ofNat 64 b1.data.toList.length,
       qbe3P2 b0 b1, BitVec.ofNat 64 (zeroByteArray workCap).data.toList.length, ())
      (qbe3InitMem b0 b1 (zeroByteArray workCap)) = .ok (rc, ()) m₁' := by
    simpa only [qbe3Args, zeroByteArray_size, hl0, hl1, hl2] using hrun₁_u
  obtain ⟨f₂, m₂', hr₂⟩ := cec_check_bytes_arb_reloc (by omega)
    (by simpa only [zsQbe3Placement, zsCustom3Placement, hl0, hl1, hl2] using hV3_1)
    (by simpa only [hl0, hl1, hl2] using hV3_2)
    hm1_sep hm hrun₁_u'
  rw [hl0, hl1, hl2] at hr₂
  obtain ⟨f₂_p, hr₂_p⟩ := zs_cecPlanLinked_of_cecLinked hr₂
  exact ⟨f₂_p, m₂', hr₂_p⟩

#assert_std3 zs_cecOuter_build_rel
#assert_std3 cec_check_bytes_arb_reloc
#assert_std3 cec_universal_alignedSlabIndep

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivNativeBinSlabIndepCec
