/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivNativeBinSlabIndepCecInit
import LeanQbe.T.Examples.Kissat.Proofs.Internal.Basic
import LeanQbe.T.Examples.Kissat.Proofs.Internal.InitHelpers
import LeanQbe.T.Examples.Kissat.Proofs.Tiers.Basic
import LeanQbe.T.Examples.Cec.Proofs.Common.Bytes
import LeanQbe.T.Examples.Cec.Proofs.Common.Ctx
import LeanQbe.T.Examples.Cec.Proofs.Common.Arena
import LeanQbe.T.Det.DetTactics
import LeanQbe.T.Det.FlatInterpDet
import LeanQbe.T.Det.Frame
import LeanQbe.T.FlatDirectLemmas
import LeanQbe.T.FlatLemmas
import LeanQbe.T.WPLemmas
import LeanQbe.T.Logic.Arith
import LeanQbe.T.Logic.Bytes
import LeanQbe.T.Logic.BytesUnaligned
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.Ops
import LeanQbe.T.Logic.FrameCalc.C0StepperLemmas
import LeanQbe.T.Native.Std3Guard
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# CEC v2 `512 KiB` `cec_init_kitten` Slot-19 Independence
(`SingleFile/UnivNativeBinSlabIndepCecKitten512`)

Strictly arch-free (`0` X64 / Amd64 / Arm64 / AArch64 imports, `<= std3`, `#assert_std3`,
`0` `sorry`, `0` `maxHeartbeats`):
- `zs_cec_init_ws_512k_scrCap`: for `"p cnf 1 0\n"` and `524288 ≤ wInit.length`,
  `kissat_init_workspace` sets `h->scratch_cap ≥ 24576`.
- `zs_cecInitKitten_512k_ignore_slot19`: for `524288 ≤ work_end - sub_work`,
  `cec_init_kitten` unconditionally returns `true` and overwrites `cx->kissat_hdr`, so `m` and
  `storeMem m i64 (cx + 152#64) vFake` yield the exact same `(true, m')`!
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
    throwError "UnivNativeBinSlabIndepCecKitten512 leaked arch imports: {arch.toList}"

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivNativeBinSlabIndepCecKitten512

open _root_.Std _root_.Std.ExtHashMap
open LeanQbe.T LeanQbe.T.FC LeanQbe.T.Native
open scoped LeanQbe.T.FC
open LeanQbe.T.Examples.Kissat.Src
open LeanQbe.T.Examples.Kissat.Src.Full
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Config
open LeanQbe.T.Examples.Kissat.Spec.Internal
open LeanQbe.T.Examples.Kissat.Proofs.Internal
open LeanQbe.T.Examples.Kissat.Proofs.Full
open LeanQbe.T.Examples.Cec.Src.Module
open LeanQbe.T.Examples.Cec.Src.ConeSat
open LeanQbe.T.Examples.Cec.Spec
open LeanQbe.T.Examples.Cec.Proofs.Common
open LeanQbe.T.Examples.Cec.KissatLink
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivNativeBinSlabIndepBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivNativeBinSlabIndepKissatInitBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivNativeBinSlabIndepCecKissatPh
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivNativeBinSlabIndepCecKissat
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivNativeBinSlabIndepCecCheckBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivNativeBinSlabIndepCecCheck
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivNativeBinSlabIndepCecPlan
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivNativeBinSlabIndepCecInit

/-! ## 1. Generic Byte-Slice Load/Store & Helper Lookups -/

private def fnInitWs : Fn :=
  ⟨"kissat_init_workspace", [i64, i64, i64, i64, i64], [i64], Internal.kissat_init_workspace_body⟩
private def fnKittenMaxVars : Fn :=
  ⟨"kitten_max_vars", [i64], [i64], Kitten.kitten_max_vars_body⟩

private theorem zs_k512_runEnv_elim {M : Module} {nm : Sym} {as bs : List Ty} {body : Func as bs}
    (hlook : lookupFn M nm as bs = some body)
    {xs : Tup Val as} {m : Mem 64} {P : Post bs} {X : XPost}
    (h : runEnv M nm as bs xs m P X)
    (hX : ∀ s as' vs m', X s as' vs m' → False) :
    ∃ f r m', interpFn M f ⟨nm, as, bs, body⟩ xs m = .ok r m' ∧ P r m' := by
  rcases h with ⟨body', f, res, hlk, hrun, hne, hok⟩
  rw [hlook] at hlk; cases hlk
  cases res with
  | outOfFuel => exact False.elim (hne rfl)
  | ub => exact False.elim hok
  | exit _ _ _ => exact False.elim (hX _ _ _ _ hok)
  | ok r m' => exact ⟨f, r, m', hrun, hok⟩

private theorem zs_bytes_load64 {p : BitVec 64} {bs : List UInt8} {R : Mem 64 → Prop} {m : Mem 64}
    {off : Nat} {val : BitVec 64}
    (hoff : off + 8 ≤ bs.length) (hfit : bs.length ≤ 2 ^ 64)
    (hslice : (bs.drop off).take 8 = Int.toBytes 8 val.toInt)
    (hm : (bytes p bs ⋆ R) m) :
    loadVal m i64 (p + BitVec.ofNat 64 off) = some val := by
  have hsp := bytes_slice p bs off 8 hoff hfit
  rw [hslice] at hsp
  rw [hsp, sep_assoc] at hm
  exact loadVal_cell64 hm

private theorem zs_bytes_store_bits {k : Nat} {p : BitVec 64} {bs bs' : List UInt8}
    {R : Mem 64 → Prop} {m : Mem 64} {off : Nat} (val : BitVec (8 * k))
    (hk : k ≤ 2 ^ 64) (hoff : off + k ≤ bs.length) (hfit : bs.length ≤ 2 ^ 64)
    (hupd : bs.take off ++ Int.toBytes k val.toInt ++ bs.drop (off + k) = bs')
    (hm : (bytes p bs ⋆ R) m) :
    storeOk m (.bits (8 * k)) (p + BitVec.ofNat 64 off) ∧
    (bytes p bs' ⋆ R) (storeMem m (.bits (8 * k)) (p + BitVec.ofNat 64 off) val) := by
  have hb : (Ty.bits (8 * k)).bytes = k := by simp only [Ty.bytes, Ty.size]; omega
  have hsp := bytes_slice p bs off k hoff hfit
  have hm1 : (bytes (p + BitVec.ofNat 64 off) ((bs.drop off).take k) ⋆
      (bytes p (bs.take off) ⋆
        bytes (p + BitVec.ofNat 64 (off + k)) (bs.drop (off + k)) ⋆ R)) m := by
    rw [hsp] at hm; fperm hm
  have hlenk : ((bs.drop off).take k).length = k := by simp; omega
  have hok : storeOk m (.bits (8 * k)) (p + BitVec.ofNat 64 off) :=
    FC.C0Stepper.storeOk_of_sep hm1 (by rw [hlenk, hb]) (by rw [hb]; exact hk)
  have hsub_ok : storeOk (((bs.drop off).take k).At (p + BitVec.ofNat 64 off))
      (.bits (8 * k)) (p + BitVec.ofNat 64 off) :=
    FC.C0Stepper.storeOk_of_sep (R := emp) (by rw [sep_emp])
      (by rw [hlenk, hb]) (by rw [hb]; exact hk)
  have hst := storeMem_frame hm1 hsub_ok val
  have hst_at : storeMem (((bs.drop off).take k).At (p + BitVec.ofNat 64 off))
      (.bits (8 * k)) (p + BitVec.ofNat 64 off) val =
      (Int.toBytes k val.toInt).At (p + BitVec.ofNat 64 off) := by
    rw [FC.C0Stepper.storeMem_bits_eq rfl, mem_storeInt_def, mem_storeBytes_def]
    apply ExtHashMap.ext_getElem?; intro q
    rw [ExtHashMap.union_eq, ExtHashMap.getElem?_union]
    by_cases hq : q ∈ (Int.toBytes k val.toInt).At (p + BitVec.ofNat 64 off)
    · obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp (ExtHashMap.mem_iff_isSome_getElem?.mp hq)
      rw [hv]; rfl
    · rw [ExtHashMap.getElem?_eq_none hq, Option.none_or]
      apply ExtHashMap.getElem?_eq_none; intro hm_q
      obtain ⟨j, hj, rfl⟩ := (mem_At_iff _ _ _).mp hm_q
      exact hq ((mem_At_iff _ _ _).mpr ⟨j, by rw [Int.toBytes_length]; omega, rfl⟩)
  rw [hst_at] at hst
  have hsp' : bytes p bs' = (bytes (p + BitVec.ofNat 64 off) (Int.toBytes k val.toInt) ⋆
      (bytes p (bs.take off) ⋆
        bytes (p + BitVec.ofNat 64 (off + k)) (bs.drop (off + k)))) := by
    have hlen' : bs'.length = bs.length := by
      rw [← hupd]; simp [List.length_take_of_le (by omega : off ≤ bs.length), Int.toBytes_length]
      omega
    have h1 := bytes_slice p bs' off k (hlen'.symm ▸ hoff) (hlen'.symm ▸ hfit)
    have htk_len : (bs.take off).length = off := List.length_take_of_le (by omega)
    have ht : bs'.take off = bs.take off := by
      rw [← hupd, List.append_assoc,
        List.take_append_of_le_length (by rw [htk_len]; exact Nat.le_refl _),
        List.take_take, Nat.min_self]
    have hpre_len : (bs.take off ++ Int.toBytes k val.toInt).length = off + k := by
      rw [List.length_append, htk_len, Int.toBytes_length]
    have hd : bs'.drop (off + k) = bs.drop (off + k) := by
      rw [← hupd, List.drop_append, hpre_len, Nat.sub_self, List.drop_zero,
        List.drop_of_length_le (by rw [hpre_len]; exact Nat.le_refl _), List.nil_append]
    have hs : (bs'.drop off).take k = Int.toBytes k val.toInt := by
      rw [← hupd, List.append_assoc, List.drop_append, htk_len, Nat.sub_self, List.drop_zero,
        List.drop_of_length_le (by rw [htk_len]; exact Nat.le_refl _), List.nil_append,
        List.take_append_of_le_length (by rw [Int.toBytes_length]; exact Nat.le_refl _),
        List.take_of_length_le (by rw [Int.toBytes_length]; exact Nat.le_refl _)]
    rw [ht, hd, hs] at h1; exact h1
  refine ⟨hok, ?_⟩
  rw [hsp']
  change (bytes (p + BitVec.ofNat 64 off) (Int.toBytes k val.toInt) ⋆ _) _ at hst
  fperm hst

private theorem zs_bytes_storeOk_u32 {p : BitVec 64} {bs : List UInt8} {R : Mem 64 → Prop}
    {m : Mem 64} {off : Nat} (hoff : off + 4 ≤ bs.length) (hfit : bs.length ≤ 2 ^ 64)
    (hm : (bytes p bs ⋆ R) m) :
    storeOk m i32 (p + BitVec.ofNat 64 off) := by
  have hsp := bytes_slice p bs off 4 hoff hfit
  have hm1 : (bytes (p + BitVec.ofNat 64 off) ((bs.drop off).take 4) ⋆
      (bytes p (bs.take off) ⋆
        bytes (p + BitVec.ofNat 64 (off + 4)) (bs.drop (off + 4)) ⋆ R)) m := by
    rw [hsp] at hm; fperm hm
  exact FC.C0Stepper.storeOk_of_sep hm1
    (by rw [show i32.bytes = 4 from rfl, List.length_take, List.length_drop]; omega) (by decide)

private theorem zs_k512_mem_fb :
    (⟨"kissat_fixed_bytes", [i64], [i64], Internal.kissat_fixed_bytes_body⟩ : Fn) ∈
      kissatModule.fns := by
  have hi : (⟨"kissat_fixed_bytes", [i64], [i64], Internal.kissat_fixed_bytes_body⟩ : Fn) ∈
      Internal.fns := List.mem_of_getElem? (i := 2) rfl
  change _ ∈ kissatFns; unfold kissatFns; simp [hi]

private theorem zs_k512_mem_zt1 :
    (⟨"kissat_zero_tables_part1", [i64], [], Internal.kissat_zero_tables_part1_body⟩ : Fn) ∈
      kissatModule.fns := by
  have hi : (⟨"kissat_zero_tables_part1", [i64], [], Internal.kissat_zero_tables_part1_body⟩ : Fn) ∈
      Internal.fns := List.mem_of_getElem? (i := 0) rfl
  change _ ∈ kissatFns; unfold kissatFns; simp [hi]

private theorem zs_k512_mem_zt2 :
    (⟨"kissat_zero_tables_part2", [i64], [], Internal.kissat_zero_tables_part2_body⟩ : Fn) ∈
      kissatModule.fns := by
  have hi : (⟨"kissat_zero_tables_part2", [i64], [], Internal.kissat_zero_tables_part2_body⟩ : Fn) ∈
      Internal.fns := List.mem_of_getElem? (i := 1) rfl
  change _ ∈ kissatFns; unfold kissatFns; simp [hi]

private theorem zs_k512_mem_ih :
    (⟨"kissat_init_header", [i64, i64, i64, i64], [], Internal.kissat_init_header_body⟩ : Fn) ∈
      kissatModule.fns := by
  have hi :
      (⟨"kissat_init_header", [i64, i64, i64, i64], [], Internal.kissat_init_header_body⟩ : Fn) ∈
        Internal.fns := List.mem_of_getElem? (i := 4) rfl
  change _ ∈ kissatFns; unfold kissatFns; simp [hi]

private theorem zs_k512_mem_cmv :
    (⟨"kissat_calc_max_vars", [i64, i64, i64, i64], [i64],
      Internal.kissat_calc_max_vars_body⟩ : Fn) ∈ kissatModule.fns := by
  have hi : (⟨"kissat_calc_max_vars", [i64, i64, i64, i64], [i64],
      Internal.kissat_calc_max_vars_body⟩ : Fn) ∈ Internal.fns := List.mem_of_getElem? (i := 5) rfl
  change _ ∈ kissatFns; unfold kissatFns; simp [hi]

private theorem zs_k512_mem_ec :
    (⟨"kissat_calc_extend_cap", [i64], [i64], Internal.kissat_calc_extend_cap_body⟩ : Fn) ∈
      kissatModule.fns := by
  have hi : (⟨"kissat_calc_extend_cap", [i64], [i64], Internal.kissat_calc_extend_cap_body⟩ : Fn) ∈
      Internal.fns := List.mem_of_getElem? (i := 6) rfl
  change _ ∈ kissatFns; unfold kissatFns; simp [hi]

private theorem zs_k512_mem_sc :
    (⟨"kissat_calc_scratch_cap", [i64], [i64], Internal.kissat_calc_scratch_cap_body⟩ : Fn) ∈
      kissatModule.fns := by
  have hi :
      (⟨"kissat_calc_scratch_cap", [i64], [i64], Internal.kissat_calc_scratch_cap_body⟩ : Fn) ∈
        Internal.fns := List.mem_of_getElem? (i := 7) rfl
  change _ ∈ kissatFns; unfold kissatFns; simp [hi]

private theorem zs_k512_mem_ia :
    (⟨"kissat_init_arenas", [i64, i64, i64, i64], [], Internal.kissat_init_arenas_body⟩ : Fn) ∈
      kissatModule.fns := by
  have hi :
      (⟨"kissat_init_arenas", [i64, i64, i64, i64], [], Internal.kissat_init_arenas_body⟩ : Fn) ∈
        Internal.fns := List.mem_of_getElem? (i := 8) rfl
  change _ ∈ kissatFns; unfold kissatFns; simp [hi]

private theorem zs_k512_mem_ti :
    (⟨"kissat_tiers_init", [i64], [], Tiers.kissat_tiers_init_body⟩ : Fn) ∈ kissatModule.fns := by
  have hi : (⟨"kissat_tiers_init", [i64], [], Tiers.kissat_tiers_init_body⟩ : Fn) ∈
      Tiers.fns := List.mem_of_getElem? (i := 0) rfl
  change _ ∈ kissatFns; unfold kissatFns; simp [hi]

private theorem zs_k512_mem_kmv : fnKittenMaxVars ∈ kissatModule.fns := by
  have h0 : fnKittenMaxVars ∈ Kitten.fns := List.mem_cons_self
  change _ ∈ kissatFns; unfold kissatFns; simp [h0]

/-! ## 2. Pure Scalar Bounds (`calc_max_vars`, `calc_scratch_cap`, `kitten_max_vars`) -/

private theorem zs_k512_wp_group {Γ : Env} {rs : List Ty} {sig : List (List Ty)}
    {Q : Post rs} {X : XPost} {bs : Tup Cont sig → Blocks Val Cont rs sig}
    {k : Tup Cont sig → Expr Val Cont rs} {m : Mem 64} :
    wp Γ Q X (.group bs k) m = (∀ Js, Closed Γ Q X (bs Js) Js → wp Γ Q X (k Js) m) := rfl

private theorem zs_k512_wp_call {Γ : Env} {rs as bs : List Ty} {Q : Post rs} {X : XPost}
    {f : Sym} {args : Tup (Arg Val) as} {k : Tup Val bs → Expr Val Cont rs} {m : Mem 64} :
    wp Γ Q X (.call f args k) m =
      (∃ P X', Γ f as bs (vals args) m P X' ∧
        (∀ r m', P r m' → wp Γ Q X (k r) m') ∧
        (∀ g ts vs m', X' g ts vs m' → X g ts vs m')) := rfl

private theorem zs_kissat_calc_max_vars_mv1 {avail : BitVec 64} {m : Mem 64}
    {f : Nat} {r : BitVec 64} {m' : Mem 64}
    (h512 : 520000 ≤ avail.toNat)
    (hrun : interpFn kissatModule f
      ⟨"kissat_calc_max_vars", [i64, i64, i64, i64], [i64], Internal.kissat_calc_max_vars_body⟩
      (avail, 1#64, 0#64, 1760#64, ()) m = .ok (r, ()) m') :
    r = 1#64 ∧ m' = m := by
  haveI : ModuleNoStackAlloc kissatModule := ModuleNoStackAlloc.of_opsDet kissatModule_opsDet
  have hfb_lk := lookupFn_of_mem full_moduleOk.nodup zs_k512_mem_fb
  have hwp_fb := full_moduleOk.ofModule.wp_mem zs_k512_mem_fb
    ⟨List.mem_append_left _ (List.mem_map_of_mem zs_k512_mem_fb),
     zs_fullEnv_has_fixed_bytes (1#64, ()) m (fun rv mv => rv = (1760#64, ()) ∧ mv = m)
       (fun _ _ _ _ => False) ⟨by unfold Kissat.Ref.dimacsBound; decide, ⟨rfl, rfl⟩⟩⟩
  obtain ⟨f_fb, rf, mf, hrun_fb, hrf, hmf⟩ :=
    interpFn_terminates_of_wp full_moduleOk rfl zs_k512_mem_fb hwp_fb
  rw [hrf, hmf] at hrun_fb
  have hwp_fwd : Func.wp (Env.ofModule kissatModule (fullEnv.orRun kissatModule))
      Internal.kissat_calc_max_vars_body (avail, 1#64, 0#64, 1760#64, ()) m
      (fun rv mv => rv = (1#64, ()) ∧ mv = m) (fun _ _ _ _ => False) := by
    simp only [Func.wp, Internal.kissat_calc_max_vars_body, zs_k512_wp_group, zs_k512_wp_call,
      Closed, wp_let_add_eq, wp_let_sub_eq, wp_let_mul_eq, wp_let_shl_eq, wp_let_sext_eq,
      wp_let_udiv_eq, wp_let_cmp_eq, wp_jnz, wp_ret, wp_jump, vals_nil, vals_cons,
      Arg.val_var, Arg.val_imm, liftCmp, lift2, CmpOp.evalBits, cast_eq]
    intro Js ⟨hJ, _⟩
    refine ⟨fun h => by simp at h, fun _ => hJ (0#64, ()) m ?_⟩
    refine ⟨fun rv mv => rv = (1760#64, ()) ∧ mv = m, fun _ _ _ _ => False,
      ⟨List.mem_append_left _ (List.mem_map_of_mem zs_k512_mem_fb),
       Or.inr ⟨Internal.kissat_fixed_bytes_body, f_fb, .ok (1760#64, ()) m, hfb_lk, hrun_fb,
         (fun h => by cases h), ⟨rfl, rfl⟩⟩⟩, ?_, fun _ _ _ _ h => h⟩
    rintro ⟨fb, ⟨⟩⟩ m1 ⟨heq, rfl⟩; cases heq
    have hlt1 : avail.ult 1760 = false := by
      simp only [BitVec.ult, show (1760 : BitVec 64).toNat = 1760 from rfl,
        decide_eq_false_iff_not]; omega
    have hsub1 : (avail - 1760 : BitVec 64).toNat = avail.toNat - 1760 := by
      rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by
        rw [show (1760 : BitVec 64).toNat = 1760 from rfl]; omega)),
        show (1760 : BitVec 64).toNat = 1760 from rfl]
    have hlt2 : (avail - 1760).ult 136 = false := by
      simp only [BitVec.ult, hsub1, show (136 : BitVec 64).toNat = 136 from rfl,
        decide_eq_false_iff_not]; omega
    exact ⟨fun h => (by cases (hlt1.symm.trans h)), fun _ =>
      ⟨fun h => (by cases (hlt2.symm.trans h)), fun _ => by simp⟩⟩
  obtain ⟨_, _, _, hrun2, hreq2, hmeq2⟩ :=
    interpFn_terminates_of_wp (full_moduleOk.orRun kissatModule_opsDet) rfl zs_k512_mem_cmv hwp_fwd
  rw [hreq2, hmeq2] at hrun2
  obtain ⟨hreq, hmeq⟩ := interpFn_ok_eq hrun hrun2
  exact ⟨congrArg Prod.fst hreq, hmeq⟩

private theorem zs_kissat_calc_scratch_cap_ge {rem : BitVec 64} {m : Mem 64}
    {f : Nat} {r : BitVec 64} {m' : Mem 64}
    (hrem : 520000 ≤ rem.toNat)
    (hrun : interpFn kissatModule f
      ⟨"kissat_calc_scratch_cap", [i64], [i64], Internal.kissat_calc_scratch_cap_body⟩
      (rem, ()) m = .ok (r, ()) m') :
    24576 ≤ r.toNat ∧ m' = m := by
  haveI : ModuleNoStackAlloc kissatModule := ModuleNoStackAlloc.of_opsDet kissatModule_opsDet
  have hshr : (rem >>> 4).toNat = rem.toNat / 16 := by
    rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  have hband : ∀ x : BitVec 64, 32500 ≤ x.toNat → 24576 ≤ (x &&& (~~~ 1#64)).toNat := by
    intro x hx
    have hshift_eq : x &&& (~~~ 1#64) = (x >>> 1) <<< 1 := by
      apply BitVec.eq_of_getElem_eq; intro k hk
      cases k with
      | zero => simp [BitVec.getElem_and, BitVec.getElem_shiftLeft]
      | succ k' =>
        have hk1 : k' + 1 < 64 := hk
        have hnot1 : (~~~ (1#64 : BitVec 64))[k' + 1] = true := by
          rw [BitVec.getElem_not]; simp
        rw [BitVec.getElem_and, hnot1, Bool.and_true, BitVec.getElem_shiftLeft]
        simp only [show ¬ k' + 1 < 1 by omega, decide_false, Nat.add_sub_cancel,
          BitVec.getElem_ushiftRight]
        simp only [Nat.add_comm]
        exact (BitVec.getLsbD_eq_getElem hk1).symm
    rw [hshift_eq, BitVec.toNat_shiftLeft, BitVec.toNat_ushiftRight, Nat.shiftLeft_eq,
      Nat.shiftRight_eq_div_pow, Nat.pow_one, Nat.mod_eq_of_lt (by have := x.isLt; omega)]
    omega
  have hwp_fwd : Func.wp (Env.ofModule kissatModule (fullEnv.orRun kissatModule))
      Internal.kissat_calc_scratch_cap_body (rem, ()) m
      (fun (rv, ()) mv => 24576 ≤ rv.toNat ∧ mv = m) (fun _ _ _ _ => False) := by
    simp only [Func.wp, Internal.kissat_calc_scratch_cap_body, zs_k512_wp_group, Closed,
      wp_let_and_eq, wp_let_not_eq, wp_let_cmp_eq,
      wp_jnz, wp_ret, wp_jump, vals_nil, vals_cons, Arg.val_var, Arg.val_imm,
      liftCmp, lift2, lift1, CmpOp.evalBits, cast_eq]
    have hlt8k : rem.ult 8192 = false := by
      simp only [BitVec.ult, show (8192 : BitVec 64).toNat = 8192 from rfl,
        decide_eq_false_iff_not]; omega
    have hge16k : (16384 : BitVec 64).ule rem = true := by
      simp only [BitVec.ule, show (16384 : BitVec 64).toNat = 16384 from rfl,
        decide_eq_true_eq]; omega
    refine ⟨fun h => (by cases (hlt8k.symm.trans h)), fun _ Js1 ⟨hJ1, _⟩ =>
      ⟨fun _ => hJ1 (rem >>> (4#64).toNat, ()) m ?_, fun h => (by cases (hge16k.symm.trans h))⟩⟩
    intro Js2 ⟨hJ2, _⟩
    refine ⟨fun _ => hJ2 (67108864#64, ()) m ⟨by decide, rfl⟩,
      fun _ => hJ2 (rem >>> (4#64).toNat, ()) m
        ⟨hband _ (by rw [show (4#64 : BitVec 64).toNat = 4 from rfl, hshr]; omega), rfl⟩⟩
  obtain ⟨_, ⟨r2, ⟨⟩⟩, m2, hrun2, hge2, hmeq2⟩ :=
    interpFn_terminates_of_wp (full_moduleOk.orRun kissatModule_opsDet) rfl zs_k512_mem_sc hwp_fwd
  obtain ⟨hreq, hmeq⟩ := interpFn_ok_eq hrun hrun2
  have hrr : r = r2 := congrArg Prod.fst hreq
  exact ⟨hrr ▸ hge2, hmeq.trans hmeq2⟩

private theorem zs_kitten_max_vars_run_empty {scr : BitVec 64} (hscr : 24576 ≤ scr.toNat) :
    ∃ f mv, interpFn cecLinkedMod f fnKittenMaxVars (scr, ()) ∅ = .ok (mv, ()) ∅ ∧ mv ≠ 0#64 := by
  haveI : ModuleNoStackAlloc kissatModule := ModuleNoStackAlloc.of_opsDet kissatModule_opsDet
  have hmv_pos : 512 ≤ Kitten.kittenMaxVars scr.toNat ∧ Kitten.kittenMaxVars scr.toNat ≤ 8192 := by
    unfold Kitten.kittenMaxVars Kitten.kittenMinScr Kitten.kittenMaxVCap
    split
    · omega
    · split
      · omega
      · simp only [Nat.max_def, Nat.min_def]
        split <;> split <;> omega
  have hwp_k := full_moduleOk.ofModule.wp_mem zs_k512_mem_kmv
    ⟨List.mem_append_left _ (List.mem_map_of_mem zs_k512_mem_kmv),
     fullEnv_has_kitten_max_vars (scr, ()) ∅
       (fun (mv, ()) mv' => mv = BitVec.ofNat 64 (Kitten.kittenMaxVars scr.toNat) ∧ mv' = ∅)
       (fun _ _ _ _ => False) ⟨rfl, rfl⟩⟩
  obtain ⟨f, ⟨mv, ⟨⟩⟩, m', hr_k, rfl, rfl⟩ :=
    interpFn_terminates_of_wp full_moduleOk rfl zs_k512_mem_kmv hwp_k
  have hr_cec : interpFn cecLinkedMod f fnKittenMaxVars (scr, ()) ∅ =
      .ok (BitVec.ofNat 64 (Kitten.kittenMaxVars scr.toNat), ()) ∅ :=
    interpFn_mono_mod zs_cecLinked_namesNodup
      (fun _ hf => List.mem_append_left _ (List.mem_append_left _ hf)) hr_k
  refine ⟨f, BitVec.ofNat 64 (Kitten.kittenMaxVars scr.toNat), hr_cec, fun hz => ?_⟩
  have h0 := congrArg BitVec.toNat hz
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
    show (0#64 : BitVec 64).toNat = 0 from rfl] at h0
  omega

/-! ## 3. `512 KiB` `kissat_init_workspace` `scratch_cap` Lower Bound -/

private theorem zs_dimacs_region_to_fullHdr {hp : BitVec 64} {d' : KissatDimacs} {x : Mem 64}
    (hmv : d'.mv = 1#64) (hnc : d'.nc = 0#64)
    (hx : (Eq (d'.At hp) ⋆ region (hp + 32#64) 1120) x) :
    ∃ hd0 : FullHdr, hd0.d.mv = 1#64 ∧ hd0.d.nc = 0#64 ∧ Eq (hd0.At hp) x := by
  have h1152_64 : (1152 : Nat) ≤ 2 ^ 64 := by decide
  have hreg1152 : region hp 1152 x := by
    have hx1 := sep_mono (fun _ h => kissatDimacs_to_region d' hp h) hx
    have hsp1152 := region_split (a := hp) (n1 := 32) (n2 := 1120) (by decide)
    rw [show hp + BitVec.ofNat 64 32 = hp + 32#64 from rfl] at hsp1152
    rw [hsp1152]; exact hx1
  obtain ⟨hd0, hhd0⟩ := FullHdr.of_region hreg1152
  have hm2 : (Eq (hd0.d.toBytes.At hp) ⋆
      bytes (hp + 32#64) (hd0.toBytes.drop 32)) x := by
    have hlen : hd0.toBytes.length = 1152 := FullHdr.toBytes_length hd0
    have hpre := bytes_prefix hp hd0.toBytes 32
      (by rw [hlen]; decide) (by rw [hlen]; exact h1152_64)
    rw [FullHdr.slice_d hd0] at hpre
    change bytes hp hd0.toBytes x at hhd0
    rwa [hpre] at hhd0
  have hl1 := loadBytes_sep_At (by rw [KissatDimacs.toBytes_length]; decide) hx
  have hl2 := loadBytes_sep_At (by rw [KissatDimacs.toBytes_length]; decide) hm2
  rw [KissatDimacs.toBytes_length] at hl1 hl2
  rw [hl2, Option.some.injEq] at hl1
  have hmv_b : Int.toBytes 8 hd0.d.mv.toInt = Int.toBytes 8 d'.mv.toInt := by
    rw [← KissatDimacs.slice_mv, ← KissatDimacs.slice_mv, hl1]
  have hnc_b : Int.toBytes 8 hd0.d.nc.toInt = Int.toBytes 8 d'.nc.toInt := by
    rw [← KissatDimacs.slice_nc, ← KissatDimacs.slice_nc, hl1]
  have hbv_inj : ∀ a b : BitVec 64, Int.toBytes 8 a.toInt = Int.toBytes 8 b.toInt →
      a = b := fun a b h => by
    have := congrArg (fun bs => BitVec.ofInt 64 (Int.ofBytes bs)) h
    simpa only [BitVec.ofInt_ofBytes_toBytes 64 8 rfl] using this
  exact ⟨hd0, (hbv_inj _ _ hmv_b).trans hmv, (hbv_inj _ _ hnc_b).trans hnc, hhd0⟩

private theorem zs_cec_init_ws_512k_phase1 {inPtr workPtr fuel : BitVec 64} {wInit : List UInt8}
    (h512 : 524288 ≤ wInit.length) (hfit : inPtr.toNat + 10 < 2 ^ 64)
    (hwfit : workPtr.toNat + wInit.length < 2 ^ 64)
    (hdj : (zsCecKittenDimacs.At inPtr).inter (wInit.At workPtr) = ∅)
    {f : Nat} {m' : Mem 64}
    (hrun : interpFn kissatModule f fnInitWs
      (inPtr, inPtr + 10#64, workPtr, BitVec.ofNat 64 wInit.length, fuel, ())
      ((zsCecKittenDimacs.At inPtr).union (wInit.At workPtr)) =
        .ok (workPtr + 2304#64, ()) m') :
    let hp := workPtr + 2304#64
    let rem := BitVec.ofNat 64 wInit.length - 2304#64 - 1760#64
    ∃ (hd_s3 : FullHdr) (del_cap ext_cap scr_cap : BitVec 64) (m_s3 m_ia m_ih m_z1 m_z2 : Mem 64)
      (f_ia f_ih f_z1 f_z2 f_ti : Nat),
      hd_s3.delayed_cap = del_cap ∧ hd_s3.extend_cap = ext_cap ∧ hd_s3.scratch_cap = scr_cap ∧
      del_cap.toNat ≤ 4096 ∧ ext_cap.toNat ≤ 4194304 ∧ 4 * ext_cap.toNat ≤ rem.toNat / 8 ∧
      24576 ≤ scr_cap.toNat ∧ scr_cap.toNat ≤ 67108864 ∧ 4 * scr_cap.toNat ≤ rem.toNat / 4 ∧
      (Eq (hd_s3.At hp) ⋆ (bytes inPtr zsCecKittenDimacs ⋆ region workPtr 2304 ⋆
        region (hp + 1152#64) (wInit.length - 3456))) m_s3 ∧
      interpFn kissatModule f_ia
        ⟨"kissat_init_arenas", [i64, i64, i64, i64], [], Internal.kissat_init_arenas_body⟩
        (hp, hp, 1#64, rem - (del_cap * 12#64 + (ext_cap <<< 2) + (scr_cap <<< 2)), ()) m_s3 =
        .ok () m_ia ∧
      interpFn kissatModule f_ih
        ⟨"kissat_init_header", [i64, i64, i64, i64], [], Internal.kissat_init_header_body⟩
        (hp, 1#64, 1#64, fuel, ()) m_ia = .ok () m_ih ∧
      interpFn kissatModule f_z1
        ⟨"kissat_zero_tables_part1", [i64], [], Internal.kissat_zero_tables_part1_body⟩
        (hp, ()) m_ih = .ok () m_z1 ∧
      interpFn kissatModule f_z2
        ⟨"kissat_zero_tables_part2", [i64], [], Internal.kissat_zero_tables_part2_body⟩
        (hp, ()) m_z1 = .ok () m_z2 ∧
      interpFn kissatModule f_ti
        ⟨"kissat_tiers_init", [i64], [], Tiers.kissat_tiers_init_body⟩
        (hp, ()) m_z2 = .ok () m' := by
  haveI : ModuleNoStackAlloc kissatModule := ModuleNoStackAlloc.of_opsDet kissatModule_opsDet
  let hp := workPtr + 2304#64
  have hhp_nat : hp.toNat = workPtr.toNat + 2304 := by
    dsimp only [hp]
    rw [BitVec.toNat_add, show (2304#64 : BitVec 64).toNat = 2304 from rfl,
      Nat.mod_eq_of_lt (by omega)]
  have hwl : (BitVec.ofNat 64 wInit.length).toNat = wInit.length := by
    rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
  have h1152_64 : (1152 : Nat) ≤ 2 ^ 64 := by decide
  have hwp_iw := zs_interpFn_to_wp_runEnv (full_moduleOk.wf_mem zs_fnInitWsLit_mem)
    (List.all_eq_true.mp kissatModule_opsDet _ zs_fnInitWsLit_mem) hrun
  dsimp only [Func.wp, Internal.kissat_init_workspace_body, wp_let, Op.wp, OpCode.wp,
    wp_jnz, wp_ret, vals, Arg.val, liftCmp, lift2, CmpOp.evalBits] at hwp_iw
  have hlt3456 : (BitVec.ofNat 64 wInit.length).ult 3456 = false := by
    simp only [BitVec.ult, hwl, show (3456 : BitVec 64).toNat = 3456 from rfl,
      decide_eq_false_iff_not]; omega
  have hmax64 : (0xFFFFFFFFFFFFFFFF#64 : BitVec 64).toNat = 2 ^ 64 - 1 := by decide
  have hov : (0xFFFFFFFFFFFFFFFF#64 - BitVec.ofNat 64 wInit.length).ult workPtr = false := by
    have hsub : (0xFFFFFFFFFFFFFFFF#64 - BitVec.ofNat 64 wInit.length).toNat =
        2 ^ 64 - 1 - wInit.length := by
      rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by rw [hwl, hmax64]; omega)), hmax64, hwl]
    simp only [BitVec.ult, hsub, decide_eq_false_iff_not]; omega
  obtain ⟨P_st, X_st, hcall_st, hP_st, hX_st⟩ := (hwp_iw.2 hlt3456).2 hov
  obtain ⟨f_st, ⟨ok_st, ⟨⟩⟩, m_st, hrun_st, hPst⟩ :=
    zs_k512_runEnv_elim (lookupFn_of_mem full_moduleOk.nodup zs_fnInitStateLit_mem) hcall_st hX_st
  dsimp only [vals, Arg.val] at hrun_st
  have hcont_st := hP_st (ok_st, ()) m_st hPst
  simp only [wp_jnz, wp_ret, vals, Arg.val] at hcont_st
  have hok_st : ok_st = true := by
    cases ok_st with
    | true => rfl
    | false =>
      rcases hcont_st.2 rfl with ⟨heq, _⟩
      have h0 := congrArg (fun x => (Prod.fst x).toNat) heq
      rw [show (workPtr + 2304#64).toNat = workPtr.toNat + 2304 from hhp_nat] at h0
      simp at h0
  subst hok_st
  obtain ⟨P_ti, X_ti, hcall_ti, hP_ti, hX_ti⟩ := hcont_st.1 rfl
  obtain ⟨f_ti, ⟨⟩, m_ti, hrun_ti, hPti⟩ :=
    zs_k512_runEnv_elim (lookupFn_of_mem full_moduleOk.nodup zs_k512_mem_ti) hcall_ti hX_ti
  dsimp only [vals, Arg.val] at hrun_ti
  rcases hP_ti () m_ti hPti with ⟨_, rfl⟩
  have hwp_st := zs_interpFn_to_wp_runEnv (full_moduleOk.wf_mem zs_fnInitStateLit_mem)
    (List.all_eq_true.mp kissatModule_opsDet _ zs_fnInitStateLit_mem) hrun_st
  simp only [Func.wp, Internal.kissat_init_state_body] at hwp_st
  obtain ⟨P_si, X_si, hcall_si, hP_si, hX_si⟩ := hwp_st
  obtain ⟨f_si, ⟨ok_si, ⟨⟩⟩, m_si, hrun_si, hPsi⟩ :=
    zs_k512_runEnv_elim (lookupFn_of_mem full_moduleOk.nodup zs_fnInitStateImplLit_mem)
      hcall_si hX_si
  dsimp only [vals, Arg.val] at hrun_si
  obtain ⟨heq_si, hm_si_eq⟩ := hP_si (ok_si, ()) m_si hPsi
  have hok_si : ok_si = true := congrArg Prod.fst heq_si
  subst hok_si; rw [hm_si_eq] at hrun_si
  have hwp_si := zs_interpFn_to_wp_runEnv (full_moduleOk.wf_mem zs_fnInitStateImplLit_mem)
    (List.all_eq_true.mp kissatModule_opsDet _ zs_fnInitStateImplLit_mem) hrun_si
  simp only [Func.wp, Internal.kissat_init_state_impl_body] at hwp_si
  obtain ⟨P_ph, X_ph, hcall_ph, hP_ph, hX_ph⟩ := hwp_si
  obtain ⟨f_ph, ⟨ok_ph, ⟨⟩⟩, m_ph, hrun_ph, hPph⟩ :=
    zs_k512_runEnv_elim (lookupFn_of_mem full_moduleOk.nodup zs_fnParseHeaderLit_mem) hcall_ph hX_ph
  dsimp only [vals, Arg.val] at hrun_ph
  have hcont_ph := hP_ph (ok_ph, ()) m_ph hPph
  dsimp only [wp_let, Op.wp, OpCode.wp, wp_load, wp_jnz, wp_ret, vals, Arg.val, lift2] at hcont_ph
  have hok_ph : ok_ph = true := by
    cases ok_ph with | true => rfl | false => rcases hcont_ph.2 rfl with ⟨heq, _⟩; cases heq
  subst hok_ph
  have hsplit_init : ∃ d_init : KissatDimacs,
      (bytes inPtr zsCecKittenDimacs ⋆ Eq (d_init.At hp) ⋆
        (region workPtr 2304 ⋆ region (hp + 32#64) 1120 ⋆
          region (hp + 1152#64) (wInit.length - 3456)))
      ((zsCecKittenDimacs.At inPtr).union (wInit.At workPtr)) := by
    have hreg : region workPtr wInit.length (wInit.At workPtr) := ⟨wInit, rfl, rfl⟩
    have h1 : region workPtr wInit.length =
        (region workPtr 2304 ⋆ region hp (wInit.length - 2304)) := by
      have hn : 2304 + (wInit.length - 2304) ≤ 2 ^ 64 := by omega
      have hs := region_split (a := workPtr) hn
      rw [show 2304 + (wInit.length - 2304) = wInit.length by omega,
        show workPtr + BitVec.ofNat 64 2304 = hp from rfl] at hs
      exact hs
    have h2 : region hp (wInit.length - 2304) =
        (region hp 32 ⋆ region (hp + 32#64) (wInit.length - 2336)) := by
      have hn : 32 + (wInit.length - 2336) ≤ 2 ^ 64 := by omega
      have hs := region_split (a := hp) hn
      rw [show 32 + (wInit.length - 2336) = wInit.length - 2304 by omega,
        show hp + BitVec.ofNat 64 32 = hp + 32#64 from rfl] at hs
      exact hs
    have h3 : region (hp + 32#64) (wInit.length - 2336) =
        (region (hp + 32#64) 1120 ⋆ region (hp + 1152#64) (wInit.length - 3456)) := by
      have hn : 1120 + (wInit.length - 3456) ≤ 2 ^ 64 := by omega
      have hs := region_split (a := hp + 32#64) hn
      have hadd : (hp + 32#64) + BitVec.ofNat 64 1120 = hp + 1152#64 := by
        rw [BitVec.add_assoc]; rfl
      rw [show 1120 + (wInit.length - 3456) = wInit.length - 2336 by omega, hadd] at hs
      exact hs
    rw [h1, h2, h3] at hreg
    have hall : (region hp 32 ⋆ (bytes inPtr zsCecKittenDimacs ⋆ region workPtr 2304 ⋆
        region (hp + 32#64) 1120 ⋆ region (hp + 1152#64) (wInit.length - 3456)))
        ((zsCecKittenDimacs.At inPtr).union (wInit.At workPtr)) := by
      have ha : (bytes inPtr zsCecKittenDimacs ⋆ (region workPtr 2304 ⋆
          ((region hp 32 ⋆ (region (hp + 32#64) 1120 ⋆
            region (hp + 1152#64) (wInit.length - 3456))))))
          ((zsCecKittenDimacs.At inPtr).union (wInit.At workPtr)) :=
        sep_iff.mpr ⟨_, _, rfl, hdj, rfl, hreg⟩
      fperm ha
    have hdm := sep_mono (fun _ hr => KissatDimacs.of_region hr) hall
    simp only [sep_ex_l] at hdm
    obtain ⟨d_init, hd_init⟩ := hdm
    change (Eq (d_init.At hp) ⋆ _) _ at hd_init
    exact ⟨d_init, by fperm hd_init⟩
  obtain ⟨d_init, hsplit_init⟩ := hsplit_init
  have hparse_kd : Kissat.Ref.parseHeader zsCecKittenDimacs = some (1, 0, [10]) := by decide
  obtain ⟨hd0, hhd0_mv, hhd0_nc, hmph_hd0⟩ :
      ∃ hd0 : FullHdr, hd0.d.mv = 1#64 ∧ hd0.d.nc = 0#64 ∧
        (Eq (hd0.At hp) ⋆ (bytes inPtr zsCecKittenDimacs ⋆ region workPtr 2304 ⋆
          region (hp + 1152#64) (wInit.length - 3456))) m_ph := by
    have hwp_ph := full_moduleOk.ofModule.wp_mem zs_fnParseHeaderLit_mem
      ⟨List.mem_append_left _ (List.mem_map_of_mem zs_fnParseHeaderLit_mem),
       zs_fullEnv_has_parse_header (inPtr, inPtr + 10#64, hp, ()) _
         (fun (ok, ()) m0 => ok = true →
           ∃ hd0 : FullHdr, hd0.d.mv = 1#64 ∧ hd0.d.nc = 0#64 ∧
             (Eq (hd0.At hp) ⋆ (bytes inPtr zsCecKittenDimacs ⋆ region workPtr 2304 ⋆
               region (hp + 1152#64) (wInit.length - 3456))) m0)
         (fun _ _ _ _ => False)
         ⟨d_init, zsCecKittenDimacs,
          region workPtr 2304 ⋆ region (hp + 32#64) 1120 ⋆
            region (hp + 1152#64) (wInit.length - 3456),
          rfl, hfit, hsplit_init, by
            rw [hparse_kd]
            intro j m0 _ _ _ _ hm0 _
            let d' : KissatDimacs :=
              { d_init with
                mv := 1#64, nc := 0#64, cur := inPtr + BitVec.ofNat 64 j, val := 0#64 }
            have hm_hdr : ((Eq (d'.At hp) ⋆ region (hp + 32#64) 1120) ⋆
                (bytes inPtr zsCecKittenDimacs ⋆ region workPtr 2304 ⋆
                  region (hp + 1152#64) (wInit.length - 3456))) m0 := by
              dsimp only [d']; fperm hm0
            have hm_ex := sep_mono (fun _ hx => zs_dimacs_region_to_fullHdr rfl rfl hx) hm_hdr
            simp only [sep_ex_l, sep_pure_l] at hm_ex
            obtain ⟨hd0, hmv0, hnc0, hhd0⟩ := hm_ex
            exact ⟨hd0, hmv0, hnc0, hhd0⟩⟩⟩
    obtain ⟨f0, ⟨ok0, ⟨⟩⟩, m0, hr0, hpost0⟩ :=
      interpFn_terminates_of_wp full_moduleOk rfl zs_fnParseHeaderLit_mem hwp_ph
    obtain ⟨heq0, rfl⟩ := interpFn_ok_eq hrun_ph hr0
    exact hpost0 (congrArg Prod.fst heq0).symm
  have hph_mv : loadVal m_ph i64 hp = some 1#64 := by
    rw [← hhd0_mv]
    have h0 := zs_bytes_load64 (p := hp) (bs := hd0.toBytes) (off := 0)
      (by rw [FullHdr.toBytes_length]; decide)
      (by rw [FullHdr.toBytes_length]; exact h1152_64)
      (by rw [List.drop_zero]; exact FullHdr.slice_d_mv hd0) hmph_hd0
    simpa only [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] using h0
  have hph_nc : loadVal m_ph i64 (hp + 8#64) = some 0#64 := by
    rw [← hhd0_nc]
    exact zs_bytes_load64 (p := hp) (bs := hd0.toBytes) (off := 8)
      (by rw [FullHdr.toBytes_length]; decide)
      (by rw [FullHdr.toBytes_length]; exact h1152_64) (FullHdr.slice_d_nc hd0) hmph_hd0
  obtain ⟨mv, hlmv, nc, hlnc, P_fb, X_fb, hcall_fb, hP_fb, hX_fb⟩ := hcont_ph.1 rfl
  have hmv_eq : mv = 1#64 := Option.some.inj (hlmv.symm.trans hph_mv); subst hmv_eq
  have hnc_eq : nc = 0#64 := Option.some.inj (hlnc.symm.trans hph_nc); subst hnc_eq
  have hlk_fb := lookupFn_of_mem full_moduleOk.nodup zs_k512_mem_fb
  obtain ⟨f_fb1, ⟨f0, ⟨⟩⟩, m_fb1, hrun_fb1, hPfb1⟩ := zs_k512_runEnv_elim hlk_fb hcall_fb hX_fb
  dsimp only [vals, Arg.val] at hrun_fb1
  have hf0_eq : f0 = 1760#64 ∧ m_fb1 = m_ph := by
    have hwp_fb := full_moduleOk.ofModule.wp_mem zs_k512_mem_fb
      ⟨List.mem_append_left _ (List.mem_map_of_mem zs_k512_mem_fb),
       zs_fullEnv_has_fixed_bytes (1#64, ()) m_ph (fun rv mv => rv = (1760#64, ()) ∧ mv = m_ph)
         (fun _ _ _ _ => False) ⟨by unfold Kissat.Ref.dimacsBound; decide, ⟨rfl, rfl⟩⟩⟩
    obtain ⟨_, rf, mf, hr', hrf, hmf⟩ :=
      interpFn_terminates_of_wp full_moduleOk rfl zs_k512_mem_fb hwp_fb
    rw [hrf, hmf] at hr'
    obtain ⟨heq, hmeq⟩ := interpFn_ok_eq hrun_fb1 hr'
    exact ⟨congrArg Prod.fst heq, hmeq⟩
  obtain ⟨hf0_e, hm_fb1_e⟩ := hf0_eq
  subst hf0_e; rw [hm_fb1_e] at hPfb1 hrun_fb1
  have hcont_fb1 := hP_fb (1760#64, ()) m_ph hPfb1
  dsimp only [wp_let, Op.wp, OpCode.wp, wp_jnz, wp_ret, vals, Arg.val, liftCmp, lift2,
    CmpOp.evalBits] at hcont_fb1
  have hav_hdr : (BitVec.ofNat 64 wInit.length - 2304#64).toNat = wInit.length - 2304 := by
    rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by
      rw [hwl, show (2304#64 : BitVec 64).toNat = 2304 from rfl]; omega)),
      hwl, show (2304#64 : BitVec 64).toNat = 2304 from rfl]
  have hlt_f0 : (BitVec.ofNat 64 wInit.length - 2304#64).ult 1760 = false := by
    simp only [BitVec.ult, hav_hdr, show (1760 : BitVec 64).toNat = 1760 from rfl,
      decide_eq_false_iff_not]; omega
  have hrem_n : (BitVec.ofNat 64 wInit.length - 2304#64 - 1760#64).toNat = wInit.length - 4064 := by
    rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by
      rw [hav_hdr, show (1760#64 : BitVec 64).toNat = 1760 from rfl]; omega)),
      hav_hdr, show (1760#64 : BitVec 64).toNat = 1760 from rfl]; omega
  have hlt_136 : (BitVec.ofNat 64 wInit.length - 2304#64 - 1760#64).ult 136 = false := by
    simp only [BitVec.ult, hrem_n, show (136 : BitVec 64).toNat = 136 from rfl,
      decide_eq_false_iff_not]; omega
  obtain ⟨P_mv, X_mv, hcall_mv, hP_mv, hX_mv⟩ := (hcont_fb1.2 hlt_f0).2 hlt_136
  obtain ⟨f_cmv, ⟨max_v, ⟨⟩⟩, m_cmv, hrun_cmv, hPcmv⟩ :=
    zs_k512_runEnv_elim (lookupFn_of_mem full_moduleOk.nodup zs_k512_mem_cmv) hcall_mv hX_mv
  dsimp only [vals, Arg.val] at hrun_cmv
  obtain ⟨hmax_eq, hm_cmv_eq⟩ := zs_kissat_calc_max_vars_mv1
    (by rw [show (2304 : BitVec 64) = 2304#64 from rfl, hav_hdr]; omega) hrun_cmv
  subst hmax_eq; rw [hm_cmv_eq] at hPcmv hrun_cmv
  obtain ⟨P_fb2, X_fb2, hcall_fb2, hP_fb2, hX_fb2⟩ := hP_mv (1#64, ()) m_ph hPcmv
  obtain ⟨f_fb2, ⟨f2, ⟨⟩⟩, m_fb2, hrun_fb2, hPfb2⟩ := zs_k512_runEnv_elim hlk_fb hcall_fb2 hX_fb2
  dsimp only [vals, Arg.val] at hrun_fb2
  obtain ⟨heq_fb2, hm_fb2_eq⟩ := interpFn_ok_eq hrun_fb2 hrun_fb1
  have hf2_eq : f2 = 1760#64 := congrArg Prod.fst heq_fb2
  subst hf2_eq; rw [hm_fb2_eq] at hPfb2 hrun_fb2
  have hcont_fb2 := hP_fb2 (1760#64, ()) m_ph hPfb2
  let rem := BitVec.ofNat 64 wInit.length - 2304#64 - 1760#64
  have hrem_nat : rem.toNat = wInit.length - 4064 := by
    dsimp only [rem]
    rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by
      rw [hav_hdr, show (1760#64 : BitVec 64).toNat = 1760 from rfl]; omega)),
      hav_hdr, show (1760#64 : BitVec 64).toNat = 1760 from rfl]; omega
  simp only [zs_k512_wp_group, zs_k512_wp_call, Closed, wp_let_add_eq, wp_let_sub_eq,
    wp_let_mul_eq, wp_let_shl_eq, wp_let_cmp_eq, wp_let_sext_eq, wp_jnz, wp_ret, wp_store,
    wp_jump, vals_nil, vals_cons, Arg.val_var, Arg.val_imm, liftCmp, lift2,
    CmpOp.evalBits, cast_eq] at hcont_fb2
  let del_cap : BitVec 64 := if 524288 ≤ rem.toNat then 4096#64 else 8#64
  have hdel_le : del_cap.toNat ≤ 4096 := by dsimp only [del_cap]; split <;> decide
  have hite : ∀ {Js : Tup Cont [[i64]]} (c : Prop) [Decidable c] {a b : BitVec 64} {mv : Mem 64},
      (c → Js.fst (a, ()) mv) → (¬ c → Js.fst (b, ()) mv) →
      Js.fst ((if c then a else b), ()) mv := by
    intro Js c _ a b mv ha hb
    split
    · exact ha ‹_›
    · exact hb ‹_›
  have hE := hcont_fb2 (_, ()) ⟨fun _ _ h => h, trivial⟩
  have hcont_d := hite (524288 ≤ rem.toNat)
    (fun h524 => hE.1 (by
      simp only [BitVec.ule, show (524288 : BitVec 64).toNat = 524288 from rfl,
        decide_eq_true_eq]; exact h524))
    (fun h524 => hE.2 (by
      simp only [BitVec.ule, show (524288 : BitVec 64).toNat = 524288 from rfl,
        decide_eq_false_iff_not]; exact h524))
  dsimp only at hcont_d
  obtain ⟨P_ec, X_ec, hcall_ec, hP_ec, hX_ec⟩ := hcont_d
  obtain ⟨f_ec, ⟨ext_cap, ⟨⟩⟩, m_ec, hrun_ec, hPec⟩ :=
    zs_k512_runEnv_elim (lookupFn_of_mem full_moduleOk.nodup zs_k512_mem_ec) hcall_ec hX_ec
  dsimp only [vals, Arg.val] at hrun_ec
  have hec_bd : ext_cap.toNat ≤ 4194304 ∧ 4 * ext_cap.toNat ≤ rem.toNat / 8 ∧ m_ec = m_ph := by
    have hwp_ec := full_moduleOk.ofModule.wp_mem zs_k512_mem_ec
      ⟨List.mem_append_left _ (List.mem_map_of_mem zs_k512_mem_ec),
       zs_fullEnv_has_calc_extend_cap (rem, ()) m_ph
         (fun (r, ()) mv => r.toNat ≤ 4194304 ∧ 4 * r.toNat ≤ rem.toNat / 8 ∧ mv = m_ph)
         (fun _ _ _ _ => False) (fun _ h1 _ h2 => ⟨h1, h2, rfl⟩)⟩
    obtain ⟨_, ⟨r', ⟨⟩⟩, _, hr', h1', h2', rfl⟩ :=
      interpFn_terminates_of_wp full_moduleOk rfl zs_k512_mem_ec hwp_ec
    obtain ⟨heq, hmeq⟩ := interpFn_ok_eq hrun_ec hr'
    have : ext_cap = r' := congrArg Prod.fst heq; subst this; exact ⟨h1', h2', hmeq⟩
  obtain ⟨hext_cap_le, hext_le, hm_ec_eq⟩ := hec_bd
  rw [hm_ec_eq] at hPec
  obtain ⟨P_sc, X_sc, hcall_sc, hP_sc, hX_sc⟩ := hP_ec (ext_cap, ()) m_ph hPec
  obtain ⟨f_sc, ⟨scr_cap, ⟨⟩⟩, m_sc, hrun_sc, hPsc⟩ :=
    zs_k512_runEnv_elim (lookupFn_of_mem full_moduleOk.nodup zs_k512_mem_sc) hcall_sc hX_sc
  dsimp only [vals, Arg.val] at hrun_sc
  obtain ⟨hscr_ge, hm_sc_eq⟩ := zs_kissat_calc_scratch_cap_ge
    (by rw [show (2304 : BitVec 64) = 2304#64 from rfl, hrem_n]; omega) hrun_sc
  rw [hm_sc_eq] at hPsc hrun_sc
  have hscr_bd : scr_cap.toNat ≤ 67108864 ∧ 4 * scr_cap.toNat ≤ rem.toNat / 4 := by
    have hwp_sc := full_moduleOk.ofModule.wp_mem zs_k512_mem_sc
      ⟨List.mem_append_left _ (List.mem_map_of_mem zs_k512_mem_sc),
       zs_fullEnv_has_calc_scratch_cap (rem, ()) m_ph
         (fun (r, ()) _ => r.toNat ≤ 67108864 ∧ 4 * r.toNat ≤ rem.toNat / 4)
         (fun _ _ _ _ => False) (fun _ h1 _ h2 => ⟨h1, h2⟩)⟩
    obtain ⟨_, ⟨r', ⟨⟩⟩, _, hr', h1', h2'⟩ :=
      interpFn_terminates_of_wp full_moduleOk rfl zs_k512_mem_sc hwp_sc
    obtain ⟨heq, _⟩ := interpFn_ok_eq hrun_sc hr'
    have : scr_cap = r' := congrArg Prod.fst heq; subst this; exact ⟨h1', h2'⟩
  rcases hscr_bd with ⟨hscr_cap_le, hscr_le⟩
  have hcont_sc := hP_sc (scr_cap, ()) m_ph hPsc
  have hdyn_nat : (del_cap * 12#64 + (ext_cap <<< 2) + (scr_cap <<< 2)).toNat =
      del_cap.toNat * 12 + 4 * ext_cap.toNat + 4 * scr_cap.toNat := by
    have hlt64 := rem.isLt
    have hsh1 : (ext_cap <<< 2).toNat = 4 * ext_cap.toNat := by
      rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by omega)]; omega
    have hsh2 : (scr_cap <<< 2).toNat = 4 * scr_cap.toNat := by
      rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by omega)]; omega
    have hm12 : (del_cap * 12#64).toNat = del_cap.toNat * 12 := by
      rw [BitVec.toNat_mul, show (12#64 : BitVec 64).toNat = 12 from rfl,
        Nat.mod_eq_of_lt (by omega)]
    have hlt_a : del_cap.toNat * 12 + 4 * ext_cap.toNat < 2 ^ 64 := by omega
    have hlt_b : del_cap.toNat * 12 + 4 * ext_cap.toNat + 4 * scr_cap.toNat < 2 ^ 64 := by omega
    rw [BitVec.toNat_add, BitVec.toNat_add, hm12, hsh1, hsh2,
      Nat.mod_eq_of_lt hlt_a, Nat.mod_eq_of_lt hlt_b]
  have hlt_dyn :
      rem.ult (del_cap * 12#64 + (ext_cap <<< 2) + (scr_cap <<< 2) + 136#64) = false := by
    have hlt64 := rem.isLt
    simp only [BitVec.ult, decide_eq_false_iff_not, BitVec.toNat_add, hdyn_nat,
      show (136#64 : BitVec 64).toNat = 136 from rfl]; omega
  have hsext2 : (BitVec.signExtend 64 (2 : BitVec 32)).toNat % 64 = 2 := rfl
  have hcont_fin := (hcont_sc (_, ()) ⟨fun _ _ h => h, trivial⟩).2 (by
    simp only [hsext2, BitVec.zero_mul, BitVec.add_zero]
    exact hlt_dyn)
  dsimp only at hcont_fin
  obtain ⟨_, _, _, P_ia, X_ia, hcall_ia, hP_ia, hX_ia⟩ := hcont_fin
  obtain ⟨f_ia, ⟨⟩, m_ia, hrun_ia, hPia⟩ :=
    zs_k512_runEnv_elim (lookupFn_of_mem full_moduleOk.nodup zs_k512_mem_ia) hcall_ia hX_ia
  dsimp only [vals, Arg.val] at hrun_ia
  obtain ⟨P_ih, X_ih, hcall_ih, hP_ih, hX_ih⟩ := hP_ia () m_ia hPia
  obtain ⟨f_ih, ⟨⟩, m_ih, hrun_ih, hPih⟩ :=
    zs_k512_runEnv_elim (lookupFn_of_mem full_moduleOk.nodup zs_k512_mem_ih) hcall_ih hX_ih
  dsimp only [vals, Arg.val] at hrun_ih
  obtain ⟨P_z1, X_z1, hcall_z1, hP_z1, hX_z1⟩ := hP_ih () m_ih hPih
  obtain ⟨f_z1, ⟨⟩, m_z1, hrun_z1, hPz1⟩ :=
    zs_k512_runEnv_elim (lookupFn_of_mem full_moduleOk.nodup zs_k512_mem_zt1) hcall_z1 hX_z1
  dsimp only [vals, Arg.val] at hrun_z1
  obtain ⟨P_z2, X_z2, hcall_z2, hP_z2, hX_z2⟩ := hP_z1 () m_z1 hPz1
  obtain ⟨f_z2, ⟨⟩, m_z2, hrun_z2, hPz2⟩ :=
    zs_k512_runEnv_elim (lookupFn_of_mem full_moduleOk.nodup zs_k512_mem_zt2) hcall_z2 hX_z2
  dsimp only [vals, Arg.val] at hrun_z2
  rcases hP_z2 () m_z2 hPz2 with ⟨_, rfl⟩
  let hd1 := hd0.set_delayed_cap del_cap
  let hd2 := hd1.set_extend_cap ext_cap
  let hd_s3 := hd2.set_scratch_cap scr_cap
  have hm1 := (zs_bytes_store_bits (k := 8) (off := 448) del_cap (by decide)
    (by rw [FullHdr.toBytes_length]; decide) (by rw [FullHdr.toBytes_length]; exact h1152_64)
    (FullHdr.set_delayed_cap_toBytes hd0 del_cap) hmph_hd0).2
  have hm2 := (zs_bytes_store_bits (k := 8) (off := 904) ext_cap (by decide)
    (by rw [FullHdr.toBytes_length]; decide) (by rw [FullHdr.toBytes_length]; exact h1152_64)
    (FullHdr.set_extend_cap_toBytes hd1 ext_cap) hm1).2
  have hm_s3 := (zs_bytes_store_bits (k := 8) (off := 928) scr_cap (by decide)
    (by rw [FullHdr.toBytes_length]; decide) (by rw [FullHdr.toBytes_length]; exact h1152_64)
    (FullHdr.set_scratch_cap_toBytes hd2 scr_cap) hm2).2
  have h1d : hd_s3.delayed_cap = del_cap := by
    dsimp only [hd_s3, hd2, hd1, FullHdr.set_scratch_cap, FullHdr.set_extend_cap,
      FullHdr.set_delayed_cap]
  have h1e : hd_s3.extend_cap = ext_cap := by
    dsimp only [hd_s3, hd2, hd1, FullHdr.set_scratch_cap, FullHdr.set_extend_cap,
      FullHdr.set_delayed_cap]
  have h1s : hd_s3.scratch_cap = scr_cap := by
    dsimp only [hd_s3, FullHdr.set_scratch_cap]
  exact ⟨hd_s3, del_cap, ext_cap, scr_cap, _, m_ia, m_ih, m_z1, m_z2, f_ia, f_ih, f_z1, f_z2, f_ti,
    h1d, h1e, h1s, hdel_le, hext_cap_le, hext_le, hscr_ge, hscr_cap_le, hscr_le, hm_s3,
    hrun_ia, hrun_ih, hrun_z1, hrun_z2, hrun_ti⟩

private theorem zs_cec_init_ws_512k_scrCap {inPtr workPtr fuel : BitVec 64} {wInit : List UInt8}
    (h512 : 524288 ≤ wInit.length) (hfit : inPtr.toNat + 10 < 2 ^ 64)
    (hwfit : workPtr.toNat + wInit.length < 2 ^ 64)
    (hdj : (zsCecKittenDimacs.At inPtr).inter (wInit.At workPtr) = ∅)
    {f : Nat} {m' : Mem 64}
    (hrun : interpFn kissatModule f fnInitWs
      (inPtr, inPtr + 10#64, workPtr, BitVec.ofNat 64 wInit.length, fuel, ())
      ((zsCecKittenDimacs.At inPtr).union (wInit.At workPtr)) =
        .ok (workPtr + 2304#64, ()) m') :
    ∃ scr : BitVec 64, loadVal m' i64 (workPtr + 2304#64 + 928#64) = some scr ∧
      24576 ≤ scr.toNat := by
  haveI : ModuleNoStackAlloc kissatModule := ModuleNoStackAlloc.of_opsDet kissatModule_opsDet
  let hp := workPtr + 2304#64
  let rem := BitVec.ofNat 64 wInit.length - 2304#64 - 1760#64
  have hhp_nat : hp.toNat = workPtr.toNat + 2304 := by
    dsimp only [hp]
    rw [BitVec.toNat_add, show (2304#64 : BitVec 64).toNat = 2304 from rfl,
      Nat.mod_eq_of_lt (by omega)]
  have hwl : (BitVec.ofNat 64 wInit.length).toNat = wInit.length := by
    rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
  have hrem_nat : rem.toNat = wInit.length - 4064 := by
    dsimp only [rem]
    have h1 : (BitVec.ofNat 64 wInit.length - 2304#64).toNat = wInit.length - 2304 := by
      rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by
        rw [hwl, show (2304#64 : BitVec 64).toNat = 2304 from rfl]; omega)),
        hwl, show (2304#64 : BitVec 64).toNat = 2304 from rfl]
    rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by
      rw [h1, show (1760#64 : BitVec 64).toNat = 1760 from rfl]; omega)),
      h1, show (1760#64 : BitVec 64).toNat = 1760 from rfl]; omega
  obtain ⟨hd_s3, del_cap, ext_cap, scr_cap, m_s3, m_ia, m_ih, m_z1, m_z2,
      f_ia, f_ih, f_z1, f_z2, f_ti,
      hd_d, hd_e, hd_s, hdel_le, hext_cap_le, hext_le, hscr_ge, hscr_cap_le, hscr_le,
      hm_s3, hrun_ia, hrun_ih, hrun_z1, hrun_z2, hrun_ti⟩ :=
    zs_cec_init_ws_512k_phase1 h512 hfit hwfit hdj hrun
  change 4 * ext_cap.toNat ≤ rem.toNat / 8 at hext_le
  change 4 * scr_cap.toNat ≤ rem.toNat / 4 at hscr_le
  let R_ws := bytes inPtr zsCecKittenDimacs ⋆ region workPtr 2304 ⋆
    region (hp + 1152#64) (wInit.length - 3456)
  let dn := del_cap * 12#64 + (ext_cap <<< 2) + (scr_cap <<< 2)
  let adyn := rem - dn
  have hdyn_nat : dn.toNat = del_cap.toNat * 12 + 4 * ext_cap.toNat + 4 * scr_cap.toNat := by
    dsimp only [dn]
    have hlt64 := rem.isLt
    have hsh1 : (ext_cap <<< 2).toNat = 4 * ext_cap.toNat := by
      rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by omega)]; omega
    have hsh2 : (scr_cap <<< 2).toNat = 4 * scr_cap.toNat := by
      rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by omega)]; omega
    have hm12 : (del_cap * 12#64).toNat = del_cap.toNat * 12 := by
      rw [BitVec.toNat_mul, show (12#64 : BitVec 64).toNat = 12 from rfl,
        Nat.mod_eq_of_lt (by omega)]
    have hlt_a : del_cap.toNat * 12 + 4 * ext_cap.toNat < 2 ^ 64 := by omega
    have hlt_b : del_cap.toNat * 12 + 4 * ext_cap.toNat + 4 * scr_cap.toNat < 2 ^ 64 := by omega
    rw [BitVec.toNat_add, BitVec.toNat_add, hm12, hsh1, hsh2,
      Nat.mod_eq_of_lt hlt_a, Nat.mod_eq_of_lt hlt_b]
  have hadyn_nat : adyn.toNat = rem.toNat - dn.toNat := by
    dsimp only [adyn]
    rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by rw [hdyn_nat]; omega))]
  let hd_ia := initArenasUpd hd_s3 hp 1 adyn.toNat
  have hm_ia : (Eq (hd_ia.At hp) ⋆ R_ws) m_ia := by
    have hwp_ia := full_moduleOk.ofModule.wp_mem zs_k512_mem_ia
      ⟨List.mem_append_left _ (List.mem_map_of_mem zs_k512_mem_ia),
       zs_fullEnv_has_init_arenas (hp, hp, 1#64, adyn, ()) m_s3
         (fun _ mv => (Eq (hd_ia.At hp) ⋆ R_ws) mv) (fun _ _ _ _ => False)
         ⟨hd_s3, R_ws, by unfold Kissat.Ref.dimacsBound; decide,
          by rw [hd_d]; unfold Kissat.Ref.dimacsBound; omega,
          by rw [hd_e]; unfold Kissat.Ref.dimacsBound; omega, hm_s3, fun _ h => h⟩⟩
    obtain ⟨_, _, _, hr', hpost'⟩ :=
      interpFn_terminates_of_wp full_moduleOk rfl zs_k512_mem_ia hwp_ia
    exact (interpFn_ok_eq hrun_ia hr').2 ▸ hpost'
  let hd_ih := initHeaderUpd hd_ia 1#64 1#64 fuel
  have hm_ih : (Eq (hd_ih.At hp) ⋆ R_ws) m_ih := by
    have hwp_ih := full_moduleOk.ofModule.wp_mem zs_k512_mem_ih
      ⟨List.mem_append_left _ (List.mem_map_of_mem zs_k512_mem_ih),
       zs_fullEnv_has_init_header (hp, 1#64, 1#64, fuel, ()) m_ia
         (fun _ mv => (Eq (hd_ih.At hp) ⋆ R_ws) mv) (fun _ _ _ _ => False)
         ⟨hd_ia, R_ws, hm_ia, fun _ h => h⟩⟩
    obtain ⟨_, _, _, hr', hpost'⟩ :=
      interpFn_terminates_of_wp full_moduleOk rfl zs_k512_mem_ih hwp_ih
    exact (interpFn_ok_eq hrun_ih hr').2 ▸ hpost'
  have hhd_scr : hd_ih.scratch_cap = scr_cap := by
    dsimp only [hd_ih, hd_ia, initHeaderUpd, initArenasUpd, initPtrsUpd]; exact hd_s
  have hhd_mx : hd_ih.max_vars = 1#64 := by dsimp only [hd_ih, initHeaderUpd]
  have hd_d' : hd_ih.delayed_cap = del_cap := by
    dsimp only [hd_ih, hd_ia, initHeaderUpd, initArenasUpd, initPtrsUpd]; exact hd_d
  have hd_e' : hd_ih.extend_cap = ext_cap := by
    dsimp only [hd_ih, hd_ia, initHeaderUpd, initArenasUpd, initPtrsUpd]; exact hd_e
  have hgeom : InitGeom hd_ih hp (wInit.length - 2304) := by
    have h_ap := fullInitAp_add_rp_le adyn.toNat
    have h_ac : hd_ih.arena_cap.toNat = 2 * fullInitAp adyn.toNat := by
      dsimp only [hd_ih, hd_ia, initHeaderUpd, initArenasUpd]
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold fullInitAp; omega)]
    have h_rc : hd_ih.red_cap.toNat = 2 * fullInitRp adyn.toNat := by
      dsimp only [hd_ih, hd_ia, initHeaderUpd, initArenasUpd]
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold fullInitRp fullInitAp; omega)]
    have h_wc : hd_ih.wcap.toNat = 2 * fullInitWp adyn.toNat := by
      dsimp only [hd_ih, hd_ia, initHeaderUpd, initArenasUpd]
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold fullInitWp; omega)]
    have h_sum_dyn : 4 * hd_ih.arena_cap.toNat + 4 * hd_ih.wcap.toNat + 4 * hd_ih.red_cap.toNat ≤
        adyn.toNat := by rw [h_ac, h_wc, h_rc]; unfold fullInitWp; omega
    have hff1 : Internal.fullFixedBytes 1 = 1760 := by decide
    have hdel_mul : del_cap * 12#64 = BitVec.ofNat 64 (12 * del_cap.toNat) := by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_mul, show (12#64 : BitVec 64).toNat = 12 from rfl, BitVec.toNat_ofNat,
        Nat.mul_comm]
    have hec_shl : ext_cap <<< (2 : Nat) = BitVec.ofNat 64 (4 * ext_cap.toNat) := by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.mul_comm _ 4, BitVec.toNat_ofNat]
    have hmx1 : hd_ih.max_vars.toNat = 1 := by rw [hhd_mx]; rfl
    refine
      { mx_lt := by rw [hhd_mx]; unfold Kissat.Ref.dimacsBound; decide
        ac_lt := by rw [h_ac]; unfold fullInitAp Kissat.Ref.dimacsBound; omega
        wc_lt := by rw [h_wc]; unfold fullInitWp Kissat.Ref.dimacsBound; omega
        dc_lt := by rw [hd_d']; unfold Kissat.Ref.dimacsBound; omega
        rc_lt := by rw [h_rc]; unfold fullInitRp fullInitAp Kissat.Ref.dimacsBound; omega
        ec_lt := by rw [hd_e']; unfold Kissat.Ref.dimacsBound; omega
        sc_lt := by rw [hhd_scr]; unfold Kissat.Ref.dimacsBound; omega
        avail_ge := by omega
        hp_fit := by omega
        hsize := by rw [hmx1, hd_d', hd_e', hhd_scr, hff1]; omega
        ptrs_eq := by
          rw [hmx1]; dsimp only [initPtrsUpd, hd_ih, hd_ia, initHeaderUpd, initArenasUpd]
        watch_stk_eq := by
          rw [h_ac, show 4 * (2 * fullInitAp adyn.toNat) = 8 * fullInitAp adyn.toNat by omega]
          dsimp only [hd_ih, hd_ia, initHeaderUpd, initArenasUpd]
        delayed_eq := by
          rw [h_wc, show 4 * (2 * fullInitWp adyn.toNat) = 8 * fullInitWp adyn.toNat by omega]
          dsimp only [hd_ih, hd_ia, initHeaderUpd, initArenasUpd]
        red_refs_eq := by
          rw [hd_d']; dsimp only [hd_ih, hd_ia, initHeaderUpd, initArenasUpd]; rw [hd_d, hdel_mul]
        extend_stk_eq := by
          rw [h_rc, show 4 * (2 * fullInitRp adyn.toNat) = 8 * fullInitRp adyn.toNat by omega]
          dsimp only [hd_ih, hd_ia, initHeaderUpd, initArenasUpd]
        scratch_buf_eq := by
          rw [hd_e']; dsimp only [hd_ih, hd_ia, initHeaderUpd, initArenasUpd]; rw [hd_e, hec_shl] }
  have hm_un : (region (hp + 1152#64) (wInit.length - 2304 - 1152) ⋆
      (Eq (hd_ih.At hp) ⋆ bytes inPtr zsCecKittenDimacs ⋆ region workPtr 2304)) m_ih := by
    rw [show wInit.length - 2304 - 1152 = wInit.length - 3456 by omega]
    dsimp only [R_ws] at hm_ih; fperm hm_ih
  have hpre := sep_mono (fun _ hr => full_avail_to_pre_arrays hgeom hr) hm_un
  simp only [sep_ex_l, sep_pure_l] at hpre
  obtain ⟨vals, wvals, lmrk, mrk, ph, ptgt, pbst, wbst,
    wvec, repr, tmk, trc, mstk, gu, ll, fl, lvl, rsns, hpa, pos, qp, qn, qs, ftrl, fdec,
    sc_arr, sig_arr, dynArr,
    hv, hwv, hlm, hwvc, hrp, htm, htr, hms, hgu, hll, hmk, hph, hpt, hpb, hwb,
    hfl, hlv, hrs, hhp, hps, hqp, hqn, hqs, hft, hfd, hsc_l, hsg_l, hm_pre⟩ := hpre
  rw [prePart1Arrs_eq] at hm_pre
  have hmd_eq : hd_ih.min_depth.toNat = Internal.fullMinDepthOf hd_ih.max_vars.toNat := by
    have hpt := congrArg FullHdr.min_depth hgeom.ptrs_eq.symm
    dsimp only [initPtrsUpd] at hpt
    rw [hpt, BitVec.toNat_ofNat, Nat.mod_eq_of_lt
      (Nat.lt_of_le_of_lt (fullMinDepthOf_le _) (by decide))]
  let wstk' := if 0 < hd_ih.wcap.toNat then dynArr.wstk.set 0 0#32 else dynArr.wstk
  have hm_z1 : (Eq (hd_ih.At hp) ⋆
      prePart2Arrs hd_ih mrk ph ptgt pbst wbst fl lvl rsns hpa pos qp qn qs ftrl fdec
        sc_arr sig_arr ⋆
      (initZeroedPart1Arrs hd_ih wstk' ⋆ initDynArrsMem hd_ih dynArr ⋆
        initPad hd_ih (wInit.length - 2304) ⋆ bytes inPtr zsCecKittenDimacs ⋆
        region workPtr 2304)) m_z1 := by
    have hwp_z1 := full_moduleOk.ofModule.wp_mem zs_k512_mem_zt1
      ⟨List.mem_append_left _ (List.mem_map_of_mem zs_k512_mem_zt1),
       zs_fullEnv_has_zt1 (hp, ()) m_ih
         (fun _ mv => (Eq (hd_ih.At hp) ⋆
           prePart2Arrs hd_ih mrk ph ptgt pbst wbst fl lvl rsns hpa pos qp qn qs ftrl fdec
             sc_arr sig_arr ⋆
           (initZeroedPart1Arrs hd_ih wstk' ⋆ initDynArrsMem hd_ih dynArr ⋆
             initPad hd_ih (wInit.length - 2304) ⋆ bytes inPtr zsCecKittenDimacs ⋆
             region workPtr 2304)) mv)
         (fun _ _ _ _ => False)
         ⟨hd_ih, vals, wvals, lmrk, wvec, repr, tmk, trc, dynArr.wstk, mstk, gu, ll,
          prePart2Arrs hd_ih mrk ph ptgt pbst wbst fl lvl rsns hpa pos qp qn qs ftrl fdec
            sc_arr sig_arr ⋆ initDynArrsMem hd_ih dynArr ⋆ initPad hd_ih (wInit.length - 2304) ⋆
            bytes inPtr zsCecKittenDimacs ⋆ region workPtr 2304,
          hgeom.mx_lt, by rw [hmd_eq]; exact fullMinDepthOf_le _, hgeom.wc_lt,
          hv, hwv, hlm, hwvc, hrp, htm, htr, dynArr.ok.2.2.2.2.2.2.2.2.2.1,
          by rw [hmd_eq]; exact hms, hgu, hll, by fperm hm_pre,
          fun _ hm4 => by
            dsimp only [initZeroedPart1Arrs, wstk']; rw [hmd_eq] at hm4; fperm hm4⟩⟩
    obtain ⟨_, _, _, hr', hpost'⟩ :=
      interpFn_terminates_of_wp full_moduleOk rfl zs_k512_mem_zt1 hwp_z1
    exact (interpFn_ok_eq hrun_z1 hr').2 ▸ hpost'
  rw [prePart2Arrs_eq] at hm_z1
  have hm_z2 : (Eq (hd_ih.At hp) ⋆ region workPtr 2304 ⋆
      (initZeroedPart2Arrs hd_ih ⋆ initZeroedPart1Arrs hd_ih wstk' ⋆
        initDynArrsMem hd_ih dynArr ⋆ initPad hd_ih (wInit.length - 2304) ⋆
        bytes inPtr zsCecKittenDimacs)) m_z2 := by
    have hwp_z2 := full_moduleOk.ofModule.wp_mem zs_k512_mem_zt2
      ⟨List.mem_append_left _ (List.mem_map_of_mem zs_k512_mem_zt2),
       zs_fullEnv_has_zt2 (hp, ()) m_z1
         (fun _ mv => (Eq (hd_ih.At hp) ⋆ region workPtr 2304 ⋆
           (initZeroedPart2Arrs hd_ih ⋆ initZeroedPart1Arrs hd_ih wstk' ⋆
             initDynArrsMem hd_ih dynArr ⋆ initPad hd_ih (wInit.length - 2304) ⋆
             bytes inPtr zsCecKittenDimacs)) mv)
         (fun _ _ _ _ => False)
         ⟨hd_ih, mrk, ph, ptgt, pbst, wbst, fl, lvl, rsns, hpa, pos, qp, qn, qs, ftrl, fdec,
          sc_arr, sig_arr,
          initZeroedPart1Arrs hd_ih wstk' ⋆ initDynArrsMem hd_ih dynArr ⋆
            initPad hd_ih (wInit.length - 2304) ⋆ bytes inPtr zsCecKittenDimacs ⋆
            region workPtr 2304,
          hgeom.mx_lt, hmk, hph, hpt, hpb, hwb, hfl, hlv, hrs, hhp, hps, hqp, hqn, hqs,
          hft, hfd, hsc_l, hsg_l, by fperm hm_z1,
          fun _ hm5 => by dsimp only [initZeroedPart2Arrs]; fperm hm5⟩⟩
    obtain ⟨_, _, _, hr', hpost'⟩ :=
      interpFn_terminates_of_wp full_moduleOk rfl zs_k512_mem_zt2 hwp_z2
    exact (interpFn_ok_eq hrun_z2 hr').2 ▸ hpost'
  let R_ti := initZeroedPart2Arrs hd_ih ⋆ initZeroedPart1Arrs hd_ih wstk' ⋆
    initDynArrsMem hd_ih dynArr ⋆ initPad hd_ih (wInit.length - 2304) ⋆
    bytes inPtr zsCecKittenDimacs
  have hm_ext : ((fun m => ∃ ext : List (BitVec 64), ext.length = 288 ∧ array64 workPtr ext m) ⋆
      (Eq (hd_ih.At hp) ⋆ R_ti)) m_z2 := by
    have h1 : (region workPtr (8 * 288) ⋆ (Eq (hd_ih.At hp) ⋆ R_ti)) m_z2 := by
      dsimp only [R_ti]; fperm hm_z2
    exact sep_mono (fun _ hx => region_to_array64 288 (by decide) hx) h1
  simp only [sep_ex_l, sep_pure_l] at hm_ext
  obtain ⟨ext, hext_len, hm_ext2⟩ := hm_ext
  have heq_base : hp - 2304#64 = workPtr := BitVec.add_sub_cancel workPtr 2304#64
  have hwm_pre : (wmMem false hp hd_ih.switched ext ⋆
      (bytes hp ((FullHdr.toBytes hd_ih).take 560) ⋆
        bytes (hp + 568#64) ((FullHdr.toBytes hd_ih).drop 568) ⋆ R_ti)) m_z2 :=
    (congrFun (LeanQbe.T.Examples.Kissat.Proofs.Tiers.hdr_ext_to_wmMem_false
      hd_ih hp ext R_ti) m_z2).mp (by rw [heq_base]; fperm hm_ext2)
  let initExt := LeanQbe.T.Examples.Kissat.Spec.Tiers.m6InitExt hd_ih.switched
  have hm_fin : (Eq (hd_ih.At hp) ⋆ (array64 workPtr initExt ⋆ R_ti)) m' := by
    have hwp_ti := full_moduleOk.ofModule.wp_mem zs_k512_mem_ti
      ⟨List.mem_append_left _ (List.mem_map_of_mem zs_k512_mem_ti),
       zs_fullEnv_has_tiers_init (hp, ()) m_z2
         (fun _ mv => (Eq (hd_ih.At hp) ⋆ (array64 workPtr initExt ⋆ R_ti)) mv)
         (fun _ _ _ _ => False)
         ⟨hd_ih.switched, ext,
          bytes hp ((FullHdr.toBytes hd_ih).take 560) ⋆
            bytes (hp + 568#64) ((FullHdr.toBytes hd_ih).drop 568) ⋆ R_ti,
          hext_len, hwm_pre, fun mv hmv => by
            have h2 := (congrFun (LeanQbe.T.Examples.Kissat.Proofs.Tiers.hdr_ext_to_wmMem_false
              hd_ih hp initExt R_ti) mv).mpr hmv
            rw [heq_base, sep_assoc] at h2; exact h2⟩⟩
    obtain ⟨_, _, _, hr', hpost'⟩ :=
      interpFn_terminates_of_wp full_moduleOk rfl zs_k512_mem_ti hwp_ti
    exact (interpFn_ok_eq hrun_ti hr').2 ▸ hpost'
  refine ⟨scr_cap, ?_, hscr_ge⟩
  rw [← hhd_scr]
  exact zs_bytes_load64 (off := 928) (by rw [FullHdr.toBytes_length]; decide)
    (by rw [FullHdr.toBytes_length]; decide) (FullHdr.slice_scratch_cap hd_ih) hm_fin

/-! ## 4. `zs_cecInitKitten_512k_ignore_slot19` -/

private def zsWr10 (dimBuf : BitVec 64) (m0 : Mem 64) : Mem 64 :=
  storeMem (storeMem (storeMem (storeMem (storeMem (storeMem (storeMem (storeMem (storeMem
    (storeMem m0 i8 (dimBuf + 0#64) 112#8)
    i8 (dimBuf + 1#64) 32#8) i8 (dimBuf + 2#64) 99#8)
    i8 (dimBuf + 3#64) 110#8) i8 (dimBuf + 4#64) 102#8)
    i8 (dimBuf + 5#64) 32#8) i8 (dimBuf + 6#64) 49#8)
    i8 (dimBuf + 7#64) 32#8) i8 (dimBuf + 8#64) 48#8)
    i8 (dimBuf + 9#64) 10#8

private theorem zs_storeMem_u8_comm_u64 {ma : Mem 64} {a1 a2 : BitVec 64} (v1 : BitVec 8)
    (v2 : BitVec 64) (hne : ∀ j < 8, a1 ≠ a2 + BitVec.ofNat 64 j) :
    storeMem (storeMem ma i64 a2 v2) i8 a1 v1 = storeMem (storeMem ma i8 a1 v1) i64 a2 v2 := by
  apply ExtHashMap.ext_getElem?; intro a
  rw [← ExtHashMap.get?_eq_getElem?, ← ExtHashMap.get?_eq_getElem?]
  by_cases h1 : a = a1
  · subst h1
    rw [zs_storeMem_get?_ne (fun j hj => (hne j (by change j < 8 at hj; exact hj)).symm)]
    simp only [storeMem, mem_storeInt_def, mem_storeBytes_def,
      ExtHashMap.get?_eq_getElem?, ExtHashMap.union_eq, ExtHashMap.getElem?_union]
    have hmem_at : ((Int.toBytes 1 ((toBits i8 v1).setWidth 8).toInt).At a)[a]? =
        some ((Int.toBytes 1 ((toBits i8 v1).setWidth 8).toInt)[0]'(by
          rw [Int.toBytes_length]; decide)) := by
      rw [← ExtHashMap.get?_eq_getElem?]
      conv => lhs; arg 2; rw [show a = a + BitVec.ofNat 64 0 from (BitVec.add_zero a).symm]
      rw [get?_At_idx (Int.toBytes 1 ((toBits i8 v1).setWidth 8).toInt) a 0
            (by decide) (by rw [Int.toBytes_length]; decide),
        List.getElem?_eq_getElem (by rw [Int.toBytes_length]; decide)]
    have hb1 : i8.bytes = 1 := rfl
    rw [hb1, show 8 * 1 = 8 from rfl, hmem_at, Option.some_or, Option.some_or]
  · rw [zs_storeMem_get?_ne (t := i8) (fun j hj => by
      have hj0 : j = 0 := by change j < 1 at hj; omega
      subst hj0; simpa using Ne.symm h1)]
    by_cases h2 : ∃ j < 8, a = a2 + BitVec.ofNat 64 j
    · rcases h2 with ⟨j, hj, rfl⟩
      unfold storeMem
      rw [mem_storeInt_def, mem_storeBytes_def, mem_storeInt_def, mem_storeBytes_def,
        ExtHashMap.get?_eq_getElem?, ExtHashMap.union_eq, ExtHashMap.getElem?_union,
        ExtHashMap.get?_eq_getElem?, ExtHashMap.union_eq, ExtHashMap.getElem?_union]
      have hmem_at :
          ((Int.toBytes 8 ((toBits i64 v2).setWidth 64).toInt).At a2)[a2 + BitVec.ofNat 64 j]? =
          some ((Int.toBytes 8 ((toBits i64 v2).setWidth 64).toInt)[j]'(by
            rw [Int.toBytes_length]; exact hj)) := by
        rw [← ExtHashMap.get?_eq_getElem?,
          get?_At_idx (Int.toBytes 8 ((toBits i64 v2).setWidth 64).toInt) a2 j
            (by omega) (by rw [Int.toBytes_length]; decide),
          List.getElem?_eq_getElem (by rw [Int.toBytes_length]; exact hj)]
      have hb8 : i64.bytes = 8 := rfl
      rw [hb8, show 8 * 8 = 64 from rfl, hmem_at, Option.some_or, Option.some_or]
    · have hall : ∀ j < 8, a2 + BitVec.ofNat 64 j ≠ a := fun j hj heq => h2 ⟨j, hj, heq.symm⟩
      rw [zs_storeMem_get?_ne (t := i64) (fun j hj => hall j (by change j < 8 at hj; exact hj)),
        zs_storeMem_get?_ne (t := i64) (fun j hj => hall j (by change j < 8 at hj; exact hj)),
        zs_storeMem_get?_ne (t := i8) (fun j hj => by
          have hj0 : j = 0 := by change j < 1 at hj; omega
          subst hj0; simpa using Ne.symm h1)]

private theorem zs_wr10_ok {dimBuf : BitVec 64} {bs0 : List UInt8}
    {R0 : Mem 64 → Prop} {m0 : Mem 64}
    (hlen : bs0.length = 10) (_hfit : dimBuf.toNat + 10 < 2 ^ 64)
    (hm : (bytes dimBuf bs0 ⋆ R0) m0) :
    (bytes dimBuf zsCecKittenDimacs ⋆ R0) (zsWr10 dimBuf m0) ∧
    (∀ k < 10, storeOk m0 i8 (dimBuf + BitVec.ofNat 64 k)) := by
  have hstep : ∀ (bs : List UInt8) (k : Nat) (v : BitVec 8) (ma : Mem 64),
      bs.length = 10 → k < 10 → (bytes dimBuf bs ⋆ R0) ma →
      storeOk ma i8 (dimBuf + BitVec.ofNat 64 k) ∧
      (bytes dimBuf (bs.set k (UInt8.ofBitVec v)) ⋆ R0)
        (storeMem ma i8 (dimBuf + BitVec.ofNat 64 k) v) := by
    intro bs k v ma hbs hk hma
    have hupd : bs.take k ++ Int.toBytes 1 v.toInt ++ bs.drop (k + 1) =
        bs.set k (UInt8.ofBitVec v) := by
      have h1b : Int.toBytes 1 v.toInt = [UInt8.ofBitVec v] := by
        have hv : v = BitVec.ofInt 8 ((UInt8.ofBitVec v).toNat : Int) := by
          rw [BitVec.ofInt_natCast]
          apply BitVec.eq_of_toNat_eq
          rw [BitVec.toNat_ofNat, UInt8.toNat_ofBitVec, Nat.mod_eq_of_lt v.isLt]
        conv => lhs; rw [hv]
        rw [FC.toBytes_ofInt_1_eq, toBytes_u8]
      rw [h1b]
      apply List.ext_getElem (by simp [hbs]; omega)
      intro i hi _
      have hi10 : i < 10 := by simp [hbs] at hi; omega
      have htk_len : (bs.take k).length = k := List.length_take_of_le (by omega)
      have hpre_len : (bs.take k ++ [UInt8.ofBitVec v]).length = k + 1 := by simp [htk_len]
      by_cases hlt : i < k
      · rw [List.getElem_append_left (by omega), List.getElem_append_left (by omega),
          List.getElem_take, List.getElem_set_ne (by omega)]
      · by_cases heq : i = k
        · subst heq
          simp only [List.getElem_append, List.getElem_singleton, List.getElem_set,
            htk_len, hpre_len]
          simp [show i < i + 1 by omega]
        · rw [List.getElem_append_right (by omega), List.getElem_drop,
            List.getElem_set_ne (by omega)]
          congr 1; omega
    exact zs_bytes_store_bits (k := 1) (off := k) v (by decide) (by omega) (by omega) hupd hma
  obtain ⟨_, h1⟩ := hstep _ 0 112#8 m0 hlen (by decide) hm
  obtain ⟨_, h2⟩ := hstep _ 1 32#8 _ (by simp [hlen]) (by decide) h1
  obtain ⟨_, h3⟩ := hstep _ 2 99#8 _ (by simp [hlen]) (by decide) h2
  obtain ⟨_, h4⟩ := hstep _ 3 110#8 _ (by simp [hlen]) (by decide) h3
  obtain ⟨_, h5⟩ := hstep _ 4 102#8 _ (by simp [hlen]) (by decide) h4
  obtain ⟨_, h6⟩ := hstep _ 5 32#8 _ (by simp [hlen]) (by decide) h5
  obtain ⟨_, h7⟩ := hstep _ 6 49#8 _ (by simp [hlen]) (by decide) h6
  obtain ⟨_, h8⟩ := hstep _ 7 32#8 _ (by simp [hlen]) (by decide) h7
  obtain ⟨_, h9⟩ := hstep _ 8 48#8 _ (by simp [hlen]) (by decide) h8
  obtain ⟨_, h10⟩ := hstep _ 9 10#8 _ (by simp [hlen]) (by decide) h9
  have heq : ((((((((((bs0.set 0 (UInt8.ofBitVec 112#8)).set 1 (UInt8.ofBitVec 32#8)).set
      2 (UInt8.ofBitVec 99#8)).set 3 (UInt8.ofBitVec 110#8)).set 4 (UInt8.ofBitVec 102#8)).set
      5 (UInt8.ofBitVec 32#8)).set 6 (UInt8.ofBitVec 49#8)).set 7 (UInt8.ofBitVec 32#8)).set
      8 (UInt8.ofBitVec 48#8)).set 9 (UInt8.ofBitVec 10#8)) = zsCecKittenDimacs := by
    apply List.ext_getElem (by simp [hlen, zsCecKittenDimacs])
    intro i hi _
    have hi10 : i < 10 := by simp [hlen] at hi; exact hi
    match i with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 => simp [zsCecKittenDimacs]
    | _ + 10 => omega
  rw [heq] at h10
  exact ⟨h10, fun k hk => (hstep _ k 0#8 m0 hlen hk hm).1⟩

private theorem zs_union_reassoc_left {a b c : Mem 64}
    (hdj1 : a.inter (b.union c) = ∅) (hdj2 : b.inter c = ∅) :
    (Eq b ⋆ Eq (a.union c)) (a.union (b.union c)) := by
  have hd : b.inter (a.union c) = ∅ := by
    rw [ExtHashMap.eq_empty_iff_forall_not_mem] at hdj1 hdj2 ⊢
    intro q hq; rw [ExtHashMap.inter_eq, ExtHashMap.mem_inter_iff, ExtHashMap.union_eq,
      ExtHashMap.mem_union_iff] at hq
    rcases hq with ⟨hb, ha | hc⟩
    · exact hdj1 q (by
        rw [ExtHashMap.inter_eq, ExtHashMap.mem_inter_iff, ExtHashMap.union_eq,
          ExtHashMap.mem_union_iff]; exact ⟨ha, Or.inl hb⟩)
    · exact hdj2 q (by rw [ExtHashMap.inter_eq, ExtHashMap.mem_inter_iff]; exact ⟨hb, hc⟩)
  have hu : b.union (a.union c) = a.union (b.union c) := by
    apply ExtHashMap.ext_getElem?; intro q
    simp only [ExtHashMap.union_eq, ExtHashMap.getElem?_union]
    cases h1 : c[q]? with
    | some _ => simp
    | none =>
      cases h2 : a[q]? with
      | none => simp
      | some _ =>
        have hnot : q ∉ b := fun hb => by
          rw [ExtHashMap.eq_empty_iff_forall_not_mem] at hdj1
          exact hdj1 q (by
            rw [ExtHashMap.inter_eq, ExtHashMap.mem_inter_iff, ExtHashMap.union_eq,
              ExtHashMap.mem_union_iff]
            exact ⟨ExtHashMap.mem_iff_isSome_getElem?.mpr (by rw [h2]; rfl), Or.inl hb⟩)
        rw [ExtHashMap.getElem?_eq_none hnot]; simp
  exact sep_iff.mpr ⟨_, _, hu, hd, rfl, rfl⟩

private theorem zs_initKitten_run_one {cx : BitVec 64} {s s0 : CecCtxState}
    {dimBs wInit : List UInt8} {R : Mem 64 → Prop} {m0 m_p m_sub' m_tail m_final : Mem 64}
    {f_iw f_mv : Nat} {scr mv : BitVec 64}
    (h512 : 524288 ≤ wInit.length) (hdimLo : 64 ≤ s.dimacs_cap.toNat)
    (hdimFit : s.dimacs_buf.toNat + s.dimacs_cap.toNat < 2 ^ 64)
    (hdimLen : dimBs.length = s.dimacs_cap.toNat)
    (hwfit : s.sub_work.toNat + wInit.length < 2 ^ 64)
    (hsub_avail : s.work_end - s.sub_work = BitVec.ofNat 64 wInit.length)
    (hwe0 : s0.work_end = s.work_end) (hsw0 : s0.sub_work = s.sub_work)
    (hdb0 : s0.dimacs_buf = s.dimacs_buf) (hmv_ne : mv ≠ 0#64)
    (hm0 : (Eq ((toCecCtx s0).At cx) ⋆ (bytesMem s.dimacs_buf dimBs ⋆
      cecSubWorkRaw s.sub_work wInit.length ⋆ R)) m0)
    (h10_0 : (bytes s.dimacs_buf (dimBs.take 10) ⋆ (bytes s.sub_work wInit ⋆
      (Eq ((toCecCtx s0).At cx) ⋆ bytes (s.dimacs_buf + 10#64) (dimBs.drop 10) ⋆ R))) m0)
    (hiw0 : interpFn cecLinkedMod f_iw fnInitWs
      (s.dimacs_buf, s.dimacs_buf + 10#64, s.sub_work, BitVec.ofNat 64 wInit.length, 1000000#64, ())
      (zsWr10 s.dimacs_buf m0) = .ok (s.sub_work + 2304#64, ()) m_p)
    (hscr0 : loadVal m_p i64 (s.sub_work + 2304#64 + 928#64) = some scr)
    (hmv0 : interpFn cecLinkedMod f_mv fnKittenMaxVars (scr, ()) m_p = .ok (mv, ()) m_p)
    (hmp0 : (Eq ((toCecCtx s0).At cx) ⋆ Eq (m_sub'.union m_tail)) m_p)
    (hfin : storeMem (storeMem (storeMem m_p i64 (cx + 152#64) (s.sub_work + 2304#64))
        i32 (cx + 228#64) (mv.setWidth 32)) i32 (cx + 224#64) 1#32 = m_final) :
    ∃ f, interpFn cecLinkedMod f zsCecFnInitKitten (cx, ()) m0 = .ok (true, ()) m_final := by
  haveI : ModuleNoStackAlloc cecLinkedMod := ModuleNoStackAlloc.of_opsDet zs_cecLinkedMod_opsDet
  have hmem_k : zsCecFnInitKitten ∈ cecLinkedMod.fns :=
    List.mem_append_right _ (zs_mem_cecCore_cone (List.mem_cons_of_mem _
      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
  have hwp : Func.wp (Env.ofModule cecLinkedMod (cecLinkedEnv.orRun cecLinkedMod))
      cec_init_kitten_body (cx, ()) m0
      (fun rv mv' => rv = (true, ()) ∧ mv' = m_final) (fun _ _ _ _ => False) := by
    have hlwe : loadVal m0 i64 (cx + 8#64) = some s.work_end := by
      rw [← hwe0]; exact zs_bytes_load64 (off := 8) (by rw [toCecCtx_toBytes_len]; decide)
        (by rw [toCecCtx_toBytes_len]; decide) (CecCtx.slice_work_end (toCecCtx s0)) hm0
    have hlsw : loadVal m0 i64 (cx + 144#64) = some s.sub_work := by
      rw [← hsw0]; exact zs_bytes_load64 (off := 144) (by rw [toCecCtx_toBytes_len]; decide)
        (by rw [toCecCtx_toBytes_len]; decide) (CecCtx.slice_sub_work (toCecCtx s0)) hm0
    have hldb : loadVal m0 i64 (cx + 136#64) = some s.dimacs_buf := by
      rw [← hdb0]; exact zs_bytes_load64 (off := 136) (by rw [toCecCtx_toBytes_len]; decide)
        (by rw [toCecCtx_toBytes_len]; decide) (CecCtx.slice_dimacs_buf (toCecCtx s0)) hm0
    have hlt512 : (s.work_end - s.sub_work).ult 524288 = false := by
      rw [hsub_avail]; simp only [BitVec.ult, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega : wInit.length < 2 ^ 64),
        show (524288 : BitVec 64).toNat = 524288 from rfl, decide_eq_false_iff_not]; omega
    have hlen10 : (dimBs.take 10).length = 10 := List.length_take_of_le (by omega)
    obtain ⟨hwr_sep, hst_ok10⟩ := zs_wr10_ok hlen10 (by omega) h10_0
    have hwr_pres : ∀ (k : Nat) (ma : Mem 64) (v : BitVec 8),
        (∀ j < 10, storeOk ma i8 (s.dimacs_buf + BitVec.ofNat 64 j)) →
        ∀ j < 10, storeOk (storeMem ma i8 (s.dimacs_buf + BitVec.ofNat 64 k) v) i8
          (s.dimacs_buf + BitVec.ofNat 64 j) := by
      intro k ma v hall j hj
      obtain ⟨i0, hi0⟩ := hall j hj
      have his : (ma.get? (s.dimacs_buf + BitVec.ofNat 64 j)).isSome = true := by
        rw [show i8.bytes = 1 from rfl, mem_loadInt_def, mem_loadBytes_def] at hi0
        cases hg : ma.get? (s.dimacs_buf + BitVec.ofNat 64 j) with
        | none =>
          rw [show List.range 1 = [0] from rfl, List.map_singleton,
            show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero, hg] at hi0
          cases hi0
        | some _ => rfl
      have his' := zs_storeMem_isSome_mono (t := i8) (a := s.dimacs_buf + BitVec.ofNat 64 k)
        (v := v) his
      obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp his'
      exact ⟨Int.ofBytes [b], by
        rw [show i8.bytes = 1 from rfl, mem_loadInt_def, mem_loadBytes_def,
          show List.range 1 = [0] from rfl, List.map_singleton,
          show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero, hb]; rfl⟩
    have hs0 := hst_ok10 0 (by decide)
    have hst1 := hwr_pres 0 m0 112#8 hst_ok10; have hs1 := hst1 1 (by decide)
    have hst2 := hwr_pres 1 _ 32#8 hst1; have hs2 := hst2 2 (by decide)
    have hst3 := hwr_pres 2 _ 99#8 hst2; have hs3 := hst3 3 (by decide)
    have hst4 := hwr_pres 3 _ 110#8 hst3; have hs4 := hst4 4 (by decide)
    have hst5 := hwr_pres 4 _ 102#8 hst4; have hs5 := hst5 5 (by decide)
    have hst6 := hwr_pres 5 _ 32#8 hst5; have hs6 := hst6 6 (by decide)
    have hst7 := hwr_pres 6 _ 49#8 hst6; have hs7 := hst7 7 (by decide)
    have hst8 := hwr_pres 7 _ 32#8 hst7; have hs8 := hst8 8 (by decide)
    have hs9 := (hwr_pres 8 _ 48#8 hst8) 9 (by decide)
    have hwr10_ctx : (bytes cx (toCecCtx s0).toBytes ⋆ (bytes s.dimacs_buf zsCecKittenDimacs ⋆
        bytes s.sub_work wInit ⋆ bytes (s.dimacs_buf + 10#64) (dimBs.drop 10) ⋆ R))
        (zsWr10 s.dimacs_buf m0) := by
      change (Eq ((toCecCtx s0).At cx) ⋆ _) _; fperm hwr_sep
    have hldb_wr : loadVal (zsWr10 s.dimacs_buf m0) i64 (cx + 136#64) = some s.dimacs_buf := by
      conv => rhs; rw [← hdb0]
      exact zs_bytes_load64 (off := 136) (by rw [toCecCtx_toBytes_len]; decide)
        (by rw [toCecCtx_toBytes_len]; decide) (CecCtx.slice_dimacs_buf (toCecCtx s0)) hwr10_ctx
    have hlsw_wr : loadVal (zsWr10 s.dimacs_buf m0) i64 (cx + 144#64) = some s.sub_work := by
      conv => rhs; rw [← hsw0]
      exact zs_bytes_load64 (off := 144) (by rw [toCecCtx_toBytes_len]; decide)
        (by rw [toCecCtx_toBytes_len]; decide) (CecCtx.slice_sub_work (toCecCtx s0)) hwr10_ctx
    have hhdr_nz : decide (s.sub_work + 2304 = 0) = false := by
      simp only [decide_eq_false_iff_not]; intro hz
      have h0 := congrArg BitVec.toNat hz
      rw [BitVec.toNat_add, show (2304 : BitVec 64).toNat = 2304 from rfl,
        Nat.mod_eq_of_lt (by omega)] at h0; simp at h0
    have hmv_nz : decide (mv = 0) = false := by simp only [decide_eq_false_iff_not]; exact hmv_ne
    have hsig_iw :
        ("kissat_init_workspace", [i64, i64, i64, i64, i64], [i64]) ∈ cecLinkedMod.sigs :=
      List.mem_append_left _ (List.mem_map_of_mem
        (List.mem_append_left _ (List.mem_append_left _ zs_fnInitWsLit_mem)))
    have hsig_kmv : ("kitten_max_vars", [i64], [i64]) ∈ cecLinkedMod.sigs :=
      List.mem_append_left _ (List.mem_map_of_mem
        (List.mem_append_left _ (List.mem_append_left _ zs_k512_mem_kmv)))
    have hlk_iw : lookupFn cecLinkedMod "kissat_init_workspace" [i64, i64, i64, i64, i64] [i64] =
        some Internal.kissat_init_workspace_body :=
      zs_cecLinked_lookupFn_eq
        (List.mem_append_left _ (List.mem_append_left _ zs_fnInitWsLit_mem)) rfl
    have hlk_kmv : lookupFn cecLinkedMod "kitten_max_vars" [i64] [i64] =
        some Kitten.kitten_max_vars_body :=
      zs_cecLinked_lookupFn_eq (List.mem_append_left _ (List.mem_append_left _ zs_k512_mem_kmv)) rfl
    dsimp only [Func.wp, cec_init_kitten_body, wp_let, Op.wp, OpCode.wp, wp_load, wp_store,
      wp_jnz, wp_ret, vals, Arg.val, liftCmp, lift2, CmpOp.evalBits]
    refine ⟨_, hlwe, _, hlsw, fun h => (by cases (hlt512.symm.trans h)), fun _ =>
      ⟨_, hldb, hs0, hs1, hs2, hs3, hs4, hs5, hs6, hs7, hs8, hs9,
       _, hldb_wr, _, hldb_wr, _, hlsw_wr,
       fun rv mv' => rv = (s.sub_work + 2304#64, ()) ∧ mv' = m_p, fun _ _ _ _ => False,
       ⟨hsig_iw, Or.inr ⟨Internal.kissat_init_workspace_body, f_iw,
         .ok (s.sub_work + 2304#64, ()) m_p, hlk_iw,
         by rw [hsub_avail]; exact hiw0, (fun h => by cases h), ⟨rfl, rfl⟩⟩⟩,
       ?_, fun _ _ _ _ h => h⟩⟩
    rintro _ _ ⟨rfl, hm_eq⟩; rw [hm_eq]
    dsimp only [wp_let, Op.wp, OpCode.wp, wp_load, wp_store, wp_jnz, wp_ret, vals, Arg.val,
      liftCmp, lift2, CmpOp.evalBits]
    refine ⟨fun h => (by cases (hhdr_nz.symm.trans h)), fun _ =>
      ⟨scr, hscr0, fun rv mv' => rv = (mv, ()) ∧ mv' = m_p, fun _ _ _ _ => False,
       ⟨hsig_kmv, Or.inr ⟨Kitten.kitten_max_vars_body, f_mv, .ok (mv, ()) m_p,
         hlk_kmv, hmv0, (fun h => by cases h), ⟨rfl, rfl⟩⟩⟩,
       ?_, fun _ _ _ _ h => h⟩⟩
    rintro _ _ ⟨rfl, hm_eq2⟩; rw [hm_eq2]
    dsimp only [wp_let, Op.wp, OpCode.wp, wp_store, wp_jnz, wp_ret, vals, Arg.val,
      liftCmp, lift2, CmpOp.evalBits]
    refine ⟨fun h => (by cases (hmv_nz.symm.trans h)), fun _ => ?_⟩
    obtain ⟨ha1, hmp1⟩ := zs_bytes_store_bits (k := 8) (off := 152) (s.sub_work + 2304#64)
      (by decide) (by rw [toCecCtx_toBytes_len]; decide) (by rw [toCecCtx_toBytes_len]; decide)
      (CecCtx.set_kissat_hdr_toBytes (toCecCtx s0) _) hmp0
    obtain ⟨ha2, hmp2⟩ := zs_bytes_store_bits (k := 4) (off := 228) (mv.setWidth 32) (by decide)
      (by rw [CecCtx.toBytes_length]; decide) (by rw [CecCtx.toBytes_length]; decide)
      (CecCtx.set_kitten_max_v_toBytes ((toCecCtx s0).set_kissat_hdr (s.sub_work + 2304#64)) _) hmp1
    have ha3 : storeOk _ i32 (cx + 224#64) :=
      zs_bytes_storeOk_u32 (off := 224) (by rw [CecCtx.toBytes_length]; decide)
        (by rw [CecCtx.toBytes_length]; decide) hmp2
    exact ⟨ha1, ha2, ha3, rfl, hfin⟩
  obtain ⟨f, _, _, hr, rfl, rfl⟩ :=
    interpFn_terminates_of_wp (cecLinked_uninl_moduleOk.orRun zs_cecLinkedMod_opsDet) rfl hmem_k hwp
  exact ⟨f, hr⟩

/-- For `524288 ≤ work_end - sub_work`, `cec_init_kitten` unconditionally returns `true` and
overwrites `cx->kissat_hdr`, producing the exact same final memory on `m` and
`storeMem m i64 (cx + 152#64) vFake`! -/
public theorem zs_cecInitKitten_512k_ignore_slot19 {cx : BitVec 64} {s : CecCtxState}
    {dimBs : List UInt8} {R : Mem 64 → Prop} {m : Mem 64} (vFake : BitVec 64)
    (h512 : 524288 ≤ s.work_end.toNat - s.sub_work.toNat)
    (hdimLo : 64 ≤ s.dimacs_cap.toNat)
    (hdimFit : s.dimacs_buf.toNat + s.dimacs_cap.toNat < 2 ^ 64)
    (hdimLen : dimBs.length = s.dimacs_cap.toNat)
    (hsubLe : s.sub_work.toNat ≤ s.work_end.toNat)
    (hm : (cecCtxMem cx s ⋆ bytesMem s.dimacs_buf dimBs ⋆
      cecSubWorkRaw s.sub_work (s.work_end.toNat - s.sub_work.toNat) ⋆ R) m) :
    let m_f := storeMem m i64 (cx + 152#64) vFake
    ∃ f₁ f₂ m',
      interpFn cecLinkedMod f₁ zsCecFnInitKitten (cx, ()) m = .ok (true, ()) m' ∧
      interpFn cecLinkedMod f₂ zsCecFnInitKitten (cx, ()) m_f = .ok (true, ()) m' := by
  haveI : ModuleNoStackAlloc cecLinkedMod := ModuleNoStackAlloc.of_opsDet zs_cecLinkedMod_opsDet
  let avail := s.work_end.toNat - s.sub_work.toNat
  let m_f := storeMem m i64 (cx + 152#64) vFake
  have hm_a : (Eq ((toCecCtx s).At cx) ⋆ (bytesMem s.dimacs_buf dimBs ⋆
      cecSubWorkRaw s.sub_work avail ⋆ R)) m := by rw [cecCtxMem_eq_At] at hm; fperm hm
  have hm_f : (Eq ((toCecCtx { s with kissat_hdr := vFake }).At cx) ⋆
      (bytesMem s.dimacs_buf dimBs ⋆ cecSubWorkRaw s.sub_work avail ⋆ R)) m_f := by
    dsimp only [m_f]; rw [← toCecCtx_set_kissat_hdr s vFake]
    exact (zs_bytes_store_bits (k := 8) (off := 152) vFake (by decide)
      (by rw [toCecCtx_toBytes_len]; decide) (by rw [toCecCtx_toBytes_len]; decide)
      (CecCtx.set_kissat_hdr_toBytes (toCecCtx s) vFake) hm_a).2
  have hsub_u : ∃ wInit : List UInt8, wInit.length = avail ∧
      (bytes s.sub_work wInit ⋆ (Eq ((toCecCtx s).At cx) ⋆ bytesMem s.dimacs_buf dimBs ⋆ R)) m := by
    have h1 : (cecSubWorkRaw s.sub_work avail ⋆ (Eq ((toCecCtx s).At cx) ⋆
        bytesMem s.dimacs_buf dimBs ⋆ R)) m := by fperm hm_a
    unfold cecSubWorkRaw at h1
    rcases sep_iff.mp h1 with ⟨a, b, hu, hdj, ⟨wInit, hwl, ha⟩, hb⟩
    have ha' : bytes s.sub_work wInit a := by
      rwa [bytesMem_eq_bytes s.sub_work wInit (by have := s.work_end.isLt; omega)] at ha
    exact ⟨wInit, hwl, sep_iff.mpr ⟨a, b, hu, hdj, ha', hb⟩⟩
  obtain ⟨wInit, hwl, hm_w⟩ := hsub_u
  have hdim_split : bytesMem s.dimacs_buf dimBs =
      (bytes s.dimacs_buf (dimBs.take 10) ⋆ bytes (s.dimacs_buf + 10#64) (dimBs.drop 10)) := by
    have htake : (dimBs.take 10).length = 10 := List.length_take_of_le (by omega)
    have hdrop : (dimBs.drop 10).length = s.dimacs_cap.toNat - 10 := by simp [hdimLen]
    have hsp := bytesMem_append s.dimacs_buf (dimBs.take 10) (dimBs.drop 10)
    rw [List.take_append_drop, htake,
      bytesMem_eq_bytes s.dimacs_buf (dimBs.take 10) (by omega),
      bytesMem_eq_bytes (s.dimacs_buf + 10#64) (dimBs.drop 10) (by omega)] at hsp
    exact hsp
  have hm_10 : (bytes s.dimacs_buf (dimBs.take 10) ⋆ (bytes s.sub_work wInit ⋆
      (Eq ((toCecCtx s).At cx) ⋆ bytes (s.dimacs_buf + 10#64) (dimBs.drop 10) ⋆ R))) m := by
    rw [hdim_split] at hm_w; fperm hm_w
  have hm_10_f : (bytes s.dimacs_buf (dimBs.take 10) ⋆ (bytes s.sub_work wInit ⋆
      (Eq ((toCecCtx { s with kissat_hdr := vFake }).At cx) ⋆
        bytes (s.dimacs_buf + 10#64) (dimBs.drop 10) ⋆ R))) m_f := by
    have h1 : (Eq ((toCecCtx s).At cx) ⋆ (bytes s.dimacs_buf (dimBs.take 10) ⋆
        bytes s.sub_work wInit ⋆ bytes (s.dimacs_buf + 10#64) (dimBs.drop 10) ⋆ R)) m := by
      fperm hm_10
    have h2 := (zs_bytes_store_bits (k := 8) (off := 152) vFake (by decide)
      (by rw [toCecCtx_toBytes_len]; decide) (by rw [toCecCtx_toBytes_len]; decide)
      (CecCtx.set_kissat_hdr_toBytes (toCecCtx s) vFake) h1).2
    rw [toCecCtx_set_kissat_hdr] at h2
    change (Eq ((toCecCtx { s with kissat_hdr := vFake }).At cx) ⋆ _) m_f at h2
    fperm h2
  have hm10_wr := (zs_wr10_ok (List.length_take_of_le (by omega)) (by omega) hm_10).1
  let m_sub := (zsCecKittenDimacs.At s.dimacs_buf).union (wInit.At s.sub_work)
  have hsub_disj : (zsCecKittenDimacs.At s.dimacs_buf).inter (wInit.At s.sub_work) = ∅ := by
    have h1 : ((bytes s.dimacs_buf zsCecKittenDimacs ⋆ bytes s.sub_work wInit) ⋆
        (Eq ((toCecCtx s).At cx) ⋆ bytes (s.dimacs_buf + 10#64) (dimBs.drop 10) ⋆ R))
        (zsWr10 s.dimacs_buf m) := by fperm hm10_wr
    rcases sep_iff.mp h1 with ⟨_, _, _, _, hcw, _⟩
    rcases sep_iff.mp hcw with ⟨a, b, _, hdj, ha, hb⟩; subst ha; subst hb; exact hdj
  have hwfit : s.sub_work.toNat + wInit.length < 2 ^ 64 := by have := s.work_end.isLt; omega
  have hsub_avail : s.work_end - s.sub_work = BitVec.ofNat 64 wInit.length := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr hsubLe), BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega), hwl]
  have hwp_iw_sub := full_moduleOk.ofModule.wp_mem zs_fnInitWsLit_mem
    ⟨List.mem_append_left _ (List.mem_map_of_mem zs_fnInitWsLit_mem),
     zs_fullEnv_has_init_workspace (s.dimacs_buf, s.dimacs_buf + 10#64, s.sub_work,
        BitVec.ofNat 64 wInit.length, 1000000#64, ()) m_sub
       (fun _ _ => True) (fun _ _ _ _ => False)
       ⟨zsCecKittenDimacs, emp, rfl,
        by rw [show zsCecKittenDimacs.length = 10 from rfl]; omega,
        by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; exact hwfit,
        by rw [sep_emp, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
           exact sep_iff.mpr ⟨_, _, rfl, hsub_disj, rfl, ⟨wInit, rfl, rfl⟩⟩,
        fun _ _ _ => trivial, fun _ _ _ _ _ _ _ _ _ _ => trivial⟩⟩
  obtain ⟨f_iw_k, ⟨hdr_k, ⟨⟩⟩, m_sub', hrun_iw_k, _⟩ :=
    interpFn_terminates_of_wp full_moduleOk rfl zs_fnInitWsLit_mem hwp_iw_sub
  have hhdr_eq : hdr_k = s.sub_work + 2304#64 :=
    zs_cec_init_ws_512k_ne_zero (by omega) (by omega) hwfit hsub_disj hrun_iw_k
  subst hhdr_eq
  obtain ⟨scr, hscr_sub, hscr_ge⟩ :=
    zs_cec_init_ws_512k_scrCap (by omega) (by omega) hwfit hsub_disj hrun_iw_k
  have hrun_iw_cec : interpFn cecLinkedMod f_iw_k fnInitWs
      (s.dimacs_buf, s.dimacs_buf + 10#64, s.sub_work, BitVec.ofNat 64 wInit.length, 1000000#64, ())
      m_sub = .ok (s.sub_work + 2304#64, ()) m_sub' :=
    interpFn_mono_mod zs_cecLinked_namesNodup
      (fun _ hf => List.mem_append_left _ (List.mem_append_left _ hf)) hrun_iw_k
  have hm_sub_fr : (Eq m_sub ⋆ (Eq ((toCecCtx s).At cx) ⋆
      (bytes (s.dimacs_buf + 10#64) (dimBs.drop 10) ⋆ R))) (zsWr10 s.dimacs_buf m) := by
    have h1 : ((bytes s.dimacs_buf zsCecKittenDimacs ⋆ bytes s.sub_work wInit) ⋆
        (Eq ((toCecCtx s).At cx) ⋆ (bytes (s.dimacs_buf + 10#64) (dimBs.drop 10) ⋆ R)))
        (zsWr10 s.dimacs_buf m) := by fperm hm10_wr
    exact sep_mono (fun _ hx => by
      rcases sep_iff.mp hx with ⟨a, b, hu, _, ha, hb⟩; subst ha; subst hb; exact hu) h1
  rcases sep_iff.mp hm_sub_fr with ⟨_, m_fr1, hmu1, hdj1, rfl, hfr1⟩
  rcases sep_iff.mp hfr1 with ⟨_, m_tail, hmt1, hdj_ct1, rfl, _⟩
  have hcomm_wr : zsWr10 s.dimacs_buf m_f =
      storeMem (zsWr10 s.dimacs_buf m) i64 (cx + 152#64) vFake := by
    have hdisj_k : ∀ k < 10, ∀ j < 8,
        s.dimacs_buf + BitVec.ofNat 64 k ≠ cx + 152#64 + BitVec.ofNat 64 j := by
      intro k hk j hj heq
      rw [ExtHashMap.eq_empty_iff_forall_not_mem] at hdj1
      apply hdj1 (s.dimacs_buf + BitVec.ofNat 64 k)
      rw [ExtHashMap.inter_eq, ExtHashMap.mem_inter_iff]
      refine ⟨?_, ?_⟩
      · dsimp only [m_sub]; rw [ExtHashMap.union_eq, ExtHashMap.mem_union_iff]
        exact Or.inl ((mem_At_iff _ _ _).mpr ⟨k, by simpa [zsCecKittenDimacs] using hk, rfl⟩)
      · rw [← hmt1, ExtHashMap.union_eq, ExtHashMap.mem_union_iff]
        left; rw [heq, show (152#64 : BitVec 64) = BitVec.ofNat 64 152 from rfl,
          BitVec.add_assoc, ← BitVec.ofNat_add]
        exact (mem_At_iff _ _ _).mpr ⟨152 + j,
          by rw [show (toCecCtx s).toBytes.length = 240 from toCecCtx_toBytes_len s]; omega, rfl⟩
    dsimp only [zsWr10, m_f]
    rw [zs_storeMem_u8_comm_u64 112#8 vFake (hdisj_k 0 (by decide)),
      zs_storeMem_u8_comm_u64 32#8 vFake (hdisj_k 1 (by decide)),
      zs_storeMem_u8_comm_u64 99#8 vFake (hdisj_k 2 (by decide)),
      zs_storeMem_u8_comm_u64 110#8 vFake (hdisj_k 3 (by decide)),
      zs_storeMem_u8_comm_u64 102#8 vFake (hdisj_k 4 (by decide)),
      zs_storeMem_u8_comm_u64 32#8 vFake (hdisj_k 5 (by decide)),
      zs_storeMem_u8_comm_u64 49#8 vFake (hdisj_k 6 (by decide)),
      zs_storeMem_u8_comm_u64 32#8 vFake (hdisj_k 7 (by decide)),
      zs_storeMem_u8_comm_u64 48#8 vFake (hdisj_k 8 (by decide)),
      zs_storeMem_u8_comm_u64 10#8 vFake (hdisj_k 9 (by decide))]
  have hst_wr : (Eq ((toCecCtx { s with kissat_hdr := vFake }).At cx) ⋆ Eq (m_sub.union m_tail))
      (zsWr10 s.dimacs_buf m_f) := by
    rw [hcomm_wr, ← toCecCtx_set_kissat_hdr s vFake]
    have hpre : (Eq ((toCecCtx s).At cx) ⋆ Eq (m_sub.union m_tail)) (zsWr10 s.dimacs_buf m) := by
      rw [← hmu1, ← hmt1]; exact zs_union_reassoc_left (by rwa [hmt1]) hdj_ct1
    exact (zs_bytes_store_bits (k := 8) (off := 152) vFake (by decide)
      (by rw [toCecCtx_toBytes_len]; decide) (by rw [toCecCtx_toBytes_len]; decide)
      (CecCtx.set_kissat_hdr_toBytes (toCecCtx s) vFake) hpre).2
  rcases sep_iff.mp hst_wr with ⟨_, _, hu_wf, hdj_wf, rfl, rfl⟩
  have hsub_fr2 : (Eq m_sub ⋆ Eq (((toCecCtx { s with kissat_hdr := vFake }).At cx).union m_tail))
      (zsWr10 s.dimacs_buf m_f) := by
    have h1 : (Eq ((toCecCtx { s with kissat_hdr := vFake }).At cx) ⋆ (Eq m_sub ⋆ Eq m_tail))
        (zsWr10 s.dimacs_buf m_f) := by
      have hd_st : m_sub.inter m_tail = ∅ := by
        rw [ExtHashMap.eq_empty_iff_forall_not_mem] at hdj1 ⊢
        intro q hq; rw [ExtHashMap.inter_eq, ExtHashMap.mem_inter_iff] at hq
        exact hdj1 q (by
          rw [ExtHashMap.inter_eq, ExtHashMap.mem_inter_iff, ← hmt1, ExtHashMap.union_eq,
            ExtHashMap.mem_union_iff]; exact ⟨hq.1, Or.inr hq.2⟩)
      exact sep_iff.mpr ⟨_, _, hu_wf, hdj_wf, rfl, sep_iff.mpr ⟨_, _, rfl, hd_st, rfl, rfl⟩⟩
    have h2 : (Eq m_sub ⋆ (Eq ((toCecCtx { s with kissat_hdr := vFake }).At cx) ⋆ Eq m_tail))
        (zsWr10 s.dimacs_buf m_f) := by fperm h1
    rcases sep_iff.mp h2 with ⟨_, _, hu2, hd2, rfl, h2r⟩
    rcases sep_iff.mp h2r with ⟨_, _, hu2r, _, rfl, rfl⟩
    exact sep_iff.mpr ⟨_, _, hu2, hd2, rfl, hu2r⟩
  rcases sep_iff.mp hsub_fr2 with ⟨_, _, hmu2, hdj2, rfl, rfl⟩
  have hdj_ct2 : ((toCecCtx { s with kissat_hdr := vFake }).At cx).inter m_tail = ∅ := by
    rw [ExtHashMap.eq_empty_iff_forall_not_mem] at hdj_wf ⊢
    intro q hq; rw [ExtHashMap.inter_eq, ExtHashMap.mem_inter_iff] at hq
    exact hdj_wf q (by
      rw [ExtHashMap.inter_eq, ExtHashMap.mem_inter_iff, ExtHashMap.union_eq,
        ExtHashMap.mem_union_iff]; exact ⟨hq.1, Or.inr hq.2⟩)
  obtain ⟨hdj1', hrun_iw1⟩ := interpFn_frame hdj1 hrun_iw_cec
  rw [hmu1] at hrun_iw1
  obtain ⟨hdj2', hrun_iw2⟩ := interpFn_frame hdj2 hrun_iw_cec
  rw [hmu2] at hrun_iw2
  let m_post1 := m_sub'.union m_fr1
  let m_post2 := m_sub'.union (((toCecCtx { s with kissat_hdr := vFake }).At cx).union m_tail)
  have hscr_fr1 : loadVal m_post1 i64 (s.sub_work + 2304#64 + 928#64) = some scr :=
    loadVal_frame (sep_iff.mpr ⟨_, _, rfl, hdj1', rfl, rfl⟩) hscr_sub
  have hscr_fr2 : loadVal m_post2 i64 (s.sub_work + 2304#64 + 928#64) = some scr :=
    loadVal_frame (sep_iff.mpr ⟨_, _, rfl, hdj2', rfl, rfl⟩) hscr_sub
  obtain ⟨f_mv0, mv, hrun_mv0, hmv_ne⟩ := zs_kitten_max_vars_run_empty hscr_ge
  have hempty_inter : ∀ ma : Mem 64, (∅ : Mem 64).inter ma = ∅ := fun ma => by
    rw [ExtHashMap.eq_empty_iff_forall_not_mem]; intro a ha
    rw [ExtHashMap.inter_eq, ExtHashMap.mem_inter_iff] at ha
    exact ExtHashMap.not_mem_empty ha.1
  have hempty_union : ∀ ma : Mem 64, (∅ : Mem 64).union ma = ma := fun ma => by
    apply ExtHashMap.ext_getElem?; intro a
    rw [ExtHashMap.union_eq, ExtHashMap.getElem?_union, ExtHashMap.getElem?_empty, Option.or_none]
  have hrun_mv1 : interpFn cecLinkedMod f_mv0 fnKittenMaxVars (scr, ()) m_post1 =
      .ok (mv, ()) m_post1 := by
    have h := (interpFn_frame (F := m_post1) (hempty_inter m_post1) hrun_mv0).2
    rwa [hempty_union] at h
  have hrun_mv2 : interpFn cecLinkedMod f_mv0 fnKittenMaxVars (scr, ()) m_post2 =
      .ok (mv, ()) m_post2 := by
    have h := (interpFn_frame (F := m_post2) (hempty_inter m_post2) hrun_mv0).2
    rwa [hempty_union] at h
  have hp1_ctx : (Eq ((toCecCtx s).At cx) ⋆ Eq (m_sub'.union m_tail)) m_post1 := by
    dsimp only [m_post1]; rw [← hmt1]
    exact zs_union_reassoc_left (by rwa [hmt1]) hdj_ct1
  have hp2_ctx : (Eq ((toCecCtx { s with kissat_hdr := vFake }).At cx) ⋆ Eq (m_sub'.union m_tail))
      m_post2 := zs_union_reassoc_left hdj2' hdj_ct2
  have hst_eq : storeMem m_post1 i64 (cx + 152#64) (s.sub_work + 2304#64) =
      storeMem m_post2 i64 (cx + 152#64) (s.sub_work + 2304#64) := by
    have hs1 := (zs_bytes_store_bits (k := 8) (off := 152) (s.sub_work + 2304#64) (by decide)
      (by rw [toCecCtx_toBytes_len]; decide) (by rw [toCecCtx_toBytes_len]; decide)
      (CecCtx.set_kissat_hdr_toBytes (toCecCtx s) _) hp1_ctx).2
    have hs2 := (zs_bytes_store_bits (k := 8) (off := 152) (s.sub_work + 2304#64) (by decide)
      (by rw [toCecCtx_toBytes_len]; decide) (by rw [toCecCtx_toBytes_len]; decide)
      (CecCtx.set_kissat_hdr_toBytes (toCecCtx { s with kissat_hdr := vFake }) _) hp2_ctx).2
    rw [toCecCtx_set_kissat_hdr] at hs1 hs2
    rcases sep_iff.mp hs1 with ⟨a1, b1, hu1, _, ha1, hb1⟩; subst ha1; subst hb1
    rcases sep_iff.mp hs2 with ⟨a2, b2, hu2, _, ha2, hb2⟩; subst ha2; subst hb2
    rw [← hu1, ← hu2]
  let m_final := storeMem (storeMem (storeMem m_post1 i64 (cx + 152#64) (s.sub_work + 2304#64))
      i32 (cx + 228#64) (mv.setWidth 32)) i32 (cx + 224#64) 1#32
  have hfin2 : storeMem (storeMem (storeMem m_post2 i64 (cx + 152#64) (s.sub_work + 2304#64))
      i32 (cx + 228#64) (mv.setWidth 32)) i32 (cx + 224#64) 1#32 = m_final := by
    dsimp only [m_final]; rw [hst_eq]
  obtain ⟨f₁, hr₁⟩ := zs_initKitten_run_one (s0 := s) (m_final := m_final)
    (by omega) hdimLo hdimFit hdimLen hwfit hsub_avail
    rfl rfl rfl hmv_ne (by rw [hwl]; exact hm_a) hm_10 hrun_iw1 hscr_fr1 hrun_mv1 hp1_ctx rfl
  obtain ⟨f₂, hr₂⟩ := zs_initKitten_run_one (s0 := { s with kissat_hdr := vFake })
    (m_final := m_final) (by omega) hdimLo hdimFit hdimLen hwfit hsub_avail
    rfl rfl rfl hmv_ne (by rw [hwl]; exact hm_f) hm_10_f hrun_iw2 hscr_fr2 hrun_mv2 hp2_ctx hfin2
  exact ⟨f₁, f₂, m_final, hr₁, hr₂⟩

private theorem univNativeBinSlabIndepCecKitten512_std3_bundle : True := by
  let _ := @zs_cecInitKitten_512k_ignore_slot19
  trivial

#assert_std3 univNativeBinSlabIndepCecKitten512_std3_bundle

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivNativeBinSlabIndepCecKitten512
