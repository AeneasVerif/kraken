/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivNativeBinSlabIndepAll
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivNativeBinSlabIndepCecFdPrep
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivNativeBinSlabIndepCecFdBuild
import LeanQbe.T.Examples.Cec.Proofs.Common.Bytes
import LeanQbe.T.Examples.Cec.FrontDoor.Proofs.Common
import LeanQbe.T.Det.FlatInterpDet
import LeanQbe.T.FlatLemmas
import LeanQbe.T.WPLemmas
import LeanQbe.T.Logic.Arith
import LeanQbe.T.Logic.Bytes
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.FrameCalc.Tactic
import LeanQbe.T.Native.Std3Guard
meta import Lean
meta import LeanQbe.T.Logic.FrameCalc.Tactic
meta import LeanQbe.T.Native.Std3Guard

/-!
# Unconditional 6/6 Multi-Binary Universal Zero-Slack `NativeBinAlignedSlabIndep` Capstone
(`SingleFile/UnivNativeBinSlabIndepMulti6`)

Strictly architecture-free (`0` X64 / Amd64 / Arm64 / AArch64 imports, `<= std3`, `100%` direct
`#assert_std3`, `0` `sorry`, `0` custom axioms, `0` `unsafe`, `0` `@[extern]`, `0`
`maxHeartbeats`):
- Proves **`cecFd_pair_tail_reloc : CecFdPairTailRelocHyp`** unconditionally after `StepMiter.lean`
  excludes `[aligned_end - 200, aligned_end)` (`FdCtx`) from `cec_check_bytes`'s workspace.
- Eliminates all residual hypotheses on Binary #3 (**`cecFd_universal_alignedSlabIndep`**) and
  proves the unconditional **`6 / 6`** universal slab-independence capstone
  (**`multi6_universal_alignedSlabIndep`**) plus the compile-time `isForall = false` checked
  `0`-hypothesis witness (**`multi6_universal_alignedSlabIndep_zero_hyp`**).
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.canonAddr true

-- Strict architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "UnivNativeBinSlabIndepMulti6 leaked arch imports: {arch.toList}"

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivNativeBinSlabIndepMulti6

open _root_.Std _root_.Std.ExtHashMap
open LeanQbe.T LeanQbe.T.FC LeanQbe.T.Native
open scoped LeanQbe.T.FC
open LeanQbe.T.Examples.Cec.Ref
open LeanQbe.T.Examples.Cec.Seq
open LeanQbe.T.Examples.Kissat.Src.Full
open LeanQbe.T.Examples.Kissat.Build.Oracle.FullPlan
open LeanQbe.T.Examples.Cec.KissatLink
open LeanQbe.T.Examples.Cec.Spec (bytesMem)
open LeanQbe.T.Examples.Cec.Spec.Driver (cecCheckBytesSpec)
open LeanQbe.T.Examples.Cec.Proofs.Common
open LeanQbe.T.Examples.Cec.Proofs.Full (cecCheckBytesFn)
open LeanQbe.T.Examples.Cec.FrontDoor.Src.Header
open LeanQbe.T.Examples.Cec.FrontDoor.Src.StepMiter
open LeanQbe.T.Examples.Cec.FrontDoor.Src.Module
open LeanQbe.T.Examples.Cec.FrontDoor.Spec
open LeanQbe.T.Examples.Cec.FrontDoor.Link
open LeanQbe.T.Examples.Cec.FrontDoor.Proofs
open LeanQbe.T.Examples.Cec.FrontDoor.Proofs.Full
open LeanQbe.T.Examples.Native.CecFrontDoorProc
open LeanQbe.T.Examples.LeanKernel.SingleFile.NativeBinCb
open LeanQbe.T.Examples.LeanKernel.SingleFile.NativeBinWpCore
open LeanQbe.T.Examples.LeanKernel.SingleFile.NativeBinWp
open LeanQbe.T.Examples.LeanKernel.SingleFile.NativeBinMulti
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivNativeBinSlabIndepBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivNativeBinSlabIndepSimple
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivNativeBinSlabIndepCecPlan
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivNativeBinSlabIndepCec
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivNativeBinSlabIndepCecFd
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivNativeBinSlabIndepCecFdPrep
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivNativeBinSlabIndepCecFdBuild
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivNativeBinSlabIndepAll

/-! ## 1. Module Embeddings & Memory Framing -/


private theorem zs_interpFlat_of_lookup_sub {M₁ M₂ : Module}
    (hsub : ∀ f as bs b, lookupFn M₁ f as bs = some b → lookupFn M₂ f as bs = some b) :
    ∀ {fuel : Nat} {rs : List Ty}
      {ls : List (GroupFrame rs)} {vs : List ((t : Ty) × Val t)}
      {tf : TFlat rs} {m : Mem 64} {r : InterpResult rs},
      r ≠ .outOfFuel → r ≠ .ub →
      interpFlat M₁ fuel ls vs tf m = r →
      interpFlat M₂ fuel ls vs tf m = r
  | 0, _, _, _, _, _, _, hnf, _, h => False.elim (hnf h.symm)
  | fuel + 1, rs, ls, vs, tf, m, r, hnf, hnu, h => by
    cases tf with
    | let_ op k =>
      dsimp only [interpFlat] at h ⊢
      cases hop : evalOp vs op <;> simp_all
      exact zs_interpFlat_of_lookup_sub hsub hnf hnu h
    | roAddr _ _ | fnAddr _ _ | callInd _ _ _ _ | hlt =>
      dsimp only [interpFlat] at h; exact False.elim (hnu h.symm)
    | stackalloc _ _ _ _ _ =>
      dsimp only [interpFlat] at h; exact False.elim (hnf h.symm)
    | load t a k =>
      dsimp only [interpFlat] at h ⊢
      cases ha : evalArg vs a <;> simp_all
      cases hl : loadVal m t _ <;> simp_all
      exact zs_interpFlat_of_lookup_sub hsub hnf hnu h
    | store v a k =>
      dsimp only [interpFlat] at h ⊢
      cases hv : evalArg vs v <;> simp_all
      cases ha : evalArg vs a <;> simp_all
      cases hl : m.loadInt _ _ <;> simp_all
      exact zs_interpFlat_of_lookup_sub hsub hnf hnu h
    | call f bs args k =>
      dsimp only [interpFlat] at h ⊢
      cases ha : evalArgs vs args <;> simp_all
      cases hl : lookupFn M₁ f _ bs with
      | none => rw [hl] at h; exact False.elim (hnu h.symm)
      | some cb =>
        rw [hl] at h; rw [hsub _ _ _ _ hl]; dsimp only at h ⊢
        cases hc : interpFlat M₁ fuel [] (pushTup _ []) (reifyFunc cb) m with
        | outOfFuel => rw [hc] at h; exact False.elim (hnf h.symm)
        | ub => rw [hc] at h; exact False.elim (hnu h.symm)
        | exit g xs m1 =>
          rw [zs_interpFlat_of_lookup_sub hsub (by intro x; cases x) (by intro x; cases x) hc]
          rw [hc] at h; exact h
        | ok rets m1 =>
          rw [zs_interpFlat_of_lookup_sub hsub (by intro x; cases x) (by intro x; cases x) hc]
          rw [hc] at h; exact zs_interpFlat_of_lookup_sub hsub hnf hnu h
    | callTable tbl bs idx args k =>
      dsimp only [interpFlat] at h ⊢
      cases hi : evalArg vs idx <;> simp_all
      cases ha : evalArgs vs args <;> simp_all
      cases ht : tbl.targets[BitVec.toNat _]? <;> simp_all
      cases hl : lookupFn M₁ _ _ bs with
      | none => rw [hl] at h; exact False.elim (hnu h.symm)
      | some cb =>
        rw [hl] at h; rw [hsub _ _ _ _ hl]; dsimp only at h ⊢
        cases hc : interpFlat M₁ fuel [] (pushTup _ []) (reifyFunc cb) m with
        | outOfFuel => rw [hc] at h; exact False.elim (hnf h.symm)
        | ub => rw [hc] at h; exact False.elim (hnu h.symm)
        | exit g xs m1 =>
          rw [zs_interpFlat_of_lookup_sub hsub (by intro x; cases x) (by intro x; cases x) hc]
          rw [hc] at h; exact h
        | ok rets m1 =>
          rw [zs_interpFlat_of_lookup_sub hsub (by intro x; cases x) (by intro x; cases x) hc]
          rw [hc] at h; exact zs_interpFlat_of_lookup_sub hsub hnf hnu h
    | jnz c t e =>
      dsimp only [interpFlat] at h ⊢
      cases hc : evalArg vs c with
      | none => rw [hc] at h; exact False.elim (hnu h.symm)
      | some b => rw [hc] at h; cases b <;> exact zs_interpFlat_of_lookup_sub hsub hnf hnu h
    | jump j args =>
      dsimp only [interpFlat] at h ⊢
      cases ha : evalArgs vs args <;> simp_all
      cases hlk : lookupLabel ls j <;> simp_all
      cases hd : listTyDecEq _ _ with
      | isFalse _ => rw [hd] at h; exact False.elim (hnu h.symm)
      | isTrue _ => rw [hd] at h; exact zs_interpFlat_of_lookup_sub hsub hnf hnu h
    | ret _ | exit _ _ => dsimp only [interpFlat] at h ⊢; exact h
    | group _ _ => dsimp only [interpFlat] at h ⊢; exact zs_interpFlat_of_lookup_sub hsub hnf hnu h

private theorem zs_interpFn_of_lookup_sub {M₁ M₂ : Module}
    (hsub : ∀ f as bs b, lookupFn M₁ f as bs = some b → lookupFn M₂ f as bs = some b)
    {fuel : Nat} {fn : Fn} {args : Tup Val fn.as} {m m' : Mem 64} {r : Tup Val fn.rs}
    (h : interpFn M₁ fuel fn args m = .ok r m') :
    interpFn M₂ fuel fn args m = .ok r m' :=
  zs_interpFlat_of_lookup_sub hsub (by intro x; cases x) (by intro x; cases x) h

private def zsFrameRunEnv (M : Module) (r : Mem 64) : Env :=
  fun f as bs xs m₁ Q X =>
    ∃ (m₂ : Mem 64) (Q₂ : Post bs) (X₂ : XPost),
      (Eq m₂ ⋆ Eq r) m₁ ∧ runEnv M f as bs xs m₂ Q₂ X₂ ∧
      (∀ vs m', (Q₂ vs ⋆ Eq r) m' → Q vs m') ∧
      (∀ g cs ys m', (X₂ g cs ys ⋆ Eq r) m' → X g cs ys m')

private theorem zs_moduleOk_frameRun {Γ : Env} {M : Module}
    (hM : ModuleOk Γ M) (hdet : M.opsDet = true) (r : Mem 64) :
    ModuleOk (zsFrameRunEnv M r) M := by
  refine ⟨hM.nodup, fun pre fn post hsplit => ?_⟩
  have ⟨hwf, hcalls, _⟩ := hM.fnsOk pre fn post hsplit
  have hmem : fn ∈ M.fns := hsplit ▸ List.mem_append_right _ List.mem_cons_self
  refine ⟨hwf, hcalls, ?_⟩
  rintro xs m₁ Q X ⟨m₂, Q₂, X₂, hsep, hrun, hQ, hX⟩
  rcases sep_iff.mp hsep with ⟨_, _, rfl, hdisj, rfl, rfl⟩
  have hwp := runEnv_wp_of_mem hM.nodup hdet (fun _ _ _ _ _ _ _ hr => hr) hmem hwf
    xs m₂ Q₂ X₂ hrun
  have hwpF := Func.wp_frame (r := r) (Γ₂ := zsFrameRunEnv M r)
    (fun f as' bs' args mA P E hd hr =>
      ⟨mA, P, E, sep_iff.mpr ⟨mA, r, rfl, hd, rfl, rfl⟩, hr,
        fun _ _ h => h, fun _ _ _ _ h => h⟩)
    hwf hdisj hwp
  exact wp_mono hQ hX _ _ hwpF

private theorem zs_interpFn_frame {Γ : Env} {M : Module}
    (hM : ModuleOk Γ M) (hext : M.externs = []) (hdet : M.opsDet = true)
    {fuel : Nat} {fn : Fn} (hfn : fn ∈ M.fns)
    {args : Tup Val fn.as} {m m' mF : Mem 64} {r : Tup Val fn.rs}
    (hdisj : m.inter mF = ∅) (h : interpFn M fuel fn args m = .ok r m') :
    ∃ fuel', m'.inter mF = ∅ ∧ interpFn M fuel' fn args (m.union mF) = .ok r (m'.union mF) := by
  haveI : ModuleNoStackAlloc M := ModuleNoStackAlloc.of_opsDet hdet
  have hMF := zs_moduleOk_frameRun hM hdet mF
  have hlk := lookupFn_of_mem hM.nodup hfn
  have hspec : Env.ofModule M (zsFrameRunEnv M mF) fn.name fn.as fn.rs args (m.union mF)
      (fun vs m'' => (Eq m' ⋆ Eq mF) m'' ∧ vs = r) (fun _ _ _ _ => False) :=
    ⟨List.mem_append_left _ (List.mem_map_of_mem hfn),
     m, (fun vs m'' => m'' = m' ∧ vs = r), (fun _ _ _ _ => False),
     sep_iff.mpr ⟨m, mF, rfl, hdisj, rfl, rfl⟩,
     ⟨fn.body, fuel, .ok r m', hlk, h, (fun x => by cases x), ⟨rfl, rfl⟩⟩,
     fun vs m'' hsep => by
       rcases sep_iff.mp hsep with ⟨m1, m2, rfl, hd, ⟨hm1, hvs⟩, hm2⟩
       rw [← hm2] at hd
       exact ⟨sep_iff.mpr ⟨m', mF, by rw [hm1, hm2], by rw [← hm1]; exact hd, rfl, rfl⟩,
         hvs⟩,
     fun _ _ _ _ hsep => by rcases sep_iff.mp hsep with ⟨_, _, _, _, hf, _⟩; exact hf⟩
  obtain ⟨fuel', r', m'', hrun', hsep', rfl⟩ :=
    interpFn_terminates_of_wp hMF hext hfn (hMF.ofModule.wp_mem hfn hspec)
  rcases sep_iff.mp hsep' with ⟨_, _, rfl, hd', rfl, rfl⟩
  exact ⟨fuel', hd', hrun'⟩


private theorem zs_lookup_reducer_sub_cecFd :
    ∀ f as bs b, lookupFn cecFrontDoorReducerModule f as bs = some b →
      lookupFn cecFdMod f as bs = some b := by
  intro f as bs b hlk
  obtain ⟨fn, hmem, rfl, rfl, rfl, rfl⟩ := lookupFn_some hlk
  have hmem_pair : fn ∈ cecFrontDoorPairModule.fns :=
    cecFrontDoorPairModule_fns_split ▸ List.mem_append_left _ hmem
  have hmem_fd : fn ∈ cecFdMod.fns :=
    List.mem_append_left _ (List.mem_append_right _ hmem_pair)
  exact lookupFn_of_mem cecFdMod_ok.nodup hmem_fd

private theorem zs_lookup_plan_sub_cecFd :
    ∀ f as bs b, lookupFn cecPlanLinkedMod f as bs = some b →
      lookupFn cecFdMod f as bs = some b := by
  intro f as bs b hlk
  obtain ⟨fn, hmem, rfl, rfl, rfl, rfl⟩ := lookupFn_some hlk
  have hmem_fd : fn ∈ cecFdMod.fns :=
    List.mem_append_left _ (List.mem_append_left _ hmem)
  exact lookupFn_of_mem cecFdMod_ok.nodup hmem_fd

/-! ## 4. `cec_check_aiger_pair` Relocation & Unconditional `6 / 6` Capstone -/

private theorem zs_align8_bv64_eq {n : Nat} (hn : n + 7 < 2 ^ 64) :
    ((BitVec.ofNat 64 n + 7#64) &&& 0xFFFFFFFFFFFFFFF8#64) = BitVec.ofNat 64 (align8Nat n) := by
  apply BitVec.eq_of_toNat_eq
  have h1 := align8_bv64_mask (BitVec.ofNat 64 n + 7#64)
  have hadd : (BitVec.ofNat 64 n + 7#64).toNat = n + 7 := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, show (7#64 : BitVec 64).toNat = 7 from rfl,
      Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  rw [h1, BitVec.toNat_shiftLeft, BitVec.toNat_ushiftRight, hadd, BitVec.toNat_ofNat]
  unfold align8Nat
  rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega),
    Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow]

private theorem zs_align8Down_bv64_eq {n : Nat} (hn : n < 2 ^ 64) :
    (BitVec.ofNat 64 n &&& 0xFFFFFFFFFFFFFFF8#64) = BitVec.ofNat 64 ((n / 8) * 8) := by
  apply BitVec.eq_of_toNat_eq
  have h1 := align8_bv64_mask (BitVec.ofNat 64 n)
  rw [h1, BitVec.toNat_shiftLeft, BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt hn, Nat.mod_eq_of_lt (by omega), Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq,
    show (2 ^ 3 : Nat) = 8 by decide, Nat.mod_eq_of_lt (by omega)]

private theorem zs_cecFdPair_step {descPtr hintsPtr hintsLen : BitVec 64}
    {d : CecPairDescState} {R : Mem 64 → Prop} {m : Mem 64}
    {fb : Nat} {cec2Len : BitVec 64} {mB : Mem 64} {rc : BitVec 64}
    (hdp : descPtr ≠ 0#64)
    (hm : (cecPairDescMem descPtr d ⋆ R) m)
    (hBuild : interpFn cecFdMod fb cecBuildAigerStepMiterFn (descPtr, ()) m =
      .ok (cec2Len, ()) mB)
    (hZero : cec2Len = 0#64 → rc = 0#64)
    (hLt200 : cec2Len ≠ 0#64 → d.work_cap.toNat < 200 → rc = 0#64)
    (hGeUs : cec2Len ≠ 0#64 → 200 ≤ d.work_cap.toNat →
      let off := (cec2Len + 7#64) &&& 0xFFFFFFFFFFFFFFF8#64
      let usable := (d.work_cap &&& 0xFFFFFFFFFFFFFFF8#64) - 200#64
      usable.toNat ≤ off.toNat → rc = 0#64)
    (hCall : cec2Len ≠ 0#64 → 200 ≤ d.work_cap.toNat →
      let off := (cec2Len + 7#64) &&& 0xFFFFFFFFFFFFFFF8#64
      let usable := (d.work_cap &&& 0xFFFFFFFFFFFFFFF8#64) - 200#64
      off.toNat < usable.toNat →
      ∃ fC mC, interpFn cecFdMod fC cecCheckBytesFn
        (d.work_ptr, cec2Len, hintsPtr, hintsLen, d.work_ptr + off, usable - off, ()) mB =
        .ok (rc, ()) mC) :
    ∃ f m', interpFn cecFdMod f cecCheckAigerPairFn (descPtr, hintsPtr, hintsLen, ()) m =
      .ok (rc, ()) m' := by
  haveI : ModuleNoStackAlloc cecFdMod := ModuleNoStackAlloc.of_opsDet cecFdUnit_opsDet
  have hnd := cecFdMod_ok.nodup
  have hfnPair : cecCheckAigerPairFn ∈ cecFdMod.fns :=
    List.mem_append_left _ (List.mem_append_right _
      (cecFrontDoorPairModule_fns_split ▸ List.mem_append_right _ List.mem_cons_self))
  have hfnBuild : cecBuildAigerStepMiterFn ∈ cecFdMod.fns :=
    List.mem_append_left _ (List.mem_append_right _
      (cecFrontDoorPairModule_fns_split ▸
        List.mem_append_left _ (zs_fdReducer_mem_of_getElem? 18 rfl)))
  have hfnChk : cecCheckBytesFn ∈ cecFdMod.fns :=
    List.mem_append_left _ (List.mem_append_left _
      (cecCheckBytesFn_mem_linked (kissatModule.inlinePlan fullPlan)))
  have hldWp : loadVal m i64 (descPtr + 48#64) = some d.work_ptr := by
    unfold cecPairDescMem at hm
    exact loadVal_array64 (i := 6) (by simp [CecPairDescState.u64s]) hm
  have hldWc : loadVal m i64 (descPtr + 56#64) = some d.work_cap := by
    unfold cecPairDescMem at hm
    exact loadVal_array64 (i := 7) (by simp [CecPairDescState.u64s]) hm
  have hwp : Func.wp (Env.ofModule cecFdMod (cecFdEnv.orRun cecFdMod)) cecCheckAigerPairFn.body
      (descPtr, hintsPtr, hintsLen, ()) m (fun r _ => r = (rc, ())) (fun _ _ _ _ => False) := by
    unfold Func.wp cecCheckAigerPairFn cec_check_aiger_pair_body
    simp only [wp_let_cmp_eq, wp_jnz, Arg.val_var, Arg.val_imm, liftCmp, evalBits_eq_beq, cast_eq]
    change ((descPtr == 0#64) = true → _) ∧ ((descPtr == 0#64) = false → _)
    rw [beq_false_of_ne hdp]
    refine ⟨(fun h => (by cases h)), fun _ => ?_⟩
    rw [wp_let]; dsimp only [Op.wp, OpCode.wp, lift2, vals, Arg.val_var, Arg.val_imm]
    rw [wp_load]; dsimp only [Arg.val_var]
    refine ⟨d.work_ptr, hldWp, ?_⟩
    rw [wp_let]; dsimp only [Op.wp, OpCode.wp, lift2, vals, Arg.val_var, Arg.val_imm]
    rw [wp_load]; dsimp only [Arg.val_var]
    refine ⟨d.work_cap, hldWc, ?_⟩
    apply wp_call_of_spec
    refine zs_fd_call_orRun hnd hfnBuild hBuild ?_
    rw [wp_let_cmp_eq, wp_jnz]
    dsimp only [Arg.val_var, Arg.val_imm, liftCmp, evalBits_eq_beq, cast_eq]
    by_cases hz : cec2Len = 0#64
    · change ((cec2Len == 0#64) = true → _) ∧ ((cec2Len == 0#64) = false → _)
      rw [beq_iff_eq.mpr hz]
      exact ⟨fun _ => by rw [wp_ret]; exact congrArg (·, ()) (hZero hz).symm,
        fun h => (by cases h)⟩
    · change ((cec2Len == 0#64) = true → _) ∧ ((cec2Len == 0#64) = false → _)
      rw [beq_false_of_ne hz]
      refine ⟨(fun h => (by cases h)), fun _ => ?_⟩
      rw [wp_let]
      dsimp only [Op.wp, OpCode.wp, liftCmp, CmpOp.evalBits, BitVec.ult, vals, Arg.val_var,
        Arg.val_imm]
      rw [wp_jnz]
      by_cases h200 : d.work_cap.toNat < 200
      · have hd : decide (d.work_cap.toNat < (200#64 : BitVec 64).toNat) = true :=
          decide_eq_true (by simpa only [show (200#64 : BitVec 64).toNat = 200 from rfl] using h200)
        change (decide (d.work_cap.toNat < (200#64 : BitVec 64).toNat) = true → _) ∧
          (decide (d.work_cap.toNat < (200#64 : BitVec 64).toNat) = false → _)
        rw [hd]
        exact ⟨fun _ => by rw [wp_ret]; exact congrArg (·, ()) (hLt200 hz h200).symm,
          fun h => (by cases h)⟩
      · have hge200 : 200 ≤ d.work_cap.toNat := Nat.le_of_not_lt h200
        have hd : decide (d.work_cap.toNat < (200#64 : BitVec 64).toNat) = false :=
          decide_eq_false (by rw [show (200#64 : BitVec 64).toNat = 200 from rfl]; omega)
        change (decide (d.work_cap.toNat < (200#64 : BitVec 64).toNat) = true → _) ∧
          (decide (d.work_cap.toNat < (200#64 : BitVec 64).toNat) = false → _)
        rw [hd]
        refine ⟨(fun h => (by cases h)), fun _ => ?_⟩
        rw [wp_let]; dsimp only [Op.wp, OpCode.wp, lift2, vals, Arg.val_var, Arg.val_imm]
        rw [wp_let]; dsimp only [Op.wp, OpCode.wp, lift2, vals, Arg.val_var, Arg.val_imm]
        rw [wp_let]; dsimp only [Op.wp, OpCode.wp, lift2, vals, Arg.val_var, Arg.val_imm]
        rw [wp_let]; dsimp only [Op.wp, OpCode.wp, lift2, vals, Arg.val_var, Arg.val_imm]
        rw [wp_let]
        dsimp only [Op.wp, OpCode.wp, liftCmp, CmpOp.evalBits, BitVec.ule, vals, Arg.val_var]
        rw [wp_jnz]
        let off := (cec2Len + 7#64) &&& 0xFFFFFFFFFFFFFFF8#64
        let usable := (d.work_cap &&& 0xFFFFFFFFFFFFFFF8#64) - 200#64
        by_cases hge : usable.toNat ≤ off.toNat
        · have hd2 : decide (usable.toNat ≤ off.toNat) = true := decide_eq_true hge
          change (decide (usable.toNat ≤ off.toNat) = true → _) ∧
            (decide (usable.toNat ≤ off.toNat) = false → _)
          rw [hd2]
          exact ⟨fun _ => by rw [wp_ret]; exact congrArg (·, ()) (hGeUs hz hge200 hge).symm,
            fun h => (by cases h)⟩
        · have hlt : off.toNat < usable.toNat := Nat.lt_of_not_le hge
          have hd2 : decide (usable.toNat ≤ off.toNat) = false := decide_eq_false hge
          change (decide (usable.toNat ≤ off.toNat) = true → _) ∧
            (decide (usable.toNat ≤ off.toNat) = false → _)
          rw [hd2]
          refine ⟨(fun h => (by cases h)), fun _ => ?_⟩
          rw [wp_let]; dsimp only [Op.wp, OpCode.wp, lift2, vals, Arg.val_var]
          rw [wp_let]; dsimp only [Op.wp, OpCode.wp, lift2, vals, Arg.val_var]
          obtain ⟨fC, mC, hC⟩ := hCall hz hge200 hlt
          apply wp_call_of_spec
          refine zs_fd_call_orRun hnd hfnChk hC ?_
          rw [wp_ret]; rfl
  obtain ⟨f, r, m', hr, hrr⟩ :=
    interpFn_terminates_of_wp (cecFdMod_ok.orRun cecFdUnit_opsDet) cecFdUnit_externs hfnPair hwp
  exact ⟨f, m', hrr ▸ hr⟩

private theorem zs_fd_sub3_valid {r0 r1 r2 : BitVec 64}
    {packLen hintsLen workCap cec2Len off usable : Nat}
    (hV3 : ZSValidPlacement zsScalar3Cfg (zsCustom3Placement r0 r1 r2 packLen hintsLen workCap))
    (h264 : 264 ≤ workCap) (hus : usable = ((workCap - 64) / 8) * 8 - 200)
    (hoff : off = align8Nat cec2Len) (hlt : off < usable) :
    ZSValidPlacement zsScalar3Cfg
      (zsCustom3Placement (r2 + 64#64) r1 (r2 + 64#64 + BitVec.ofNat 64 off)
        cec2Len hintsLen (usable - off)) := by
  have hfit1 : r1.toNat + hintsLen < 2 ^ 64 := hV3.fits 1 (by decide)
  have hfit2 : r2.toNat + workCap < 2 ^ 64 := hV3.fits 2 (by decide)
  have hnn1 : r1 ≠ 0#64 := hV3.nonnull 1 (by decide)
  have hnn2 : r2 ≠ 0#64 := hV3.nonnull 2 (by decide)
  have hal2 : r2.toNat % 8 = 0 := hV3.aligned 2 (by decide) rfl
  have htot : packLen + hintsLen + workCap ≤ qbe3MaxBytes := by
    have h := hV3.totalSize
    simp only [zsTotalSize, zsScalar3Cfg, ZSCfg.numRegions, List.length, List.range,
      List.range.loop, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      zsCustom3Placement] at h
    omega
  have hpos2 : 0 < r2.toNat := Nat.pos_of_ne_zero fun h => hnn2 (BitVec.eq_of_toNat_eq h)
  have hle_c : cec2Len ≤ off := by rw [hoff]; unfold align8Nat; omega
  have hoff8 : off % 8 = 0 := by rw [hoff]; unfold align8Nat; omega
  have hus_le : usable + 200 ≤ workCap - 64 := by omega
  have hb0 : (r2 + 64#64).toNat = r2.toNat + 64 := by
    rw [BitVec.toNat_add, show (64#64 : BitVec 64).toNat = 64 from rfl, Nat.mod_eq_of_lt (by omega)]
  have hb2 : (r2 + 64#64 + BitVec.ofNat 64 off).toNat = r2.toNat + 64 + off := by
    rw [BitVec.toNat_add, hb0, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
      Nat.mod_eq_of_lt (by omega)]
  have hsub2 : ∀ {r : RegionId} {p : BitVec 64}, (r = 0 ∨ r = 2) →
      inRegion (zsCustom3Placement (r2 + 64#64) r1 (r2 + 64#64 + BitVec.ofNat 64 off)
        cec2Len hintsLen (usable - off)) r p →
      inRegion (zsCustom3Placement r0 r1 r2 packLen hintsLen workCap) 2 p := by
    rintro r p (rfl | rfl) ⟨k, hk, rfl⟩
    · change k < cec2Len at hk
      refine ⟨64 + k, by change 64 + k < workCap; omega, ?_⟩
      change r2 + 64#64 + BitVec.ofNat 64 k = r2 + BitVec.ofNat 64 (64 + k)
      rw [BitVec.add_assoc]; congr 1
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat]; omega
    · change k < usable - off at hk
      refine ⟨64 + off + k, by change 64 + off + k < workCap; omega, ?_⟩
      change r2 + 64#64 + BitVec.ofNat 64 off + BitVec.ofNat 64 k =
        r2 + BitVec.ofNat 64 (64 + off + k)
      rw [BitVec.add_assoc, BitVec.add_assoc]; congr 1
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
        BitVec.toNat_ofNat, BitVec.toNat_ofNat]
      omega
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro r hr; match r with
    | 0 => intro hz; change r2 + 64#64 = 0#64 at hz
           have : (r2 + 64#64).toNat = 0 := by rw [hz]; rfl
           omega
    | 1 => exact hnn1
    | 2 => intro hz; change r2 + 64#64 + BitVec.ofNat 64 off = 0#64 at hz
           have : (r2 + 64#64 + BitVec.ofNat 64 off).toNat = 0 := by rw [hz]; rfl
           omega
    | _ + 3 => simp [zsScalar3Cfg, ZSCfg.numRegions] at hr; omega
  · intro r hr hal; match r with
    | 0 | 1 => cases hal
    | 2 => change (r2 + 64#64 + BitVec.ofNat 64 off).toNat % 8 = 0; omega
    | _ + 3 => simp [zsScalar3Cfg, ZSCfg.numRegions] at hr; omega
  · intro r hr sd hsd; match r with
    | 0 | 1 | 2 => simp [zsScalar3Cfg, ZSCfg.struct?, ZSCfg.regionSpec, listGet?] at hsd
    | _ + 3 => simp [zsScalar3Cfg, ZSCfg.numRegions] at hr; omega
  · intro r hr; match r with
    | 0 => change (r2 + 64#64).toNat + cec2Len < 2 ^ 64; omega
    | 1 => exact hfit1
    | 2 => change (r2 + 64#64 + BitVec.ofNat 64 off).toNat + (usable - off) < 2 ^ 64; omega
    | _ + 3 => simp [zsScalar3Cfg, ZSCfg.numRegions] at hr; omega
  · simp only [zsTotalSize, zsScalar3Cfg, ZSCfg.numRegions, List.length, List.range,
      List.range.loop, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      zsCustom3Placement]
    omega
  · intro r₁ hr₁ r₂ hr₂ hne p hp₁ hp₂
    match r₁, r₂ with
    | 0, 1 =>
      exact hV3.disjoint 2 (by decide) 1 (by decide) (by decide) p (hsub2 (Or.inl rfl) hp₁) hp₂
    | 1, 0 =>
      exact hV3.disjoint 1 (by decide) 2 (by decide) (by decide) p hp₁ (hsub2 (Or.inl rfl) hp₂)
    | 2, 1 =>
      exact hV3.disjoint 2 (by decide) 1 (by decide) (by decide) p (hsub2 (Or.inr rfl) hp₁) hp₂
    | 1, 2 =>
      exact hV3.disjoint 1 (by decide) 2 (by decide) (by decide) p hp₁ (hsub2 (Or.inr rfl) hp₂)
    | 0, 2 =>
      rcases hp₁ with ⟨i, hi, rfl⟩; rcases hp₂ with ⟨j, hj, heq⟩
      change i < cec2Len at hi; change j < usable - off at hj
      change r2 + 64#64 + BitVec.ofNat 64 i =
        r2 + 64#64 + BitVec.ofNat 64 off + BitVec.ofNat 64 j at heq
      have h := congrArg BitVec.toNat heq
      rw [BitVec.toNat_add (r2 + 64#64), BitVec.toNat_add (r2 + 64#64 + BitVec.ofNat 64 off),
        hb0, hb2, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega),
        Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at h
      omega
    | 2, 0 =>
      rcases hp₁ with ⟨i, hi, rfl⟩; rcases hp₂ with ⟨j, hj, heq⟩
      change i < usable - off at hi; change j < cec2Len at hj
      change r2 + 64#64 + BitVec.ofNat 64 off + BitVec.ofNat 64 i =
        r2 + 64#64 + BitVec.ofNat 64 j at heq
      have h := congrArg BitVec.toNat heq
      rw [BitVec.toNat_add (r2 + 64#64 + BitVec.ofNat 64 off), hb2,
        BitVec.toNat_add (r2 + 64#64), hb0, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega),
        Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at h
      omega
    | 0, 0 | 1, 1 | 2, 2 => exact absurd rfl hne
    | _ + 3, _ => simp [zsScalar3Cfg, ZSCfg.numRegions] at hr₁; omega
    | _, _ + 3 => simp [zsScalar3Cfg, ZSCfg.numRegions] at hr₂; omega

/-- **Unconditional Post-`FDP1` Pair-Checker Tail Relocation (`cecFd_pair_tail_reloc`):**
discharges `CecFdPairTailRelocHyp` completely with zero residual hypotheses (`0` ISA imports,
`<= std3`). -/
public theorem cecFd_pair_tail_reloc : CecFdPairTailRelocHyp := by
  intro b0 b1 workCap a0 a1 rmBs p0 p1 p2 mD₁ mD₂ hfit hp h72 hp0 hp1 hp2 hal2 hnw hmD₁ hmD₂
    f₁ rc m₁' hrun₁
  have hb0l : b0.data.toList.length = b0.size := Array.length_toList
  have hb1l : b1.data.toList.length = b1.size := Array.length_toList
  have hfit_all : b0.size < 2 ^ 64 ∧ b1.size < 2 ^ 64 ∧ workCap < 2 ^ 64 := by
    unfold qbe3MaxBytes at hfit; omega
  have hV3₁ : ZSValidPlacement zsScalar3Cfg
      (zsCustom3Placement qbe3P0 (qbe3P1 b0) (qbe3P2 b0 b1)
        b0.data.toList.length b1.data.toList.length workCap) := by
    simpa only [zsQbe3Placement, zsCustom3Placement, hb0l, hb1l] using zsValidPlacement_qbe3 hfit
  have hV3₂ : ZSValidPlacement zsScalar3Cfg
      (zsCustom3Placement p0 p1 p2 b0.data.toList.length b1.data.toList.length workCap) := by
    have hV := zsValidPlacement_custom3 hfit hp0 hp1 hp2 hal2 hnw
      (m := ((b0.data.toList.At p0).union (b1.data.toList.At p1)).union
        ((zeroByteArray workCap).data.toList.At p2)) ?_
    · simpa only [hb0l, hb1l] using hV
    · have hsep := hmD₂
      rw [cecPairDescMem_eq_At] at hsep
      have hfit2 : p2.toNat + workCap < 2 ^ 64 := by
        have := hnw; unfold ArenaNoWrap at this; simp [zeroByteArray_size] at this; omega
      have hdisj : ∀ {a b : Mem 64}, (Eq a ⋆ Eq b) (a.union b) → a.inter b = ∅ := fun h => by
        rcases sep_iff.mp h with ⟨_, _, _, hd, rfl, rfl⟩; exact hd
      -- Extract pairwise disjointness directly from `hmD₂`!
      rcases sep_iff.mp hsep with ⟨mA, mW, rfl, hdW, hmA, hmW⟩
      rcases sep_iff.mp hmA with ⟨mB, m1, rfl, hd1, hmB, hm1⟩
      rcases sep_iff.mp hmB with ⟨mDesc, m0, rfl, hd0, hmDesc, hm0⟩
      dsimp only [bytes] at hm0 hm1 hmW; subst hm0; subst hm1; subst hmW; subst hmDesc
      have hsub_disj : ∀ {x y z : Mem 64}, (x.union y).inter z = ∅ →
          x.inter z = ∅ ∧ y.inter z = ∅ := fun h => by
        rw [ExtHashMap.eq_empty_iff_forall_not_mem] at h
        refine ⟨ExtHashMap.eq_empty_iff_forall_not_mem.mpr fun k hk => h k ?_,
          ExtHashMap.eq_empty_iff_forall_not_mem.mpr fun k hk => h k ?_⟩
        · rw [ExtHashMap.inter_eq, ExtHashMap.mem_inter_iff] at hk ⊢
          exact ⟨by rw [ExtHashMap.union_eq, ExtHashMap.mem_union_iff]; exact Or.inl hk.1, hk.2⟩
        · rw [ExtHashMap.inter_eq, ExtHashMap.mem_inter_iff] at hk ⊢
          exact ⟨by rw [ExtHashMap.union_eq, ExtHashMap.mem_union_iff]; exact Or.inr hk.1, hk.2⟩
      have hd0_sym : ∀ {x y : Mem 64}, x.inter y = ∅ → y.inter x = ∅ := fun h => by
        rw [ExtHashMap.eq_empty_iff_forall_not_mem] at h ⊢
        intro k hk; rw [ExtHashMap.inter_eq, ExtHashMap.mem_inter_iff] at hk
        exact h k (by rw [ExtHashMap.inter_eq, ExtHashMap.mem_inter_iff]; exact ⟨hk.2, hk.1⟩)
      have hd_b0_b1 : (b0.data.toList.At p0).inter (b1.data.toList.At p1) = ∅ :=
        (hsub_disj hd1).2
      have hd_desc_b1 : ((toPairDesc (zsFdDescOf p0 p2 b0.data.toList workCap)).toBytes.At p2).inter
          (b1.data.toList.At p1) = ∅ := (hsub_disj hd1).1
      have hd_desc_w : ((toPairDesc (zsFdDescOf p0 p2 b0.data.toList workCap)).toBytes.At p2).inter
          ((List.replicate (workCap - 64) 0).At (p2 + 64#64)) = ∅ := (hsub_disj (hsub_disj hdW).1).1
      have hd_b0_w : (b0.data.toList.At p0).inter
          ((List.replicate (workCap - 64) 0).At (p2 + 64#64)) = ∅ := (hsub_disj (hsub_disj hdW).1).2
      have hd_b1_w : (b1.data.toList.At p1).inter
          ((List.replicate (workCap - 64) 0).At (p2 + 64#64)) = ∅ := (hsub_disj hdW).2
      have hdisj_zero : ∀ {l : List UInt8} {q : BitVec 64},
          ((toPairDesc (zsFdDescOf p0 p2 b0.data.toList workCap)).toBytes.At p2).inter
            (l.At q) = ∅ →
          ((List.replicate (workCap - 64) 0).At (p2 + 64#64)).inter (l.At q) = ∅ →
          (l.At q).inter ((zeroByteArray workCap).data.toList.At p2) = ∅ := by
        intro l q h1 h2
        rw [ExtHashMap.eq_empty_iff_forall_not_mem] at h1 h2 ⊢
        intro a ha
        rw [ExtHashMap.inter_eq, ExtHashMap.mem_inter_iff] at ha
        rcases ha with ⟨haL, haZ⟩
        obtain ⟨i, hi, rfl⟩ := (mem_At_iff _ _ _).mp haZ
        rw [zeroByteArray_data_toList, List.length_replicate] at hi
        by_cases h64 : i < 64
        · exact h1 _ (by
            rw [ExtHashMap.inter_eq, ExtHashMap.mem_inter_iff, mem_At_iff]
            exact ⟨⟨i, by rw [CecPairDesc.toBytes_length]; exact h64, rfl⟩, haL⟩)
        · exact h2 _ (by
            rw [ExtHashMap.inter_eq, ExtHashMap.mem_inter_iff, mem_At_iff]
            refine ⟨⟨i - 64, by rw [List.length_replicate]; omega, ?_⟩, haL⟩
            rw [BitVec.add_assoc]; congr 1
            apply BitVec.eq_of_toNat_eq
            rw [BitVec.toNat_add, show (64#64 : BitVec 64).toNat = 64 from rfl,
              BitVec.toNat_ofNat, BitVec.toNat_ofNat,
              Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega),
              Nat.mod_eq_of_lt (by omega)]
            omega)
      have hd_b0_z := hdisj_zero hd0 (hd0_sym hd_b0_w)
      have hd_b1_z := hdisj_zero hd_desc_b1 (hd0_sym hd_b1_w)
      have hd_01_z : ((b0.data.toList.At p0).union (b1.data.toList.At p1)).inter
          ((zeroByteArray workCap).data.toList.At p2) = ∅ := by
        rw [ExtHashMap.eq_empty_iff_forall_not_mem] at hd_b0_z hd_b1_z ⊢
        intro a ha
        rw [ExtHashMap.inter_eq, ExtHashMap.mem_inter_iff, ExtHashMap.union_eq,
          ExtHashMap.mem_union_iff] at ha
        rcases ha with ⟨h0 | h1, hz⟩
        · exact hd_b0_z a (by rw [ExtHashMap.inter_eq, ExtHashMap.mem_inter_iff]; exact ⟨h0, hz⟩)
        · exact hd_b1_z a (by rw [ExtHashMap.inter_eq, ExtHashMap.mem_inter_iff]; exact ⟨h1, hz⟩)
      exact sep_iff.mpr ⟨_, _, rfl, hd_01_z, sep_iff.mpr ⟨_, _, rfl, hd_b0_b1, rfl, rfl⟩, rfl⟩
  have hq2_nn : qbe3P2 b0 b1 ≠ 0#64 := hV3₁.nonnull 2 (by decide)
  by_cases h264 : workCap < 264
  · obtain ⟨fb1, mb1, hrb1, _⟩ := zs_fd_build_lt264 cecFrontDoorReducer_moduleOk h72 h264 hq2_nn
      (by fperm hmD₁)
    obtain ⟨fb2, mb2, hrb2, _⟩ := zs_fd_build_lt264 cecFrontDoorReducer_moduleOk h72 h264 hp2
      (by fperm hmD₂)
    have hrb1' := zs_interpFn_of_lookup_sub zs_lookup_reducer_sub_cecFd hrb1
    have hrb2' := zs_interpFn_of_lookup_sub zs_lookup_reducer_sub_cecFd hrb2
    obtain ⟨f1c, m1c, hr1c⟩ := zs_cecFdPair_step (rc := 0#64) hq2_nn (by fperm hmD₁) hrb1'
      (fun _ => rfl) (fun h => absurd rfl h) (fun h => absurd rfl h) (fun h => absurd rfl h)
    have hrc0 : rc = 0#64 := congrArg Prod.fst (interpFn_ok_eq hrun₁ hr1c).1
    subst hrc0
    exact zs_cecFdPair_step (rc := 0#64) hp2 (by fperm hmD₂) hrb2'
      (fun _ => rfl) (fun h => absurd rfl h) (fun h => absurd rfl h) (fun h => absurd rfl h)
  · have h264' : 264 ≤ workCap := Nat.le_of_not_lt h264
    let usable := ((workCap - 64) / 8) * 8 - 200
    let rem := (workCap - 64) % 8
    have hSplitD : ∀ {r0 r1 r2 : BitVec 64} {mD : Mem 64},
        (cecPairDescMem r2 (zsFdDescOf r0 r2 b0.data.toList workCap) ⋆
          bytes r0 b0.data.toList ⋆ bytes r1 b1.data.toList ⋆
          bytes (r2 + 64#64) (List.replicate (workCap - 64) 0)) mD →
        ∃ mR mF, mD = mR.union mF ∧ mR.inter mF = ∅ ∧
          (bytes ((zsFdPlacement r0 r2 b0.data.toList.length usable).base 0) b0.data.toList ⋆
            cecPairDescMem ((zsFdPlacement r0 r2 b0.data.toList.length usable).base 1)
              (zsFdDescOfRel (zsFdPlacement r0 r2 b0.data.toList.length usable)
                (fdPackRd64 b0.data.toList 8) (fdPackRd64 b0.data.toList 16)
                (fdPackRd64 b0.data.toList 24) (BitVec.ofNat 64 (workCap - 64))) ⋆
            bytes ((zsFdPlacement r0 r2 b0.data.toList.length usable).base 2)
              (List.replicate usable 0) ⋆
            fdCtxMem ((zsFdPlacement r0 r2 b0.data.toList.length usable).base 3)
              zsFdZeroCtxState) mR ∧
          (bytes r1 b1.data.toList ⋆
            bytes (r2 + 64#64 + BitVec.ofNat 64 usable + 200#64) (List.replicate rem 0)) mF := by
      intro r0 r1 r2 mD hmD
      have hsum : workCap - 64 = usable + 200 + rem := by dsimp only [usable, rem]; omega
      have hrep : ∀ a b : Nat, List.replicate (a + b) (0 : UInt8) =
          List.replicate a 0 ++ List.replicate b 0 := fun a b => by
        induction a with
        | zero => simp
        | succ _ ih =>
          rw [Nat.succ_add, List.replicate_succ, List.replicate_succ, List.cons_append, ih]
      have hlenW : (List.replicate (workCap - 64) (0 : UInt8)).length ≤ 2 ^ 64 := by
        rw [List.length_replicate]; omega
      have hsp1 : bytes (r2 + 64#64) (List.replicate (workCap - 64) 0) =
          (bytes (r2 + 64#64) (List.replicate usable 0) ⋆
            bytes (r2 + 64#64 + BitVec.ofNat 64 usable) (List.replicate 200 0) ⋆
            bytes (r2 + 64#64 + BitVec.ofNat 64 usable + 200#64) (List.replicate rem 0)) := by
        rw [← bytesMem_eq_bytes _ _ hlenW, hsum, hrep (usable + 200) rem, hrep usable 200,
          bytesMem_append, bytesMem_append, List.length_append, List.length_replicate,
          List.length_replicate, bytesMem_eq_bytes _ _ (by rw [List.length_replicate]; omega),
          bytesMem_eq_bytes _ _ (by rw [List.length_replicate]; decide),
          bytesMem_eq_bytes _ _ (by rw [List.length_replicate]; omega)]
        have ha : r2 + 64#64 + BitVec.ofNat 64 (usable + 200) =
            r2 + 64#64 + BitVec.ofNat 64 usable + 200#64 := by
          rw [BitVec.ofNat_add, ← BitVec.add_assoc]
        rw [ha]
      rw [hsp1] at hmD
      have hctx : bytes (r2 + 64#64 + BitVec.ofNat 64 usable) (List.replicate 200 0) =
          fdCtxMem (r2 + 64#64 + BitVec.ofNat 64 usable) zsFdZeroCtxState := by
        rw [fdCtxMem_eq_At, ← zs_fdZeroCtx_toBytes]; rfl
      rw [hctx] at hmD
      have hmD' : ((bytes ((zsFdPlacement r0 r2 b0.data.toList.length usable).base 0)
            b0.data.toList ⋆
          cecPairDescMem ((zsFdPlacement r0 r2 b0.data.toList.length usable).base 1)
            (zsFdDescOfRel (zsFdPlacement r0 r2 b0.data.toList.length usable)
              (fdPackRd64 b0.data.toList 8) (fdPackRd64 b0.data.toList 16)
              (fdPackRd64 b0.data.toList 24) (BitVec.ofNat 64 (workCap - 64))) ⋆
          bytes ((zsFdPlacement r0 r2 b0.data.toList.length usable).base 2)
            (List.replicate usable 0) ⋆
          fdCtxMem ((zsFdPlacement r0 r2 b0.data.toList.length usable).base 3) zsFdZeroCtxState) ⋆
          (bytes r1 b1.data.toList ⋆
            bytes (r2 + 64#64 + BitVec.ofNat 64 usable + 200#64) (List.replicate rem 0))) mD := by
        dsimp only [zsFdPlacement, zsFdDescOfRel]
        change ((bytes r0 b0.data.toList ⋆
          cecPairDescMem r2 (zsFdDescOf r0 r2 b0.data.toList workCap) ⋆
          bytes (r2 + 64#64) (List.replicate usable 0) ⋆
          fdCtxMem (r2 + 64#64 + BitVec.ofNat 64 usable) zsFdZeroCtxState) ⋆ _) mD
        fperm hmD
      rcases sep_iff.mp hmD' with ⟨mR, mF, hU, hD, hR, hF⟩
      exact ⟨mR, mF, hU.symm, hD, hR, hF⟩
    obtain ⟨mR₁, mF₁, hmU₁, hmDisj₁, hmR₁, hmF₁⟩ := hSplitD hmD₁
    obtain ⟨mR₂, mF₂, hmU₂, hmDisj₂, hmR₂, hmF₂⟩ := hSplitD hmD₂
    obtain ⟨fb₁, fb₂, cec2Len, mR₁', mR₂', hrb₁, hrb₂, hpost⟩ :=
      zs_fd_build_miter_reloc cecFrontDoorReducer_moduleOk h264' hV3₁ hV3₂ hp hmR₁ hmR₂
    have hfnB : cecBuildAigerStepMiterFn ∈ cecFdMod.fns :=
      List.mem_append_left _ (List.mem_append_right _
        (cecFrontDoorPairModule_fns_split ▸
          List.mem_append_left _ (zs_fdReducer_mem_of_getElem? 18 rfl)))
    obtain ⟨fb₁', hdisj₁', hrb₁F⟩ :=
      zs_interpFn_frame cecFdMod_ok cecFdUnit_externs cecFdUnit_opsDet
      hfnB hmDisj₁ (zs_interpFn_of_lookup_sub zs_lookup_reducer_sub_cecFd hrb₁)
    obtain ⟨fb₂', hdisj₂', hrb₂F⟩ :=
      zs_interpFn_frame cecFdMod_ok cecFdUnit_externs cecFdUnit_opsDet
      hfnB hmDisj₂ (zs_interpFn_of_lookup_sub zs_lookup_reducer_sub_cecFd hrb₂)
    rw [← hmU₁] at hrb₁F; rw [← hmU₂] at hrb₂F
    have hwcap_eq : (zsFdDescOf qbe3P0 (qbe3P2 b0 b1) b0.data.toList workCap).work_cap =
        BitVec.ofNat 64 (workCap - 64) := rfl
    have hwcap2_eq : (zsFdDescOf p0 p2 b0.data.toList workCap).work_cap =
        BitVec.ofNat 64 (workCap - 64) := rfl
    have hwcap_nat : (BitVec.ofNat 64 (workCap - 64)).toNat = workCap - 64 := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    have husBv : ((BitVec.ofNat 64 (workCap - 64) &&& 0xFFFFFFFFFFFFFFF8#64) - 200#64) =
        BitVec.ofNat 64 usable := by
      rw [zs_align8Down_bv64_eq (by omega)]
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by
          rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat]; omega)),
        BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
      dsimp only [usable]; omega
    by_cases hz : cec2Len = 0#64
    · obtain ⟨f1c, m1c, hr1c⟩ := zs_cecFdPair_step (rc := 0#64) hq2_nn (by fperm hmD₁) hrb₁F
        (fun _ => rfl) (fun h => absurd hz h) (fun h => absurd hz h) (fun h => absurd hz h)
      have hrc0 : rc = 0#64 := congrArg Prod.fst (interpFn_ok_eq hrun₁ hr1c).1
      subst hrc0
      exact zs_cecFdPair_step (rc := 0#64) hp2 (by fperm hmD₂) hrb₂F
        (fun _ => rfl) (fun h => absurd hz h) (fun h => absurd hz h) (fun h => absurd hz h)
    · obtain ⟨workBs, R₁, R₂, hwbLen, hCecLe, hmwb₁, hmwb₂⟩ := hpost hz
      have hCecFit : cec2Len.toNat + 7 < 2 ^ 64 := by omega
      have hoffEq : ((cec2Len + 7#64) &&& 0xFFFFFFFFFFFFFFF8#64) =
          BitVec.ofNat 64 (align8Nat cec2Len.toNat) := by
        simpa only [BitVec.ofNat_toNat, BitVec.setWidth_eq] using zs_align8_bv64_eq hCecFit
      let off := align8Nat cec2Len.toNat
      have hoffNat : ((cec2Len + 7#64) &&& 0xFFFFFFFFFFFFFFF8#64).toNat = off := by
        rw [hoffEq, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold align8Nat; omega)]
      have husNat : ((BitVec.ofNat 64 (workCap - 64) &&& 0xFFFFFFFFFFFFFFF8#64) - 200#64).toNat =
          usable := by
        rw [husBv, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
      by_cases hge : usable ≤ off
      · obtain ⟨f1c, m1c, hr1c⟩ := zs_cecFdPair_step (hintsPtr := qbe3P1 b0)
          (hintsLen := BitVec.ofNat 64 b1.size) (rc := 0#64) hq2_nn (by fperm hmD₁) hrb₁F
          (fun h => absurd h hz) (fun _ _ => rfl)
          (fun _ _ _ => rfl) (fun _ _ hlt => by
            rw [hwcap_eq, husNat, hoffNat] at hlt; exact absurd hlt (Nat.not_lt.mpr hge))
        have hrc0 : rc = 0#64 := congrArg Prod.fst (interpFn_ok_eq hrun₁ hr1c).1
        subst hrc0
        exact zs_cecFdPair_step (hintsPtr := p1) (hintsLen := BitVec.ofNat 64 b1.size) (rc := 0#64)
          hp2 (by fperm hmD₂) hrb₂F
          (fun h => absurd h hz) (fun _ _ => rfl)
          (fun _ _ _ => rfl) (fun _ _ hlt => by
            rw [hwcap2_eq, husNat, hoffNat] at hlt; exact absurd hlt (Nat.not_lt.mpr hge))
      · have hlt : off < usable := Nat.lt_of_not_le hge
        have hCecLeOff : cec2Len.toNat ≤ off := by dsimp only [off]; unfold align8Nat; omega
        let probBs := workBs.take cec2Len.toNat
        let tailWorkBs := workBs.drop off
        have hProbLen : probBs.length = cec2Len.toNat := by
          dsimp only [probBs]; rw [List.length_take]; omega
        have hTailLen : tailWorkBs.length = usable - off := by
          dsimp only [tailWorkBs]; rw [List.length_drop, hwbLen]
        have hSplitSub : ∀ {r1 r2 : BitVec 64} {mR' mF : Mem 64} {R : Mem 64 → Prop},
            mR'.inter mF = ∅ →
            (bytes (r2 + 64#64) workBs ⋆ R) mR' →
            (bytes r1 b1.data.toList ⋆
              bytes (r2 + 64#64 + BitVec.ofNat 64 usable + 200#64) (List.replicate rem 0)) mF →
            ∃ mSub mRest, mR'.union mF = mSub.union mRest ∧ mSub.inter mRest = ∅ ∧
              (bytes (r2 + 64#64) probBs ⋆ bytes r1 b1.data.toList ⋆
                bytes (r2 + 64#64 + BitVec.ofNat 64 off) tailWorkBs) mSub := by
          intro r1 r2 mR' mF R hdisj hmR' hmF
          have hspW : bytes (r2 + 64#64) workBs =
              (bytes (r2 + 64#64) probBs ⋆
                bytes (r2 + 64#64 + BitVec.ofNat 64 cec2Len.toNat)
                  ((workBs.take off).drop cec2Len.toNat) ⋆
                bytes (r2 + 64#64 + BitVec.ofNat 64 off) tailWorkBs) := by
            rw [← bytesMem_eq_bytes _ _ (by omega),
              bytesMem_split (r2 + 64#64) workBs (off := off) (by omega),
              bytesMem_split (r2 + 64#64) (workBs.take off) (off := cec2Len.toNat)
                (by rw [List.length_take]; omega),
              List.take_take, Nat.min_eq_left hCecLeOff,
              bytesMem_eq_bytes _ _ (by rw [List.length_take]; omega),
              bytesMem_eq_bytes _ _ (by rw [List.length_drop, List.length_take]; omega),
              bytesMem_eq_bytes _ _ (by rw [List.length_drop]; omega)]
          rw [hspW] at hmR'
          have hAll : ((bytes (r2 + 64#64) probBs ⋆ bytes r1 b1.data.toList ⋆
                bytes (r2 + 64#64 + BitVec.ofNat 64 off) tailWorkBs) ⋆
              (bytes (r2 + 64#64 + BitVec.ofNat 64 cec2Len.toNat)
                  ((workBs.take off).drop cec2Len.toNat) ⋆ R ⋆
                bytes (r2 + 64#64 + BitVec.ofNat 64 usable + 200#64) (List.replicate rem 0)))
              (mR'.union mF) := by
            have hU := sep_iff.mpr ⟨mR', mF, rfl, hdisj, hmR', hmF⟩
            fperm hU
          rcases sep_iff.mp hAll with ⟨mSub, mRest, hU, hD, hS, _⟩
          exact ⟨mSub, mRest, hU.symm, hD, hS⟩
        obtain ⟨mSub₁, mRest₁, hmSubU₁, hmSubD₁, hmSub₁⟩ := hSplitSub hdisj₁' hmwb₁ hmF₁
        obtain ⟨mSub₂, mRest₂, hmSubU₂, hmSubD₂, hmSub₂⟩ := hSplitSub hdisj₂' hmwb₂ hmF₂
        have hV3Sub₁ : ZSValidPlacement zsScalar3Cfg
            (zsCustom3Placement (qbe3P2 b0 b1 + 64#64) (qbe3P1 b0)
              (qbe3P2 b0 b1 + 64#64 + BitVec.ofNat 64 off)
              probBs.length b1.data.toList.length tailWorkBs.length) := by
          rw [hProbLen, hTailLen]; exact zs_fd_sub3_valid hV3₁ h264' rfl rfl hlt
        have hV3Sub₂ : ZSValidPlacement zsScalar3Cfg
            (zsCustom3Placement (p2 + 64#64) p1 (p2 + 64#64 + BitVec.ofNat 64 off)
              probBs.length b1.data.toList.length tailWorkBs.length) := by
          rw [hProbLen, hTailLen]; exact zs_fd_sub3_valid hV3₂ h264' rfl rfl hlt
        have hSubFit :
            probBs.length + b1.data.toList.length + tailWorkBs.length ≤ qbe3MaxBytes := by
          rw [hProbLen, hTailLen, hb1l]; omega
        -- Run `cec_check_bytes` in `cecLinkedMod` on `mSub₁` via `cecLinked_uninl_moduleOk`!
        haveI : ModuleNoStackAlloc cecLinkedMod :=
          ModuleNoStackAlloc.of_opsDet zs_cecLinkedMod_opsDet
        have hmemU : cecCheckBytesFn ∈ cecLinkedMod.fns := cecCheckBytesFn_mem_linked kissatModule
        have hspec₁ : cecCheckBytesSpec
            (qbe3P2 b0 b1 + 64#64, BitVec.ofNat 64 probBs.length,
             qbe3P1 b0, BitVec.ofNat 64 b1.data.toList.length,
             qbe3P2 b0 b1 + 64#64 + BitVec.ofNat 64 off, BitVec.ofNat 64 tailWorkBs.length, ())
            mSub₁ (fun _ _ => True) (fun _ _ _ _ => False) := by
          refine ⟨probBs, b1.data.toList, tailWorkBs, emp,
            by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)],
            by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)],
            by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)], ?_,
            fun _ _ _ _ _ _ _ _ => trivial⟩
          rw [sep_emp, bytesMem_eq_bytes _ _ (by omega), bytesMem_eq_bytes _ _ (by omega),
            bytesMem_eq_bytes _ _ (by omega)]
          exact hmSub₁
        have hwpU := cecLinked_uninl_moduleOk.ofModule.wp_mem hmemU
          ⟨List.mem_append_left _ (List.mem_map_of_mem hmemU),
           cecLinkedEnvOf_cecCheckBytesSpec kissatModule hspec₁⟩
        obtain ⟨fU₁, ⟨rcU, ⟨⟩⟩, mSub₁', hrU₁, _⟩ :=
          interpFn_terminates_of_wp cecLinked_uninl_moduleOk rfl hmemU hwpU
        -- Relocate `cec_check_bytes` from `mSub₁` to `mSub₂` via `cec_check_bytes_arb_reloc`!
        obtain ⟨fU₂, mSub₂', hrU₂⟩ :=
          cec_check_bytes_arb_reloc hSubFit hV3Sub₁ hV3Sub₂ hmSub₁ hmSub₂ hrU₁
        -- Lift BOTH `hrU₁` and `hrU₂` from `cecLinkedMod` -> `cecPlanLinkedMod` -> `cecFdMod`!
        have hfnChkFd : cecCheckBytesFn ∈ cecFdMod.fns :=
          List.mem_append_left _ (List.mem_append_left _
            (cecCheckBytesFn_mem_linked (kissatModule.inlinePlan fullPlan)))
        obtain ⟨fP₁, hrP₁⟩ := zs_cecPlanLinked_of_cecLinked hrU₁
        obtain ⟨fP₂, hrP₂⟩ := zs_cecPlanLinked_of_cecLinked hrU₂
        obtain ⟨fF₁, _, hrF₁⟩ := zs_interpFn_frame cecFdMod_ok cecFdUnit_externs cecFdUnit_opsDet
          hfnChkFd hmSubD₁ (zs_interpFn_of_lookup_sub zs_lookup_plan_sub_cecFd hrP₁)
        obtain ⟨fF₂, _, hrF₂⟩ := zs_interpFn_frame cecFdMod_ok cecFdUnit_externs cecFdUnit_opsDet
          hfnChkFd hmSubD₂ (zs_interpFn_of_lookup_sub zs_lookup_plan_sub_cecFd hrP₂)
        rw [← hmSubU₁] at hrF₁; rw [← hmSubU₂] at hrF₂
        have hSubEq : BitVec.ofNat 64 usable - BitVec.ofNat 64 off =
            BitVec.ofNat 64 tailWorkBs.length := by
          rw [hTailLen]; apply BitVec.eq_of_toNat_eq
          rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by
              rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
                Nat.mod_eq_of_lt (by omega)]; omega)),
            BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
            Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
        have hProbBv : BitVec.ofNat 64 probBs.length = cec2Len := by
          rw [hProbLen, BitVec.ofNat_toNat, BitVec.setWidth_eq]
        obtain ⟨f1c, m1c, hr1c⟩ := zs_cecFdPair_step (hintsPtr := qbe3P1 b0)
          (hintsLen := BitVec.ofNat 64 b1.size) (rc := rcU) hq2_nn (by fperm hmD₁) hrb₁F
          (fun h => absurd h hz) (fun _ hlt2 => by rw [hwcap_eq, hwcap_nat] at hlt2; omega)
          (fun _ _ hge2 => by rw [hwcap_eq, husNat, hoffNat] at hge2; omega)
          (fun _ _ _ => by
            dsimp only [zsFdDescOf]
            rw [husBv, hoffEq, hSubEq]
            have hr1' := hrF₁
            rw [hProbBv, hb1l] at hr1'
            exact ⟨fF₁, _, hr1'⟩)
        have hrcEq : rc = rcU := congrArg Prod.fst (interpFn_ok_eq hrun₁ hr1c).1
        subst hrcEq
        exact zs_cecFdPair_step (hintsPtr := p1) (hintsLen := BitVec.ofNat 64 b1.size) (rc := rc)
          hp2 (by fperm hmD₂) hrb₂F
          (fun h => absurd h hz) (fun _ hlt2 => by rw [hwcap2_eq, hwcap_nat] at hlt2; omega)
          (fun _ _ hge2 => by rw [hwcap2_eq, husNat, hoffNat] at hge2; omega)
          (fun _ _ _ => by
            dsimp only [zsFdDescOf]
            rw [husBv, hoffEq, hSubEq]
            have hr2' := hrF₂
            rw [hProbBv, hb1l] at hr2'
            exact ⟨fF₂, _, hr2'⟩)

/-- **Unconditional Universal `NativeBinAlignedSlabIndep` for Binary #3 (`cecFdVerifiedBin`):**
zero residual hypotheses (`0` ISA imports, `<= std3`). -/
public theorem cecFd_universal_alignedSlabIndep (b0 b1 : ByteArray) (workCap : Nat)
    (hwp : Qbe3WpSingleton cecFdVerifiedBin.unit.mod cecFdVerifiedBin.fn
      b0 b1 (zeroByteArray workCap)) :
    ∃ rc : UInt64, NativeBinAlignedSlabIndep cecFdVerifiedBin b0 b1 workCap rc :=
  cecFd_universal_alignedSlabIndep_of_pairHyp cecFd_pair_tail_reloc b0 b1 workCap hwp

/-- **Unconditional `6 / 6` Multi-Binary Universal `NativeBinAlignedSlabIndep` Capstone:**
eliminates placement-polymorphic slab-independence hypotheses completely (`0` residual hypotheses!)
across ALL `6` binaries in `multi6VerifiedBins` (`bvSolve`, `cec`, `cecFd`, `arisca`, `lrat`,
`order`). -/
public theorem multi6_universal_alignedSlabIndep :
    ∀ bin ∈ multi6VerifiedBins, ∀ (b0 b1 : ByteArray) (workCap : Nat),
      Qbe3WpSingleton bin.unit.mod bin.fn b0 b1 (zeroByteArray workCap) →
      ∃ rc : UInt64, NativeBinAlignedSlabIndep bin b0 b1 workCap rc :=
  multi6_universal_alignedSlabIndep_of_fdPairHyp cecFd_pair_tail_reloc

/-- **Compile-Time `isForall = false` `0`-Hypothesis Capstone Witness:** packages the `6 / 6`
binary count, unconditional `CecFdPairTailRelocHyp`, and `multi6_universal_alignedSlabIndep`
with zero leading universal binders (`info.type.isForall = false`). -/
public theorem multi6_universal_alignedSlabIndep_zero_hyp :
    multi6VerifiedBins.length = 6 ∧
    CecFdPairTailRelocHyp ∧
    (∀ bin ∈ multi6VerifiedBins, ∀ (b0 b1 : ByteArray) (workCap : Nat),
      Qbe3WpSingleton bin.unit.mod bin.fn b0 b1 (zeroByteArray workCap) →
      ∃ rc : UInt64, NativeBinAlignedSlabIndep bin b0 b1 workCap rc) :=
  ⟨rfl, cecFd_pair_tail_reloc, multi6_universal_alignedSlabIndep⟩

-- Compile-time `isForall = false` (0-hypothesis!) verification on the master witness!
#eval show Lean.CoreM Unit from do
  let info ← Lean.getConstInfo ``multi6_universal_alignedSlabIndep_zero_hyp
  if info.type.isForall then
    throwError "multi6_universal_alignedSlabIndep_zero_hyp must have isForall = false"

#assert_std3 cecFd_pair_tail_reloc
#assert_std3 cecFd_universal_alignedSlabIndep
#assert_std3 multi6_universal_alignedSlabIndep
#assert_std3 multi6_universal_alignedSlabIndep_zero_hyp

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivNativeBinSlabIndepMulti6
