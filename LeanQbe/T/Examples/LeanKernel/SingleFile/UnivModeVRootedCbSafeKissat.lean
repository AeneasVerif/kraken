/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivNativeBinSlabIndepBitblast
public import LeanQbe.T.Native.Qbe3Wp
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.Bytes
import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# Wave-E6 Unconditional Kissat `Qbe3WpSingleton` & `NativeBinAlignedSlabIndep`
(`SingleFile/UnivModeVRootedCbSafeKissat`)

100% architecture-free (`0` ISA imports `#eval` guard, `set_option framecalc.check true`,
`set_option autoImplicit false`, `XPost := False`, `<= std3`, `100%` direct `#assert_std3`,
`0` `sorry`, `0` custom axioms, `0` `unsafe`, `0` `maxHeartbeats`) unconditional discharge of
`Qbe3WpSingleton` and `NativeBinAlignedSlabIndep` for `bvSolveVerifiedBin` (`bv_solve_bytes_buf`,
483 functions) on ALL fitting `(b0, b1, workCap)` with `b0.size + b1.size + workCap ≤ qbe3MaxBytes`
(`0` proof-gate soundness assumptions!).
-/

set_option framecalc.check true
set_option autoImplicit false

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivModeVRootedCbSafeKissat

open _root_.Std _root_.Std.ExtHashMap
open LeanQbe.T LeanQbe.T.FC LeanQbe.T.Rep LeanQbe.T.Native
open NativeBinWp NativeBinMulti
open UnivNativeBinSlabIndepBase UnivNativeBinSlabIndepSimple UnivNativeBinSlabIndepBitblast
open UnivNativeBinSlabIndepKissatInitBase
open LeanQbe.T.Examples.Native.BvSolve LeanQbe.T.Examples.Native.NativeBvSolveProc
open LeanQbe.T.Examples.Bitblast.Src LeanQbe.T.Examples.Bitblast.Src.Split
open LeanQbe.T.Examples.Bitblast.DetReloc
open LeanQbe.T.Examples.Kissat.Build.Oracle.FullPlan
open scoped LeanQbe.T.FC

-- Strict architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "SingleFile.UnivModeVRootedCbSafeKissat leaked arch imports: {arch.toList}"

private theorem rk_mem_subset_storeMem {m : Mem 64} {t : Ty} {a : BitVec 64} {v : Val t}
    (k : BitVec 64) (hk : k ∈ m) : k ∈ storeMem m t a v := by
  dsimp only [storeMem]
  rw [mem_storeInt_def, mem_storeBytes_def, ExtHashMap.union_eq, ExtHashMap.mem_union_iff]
  exact Or.inl hk

private theorem rk_interpFlat_mem_subset {M : Module} :
    ∀ (fuel : Nat) {rs : List Ty} (ls : List (GroupFrame rs))
      (vs : List ((t : Ty) × Val t)) (tf : TFlat rs) (m m' : Mem 64) (rets : Tup Val rs),
      interpFlat M fuel ls vs tf m = .ok rets m' →
      ∀ k ∈ m, k ∈ m'
  | 0, _, _, _, _, _, _, _, h => by cases h
  | fuel + 1, _, ls, vs, tf, m, m', rets, h => by
    cases tf with
    | let_ op k =>
      dsimp only [interpFlat] at h
      cases hop : evalOp vs op with
      | none => rw [hop] at h; cases h
      | some r =>
        rw [hop] at h
        exact rk_interpFlat_mem_subset fuel ls (pushTup r vs) k m m' rets h
    | roAddr _ _ | fnAddr _ _ | callInd _ _ _ _ | stackalloc _ _ _ _ _ | hlt => cases h
    | exit _ args =>
      dsimp only [interpFlat] at h
      cases ha : evalArgs vs args <;> rw [ha] at h <;> cases h
    | load t a k =>
      dsimp only [interpFlat] at h
      cases ha : evalArg vs a with
      | none => rw [ha] at h; cases h
      | some av =>
        rw [ha] at h; dsimp only at h
        cases hl : loadVal m t av with
        | none => rw [hl] at h; cases h
        | some v =>
          rw [hl] at h
          exact rk_interpFlat_mem_subset fuel ls (⟨t, v⟩ :: vs) k m m' rets h
    | store v a k =>
      dsimp only [interpFlat] at h
      cases hv : evalArg vs v with
      | none => rw [hv] at h; cases h
      | some vv =>
        cases ha : evalArg vs a with
        | none => rw [hv, ha] at h; cases h
        | some av =>
          rw [hv, ha] at h; dsimp only at h
          cases hl : m.loadInt av _ with
          | none => rw [hl] at h; cases h
          | some _ =>
            rw [hl] at h
            intro addr haddr
            exact rk_interpFlat_mem_subset fuel ls vs k (storeMem m _ av vv) m' rets h addr
              (rk_mem_subset_storeMem addr haddr)
    | call f bs args k =>
      dsimp only [interpFlat] at h
      cases ha : evalArgs vs args with
      | none => rw [ha] at h; cases h
      | some vargs =>
        rw [ha] at h; dsimp only at h
        cases hl : lookupFn M f _ bs with
        | none => rw [hl] at h; cases h
        | some calleeBody =>
          rw [hl] at h; dsimp only at h
          cases hc : interpFlat M fuel [] (pushTup vargs []) (reifyFunc calleeBody) m with
          | outOfFuel | ub | exit _ _ _ => rw [hc] at h; cases h
          | ok rc m1 =>
            rw [hc] at h
            intro addr haddr
            exact rk_interpFlat_mem_subset fuel ls (pushTup rc vs) k m1 m' rets h addr
              (rk_interpFlat_mem_subset fuel [] (pushTup vargs []) (reifyFunc calleeBody) m m1 rc
                hc addr haddr)
    | callTable tbl bs idx args k =>
      dsimp only [interpFlat] at h
      cases hi : evalArg vs idx with
      | none => rw [hi] at h; cases h
      | some vidx =>
        cases ha : evalArgs vs args with
        | none => rw [hi, ha] at h; cases h
        | some vargs =>
          rw [hi, ha] at h; dsimp only at h
          cases ht : tbl.targets[vidx.toNat]? with
          | none => rw [ht] at h; cases h
          | some f =>
            rw [ht] at h; dsimp only at h
            cases hl : lookupFn M f _ bs with
            | none => rw [hl] at h; cases h
            | some calleeBody =>
              rw [hl] at h; dsimp only at h
              cases hc : interpFlat M fuel [] (pushTup vargs []) (reifyFunc calleeBody) m with
              | outOfFuel | ub | exit _ _ _ => rw [hc] at h; cases h
              | ok rc m1 =>
                rw [hc] at h
                intro addr haddr
                exact rk_interpFlat_mem_subset fuel ls (pushTup rc vs) k m1 m' rets h addr
                  (rk_interpFlat_mem_subset fuel [] (pushTup vargs []) (reifyFunc calleeBody) m m1
                    rc hc addr haddr)
    | jnz c t e =>
      dsimp only [interpFlat] at h
      cases hc : evalArg vs c with
      | none => rw [hc] at h; cases h
      | some b =>
        rw [hc] at h
        cases b
        · exact rk_interpFlat_mem_subset fuel ls vs e m m' rets h
        · exact rk_interpFlat_mem_subset fuel ls vs t m m' rets h
    | jump j args =>
      dsimp only [interpFlat] at h
      cases ha : evalArgs vs args with
      | none => rw [ha] at h; cases h
      | some vargs =>
        rw [ha] at h; dsimp only at h
        cases hl : lookupLabel ls j with
        | none => rw [hl] at h; cases h
        | some entry =>
          rcases entry with ⟨ts', b, vs_tgt, ls_tgt⟩
          rw [hl] at h; dsimp only at h
          cases hd : listTyDecEq ts' _ with
          | isFalse _ => rw [hd] at h; cases h
          | isTrue hts =>
            rw [hd] at h; dsimp only at h
            exact rk_interpFlat_mem_subset fuel ls_tgt (pushTup (hts ▸ vargs) vs_tgt) b m m' rets h
    | ret vs' =>
      dsimp only [interpFlat] at h
      cases ha : evalArgs vs vs' with
      | none => rw [ha] at h; cases h
      | some _ =>
        rw [ha] at h; cases h; intro addr haddr; exact haddr
    | group bodies k =>
      dsimp only [interpFlat] at h
      exact rk_interpFlat_mem_subset fuel (GroupFrame.ofTBlocks bodies vs :: ls) vs k m m' rets h

private theorem rk_loadBytes_isSome {m : Mem 64} {a : BitVec 64} {n : Nat}
    (hall : ∀ i < n, a + BitVec.ofNat 64 i ∈ m) :
    ∃ bs : List UInt8, m.loadBytes a n = some bs := by
  have haux : ∀ (xs : List Nat), (∀ i ∈ xs, a + BitVec.ofNat 64 i ∈ m) →
      ∃ bs : List UInt8, (xs.map fun i => m.get? (a + BitVec.ofNat 64 i)).mapM id = some bs := by
    intro xs
    induction xs with
    | nil => intro _; exact ⟨[], rfl⟩
    | cons x rest ih =>
      intro hx
      have hmem : a + BitVec.ofNat 64 x ∈ m := hx x List.mem_cons_self
      obtain ⟨b, hb⟩ : ∃ b, m.get? (a + BitVec.ofNat 64 x) = some b := by
        rw [ExtHashMap.mem_iff_isSome_getElem?] at hmem
        cases hg : m[a + BitVec.ofNat 64 x]? with
        | none => rw [hg] at hmem; cases hmem
        | some v => exact ⟨v, by rwa [ExtHashMap.get?_eq_getElem?]⟩
      obtain ⟨bs, hbs⟩ := ih (fun y hy => hx y (List.mem_cons_of_mem _ hy))
      refine ⟨b :: bs, ?_⟩
      simp only [List.map_cons, List.mapM_cons, id_eq, hb]
      rw [hbs]; rfl
  obtain ⟨bs, hbs⟩ := haux (List.range n) (fun i hi => hall i (List.mem_range.mp hi))
  exact ⟨bs, by rw [mem_loadBytes_def]; exact hbs⟩

private theorem rk_qbe3ReadOut_isSome {b0 b1 b2 : ByteArray} {m' : Mem 64}
    (hsub : ∀ k ∈ qbe3InitMem b0 b1 b2, k ∈ m') (rets : Tup Val [i64]) :
    ∃ out : Qbe3Out, qbe3ReadOut b0 b1 b2 rets m' = some out := by
  have hmem0 : ∀ i < b0.size, qbe3P0 + BitVec.ofNat 64 i ∈ m' := fun i hi => by
    apply hsub; unfold qbe3InitMem
    rw [ExtHashMap.union_eq, ExtHashMap.mem_union_iff, ExtHashMap.union_eq,
      ExtHashMap.mem_union_iff]
    exact Or.inl (Or.inl ((mem_At_iff _ _ _).mpr ⟨i, by rw [Array.length_toList]; exact hi, rfl⟩))
  have hmem1 : ∀ i < b1.size, qbe3P1 b0 + BitVec.ofNat 64 i ∈ m' := fun i hi => by
    apply hsub; unfold qbe3InitMem
    rw [ExtHashMap.union_eq, ExtHashMap.mem_union_iff, ExtHashMap.union_eq,
      ExtHashMap.mem_union_iff]
    exact Or.inl (Or.inr ((mem_At_iff _ _ _).mpr ⟨i, by rw [Array.length_toList]; exact hi, rfl⟩))
  have hmem2 : ∀ i < b2.size, qbe3P2 b0 b1 + BitVec.ofNat 64 i ∈ m' := fun i hi => by
    apply hsub; unfold qbe3InitMem
    rw [ExtHashMap.union_eq, ExtHashMap.mem_union_iff]
    exact Or.inr ((mem_At_iff _ _ _).mpr ⟨i, by rw [Array.length_toList]; exact hi, rfl⟩)
  obtain ⟨r0, hr0⟩ := rk_loadBytes_isSome hmem0
  obtain ⟨r1, hr1⟩ := rk_loadBytes_isSome hmem1
  obtain ⟨r2, hr2⟩ := rk_loadBytes_isSome hmem2
  exact ⟨(UInt64.ofBitVec rets.1, ⟨r0.toArray⟩, ⟨r1.toArray⟩, ⟨r2.toArray⟩), by
    simp [qbe3ReadOut, hr0, hr1, hr2]⟩

private theorem rk_envTerminates_runEnv (M : Module) : EnvTerminates M (runEnv M) :=
  fun _ _ _ _ _ _ _ ⟨fnBody, fuel, res, hl, hr, hn, ho⟩ => ⟨fnBody, hl, fuel, res, hr, hn, ho⟩

private theorem rk_wp_call_buf {Γ : Env} {nm : Sym} {as bs : List Ty}
    {args : Tup (Arg Val) as} {k : Tup Val bs → LeanQbe.T.Expr Val Cont [i64]} {hint : InlineHint}
    {Q : Post [i64]} {X : XPost} {m : Mem 64} :
    wp Γ Q X (.call nm args k hint) m ↔
      ∃ Q' X', Γ nm as bs (vals args) m Q' X' ∧
        (∀ r m', Q' r m' → wp Γ Q X (k r) m') ∧
        (∀ s as' xs m', X' s as' xs m' → X s as' xs m') := Iff.rfl

private theorem rk_bvSolveBuf_exec_run_init {b0 b1 : ByteArray} {workCap : Nat}
    (hfit : b0.size + b1.size + workCap ≤ qbe3MaxBytes) :
    ∃ (f : Nat) (rOut : BitVec 64) (m' : Mem 64),
      interpFn bvSolveBufUnit.mod f bvSolveBufFn
        (qbe3Args b0 b1 (zeroByteArray workCap))
        (qbe3InitMem b0 b1 (zeroByteArray workCap)) = .ok (rOut, ()) m' := by
  have hnd := bvSolveBufUnit.modOk.nodup
  have hqbe : qbe3MaxBytes = 2 ^ 36 := rfl
  have hmSep : (bytes qbe3P0 b0.data.toList ⋆ bytes (qbe3P1 b0) b1.data.toList ⋆
      bytes (qbe3P2 b0 b1) (zeroByteArray workCap).data.toList)
      (qbe3InitMem b0 b1 (zeroByteArray workCap)) :=
    zs_qbe3InitMem_sep hfit
  have hV := zsValidPlacement_qbe3 hfit
  have hkb : ZSKissatBufsOk qbe3P0 (qbe3P2 b0 b1) b0.size workCap :=
    ⟨hV.nonnull 0 (by decide), hV.nonnull 2 (by decide),
     hV.aligned 2 (by decide) rfl, hV.fits 0 (by decide), hV.fits 2 (by decide),
     by omega, fun i j hi hj heq =>
       hV.disjoint 0 (by decide) 2 (by decide) (by decide) (qbe3P0 + BitVec.ofNat 64 i)
         ⟨i, hi, rfl⟩ ⟨j, hj, heq⟩⟩
  have hlen0 : b0.data.toList.length = b0.size := Array.length_toList
  have hlen1 : b1.data.toList.length = b1.size := Array.length_toList
  have hlen2 : (zeroByteArray workCap).data.toList.length = workCap := by
    simp [zeroByteArray_data_toList]
  have hExec : ∀ (rOut : BitVec 64),
      (∀ (fuel : BitVec 64), 8 ≤ b1.size →
        loadVal (qbe3InitMem b0 b1 (zeroByteArray workCap)) i64 (qbe3P1 b0) = some fuel →
        ∃ f_in m', interpFn bvSolveBufUnit.mod f_in bvSolveBytesFn
          ⟨qbe3P0, BitVec.ofNat 64 b0.size, qbe3P2 b0 b1, BitVec.ofNat 64 workCap, fuel, ()⟩
          (qbe3InitMem b0 b1 (zeroByteArray workCap)) = .ok (rOut, ()) m') →
      (b1.size < 8 → rOut = 0#64) →
      ∃ f m', interpFn bvSolveBufUnit.mod f bvSolveBufFn
        (qbe3Args b0 b1 (zeroByteArray workCap))
        (qbe3InitMem b0 b1 (zeroByteArray workCap)) = .ok (rOut, ()) m' := by
    intro rOut hcall hlt8
    have hwp : Func.wp (runEnv bvSolveBufUnit.mod) bvSolveBufFn.body
        (qbe3Args b0 b1 (zeroByteArray workCap))
        (qbe3InitMem b0 b1 (zeroByteArray workCap))
        (fun r _ => r = (rOut, ())) (fun _ _ _ _ => False) := by
      simp only [Func.wp, bvSolveBufFn, qbe3Args, zeroByteArray_size, wp_let_cmp_eq, wp_jnz,
        wp_ret, vals_nil, vals_cons, Arg.val_var, Arg.val_imm, evalBits_ult_eq, liftCmp, cast_eq]
      have hlt_iff : BitVec.ult (BitVec.ofNat 64 b1.size) 8 = true ↔ b1.size < 8 := by
        simp only [BitVec.ult, decide_eq_true_eq, BitVec.toNat_ofNat,
          show (8 : BitVec 64).toNat = 8 from rfl, Nat.mod_eq_of_lt (by omega : b1.size < 2 ^ 64)]
      refine ⟨fun h => by simp [hlt8 (hlt_iff.mp h)], fun h => ?_⟩
      have h8 : 8 ≤ b1.size := Nat.le_of_not_lt fun hlt => by rw [hlt_iff.mpr hlt] at h; cases h
      have hmCfg : (bytes (qbe3P1 b0) b1.data.toList ⋆ (bytes qbe3P0 b0.data.toList ⋆
          bytes (qbe3P2 b0 b1) (zeroByteArray workCap).data.toList))
          (qbe3InitMem b0 b1 (zeroByteArray workCap)) := by fperm hmSep
      have hload := loadVal_bytes_u64 (off := 0) (by omega) (by omega) hmCfg
      rw [BitVec.add_zero] at hload
      generalize hfuel_v : (BitVec.ofNat 64 b1.data.toList[0].toNat |||
        BitVec.ofNat 64 b1.data.toList[0 + 1].toNat <<< 8 |||
        BitVec.ofNat 64 b1.data.toList[0 + 2].toNat <<< 16 |||
        BitVec.ofNat 64 b1.data.toList[0 + 3].toNat <<< 24 |||
        BitVec.ofNat 64 b1.data.toList[0 + 4].toNat <<< 32 |||
        BitVec.ofNat 64 b1.data.toList[0 + 5].toNat <<< 40 |||
        BitVec.ofNat 64 b1.data.toList[0 + 6].toNat <<< 48 |||
        BitVec.ofNat 64 b1.data.toList[0 + 7].toNat <<< 56) = fuel at hload
      rw [wp_load]; simp only [Arg.val_var]
      refine ⟨fuel, hload, ?_⟩
      obtain ⟨f_in, m1, hrun⟩ := hcall fuel h8 hload
      rw [rk_wp_call_buf]; simp only [vals_cons, vals_nil, Arg.val_var]
      have hmemBytes : bvSolveBytesFn ∈ bvSolveBufUnit.mod.fns :=
        List.mem_append_left _
          (LeanQbe.T.Examples.Bitblast.FidelityPlanBridge.bvSolveBytesFn_mem_planLinked _ fullPlan)
      have hlk := lookupFn_of_mem hnd hmemBytes
      have hfn : bvSolveBytesFn =
          ⟨"bv_solve_bytes", [i64, i64, i64, i64, i64], [i64],
            LeanQbe.T.Examples.Bitblast.Src.Driver.bv_solve_bytes_body⟩ :=
        bvSolveBytesFn_eq
      have hrun' : interpFn bvSolveBufUnit.mod f_in
          ⟨"bv_solve_bytes", [i64, i64, i64, i64, i64], [i64],
            LeanQbe.T.Examples.Bitblast.Src.Driver.bv_solve_bytes_body⟩
          (qbe3P0, BitVec.ofNat 64 b0.size, qbe3P2 b0 b1, BitVec.ofNat 64 workCap, fuel, ())
          (qbe3InitMem b0 b1 (zeroByteArray workCap)) = .ok (rOut, ()) m1 := by
        have : ∀ (fn : Fn),
            fn = ⟨"bv_solve_bytes", [i64, i64, i64, i64, i64], [i64],
              LeanQbe.T.Examples.Bitblast.Src.Driver.bv_solve_bytes_body⟩ →
            ∀ (a : Tup Val fn.as) (r0 : Tup Val fn.rs),
              HEq a (qbe3P0, BitVec.ofNat 64 b0.size, qbe3P2 b0 b1, BitVec.ofNat 64 workCap,
                fuel, ()) →
              HEq r0 (rOut, ()) →
              interpFn bvSolveBufUnit.mod f_in fn a
                (qbe3InitMem b0 b1 (zeroByteArray workCap)) = .ok r0 m1 →
              interpFn bvSolveBufUnit.mod f_in
                ⟨"bv_solve_bytes", [i64, i64, i64, i64, i64], [i64],
                  LeanQbe.T.Examples.Bitblast.Src.Driver.bv_solve_bytes_body⟩
                (qbe3P0, BitVec.ofNat 64 b0.size, qbe3P2 b0 b1, BitVec.ofNat 64 workCap,
                  fuel, ())
                (qbe3InitMem b0 b1 (zeroByteArray workCap)) = .ok (rOut, ()) m1 := by
          intro fn hf; subst hf; intro a r0 ha hr h; cases ha; cases hr; exact h
        exact this bvSolveBytesFn hfn _ _ HEq.rfl HEq.rfl hrun
      have hlk' : lookupFn bvSolveBufUnit.mod "bv_solve_bytes" [i64, i64, i64, i64, i64] [i64] =
          some LeanQbe.T.Examples.Bitblast.Src.Driver.bv_solve_bytes_body := by
        rw [bvSolveBytesFn_eq] at hlk; exact hlk
      refine ⟨fun r _ => r = (rOut, ()), fun _ _ _ _ => False,
        ⟨LeanQbe.T.Examples.Bitblast.Src.Driver.bv_solve_bytes_body, f_in, .ok (rOut, ()) m1,
          hlk', hrun', (by intro h; cases h), rfl⟩,
        fun r _ hr => by rw [wp_ret]; simp [vals_cons, vals_nil, Arg.val_var, hr],
        fun _ _ _ _ hx => hx⟩
    have hren := Func.renorm_spec (bvSolveBufUnit.modOk.wf_mem bvSolveBufFn_mem_unit) hwp
    dsimp only [Func.wp, Func.renorm, denoteFunc] at hren
    obtain ⟨f, res, hrun, hne, hok⟩ :=
      wp_terminates_flat (rk_envTerminates_runEnv bvSolveBufUnit.mod)
        (fun r _ => r = (rOut, ())) (fun _ _ _ _ => False)
        (reifyFunc bvSolveBufFn.body) (by t_kernel_rfl) [] []
        (pushTup (qbe3Args b0 b1 (zeroByteArray workCap)) [])
        (qbe3InitMem b0 b1 (zeroByteArray workCap)) .nil hren
    cases res with
    | outOfFuel => exact False.elim (hne rfl)
    | ub => exact False.elim hok
    | exit _ _ _ => exact False.elim hok
    | ok r m1 => subst hok; exact ⟨f, m1, hrun⟩
  by_cases hlt8 : b1.size < 8
  · obtain ⟨f, m', hrun⟩ := hExec 0#64 (fun _ h8 => absurd h8 (by omega)) (fun _ => rfl)
    exact ⟨f, 0#64, m', hrun⟩
  · have h8 : 8 ≤ b1.size := by omega
    have hmCfg : (bytes (qbe3P1 b0) b1.data.toList ⋆ (bytes qbe3P0 b0.data.toList ⋆
        bytes (qbe3P2 b0 b1) (zeroByteArray workCap).data.toList))
        (qbe3InitMem b0 b1 (zeroByteArray workCap)) := by fperm hmSep
    have hld := loadVal_bytes_u64 (off := 0) (by omega) (by omega) hmCfg
    rw [BitVec.add_zero] at hld
    generalize hfuel_eq : (BitVec.ofNat 64 b1.data.toList[0].toNat |||
      BitVec.ofNat 64 b1.data.toList[0 + 1].toNat <<< 8 |||
      BitVec.ofNat 64 b1.data.toList[0 + 2].toNat <<< 16 |||
      BitVec.ofNat 64 b1.data.toList[0 + 3].toNat <<< 24 |||
      BitVec.ofNat 64 b1.data.toList[0 + 4].toNat <<< 32 |||
      BitVec.ofNat 64 b1.data.toList[0 + 5].toNat <<< 40 |||
      BitVec.ofNat 64 b1.data.toList[0 + 6].toNat <<< 48 |||
      BitVec.ofNat 64 b1.data.toList[0 + 7].toNat <<< 56) = fuel at hld
    have hmBv : (bytes qbe3P0 b0.data.toList ⋆
        bytes (qbe3P2 b0 b1) (zeroByteArray workCap).data.toList ⋆
        bytes (qbe3P1 b0) b1.data.toList)
        (qbe3InitMem b0 b1 (zeroByteArray workCap)) := by fperm hmSep
    have hkb' : ZSKissatBufsOk qbe3P0 (qbe3P2 b0 b1)
        b0.data.toList.length (zeroByteArray workCap).data.toList.length := by
      rw [hlen0, hlen2]; exact hkb
    obtain ⟨f_b, _, rOut, m_b, _, hrb, _⟩ :=
      zs_bv_solve_bytes_reloc (fuel := fuel) hkb' hkb' hmBv hmBv
    rw [hlen0, hlen2] at hrb
    obtain ⟨f, m', hrun⟩ := hExec rOut
      (fun fl _ hfl => by
        have hfe : fl = fuel := Option.some.inj (hfl.symm.trans hld)
        subst hfe; exact ⟨f_b, m_b, hrb⟩)
      (fun h => absurd h hlt8)
    exact ⟨f, rOut, m', hrun⟩

public section

/-- **Unconditional Kissat `Qbe3WpSingleton` (`0` Proof-Gate Soundness Hyps!):**
for EVERY `(b0, b1, workCap)` satisfying `b0.size + b1.size + workCap ≤ qbe3MaxBytes`,
compiled `bvSolveVerifiedBin` (`bv_solve_bytes_buf`, 483 functions) unconditionally satisfies
`Qbe3WpSingleton bvSolveVerifiedBin.unit.mod bvSolveVerifiedBin.fn b0 b1 (zeroByteArray workCap)`!
-/
theorem bvSolve_universal_qbe3WpSingleton (b0 b1 : ByteArray) (workCap : Nat)
    (hfit : b0.size + b1.size + workCap ≤ qbe3MaxBytes) :
    Qbe3WpSingleton bvSolveVerifiedBin.unit.mod bvSolveVerifiedBin.fn b0 b1
      (zeroByteArray workCap) := by
  obtain ⟨f, rOut, m', hrun⟩ := rk_bvSolveBuf_exec_run_init hfit
  have hsub := rk_interpFlat_mem_subset f []
    (pushTup (qbe3Args b0 b1 (zeroByteArray workCap)) [])
    (reifyFunc bvSolveBufFn.body)
    (qbe3InitMem b0 b1 (zeroByteArray workCap)) m' (rOut, ()) hrun
  obtain ⟨out, hread⟩ := rk_qbe3ReadOut_isSome hsub (rOut, ())
  have hnd := bvSolveBufUnit.modOk.nodup
  have hmem : (⟨bvSolveBufFn.name, qbe3Sig, [i64], bvSolveBufFn.body⟩ : Fn) ∈
      bvSolveBufUnit.mod.fns := bvSolveBufFn_mem_unit
  have hwf : bvSolveBufFn.body.Wf := bvSolveBufUnit.modOk.wf_mem bvSolveBufFn_mem_unit
  have hrun_ok : runEnv bvSolveBufUnit.mod bvSolveBufFn.name qbe3Sig [i64]
      (qbe3Args b0 b1 (zeroByteArray workCap))
      (qbe3InitMem b0 b1 (zeroByteArray workCap))
      (fun r m'' => ∃ o, qbe3ReadOut b0 b1 (zeroByteArray workCap) r m'' = some o ∧ o = out)
      (fun _ _ _ _ => False) :=
    ⟨bvSolveBufFn.body, f, .ok (rOut, ()) m', lookupFn_of_mem hnd hmem, hrun,
      (fun hc => by cases hc), ⟨out, hread, rfl⟩⟩
  have hwp := runEnv_wp_of_mem hnd bvSolveVerifiedBin.opsDet
    (Γ := Env.orRun bvSolveBufUnit.env bvSolveBufUnit.mod)
    (fun _ _ _ _ _ _ _ hr => Or.inr hr) hmem hwf
    (qbe3Args b0 b1 (zeroByteArray workCap))
    (qbe3InitMem b0 b1 (zeroByteArray workCap))
    (fun r m'' => ∃ o, qbe3ReadOut b0 b1 (zeroByteArray workCap) r m'' = some o ∧ o = out)
    (fun _ _ _ _ => False) hrun_ok
  exact ⟨out, bvSolveVerifiedBin.externs_nil,
    (ModuleNoStackAlloc.of_opsDet bvSolveVerifiedBin.opsDet).noStackAlloc,
    by rwa [zeroByteArray_size],
    Env.orRun bvSolveBufUnit.env bvSolveBufUnit.mod, bvSolveBufFn.body,
    bvSolveBufUnit.modOk.orRun bvSolveVerifiedBin.opsDet, hmem, hwp⟩

/-- **Unconditional Kissat `NativeBinAlignedSlabIndep` (`0` `Qbe3WpSingleton` Hyp!):**
for EVERY `(b0, b1, workCap)` satisfying `b0.size + b1.size + workCap ≤ qbe3MaxBytes`,
`bvSolveVerifiedBin` satisfies `NativeBinAlignedSlabIndep` with zero proof-gate soundness
assumptions! -/
theorem bvSolve_universal_alignedSlabIndep_uncond (b0 b1 : ByteArray) (workCap : Nat)
    (hfit : b0.size + b1.size + workCap ≤ qbe3MaxBytes) :
    ∃ rc : UInt64, NativeBinAlignedSlabIndep bvSolveVerifiedBin b0 b1 workCap rc :=
  bvSolve_universal_alignedSlabIndep b0 b1 workCap
    (bvSolve_universal_qbe3WpSingleton b0 b1 workCap hfit)

end

#assert_std3 bvSolve_universal_qbe3WpSingleton
#assert_std3 bvSolve_universal_alignedSlabIndep_uncond

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivModeVRootedCbSafeKissat
