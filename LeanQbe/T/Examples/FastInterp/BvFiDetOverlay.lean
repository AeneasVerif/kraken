/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.FastInterp.SolverInstances
public import LeanQbe.T.Examples.Bitblast.DetReloc.PreOverlay
public import LeanQbe.T.Examples.Kissat.DetReloc.Target
import LeanQbe.T.InlineLemmas
import LeanQbe.T.InlinePlanLemmas
import LeanQbe.T.OptLemmas
import LeanQbe.T.Det.Frame
import LeanQbe.T.FlatLemmas
import LeanQbe.T.Logic.ControlComb
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.OpsLemmas
import LeanQbe.T.Logic.FrameCalc.HeadCore

/-!
# Bitblast `opsDet` & Kissat Overlay Discharge (`FastInterp.BvFiDetOverlay`)

Proofs only (`0` definitions, `<= std3` axioms, `0` ISA imports):
1. `module_inlinePlan_opsDet`, `bvSolveBytes_opsDet`, `bitblastModule_opsDet`, and
   `kbPlanLinkedMod_opsDet`: proves `(kbPlanLinkedMod pkg).opsDet = true` compositionally without
   unfolding `fullPlan` or `kissatModule`.
2. `loadWord64LE_eq_readU64LE` and `bv_solve_bytes_lt128_eq` (short-buffer `wlen < 128` return).
3. `kbPlanLinked_kissatOverlay_strong` and `kbPlanLinked_kissatOverlay`: discharges
   `BvKissatOverlayHyp (kbPlanLinkedMod kissatUnsatPkg)` together with the `3456 ≤ valsOff`
   postcondition on `rK = 10#64`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.FastInterp

open Std Std.ExtHashMap
open Std.Tactic.BVDecide
open LeanQbe.T
open LeanQbe.T.Examples.Kissat
open LeanQbe.T.Examples.Kissat.Src.Full
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Proofs.Full
open LeanQbe.T.Examples.Kissat.Build.Inl.Full
open LeanQbe.T.Examples.Kissat.DetReloc
open LeanQbe.T.Examples.Bitblast.Ref
open LeanQbe.T.Examples.Bitblast.Src
open LeanQbe.T.Examples.Bitblast.Src.Full
open LeanQbe.T.Examples.Bitblast.Src.Split
open LeanQbe.T.Examples.Bitblast.Proofs.Full
open LeanQbe.T.Examples.Bitblast.Proofs.FullNvKb
open LeanQbe.T.Examples.Bitblast.FidelityPlanBridge
open LeanQbe.T.Examples.Bitblast.DetReloc

/-! ## 1. `Module.inlinePlan` Preserves `opsDet` & `kbPlanLinkedMod_opsDet` -/

private theorem bool_and_keep_left' {a b c : Bool} (h : (a && b) = true)
    (hc : b = true → c = true) : (a && c) = true := by
  rw [Bool.and_eq_true] at h ⊢; exact ⟨h.1, hc h.2⟩

private theorem bool_and_both' {a b c d : Bool} (h : (a && b) = true)
    (hc : a = true → c = true) (hd : b = true → d = true) : (c && d) = true := by
  rw [Bool.and_eq_true] at h ⊢; exact ⟨hc h.1, hd h.2⟩

private theorem tblocks_opsDet_get {rs : List Ty} :
    ∀ {sig : List (List Ty)} (bs : Blocks K KL rs sig) {nv nl : Nat},
      (toTBlocks bs nv nl).opsDet = true →
      ∀ {ts} (i : Member ts sig),
        (toTFlat (bs.get i (Tup.levels ts nv)) (nv + ts.length) nl).opsDet = true
  | _, .cons _ _, _, _, hs, _, .here => by
      dsimp only [toTBlocks, TBlocks.opsDet] at hs
      rw [Bool.and_eq_true] at hs; exact hs.1
  | _, .cons _ bs, _, _, hs, _, .there i => by
      dsimp only [toTBlocks, TBlocks.opsDet] at hs
      rw [Bool.and_eq_true] at hs; exact tblocks_opsDet_get bs hs.2 i

private theorem tblocks_opsDet_of_get {rs : List Ty} :
    ∀ {sig : List (List Ty)} (bs : Blocks K KL rs sig) (nv nl : Nat),
      (∀ {ts} (i : Member ts sig),
        (toTFlat (bs.get i (Tup.levels ts nv)) (nv + ts.length) nl).opsDet = true) →
      (toTBlocks bs nv nl).opsDet = true
  | _, .nil, _, _, _ => rfl
  | _, .cons _ bs, nv, nl, h => by
      dsimp only [toTBlocks, TBlocks.opsDet]
      rw [Bool.and_eq_true]
      exact ⟨h .here, tblocks_opsDet_of_get bs nv nl fun i => h (.there i)⟩

private theorem spliceRet_opsDet {calleeRs callerRs : List Ty}
    {j₁ : KL calleeRs} {G : Ctx (Arg K) K} {D : Ctx KL KL}
    {e₁ : Expr (Arg K) KL calleeRs} {e₂ : Expr K KL calleeRs} (hwf : Wf G D e₁ e₂) :
    ∀ nv₁ nl₁ nv₂ nl₂, (toTFlat e₂ nv₂ nl₂).opsDet = true →
      (toTFlat (spliceRet (callerRs := callerRs) j₁ e₁) nv₁ nl₁).opsDet = true := by
  induction hwf using Wf.induct with
  | let_ hop _ ih =>
      intro _ _ _ _ hs; cases hop
      dsimp only [spliceRet, flattenOp, toTFlat, TFlat.opsDet] at hs ⊢
      exact bool_and_keep_left' hs (ih _ _ _ _ _ _)
  | load _ _ _ ih =>
      intro _ _ _ _ hs
      dsimp only [spliceRet, toTFlat, TFlat.opsDet] at hs ⊢
      exact ih _ _ _ _ _ _ hs
  | store _ _ _ ih =>
      intro _ _ _ _ hs
      dsimp only [spliceRet, toTFlat, TFlat.opsDet] at hs ⊢
      exact ih _ _ _ _ hs
  | call _ _ _ ih =>
      intro _ _ _ _ hs
      dsimp only [spliceRet, toTFlat, TFlat.opsDet] at hs ⊢
      exact ih _ _ _ _ _ _ hs
  | jnz _ _ _ iht ihe =>
      intro _ _ _ _ hs
      dsimp only [spliceRet, toTFlat, TFlat.opsDet] at hs ⊢
      exact bool_and_both' hs (iht _ _ _ _) (ihe _ _ _ _)
  | jump _ _ | ret _ | exit _ _ | hlt => intro _ _ _ _ _; rfl
  | @group _ _ sig _ b₂ _ _ _ _ ihb ihk =>
      intro nv₁ nl₁ nv₂ nl₂ hs
      dsimp only [spliceRet, toTFlat, TFlat.opsDet] at hs ⊢
      rw [Bool.and_eq_true] at hs ⊢
      refine ⟨tblocks_opsDet_of_get _ nv₁ (nl₁ + sig.length) fun i => ?_,
        ihk (Tup.levels sig nl₁) (Tup.levels sig nl₂) nv₁ (nl₁ + sig.length) nv₂
          (nl₂ + sig.length) hs.2⟩
      have hg := tblocks_opsDet_get (b₂ (Tup.levels sig nl₂)) hs.1 i
      rw [spliceRetB_get]
      exact ihb (Tup.levels sig nl₁) (Tup.levels sig nl₂) i (toArgTup _) (Tup.levels _ nv₂)
        (nv₁ + _) (nl₁ + sig.length) (nv₂ + _) (nl₂ + sig.length) hg

private theorem inlineExpr_opsDet {cands : List Fn}
    (hcands : ∀ fn ∈ cands, fn.Wf ∧ fn.opsDet = true) {rs : List Ty}
    {G : Ctx K K} {D : Ctx KL KL} {e₁ e₂ : Expr K KL rs} (hwf : Wf G D e₁ e₂) :
    ∀ nv₁ nl₁ nv₂ nl₂, (toTFlat e₂ nv₂ nl₂).opsDet = true →
      (toTFlat (inlineExpr cands e₁) nv₁ nl₁).opsDet = true := by
  induction hwf using Wf.induct with
  | let_ hop _ ih =>
      intro _ _ _ _ hs; cases hop
      dsimp only [inlineExpr, toTFlat, TFlat.opsDet] at hs ⊢
      exact bool_and_keep_left' hs (ih _ _ _ _ _ _)
  | load _ _ _ ih =>
      intro _ _ _ _ hs
      dsimp only [inlineExpr, toTFlat, TFlat.opsDet] at hs ⊢
      exact ih _ _ _ _ _ _ hs
  | store _ _ _ ih =>
      intro _ _ _ _ hs
      dsimp only [inlineExpr, toTFlat, TFlat.opsDet] at hs ⊢
      exact ih _ _ _ _ hs
  | @call _ _ f as bs _ args₁ _ _ _ _ _ ih =>
      intro nv₁ nl₁ nv₂ nl₂ hs
      dsimp only [toTFlat, TFlat.opsDet] at hs
      rw [inlineExpr_call]
      split
      · dsimp only [toTFlat, TFlat.opsDet]
        exact ih _ _ _ _ _ _ hs
      · cases hlook : lookupCallee cands f as bs with
        | none =>
            dsimp only [toTFlat, TFlat.opsDet]
            exact ih _ _ _ _ _ _ hs
        | some _ =>
            obtain ⟨fn, hfn, _, ha, hr, rfl⟩ := lookupCallee_mem hlook
            subst ha; subst hr
            obtain ⟨hwf_fn, hdet_fn⟩ := hcands fn hfn
            dsimp only [toTFlat, toTBlocks, TFlat.opsDet, TBlocks.opsDet]
            simp only [Bool.and_true, Bool.and_eq_true]
            exact ⟨ih (Tup.levels fn.rs nv₁) (Tup.levels fn.rs nv₂)
              (nv₁ + fn.rs.length) (nl₁ + 1) (nv₂ + fn.rs.length) nl₂ hs,
              spliceRet_opsDet (hwf_fn (Arg K) K KL KL args₁ (Tup.levels fn.as 0))
                nv₁ (nl₁ + 1) fn.as.length 0 hdet_fn⟩
  | jnz _ _ _ iht ihe =>
      intro _ _ _ _ hs
      dsimp only [inlineExpr, toTFlat, TFlat.opsDet] at hs ⊢
      exact bool_and_both' hs (iht _ _ _ _) (ihe _ _ _ _)
  | jump _ _ | ret _ | exit _ _ | hlt => intro _ _ _ _ _; rfl
  | @group _ _ sig _ b₂ _ _ _ _ ihb ihk =>
      intro nv₁ nl₁ nv₂ nl₂ hs
      dsimp only [inlineExpr, toTFlat, TFlat.opsDet] at hs ⊢
      rw [Bool.and_eq_true] at hs ⊢
      refine ⟨tblocks_opsDet_of_get _ nv₁ (nl₁ + sig.length) fun i => ?_,
        ihk (Tup.levels sig nl₁) (Tup.levels sig nl₂) nv₁ (nl₁ + sig.length) nv₂
          (nl₂ + sig.length) hs.2⟩
      have hg := tblocks_opsDet_get (b₂ (Tup.levels sig nl₂)) hs.1 i
      rw [inlineBlocks_get]
      exact ihb (Tup.levels sig nl₁) (Tup.levels sig nl₂) i (Tup.levels _ nv₁)
        (Tup.levels _ nv₂) (nv₁ + _) (nl₁ + sig.length) (nv₂ + _) (nl₂ + sig.length) hg

private theorem toTFlat_denote_opsDet :
    {rs : List Ty} → (tf : TFlat rs) → tf.opsDet = true →
    ∀ (vs : List ((t : Ty) × K t)) (ls : List ((ts : List Ty) × KL ts)) (nv nl : Nat),
      (toTFlat (denote K KL tf vs ls) nv nl).opsDet = true
  | _, .let_ op k, hs, vs, ls, _, nl => by
      dsimp only [TFlat.opsDet, denote] at hs ⊢
      cases denoteArgs vs op.args <;> first
        | rfl
        | exact bool_and_keep_left' hs fun h => toTFlat_denote_opsDet k h _ ls _ nl
  | _, .load _ a k, hs, vs, ls, _, nl => by
      dsimp only [TFlat.opsDet, denote] at hs ⊢
      cases denoteArg vs a <;> first
        | rfl
        | exact toTFlat_denote_opsDet k hs _ ls _ nl
  | _, .store v a k, hs, vs, ls, nv, nl => by
      dsimp only [TFlat.opsDet, denote] at hs ⊢
      cases denoteArg vs v
      · rfl
      · cases denoteArg vs a <;> first
          | rfl
          | exact toTFlat_denote_opsDet k hs vs ls nv nl
  | _, .call _ _ args k _, hs, vs, ls, _, nl => by
      dsimp only [TFlat.opsDet, denote] at hs ⊢
      cases denoteArgs vs args <;> first
        | rfl
        | exact toTFlat_denote_opsDet k hs _ ls _ nl
  | _, .jnz c t e, hs, vs, ls, nv, nl => by
      dsimp only [TFlat.opsDet, denote] at hs ⊢
      cases denoteArg vs c <;> first
        | rfl
        | exact bool_and_both' hs
            (fun h => toTFlat_denote_opsDet t h vs ls nv nl)
            (fun h => toTFlat_denote_opsDet e h vs ls nv nl)
  | _, .jump j args, _, vs, ls, _, _ => by
      dsimp only [denote]
      cases lookupL ls _ j
      · rfl
      · cases denoteArgs vs args <;> rfl
  | _, .ret vs', _, vs, _, _, _ => by
      dsimp only [denote]; cases denoteArgs vs vs' <;> rfl
  | _, .exit _ args, _, vs, _, _, _ => by
      dsimp only [denote]; cases denoteArgs vs args <;> rfl
  | _, .hlt, _, _, _, _, _ => rfl
  | _, .group (sig := sig) bodies k, hs, vs, ls, nv, nl => by
      dsimp only [TFlat.opsDet, denote, toTFlat] at hs ⊢
      rw [Bool.and_eq_true] at hs ⊢
      exact ⟨tblocks_opsDet_of_get _ nv (nl + sig.length) fun i =>
        toTBlocks_denote_opsDet bodies hs.1 vs _ nv (nl + sig.length) i,
        toTFlat_denote_opsDet k hs.2 vs _ nv (nl + sig.length)⟩
where
  toTBlocks_denote_opsDet {rs : List Ty} :
      {sig : List (List Ty)} → (bs : TBlocks rs sig) → bs.opsDet = true →
      ∀ (vs : List ((t : Ty) × K t)) (ls : List ((ts : List Ty) × KL ts)) (nv nl : Nat)
        {ts} (i : Member ts sig),
        (toTFlat ((denoteB K KL bs vs ls).get i (Tup.levels ts nv)) (nv + ts.length)
          nl).opsDet = true
    | _, .cons b _, hs, vs, ls, _, nl, _, .here => by
        dsimp only [TBlocks.opsDet] at hs; rw [Bool.and_eq_true] at hs
        exact toTFlat_denote_opsDet b hs.1 _ ls _ nl
    | _, .cons _ bs, hs, vs, ls, nv, nl, _, .there i => by
        dsimp only [TBlocks.opsDet] at hs; rw [Bool.and_eq_true] at hs
        exact toTBlocks_denote_opsDet bs hs.2 vs ls nv nl i

private theorem func_renorm_opsDet {as rs : List Ty} (f : Func as rs) (hdet : f.opsDet = true) :
    (Func.renorm f).opsDet = true :=
  toTFlat_denote_opsDet (reifyFunc f) hdet _ _ _ _

/-- `Module.inlinePlan` preserves `Module.opsDet` across arbitrary untrusted inlining plans. -/
public theorem module_inlinePlan_opsDet {M : Module} (plan : InlPlan)
    (hwf : ∀ f ∈ M.fns, f.Wf) (hdet : M.opsDet = true) :
    (M.inlinePlan plan).opsDet = true := by
  have hP := inlineFnsPlan_preserve (fun fn => fn.Wf ∧ fn.opsDet = true) plan
    (fun cands fn hc hfn => by
      refine ⟨Fn.renorm_wf _, func_renorm_opsDet _ ?_⟩
      dsimp only [Fn.inline, Fn.opsDet, Func.opsDet, reifyFunc] at hfn ⊢
      exact inlineExpr_opsDet hc (hfn.1 K K KL KL (Tup.levels fn.as 0) (Tup.levels fn.as 0))
        fn.as.length 0 fn.as.length 0 hfn.2)
    [] M.fns (fun _ h => nomatch h) (fun f hf => ⟨hwf f hf, List.all_eq_true.mp hdet f hf⟩)
  rw [Module.opsDet, List.all_eq_true]
  intro f hf
  exact (hP f hf).2

/-- `Driver.bv_solve_bytes` uses solely deterministic QBE operations (`opsDet = true`). -/
public theorem bvSolveBytes_opsDet : Driver.bv_solve_bytes.opsDet = true :=
  Fn.opsDet_of_exprOpsDet Driver.bv_solve_bytes_wf (by t_kernel_rfl)

/-- Every function in `bitblastModule` uses solely deterministic QBE operations. -/
public theorem bitblastModule_opsDet : bitblastModule.opsDet = true := by
  have hfns : bitblastModule.fns = bbCoreModule.fns ++ [Driver.bv_solve_bytes] := by
    have h1 : bitblastModule.fns = bitblastFns := rfl
    have h2 : bbCoreModule.fns = bbCoreFns := rfl
    rw [h1, h2, bitblastFns_split, bvSolveBytesFn_eq]; rfl
  rw [Module.opsDet, hfns]
  refine fns_opsDet_append bbCoreModule_opsDet ?_
  simp only [List.all_cons, List.all_nil, Bool.and_true, bvSolveBytes_opsDet]

/-- `kbPlanLinkedMod pkg` (`485` fns) is operationally deterministic (`opsDet = true`) without
unfolding `fullPlan` or `kissatModule`. -/
public theorem kbPlanLinkedMod_opsDet (pkg : KissatUnsatPkg) (hmod : pkg.mod = kissatModule) :
    (kbPlanLinkedMod pkg).opsDet = true := by
  dsimp only [kbPlanLinkedMod, bitblastPlanLinkedModOfPkg, Module.opsDet]
  rw [hmod]
  exact fns_opsDet_append
    (module_inlinePlan_opsDet fullPlan (fun _ hf => full_moduleOk.wf_mem hf) kissatModule_opsDet)
    bitblastModule_opsDet

/-! ## 2. Structural Bridges, Short-Buffer Return & `BvKissatOverlayHyp` Discharge -/

/-- `Split.bvSolveBytesFn` equals `Driver.bv_solve_bytes`. -/
public theorem bvSolveBytesFn_eq_driver :
    Split.bvSolveBytesFn = Driver.bv_solve_bytes :=
  bvSolveBytesFn_eq

/-- `Driver.bv_solve_bytes` is a member of `(kbPlanLinkedMod kissatUnsatPkg).fns`. -/
public theorem driver_bvSolveBytes_mem_kbPlanLinked :
    Driver.bv_solve_bytes ∈ (kbPlanLinkedMod kissatUnsatPkg).fns :=
  bvSolveBytesFn_mem_planLinked kissatUnsatPkg fullPlan

/-- `kbPlanLinkedMod kissatUnsatPkg` has distinct function names. -/
public theorem kbPlanLinked_namesNodup : (kbPlanLinkedMod kissatUnsatPkg).namesNodup :=
  (kbPlanLinked_moduleOk kissatUnsatPkg rfl rfl).nodup

/-- Every function in `bbCoreModule` belongs to `kbPlanLinkedMod kissatUnsatPkg`. -/
public theorem kbPlanLinked_bbCore_sub :
    ∀ fn ∈ bbCoreModule.fns, fn ∈ (kbPlanLinkedMod kissatUnsatPkg).fns := by
  intro fn hfn
  refine List.mem_append_right _ ?_
  have h1 : bitblastModule.fns = bitblastFns := rfl
  have h2 : bbCoreModule.fns = bbCoreFns := rfl
  rw [h1, bitblastFns_split]
  exact List.mem_append_left _ (h2 ▸ hfn)

private theorem kbPlanLinked_kissat_sub :
    ∀ fn ∈ (kissatModule.inlinePlan fullPlan).fns, fn ∈ (kbPlanLinkedMod kissatUnsatPkg).fns :=
  fun _ hfn => List.mem_append_left _ hfn

/-- `loadWord64LE` agrees with `readU64LE` whenever all 8 bytes are in bounds. -/
public theorem loadWord64LE_eq_readU64LE {bs : List UInt8} {off : Nat}
    (h : off + 8 ≤ bs.length) :
    loadWord64LE bs off = readU64LE bs off := by
  let ext := [bs[off]'(by omega), bs[off + 1]'(by omega), bs[off + 2]'(by omega),
    bs[off + 3]'(by omega), bs[off + 4]'(by omega), bs[off + 5]'(by omega),
    bs[off + 6]'(by omega), bs[off + 7]'(by omega)]
  have hslice : (bs.drop off).take 8 = ext := by
    apply List.ext_getElem (by simp [ext]; omega)
    intro i hi1 hi2
    simp only [List.getElem_take, List.getElem_drop]
    have hi8 : i < 8 := by simp [ext] at hi2; exact hi2
    match i, hi8 with
    | 0, _ => rfl | 1, _ => rfl | 2, _ => rfl | 3, _ => rfl
    | 4, _ => rfl | 5, _ => rfl | 6, _ => rfl | 7, _ => rfl
  have hm : (bytes 0#64 ext ⋆ (emp : Mem 64 → Prop)) (ext.At 0#64) := by
    rw [sep_emp]; rfl
  obtain ⟨v, hlv, hreq⟩ := readU64LE_eq_loadVal (p := 0#64) (bs := ext) (off := 0)
    (by simp [ext]) hm (by simp [ext])
  have hread_eq : readU64LE ext 0 = readU64LE bs off := by
    unfold readU64LE
    have hget : ∀ k (hk : k < 8), ext[0 + k]? = bs[off + k]? := by
      intro k hk
      rw [List.getElem?_eq_getElem (by simp [ext]; omega),
        List.getElem?_eq_getElem (by omega)]
      congr 1
      match k, hk with
      | 0, _ => rfl | 1, _ => rfl | 2, _ => rfl | 3, _ => rfl
      | 4, _ => rfl | 5, _ => rfl | 6, _ => rfl | 7, _ => rfl
    simp only [hget 0 (by decide), hget 1 (by decide), hget 2 (by decide), hget 3 (by decide),
      hget 4 (by decide), hget 5 (by decide), hget 6 (by decide), hget 7 (by decide)]
  have hlb : Mem.loadBytes (ext.At 0#64) (0#64 + BitVec.ofNat 64 0) 8 = some ext := by
    rw [show (0#64 + BitVec.ofNat 64 0 : BitVec 64) = 0#64 from rfl]
    have hl := loadBytes_sep_At (a := 0#64) (bs := ext) (R := emp) (by simp [ext]) hm
    simpa [ext] using hl
  have hv_eq : v = BitVec.ofInt 64 (Int.ofBytes ext) := by
    dsimp only [loadVal] at hlv
    rw [show i64.bytes = 8 from rfl, mem_loadInt_def, hlb] at hlv
    exact (Option.some.inj hlv).symm
  unfold loadWord64LE
  rw [hslice, ← hv_eq, ← hreq, hread_eq]

private theorem bv64_pad8_zero_of_mod8 {w : BitVec 64} (h : w.toNat % 8 = 0) :
    (((8 : BitVec 64) - (w &&& (7 : BitVec 64))) &&& (7 : BitVec 64)) = 0#64 := by
  apply BitVec.eq_of_toNat_eq
  have hand : (w &&& (7 : BitVec 64)).toNat = 0 := by
    rw [BitVec.toNat_and, show (7 : BitVec 64).toNat = 7 from rfl]
    have hm := Nat.and_two_pow_sub_one_eq_mod w.toNat 3
    simpa [h] using hm
  have hsub : ((8 : BitVec 64) - (w &&& (7 : BitVec 64))).toNat = 8 := by
    rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by rw [hand]; decide)), hand]; rfl
  rw [BitVec.toNat_and, hsub]; decide

/-- When `wlen < 128` and `workPtr` is `8`-aligned, `bv_solve_bytes` returns `0#64` immediately
with completely untouched memory `m`. -/
public theorem bv_solve_bytes_lt128_eq {M : Module}
    {progPtr workPtr fuel : BitVec 64} {progLen wlen : Nat} {m : Mem 64}
    (hal : workPtr.toNat % 8 = 0) (hwlt : wlen < 128) :
    detOutcome M Driver.bv_solve_bytes
      (progPtr, BitVec.ofNat 64 progLen, workPtr, BitVec.ofNat 64 wlen, fuel, ()) m =
      ((0#64, ()), m) := by
  have hw_bv : (BitVec.ofNat 64 wlen).toNat < 128 := by
    rw [BitVec.toNat_ofNat]; exact Nat.lt_of_le_of_lt (Nat.mod_le _ _) hwlt
  let args : Tup Val [i64, i64, i64, i64, i64] :=
    (progPtr, BitVec.ofNat 64 progLen, workPtr, BitVec.ofNat 64 wlen, fuel, ())
  let Q : Post [i64] := fun r m' => r = (0#64, ()) ∧ m' = m
  have hwp : Func.wp (runEnv M) Driver.bv_solve_bytes_body args m
      Q (fun _ _ _ _ => False) := by
    unfold Func.wp Driver.bv_solve_bytes_body
    c0_hstraight
    c0_hsplit
    · c0_hstraight; exact ⟨rfl, rfl⟩
    · clear hc; c0_hstraight
      c0_hsplit
      · c0_hstraight; exact ⟨rfl, rfl⟩
      · clear hc; c0_hstraight
        c0_hsplit
        · c0_hstraight; exact ⟨rfl, rfl⟩
        · clear hc; c0_hstraight
          refine wp_jnz_iff (((18446744073709551615 : BitVec 64) - workPtr).ult
              (BitVec.ofNat 64 wlen) = true)
            (by rfl)
            (fun _ => by c0_hstraight; exact ⟨rfl, rfl⟩) (fun _ => ?_)
          c0_hstraight
          rw [bv64_pad8_zero_of_mod8 hal]
          have hult : (BitVec.ofNat 64 wlen).ult (0#64 + (128 : BitVec 64)) = true := by
            simp only [BitVec.zero_add, BitVec.ult, decide_eq_true_eq]
            change (BitVec.ofNat 64 wlen).toNat < 128
            exact hw_bv
          refine wp_jnz_true (by dsimp only [Arg.val]; exact hult)
            (by c0_hstraight; exact ⟨rfl, rfl⟩)
  have hren := Func.renorm_spec Driver.bv_solve_bytes_wf hwp
  dsimp only [Func.wp, Func.renorm, denoteFunc] at hren
  have hterm : EnvTerminates M (runEnv M) :=
    fun _ _ _ _ _ _ _ ⟨b, f, res, hl, hr, hn, ho⟩ => ⟨b, hl, f, res, hr, hn, ho⟩
  obtain ⟨fuel_run, res, hrun, hne, hok⟩ :=
    wp_terminates_flat hterm Q (fun _ _ _ _ => False)
      (reifyFunc Driver.bv_solve_bytes_body) [] [] (pushTup args []) m .nil hren
  cases res with
  | outOfFuel => exact False.elim (hne rfl)
  | ub => exact False.elim hok
  | exit _ _ _ => exact False.elim hok
  | ok r m' =>
    have hrun' : interpFn M fuel_run Driver.bv_solve_bytes args m = .ok r m' := hrun
    dsimp only [Q] at hok
    rw [detOutcome_eq_of_interpFn hrun', hok.1, hok.2]; rfl

private theorem kbPlanLinked_kissat_sig_mem :
    ("kissat_solve_bytes", [i64, i64, i64, i64, i64], [i64]) ∈
      (kbPlanLinkedMod kissatUnsatPkg).fns.map Fn.sig := by
  have hk_ext : kissatModule.externs = [] := rfl
  have hk_ext2 : (kissatModule.inlinePlan fullPlan).externs = [] := rfl
  have hs := Module.inlinePlan_sigs kissatModule fullPlan
  simp only [Module.sigs, hk_ext, hk_ext2, List.map_nil, List.append_nil] at hs
  have hmem : fnSolveBytes.sig ∈ (kissatModule.inlinePlan fullPlan).fns.map Fn.sig := by
    rw [hs]; exact List.mem_map_of_mem fnSolveBytes_mem
  dsimp only [kbPlanLinkedMod, bitblastPlanLinkedModOfPkg]
  rw [List.map_append]
  exact List.mem_append_left _ hmem

private theorem kbPlanLinked_interpModule_kissat
    {args : Tup Val [i64, i64, i64, i64, i64]} {m m' : Mem 64} {f : Nat} {r : Tup Val [i64]}
    (hrun : interpFn kissatModule f fnSolveBytes args m = .ok r m') :
    ∃ fuelK : Nat,
      interpModule (kbPlanLinkedMod kissatUnsatPkg) fuelK "kissat_solve_bytes"
        [i64, i64, i64, i64, i64] [i64] args m = .ok r m' := by
  have hK_ok : ModuleOk (fullEnv.orRun kissatModule) (kissatModule.inlinePlan fullPlan) :=
    Module.inlinePlan_ok fullPlan (full_moduleOk.orRun kissatModule_opsDet)
  have hk_ext : kissatModule.externs = [] := rfl
  have hk_ext2 : (kissatModule.inlinePlan fullPlan).externs = [] := rfl
  have hs := Module.inlinePlan_sigs kissatModule fullPlan
  simp only [Module.sigs, hk_ext, hk_ext2, List.map_nil, List.append_nil] at hs
  have hmem_s : fnSolveBytes.sig ∈ (kissatModule.inlinePlan fullPlan).fns.map Fn.sig := by
    rw [hs]; exact List.mem_map_of_mem fnSolveBytes_mem
  obtain ⟨fnK, hfnK, hsigK⟩ := List.mem_map.mp hmem_s
  obtain ⟨hnmK, hasK, hrsK⟩ : fnK.name = "kissat_solve_bytes" ∧
      fnK.as = [i64, i64, i64, i64, i64] ∧ fnK.rs = [i64] := by
    have h1 := congrArg Prod.fst hsigK
    have h2 := congrArg (fun p : Sym × List Ty × List Ty => p.2.1) hsigK
    have h3 := congrArg (fun p : Sym × List Ty × List Ty => p.2.2) hsigK
    exact ⟨h1, h2, h3⟩
  cases fnK with
  | mk nmK asK rsK bodyK =>
    dsimp only at hnmK hasK hrsK
    subst hnmK; subst hasK; subst hrsK
    have hlk : lookupFn kissatModule "kissat_solve_bytes" [i64, i64, i64, i64, i64] [i64] =
        some fnSolveBytes.body :=
      (fun {M : Module} {fn : Fn} (hnd : M.namesNodup) (hfn : fn ∈ M.fns)
          {nm : Sym} {as rs : List Ty}
          (hnm : fn.name = nm) (has : fn.as = as) (hrs : fn.rs = rs) =>
        (by subst hnm; subst has; subst hrs; exact lookupFn_of_mem hnd hfn
          : lookupFn M nm as rs = some (has ▸ hrs ▸ fn.body)))
        full_moduleOk.nodup fnSolveBytes_mem rfl rfl rfl
    have hspec : (fullEnv.orRun kissatModule) "kissat_solve_bytes"
        [i64, i64, i64, i64, i64] [i64] args m
        (fun r' m'' => r' = r ∧ m'' = m') (fun _ _ _ _ => False) :=
      Or.inr ⟨fnSolveBytes.body, f, .ok r m', hlk,
        hrun, (fun h => by cases h), ⟨rfl, rfl⟩⟩
    have hwpK := hK_ok.ofModule.wp_mem hfnK
      ⟨List.mem_append_left _ (List.mem_map_of_mem hfnK), hspec⟩
    obtain ⟨fuelK, rK, mK', hrunK, hrK_eq, hmK_eq⟩ :=
      interpFn_terminates_of_wp hK_ok rfl hfnK hwpK
    subst hrK_eq; subst hmK_eq
    have hrunKB := interpFn_mono_mod kbPlanLinked_namesNodup kbPlanLinked_kissat_sub hrunK
    refine ⟨fuelK, ?_⟩
    dsimp only [interpModule]
    rw [lookupFn_of_mem kbPlanLinked_namesNodup (kbPlanLinked_kissat_sub _ hfnK)]
    exact hrunKB

private theorem kissat_solve_bytes_ne0_implies_init_ne0
    {inPtr workPtr fuel : BitVec 64} {cnfBytes wInit : List UInt8}
    (hbuf : DetBuffersOk inPtr workPtr cnfBytes.length wInit.length)
    (hdj : DisjointBytes inPtr cnfBytes.length workPtr wInit.length)
    (hw3456 : 3456 ≤ wInit.length)
    (hne0 : (detOutcome kissatModule fnSolveBytes
      (inPtr, BitVec.ofNat 64 cnfBytes.length, workPtr, BitVec.ofNat 64 wInit.length, fuel, ())
      ((cnfBytes.At inPtr).union (wInit.At workPtr))).1.1 ≠ 0#64) :
    fuel ≠ 0#64 ∧ (detOutcome kissatModule fnInitWorkspace
      (inPtr, inPtr + BitVec.ofNat 64 cnfBytes.length,
        workPtr, BitVec.ofNat 64 wInit.length, fuel, ())
      ((cnfBytes.At inPtr).union (wInit.At workPtr))).1.1 ≠ 0#64 := by
  have hfl_ne : fuel ≠ 0#64 := fun hfl0 => by
    subst hfl0; rw [kissat_solve_bytes_fuel0_eq] at hne0; exact hne0 rfl
  refine ⟨hfl_ne, fun hiw0 => ?_⟩
  have hm_sep := solveBytesSpec_mem rfl hbuf.in_fit hbuf.work_fit hdj
  have hw_toNat : (BitVec.ofNat 64 wInit.length).toNat = wInit.length := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by have := hbuf.work_fit; omega)]
  have hwp_iw : fullEnv "kissat_init_workspace" [i64, i64, i64, i64, i64] [i64]
      (inPtr, inPtr + BitVec.ofNat 64 cnfBytes.length,
        workPtr, BitVec.ofNat 64 wInit.length, fuel, ())
      ((cnfBytes.At inPtr).union (wInit.At workPtr)) (fun _ _ => True) (fun _ _ _ _ => False) :=
    fullEnv_has_kissat_init_workspace _ _ _ _
      ⟨cnfBytes, emp, rfl, hbuf.in_fit, hw_toNat.symm ▸ hbuf.work_fit,
        hw_toNat.symm ▸ hm_sep, fun _ _ _ => trivial, fun _ _ _ _ _ _ _ _ _ => trivial⟩
  obtain ⟨_, f_iw, hiw_run⟩ := detOutcome_spec full_moduleOk rfl fnInitWorkspace_mem hwp_iw
  have hiw_res : (detOutcome kissatModule fnInitWorkspace
      (inPtr, inPtr + BitVec.ofNat 64 cnfBytes.length,
        workPtr, BitVec.ofNat 64 wInit.length, fuel, ())
      ((cnfBytes.At inPtr).union (wInit.At workPtr))).1 = (0#64, ()) :=
    Prod.ext hiw0 rfl
  change interpFn kissatModule f_iw fnInitWorkspace _ _ = .ok _ _ at hiw_run
  rw [hiw_res] at hiw_run
  rw [solveBytes_iw0_eq (DetBuffersOk.toFit hbuf) hw3456 hfl_ne hiw_run] at hne0
  exact hne0 rfl

private theorem kissat_solve_bytes_sat_vals_ge_3456
    {inPtr workPtr fuel : BitVec 64} {cnfBytes wInit wOut : List UInt8}
    (hbuf : DetBuffersOk inPtr workPtr cnfBytes.length wInit.length)
    (hdj : DisjointBytes inPtr cnfBytes.length workPtr wInit.length)
    (hw3456 : 3456 ≤ wInit.length)
    (hr10 : (detOutcome kissatModule fnSolveBytes
      (inPtr, BitVec.ofNat 64 cnfBytes.length, workPtr, BitVec.ofNat 64 wInit.length, fuel, ())
      ((cnfBytes.At inPtr).union (wInit.At workPtr))).1.1 = 10#64)
    (hw_len : wOut.length = wInit.length)
    (hm_out : (bytes inPtr cnfBytes ⋆ bytes workPtr wOut)
      (detOutcome kissatModule fnSolveBytes
        (inPtr, BitVec.ofNat 64 cnfBytes.length, workPtr, BitVec.ofNat 64 wInit.length, fuel, ())
        ((cnfBytes.At inPtr).union (wInit.At workPtr))).2) :
    3456 ≤ (readU64LE wOut 2368 - workPtr).toNat := by
  let ρ := placementOfBuffers inPtr workPtr cnfBytes.length wInit.length
  have hV := placementOfBuffers_valid (DetBuffersOk.toFit hbuf) hdj hw3456
  have hInCnf : InRIn ρ inPtr cnfBytes.length :=
    ⟨Nat.le_refl _, by change inPtr.toNat + cnfBytes.length ≤ inPtr.toNat + cnfBytes.length; omega⟩
  have hm_sep := solveBytesSpec_mem rfl hbuf.in_fit hbuf.work_fit hdj
  have hwp : detEnv ρ "kissat_solve_bytes" [i64, i64, i64, i64, i64] [i64]
      (inPtr, BitVec.ofNat 64 cnfBytes.length, workPtr, BitVec.ofNat 64 wInit.length, fuel, ())
      ((cnfBytes.At inPtr).union (wInit.At workPtr))
      (fun rs m' => rs.1 = 10#64 → ∃ vp : BitVec 64,
        loadVal m' i64 (workPtr + 2368#64) = some vp ∧ (ρ.base 2).toNat ≤ vp.toNat)
      (fun _ _ _ _ => False) :=
    detEnv_has_solve_bytes ρ _ _ _ _
      ⟨cnfBytes, wInit.length, emp, hV, hInCnf, rfl,
        by change wInit.length = 3456 + (wInit.length - 3456); omega, rfl, rfl, rfl,
        hbuf.in_fit, hbuf.work_fit, hm_sep, fun _ _ _ h10 _ hr => (h10 hr).2⟩
  obtain ⟨hpost, _, _⟩ := detOutcome_spec (kissatDetModuleOk ρ) rfl fnSolveBytes_mem hwp
  obtain ⟨vp, hlv, hvp_ge⟩ := hpost hr10
  have hfit_w : wOut.length ≤ 2 ^ 64 := by have := hbuf.work_fit; omega
  obtain ⟨vp', hlv', hv_eq⟩ := readU64LE_eq_loadVal hfit_w
    (by rw [sep_comm]; exact hm_out) (by omega : 2368 + 8 ≤ wOut.length)
  rw [hlv] at hlv'
  have hvp_eq : vp = vp' := Option.some.inj hlv'
  subst hvp_eq
  rw [hv_eq]
  have hbase2 : (ρ.base 2).toNat = workPtr.toNat + 3456 := by
    change (workPtr + 3456#64).toNat = workPtr.toNat + 3456
    rw [BitVec.toNat_add, show (3456#64 : BitVec 64).toNat = 3456 from rfl,
      Nat.mod_eq_of_lt (by have := hbuf.work_fit; omega)]
  have hle_bv : workPtr ≤ vp := BitVec.le_def.mpr (by omega)
  rw [BitVec.toNat_sub_of_le hle_bv]
  omega

private theorem overlay_detBuffersOk
    {workPtr kcap : BitVec 64} {workLen dlen : Nat}
    (hw_ne : workPtr ≠ 0#64) (halign : 64 ∣ workPtr.toNat)
    (hw_fit2 : workPtr.toNat + 2 * workLen + relocSlack < 2 ^ 64)
    (hw56 : workLen < 2 ^ 56)
    (h3456 : 3456 ≤ kcap.toNat) (hsum : kcap.toNat + dlen = workLen) :
    DetBuffersOk (workPtr + kcap) workPtr dlen kcap.toNat ∧
    DisjointBytes (workPtr + kcap) dlen workPtr kcap.toNat := by
  have hreloc : relocSlack = 2 ^ 40 := rfl
  have hd_nat : (workPtr + kcap).toNat = workPtr.toNat + kcap.toNat := by
    rw [BitVec.toNat_add, Nat.mod_eq_of_lt (by omega)]
  have hd_ne : workPtr + kcap ≠ 0#64 := fun h => by
    have := congrArg BitVec.toNat h
    rw [hd_nat, BitVec.toNat_zero] at this
    omega
  refine ⟨DetBuffersOk.ofFields hd_ne hw_ne (Nat.mod_eq_zero_of_dvd halign)
      (by rw [hd_nat]; omega) (by omega) (by omega),
    Or.inr (Or.inr (Or.inr (by rw [hd_nat]; exact Nat.le_refl _)))⟩

/-- Strong `BvKissatOverlayHyp` discharge for `kbPlanLinkedMod kissatUnsatPkg`, also delivering
`3456 ≤ (readU64LE kworkOut₁ 2368 - workPtr₁).toNat` on `rK = 10#64`. -/
public theorem kbPlanLinked_kissatOverlay_strong
    {progPtr₁ progPtr₂ workPtr₁ workPtr₂ fuel : BitVec 64}
    {progBytes workInit : List UInt8} {R₁ R₂ : Mem 64 → Prop}
    (hw_ne₁ : workPtr₁ ≠ 0#64) (hw_ne₂ : workPtr₂ ≠ 0#64)
    (halign₁ : 64 ∣ workPtr₁.toNat) (halign₂ : 64 ∣ workPtr₂.toNat)
    (hw_fit₁ : workPtr₁.toNat + 2 * workInit.length + relocSlack < 2 ^ 64)
    (hw_fit₂ : workPtr₂.toNat + 2 * workInit.length + relocSlack < 2 ^ 64)
    (hw56 : workInit.length < 2 ^ 56) :
    ∀ (dstart₁ dstart₂ dlen kcap : BitVec 64) (dbs kwork₁ kwork₂ : List UInt8)
      (m₁_k m₂_k : Mem 64),
      dlen = BitVec.ofNat 64 dbs.length →
      dbs.length ≤ 4294967295 →
      128 ≤ kcap.toNat →
      kcap.toNat + dbs.length = workInit.length →
      dstart₁ = workPtr₁ + kcap →
      dstart₂ = workPtr₂ + kcap →
      kwork₁.length = kcap.toNat →
      kwork₂.length = kcap.toNat →
      (∀ off, 2304 ≤ off → off < kcap.toNat → kwork₁[off]? = kwork₂[off]?) →
      (bytes dstart₁ dbs ⋆ bytes workPtr₁ kwork₁ ⋆ (bytes progPtr₁ progBytes ⋆ R₁)) m₁_k →
      (bytes dstart₂ dbs ⋆ bytes workPtr₂ kwork₂ ⋆ (bytes progPtr₂ progBytes ⋆ R₂)) m₂_k →
      ∃ (fuelK₁ fuelK₂ : Nat) (rK : BitVec 64)
        (kworkOut₁ kworkOut₂ : List UInt8) (m₁_fin m₂_fin : Mem 64),
        ("kissat_solve_bytes", [i64, i64, i64, i64, i64], [i64]) ∈
          (kbPlanLinkedMod kissatUnsatPkg).fns.map Fn.sig ∧
        interpModule (kbPlanLinkedMod kissatUnsatPkg) fuelK₁ "kissat_solve_bytes"
          [i64, i64, i64, i64, i64] [i64]
          ⟨dstart₁, dlen, workPtr₁, kcap, fuel, ()⟩ m₁_k = .ok (rK, ()) m₁_fin ∧
        interpModule (kbPlanLinkedMod kissatUnsatPkg) fuelK₂ "kissat_solve_bytes"
          [i64, i64, i64, i64, i64] [i64]
          ⟨dstart₂, dlen, workPtr₂, kcap, fuel, ()⟩ m₂_k = .ok (rK, ()) m₂_fin ∧
        kworkOut₁.length = kcap.toNat ∧
        kworkOut₂.length = kcap.toNat ∧
        (bytes dstart₁ dbs ⋆ bytes workPtr₁ kworkOut₁ ⋆
          (bytes progPtr₁ progBytes ⋆ R₁)) m₁_fin ∧
        (bytes dstart₂ dbs ⋆ bytes workPtr₂ kworkOut₂ ⋆
          (bytes progPtr₂ progBytes ⋆ R₂)) m₂_fin ∧
        (kcap.toNat < 3456 → rK = 0#64 ∧ kworkOut₁ = kwork₁ ∧ kworkOut₂ = kwork₂) ∧
        (rK = 10#64 →
          (∀ off < 2304, kworkOut₁[off]? = kworkOut₂[off]?) ∧
          (∀ off, 2304 ≤ off → off < 2312 → kworkOut₁[off]? = kworkOut₂[off]?) ∧
          (∀ off, 3456 ≤ off → off < kcap.toNat → kworkOut₁[off]? = kworkOut₂[off]?) ∧
          kworkOut₁.length ≥ 2376 ∧
          loadWord64LE kworkOut₁ 2368 - workPtr₁ = loadWord64LE kworkOut₂ 2368 - workPtr₂ ∧
          3456 ≤ (readU64LE kworkOut₁ 2368 - workPtr₁).toNat) := by
  intro dstart₁ dstart₂ dlen kcap dbs kwork₁ kwork₂ m₁_k m₂_k
    hdlen _ h128 hsum hd1 hd2 hkw1_len hkw2_len htail hm₁ hm₂
  subst hdlen; subst hd1; subst hd2
  have hkcap_bv : BitVec.ofNat 64 kcap.toNat = kcap :=
    BitVec.eq_of_toNat_eq (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt kcap.isLt])
  have hreloc : relocSlack = 2 ^ 40 := rfl
  have hd1_nat : (workPtr₁ + kcap).toNat = workPtr₁.toNat + kcap.toNat := by
    rw [BitVec.toNat_add, Nat.mod_eq_of_lt (by omega)]
  have hd2_nat : (workPtr₂ + kcap).toNat = workPtr₂.toNat + kcap.toNat := by
    rw [BitVec.toNat_add, Nat.mod_eq_of_lt (by omega)]
  have hsplit_sub : ∀ {w : BitVec 64} {kw : List UInt8} {Rm : Mem 64 → Prop} {mk : Mem 64},
      (bytes (w + kcap) dbs ⋆ bytes w kw ⋆ Rm) mk →
      (Eq ((dbs.At (w + kcap)).union (kw.At w)) ⋆ Rm) mk := by
    intro w kw Rm mk hmk
    have hre : ((bytes (w + kcap) dbs ⋆ bytes w kw) ⋆ Rm) mk := sep_cast hmk (by ac_rfl)
    refine sep_mono (fun x hx => ?_) hre
    obtain ⟨a, b, rfl, _, ha, hb⟩ := sep_iff.mp hx
    rw [← ha, ← hb]
  have hF₁ := hsplit_sub hm₁
  have hF₂ := hsplit_sub hm₂
  by_cases h3456 : 3456 ≤ kcap.toNat
  · obtain ⟨hbuf₁, hdj₁⟩ := overlay_detBuffersOk hw_ne₁ halign₁ hw_fit₁ hw56 h3456 hsum
    obtain ⟨hbuf₂, hdj₂⟩ := overlay_detBuffersOk hw_ne₂ halign₂ hw_fit₂ hw56 h3456 hsum
    have hbuf₁' : DetBuffersOk (workPtr₁ + kcap) workPtr₁ dbs.length kwork₁.length :=
      hkw1_len.symm ▸ hbuf₁
    have hdj₁' : DisjointBytes (workPtr₁ + kcap) dbs.length workPtr₁ kwork₁.length :=
      hkw1_len.symm ▸ hdj₁
    have hbuf₂' : DetBuffersOk (workPtr₂ + kcap) workPtr₂ dbs.length kwork₂.length :=
      hkw2_len.symm ▸ hbuf₂
    have hdj₂' : DisjointBytes (workPtr₂ + kcap) dbs.length workPtr₂ kwork₂.length :=
      hkw2_len.symm ▸ hdj₂
    have hkw_len_eq : kwork₁.length = kwork₂.length := hkw1_len.trans hkw2_len.symm
    let m_sub₁ := (dbs.At (workPtr₁ + kcap)).union (kwork₁.At workPtr₁)
    let m_sub₂ := (dbs.At (workPtr₂ + kcap)).union (kwork₂.At workPtr₂)
    let res₁ := detOutcome kissatModule fnSolveBytes
      (workPtr₁ + kcap, BitVec.ofNat 64 dbs.length, workPtr₁, kcap, fuel, ()) m_sub₁
    let res₂ := detOutcome kissatModule fnSolveBytes
      (workPtr₂ + kcap, BitVec.ofNat 64 dbs.length, workPtr₂, kcap, fuel, ()) m_sub₂
    obtain ⟨hres_eq_raw, hok_raw⟩ :=
      kissat_solve_bytes_reloc_indep_of_ext0 (fuel := fuel)
        hbuf₁' hdj₁' hbuf₂' hdj₂' (by omega) hkw_len_eq (by simpa [hkw1_len] using htail)
    have hres_eq : res₁.1 = res₂.1 := by
      simpa [res₁, res₂, m_sub₁, m_sub₂, hkw1_len, hkw2_len, hkcap_bv] using hres_eq_raw
    have hsub_term : ∀ {w : BitVec 64} {kw : List UInt8}
        (hb : DetBuffersOk (w + kcap) w dbs.length kw.length)
        (hd : DisjointBytes (w + kcap) dbs.length w kw.length)
        (hl : kw.length = kcap.toNat),
        let ms := (dbs.At (w + kcap)).union (kw.At w)
        let r := detOutcome kissatModule fnSolveBytes
          (w + kcap, BitVec.ofNat 64 dbs.length, w, kcap, fuel, ()) ms
        ∃ f wO, wO.length = kcap.toNat ∧
          (bytes (w + kcap) dbs ⋆ bytes w wO) r.2 ∧
          interpFn kissatModule f fnSolveBytes
            (w + kcap, BitVec.ofNat 64 dbs.length, w, kcap, fuel, ()) ms = .ok r.1 r.2 := by
      intro w kw hb hd hl ms r
      have hm_s := solveBytesSpec_mem hl hb.in_fit (hl ▸ hb.work_fit) (hl ▸ hd)
      have hwp : fullEnv "kissat_solve_bytes" [i64, i64, i64, i64, i64] [i64]
          (w + kcap, BitVec.ofNat 64 dbs.length, w, kcap, fuel, ()) ms
          (fun _ m' => Solver.solveBytesMem (w + kcap) w dbs kcap.toNat m')
          (fun _ _ _ _ => False) :=
        fullEnv_solve_bytes_of ⟨(dbs, kcap.toNat), emp,
          ⟨rfl, hkcap_bv.symm, hb.in_fit, hl ▸ hb.work_fit⟩,
          hm_s, fun _ _ m' _ hm' => by rw [sep_emp] at hm'; exact hm'⟩
      obtain ⟨hpost, f, hrun⟩ := detOutcome_spec full_moduleOk rfl fnSolveBytes_mem hwp
      have hrev : (region w kcap.toNat ⋆ bytes (w + kcap) dbs) r.2 := by
        change (bytes (w + kcap) dbs ⋆ region w kcap.toNat) r.2 at hpost
        rw [sep_comm]; exact hpost
      obtain ⟨wO, hwO_len, hm_wO⟩ := region_sep_elim hrev
      exact ⟨f, wO, hwO_len, by rw [sep_comm]; exact hm_wO, hrun⟩
    obtain ⟨f₁, wO₁, hwO1_len, hm_wO1, hrun₁⟩ := hsub_term hbuf₁' hdj₁' hkw1_len
    obtain ⟨f₂, wO₂, hwO2_len, hm_wO2, hrun₂⟩ := hsub_term hbuf₂' hdj₂' hkw2_len
    obtain ⟨m₁_fin, hrun₁_f, hF₁_fin⟩ := interpFn_frame_sep hF₁ hrun₁
    obtain ⟨m₂_fin, hrun₂_f, hF₂_fin⟩ := interpFn_frame_sep hF₂ hrun₂
    obtain ⟨fuelK₁, hmodK₁⟩ := kbPlanLinked_interpModule_kissat hrun₁_f
    obtain ⟨fuelK₂, hmodK₂⟩ := kbPlanLinked_interpModule_kissat hrun₂_f
    have hr1_eq_r2 : res₂.1 = (res₁.1.1, ()) := hres_eq.symm
    have hmodK₂' : interpModule (kbPlanLinkedMod kissatUnsatPkg) fuelK₂ "kissat_solve_bytes"
        [i64, i64, i64, i64, i64] [i64]
        ⟨workPtr₂ + kcap, BitVec.ofNat 64 dbs.length, workPtr₂, kcap, fuel, ()⟩ m₂_k =
        .ok (res₁.1.1, ()) m₂_fin := by
      rwa [hr1_eq_r2] at hmodK₂
    have hfin_sep : ∀ {w : BitVec 64} {wO : List UInt8} {Rm : Mem 64 → Prop} {ms mf : Mem 64},
        (bytes (w + kcap) dbs ⋆ bytes w wO) ms → (Eq ms ⋆ Rm) mf →
        (bytes (w + kcap) dbs ⋆ bytes w wO ⋆ Rm) mf := by
      intro w wO Rm ms mf h1 h2
      have h3 : ((bytes (w + kcap) dbs ⋆ bytes w wO) ⋆ Rm) mf :=
        sep_mono (fun _ hx => by rw [← hx]; exact h1) h2
      exact sep_cast h3 (by ac_rfl)
    refine ⟨fuelK₁, fuelK₂, res₁.1.1, wO₁, wO₂, m₁_fin, m₂_fin,
      kbPlanLinked_kissat_sig_mem, hmodK₁, hmodK₂', hwO1_len, hwO2_len,
      hfin_sep hm_wO1 hF₁_fin, hfin_sep hm_wO2 hF₂_fin,
      fun hlt => absurd h3456 (by omega), fun hr10 => ?_⟩
    have hne0_raw : (detOutcome kissatModule fnSolveBytes
        (workPtr₁ + kcap, BitVec.ofNat 64 dbs.length, workPtr₁,
          BitVec.ofNat 64 kwork₁.length, fuel, ()) m_sub₁).1.1 ≠ 0#64 := by
      rw [hkw1_len, hkcap_bv]; change res₁.1.1 ≠ 0#64; rw [hr10]; decide
    have hne_both := kissat_solve_bytes_ne0_implies_init_ne0 hbuf₁' hdj₁' (by omega) hne0_raw
    obtain ⟨hm_rel, wR₁, wR₂, hwR1_len, hwR2_len, hmR₁, hmR₂, h2304, hscal, _⟩ := hok_raw hne_both
    have hw_uniq : ∀ {w : BitVec 64} {wA wB : List UInt8} {ms : Mem 64},
        wA.length = kcap.toNat → wB.length = kcap.toNat →
        w.toNat + kcap.toNat < 2 ^ 64 →
        (bytes (w + kcap) dbs ⋆ bytes w wA) ms →
        (bytes (w + kcap) dbs ⋆ bytes w wB) ms → wA = wB := by
      intro w wA wB ms hA hB hfit h1 h2
      have hlA := loadBytes_sep_At (by omega : wA.length ≤ 2 ^ 64) (by rw [sep_comm]; exact h1)
      have hlB := loadBytes_sep_At (by omega : wB.length ≤ 2 ^ 64) (by rw [sep_comm]; exact h2)
      rw [hA] at hlA; rw [hB] at hlB; rw [hlA] at hlB
      exact Option.some.inj hlB
    have hR1_eq : wO₁ = wR₁ := hw_uniq hwO1_len (hwR1_len.trans hkw1_len) (by omega) hm_wO1
      (by simpa [res₁, m_sub₁, hkw1_len, hkcap_bv] using hmR₁)
    have hR2_eq : wO₂ = wR₂ := hw_uniq hwO2_len (hwR2_len.trans hkw2_len) (by omega) hm_wO2
      (by simpa [res₂, m_sub₂, hkw2_len, hkcap_bv] using hmR₂)
    subst hR1_eq; subst hR2_eq
    have h0_2304 : ∀ off < 2304, wO₁[off]? = wO₂[off]? := by
      intro off hoff
      have h := congrArg (fun l => l[off]?) h2304
      simpa only [List.getElem?_take, hoff, ↓reduceIte] using h
    have h2304_2312 : ∀ off, 2304 ≤ off → off < 2312 → wO₁[off]? = wO₂[off]? := by
      intro off hlo hhi
      have hsc_off : isKissatScalarOff off = true := by
        unfold isKissatScalarOff
        have h1 : 2304 ≤ off ∧ off < 3456 := by omega
        have hdiv : (off - 2304) / 8 = 0 := by omega
        simp only [h1.1, h1.2, Bool.and_self, hdiv]; decide
      exact hscal.2 off (by omega) hsc_off
    have h3456_kcap : ∀ off, 3456 ≤ off → off < kcap.toNat → wO₁[off]? = wO₂[off]? := by
      intro off hlo hhi
      have hsc_off : isKissatScalarOff off = true := by
        unfold isKissatScalarOff
        have hnot : ¬ (2304 ≤ off ∧ off < 3456) := by omega
        simp [hnot]
      exact hscal.2 off (by omega) hsc_off
    have hm_rel' : MemRel kissatRelocCfg
        (placementOfBuffers (workPtr₁ + kcap) workPtr₁ dbs.length kcap.toNat)
        (placementOfBuffers (workPtr₂ + kcap) workPtr₂ dbs.length kcap.toNat)
        res₁.2 res₂.2 := by
      simpa [res₁, res₂, m_sub₁, m_sub₂, hkw1_len, hkw2_len, hkcap_bv] using hm_rel
    obtain ⟨vp1, hlv1, hv1_eq⟩ := readU64LE_eq_loadVal (by omega : wO₁.length ≤ 2 ^ 64)
      (by rw [sep_comm]; exact hm_wO1) (by omega : 2368 + 8 ≤ wO₁.length)
    obtain ⟨vp2, hlv2, hv2_eq⟩ := readU64LE_eq_loadVal (by omega : wO₂.length ≤ 2 ^ 64)
      (by rw [sep_comm]; exact hm_wO2) (by omega : 2368 + 8 ≤ wO₂.length)
    have hq296 : fullM6HdrDesc.slotKind 296 ≠ .scal := by decide
    have hvrel := hm_rel'.ptrSlots 1 (by decide) fullM6HdrDesc rfl 296 hq296 vp1 vp2 hlv1 hlv2
    have hsk296 : fullM6HdrDesc.slotKind 296 = .ptr 2 false := by decide
    rw [hsk296] at hvrel
    have hvp_shift : vp1 - workPtr₁ = vp2 - workPtr₂ := by
      rcases hvrel with ⟨_, hv2⟩
      dsimp only [Placement.delta, placementOfBuffers] at hv2
      rw [hv2]; bv_omega
    have hvals_lw : loadWord64LE wO₁ 2368 - workPtr₁ = loadWord64LE wO₂ 2368 - workPtr₂ := by
      rw [loadWord64LE_eq_readU64LE (by omega), loadWord64LE_eq_readU64LE (by omega),
        hv1_eq, hv2_eq, hvp_shift]
    have hvals_ge : 3456 ≤ (readU64LE wO₁ 2368 - workPtr₁).toNat :=
      kissat_solve_bytes_sat_vals_ge_3456 hbuf₁' hdj₁' (by omega)
        (by simpa [res₁, m_sub₁, hkw1_len, hkcap_bv] using hr10)
        (hwO1_len.trans hkw1_len.symm)
        (by simpa [res₁, m_sub₁, hkw1_len, hkcap_bv] using hm_wO1)
    exact ⟨h0_2304, h2304_2312, h3456_kcap, by omega, hvals_lw, hvals_ge⟩
  · have hklt : kcap.toNat < 3456 := by omega
    have hal1 : workPtr₁.toNat % 8 = 0 := by
      have h64 := Nat.mod_eq_zero_of_dvd halign₁; omega
    have hal2 : workPtr₂.toNat % 8 = 0 := by
      have h64 := Nat.mod_eq_zero_of_dvd halign₂; omega
    have hlt_run : ∀ {w : BitVec 64} {kw : List UInt8} {Rm : Mem 64 → Prop} {mk : Mem 64},
        w.toNat % 8 = 0 → w.toNat + 2 * workInit.length + relocSlack < 2 ^ 64 →
        kw.length = kcap.toNat →
        (bytes (w + kcap) dbs ⋆ bytes w kw ⋆ Rm) mk →
        ∃ fuelK, interpModule (kbPlanLinkedMod kissatUnsatPkg) fuelK "kissat_solve_bytes"
          [i64, i64, i64, i64, i64] [i64]
          ⟨w + kcap, BitVec.ofNat 64 dbs.length, w, kcap, fuel, ()⟩ mk = .ok (0#64, ()) mk := by
      intro w kw Rm mk hal hwfit hkwl hmk
      have hd_nat : (w + kcap).toNat = w.toNat + kcap.toNat := by
        rw [BitVec.toNat_add, Nat.mod_eq_of_lt (by omega)]
      have hm_reg : (Solver.solveBytesMem (w + kcap) w dbs kcap.toNat ⋆ Rm) mk := by
        have h1 : ((bytes (w + kcap) dbs ⋆ bytes w kw) ⋆ Rm) mk := sep_cast hmk (by ac_rfl)
        exact sep_mono (fun _ hx => sep_mono_r (fun _ hb => ⟨kw, hkwl, hb.symm⟩) hx) h1
      have hwp_k : fullEnv "kissat_solve_bytes" [i64, i64, i64, i64, i64] [i64]
          (w + kcap, BitVec.ofNat 64 dbs.length, w, kcap, fuel, ()) mk
          (fun _ _ => True) (fun _ _ _ _ => False) :=
        fullEnv_solve_bytes_of ⟨(dbs, kcap.toNat), Rm,
          ⟨rfl, hkcap_bv.symm, by rw [hd_nat]; omega, by omega⟩,
          hm_reg, fun _ _ _ _ _ => trivial⟩
      obtain ⟨_, f, hrun⟩ := detOutcome_spec full_moduleOk rfl fnSolveBytes_mem hwp_k
      have hdet := kissat_solve_bytes_lt3456_eq (cnfPtr := w + kcap) (workPtr := w)
        (fuel := fuel) (cnfLen := dbs.length) (wlen := kcap.toNat) (m := mk) hal hklt
      rw [hkcap_bv] at hdet
      rw [hdet] at hrun
      exact kbPlanLinked_interpModule_kissat hrun
    obtain ⟨fuelK₁, hmodK₁⟩ := hlt_run hal1 hw_fit₁ hkw1_len hm₁
    obtain ⟨fuelK₂, hmodK₂⟩ := hlt_run hal2 hw_fit₂ hkw2_len hm₂
    exact ⟨fuelK₁, fuelK₂, 0#64, kwork₁, kwork₂, m₁_k, m₂_k, kbPlanLinked_kissat_sig_mem,
      hmodK₁, hmodK₂, hkw1_len, hkw2_len, hm₁, hm₂, fun _ => ⟨rfl, rfl, rfl⟩,
      fun h => by cases h⟩

/-- Concrete `BvKissatOverlayHyp` discharge for `kbPlanLinkedMod kissatUnsatPkg` (`485` fns). -/
public theorem kbPlanLinked_kissatOverlay
    {progPtr₁ progPtr₂ workPtr₁ workPtr₂ fuel : BitVec 64}
    {progBytes workInit : List UInt8} {R₁ R₂ : Mem 64 → Prop}
    (hw_ne₁ : workPtr₁ ≠ 0#64) (hw_ne₂ : workPtr₂ ≠ 0#64)
    (halign₁ : 64 ∣ workPtr₁.toNat) (halign₂ : 64 ∣ workPtr₂.toNat)
    (hw_fit₁ : workPtr₁.toNat + 2 * workInit.length + relocSlack < 2 ^ 64)
    (hw_fit₂ : workPtr₂.toNat + 2 * workInit.length + relocSlack < 2 ^ 64)
    (hw56 : workInit.length < 2 ^ 56) :
    BvKissatOverlayHyp (kbPlanLinkedMod kissatUnsatPkg)
      progPtr₁ progPtr₂ workPtr₁ workPtr₂ progBytes workInit fuel R₁ R₂ := by
  intro dstart₁ dstart₂ dlen kcap dbs kwork₁ kwork₂ m₁_k m₂_k
    h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11
  obtain ⟨f1, f2, rK, kwO1, kwO2, m1f, m2f, hsig, hr1, hr2, hl1, hl2, hm1f, hm2f, hlt, h10k⟩ :=
    kbPlanLinked_kissatOverlay_strong hw_ne₁ hw_ne₂ halign₁ halign₂ hw_fit₁ hw_fit₂ hw56
      dstart₁ dstart₂ dlen kcap dbs kwork₁ kwork₂ m₁_k m₂_k h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11
  exact ⟨f1, f2, rK, kwO1, kwO2, m1f, m2f, hsig, hr1, hr2, hl1, hl2, hm1f, hm2f, hlt, fun hr =>
    let ⟨a, b, c, d, e, f⟩ := h10k hr
    ⟨a, b, c, d, by rw [loadWord64LE_eq_readU64LE d]; exact f, e⟩⟩

end LeanQbe.T.Examples.FastInterp
