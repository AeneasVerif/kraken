/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.FastInterp.KitLemmas
public import LeanQbe.T.FastInterp.DetBridgeLemmas
public import LeanQbe.T.Det.TargetLift
public import LeanQbe.T.Examples.Kissat.KissatAbiCommon
import LeanQbe.T.FastInterp.LayoutLemmas
import LeanQbe.T.FlatLemmas
import LeanQbe.T.Logic.MemLemmas

/-!
# Parametric Theorem B Wrapper-Determinism & Native-Agreement Kit (`FastInterp.KitDetLemmas`)

Proofs only (`0` definitions, `<= std3` axioms, `0` `Amd64`/`Arm64` imports, `0` solver-specific
hardcoded offsets) factoring out the shared Theorem B boilerplate across `*FiDet.lean`:
1. `wrap5Fuel_orRun_moduleOk`: links any 5-argument fuel-reading base-0 wrapper `entry` onto `M`
   under any `orRun` environment `Γ_inner`.
2. `wrap5Fuel_inner_orRun_framed`: frames any inner 5-argument `detOutcome` termination across the
   outer `FiHdr` + `bs2` + alignment-gap heap frame via `fiInnerPlacement_twoBuf_frame_split`.
3. `wrap5Fuel_detOutcome_eq_inner`: proves IR-level `detOutcome` agreement + outer-frame
   preservation between `linkEntry M entry ext` at base-0 and the inner callee at `(16, w)`.
4. `wrap5Fuel_runFastInterpWith_inner_bytes`: lifts any `V : Verified6` wrapper bundle across
   `runFastInterpWith_wp_unique` + `MemRefines`, extracting `(rc, mem', wOut)` with exact `extract`
   and `extractOut = zeros pad ++ wOut` equations.
5. `det_zero_work_eventually_of_fnSpec` & `wrap5Fuel_native_eventually_of_fnSpec`: arch-free
   `Target` / `ArchKissatAbi` lifting from `FnSpec` + `detOutcome` to `Eventually (mach.step hh)`
   with extracted post-workspace bytes `wOut`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.FastInterp

open Std Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.FastInterp
open LeanQbe.T.Examples.Kissat.KissatCertCommon

/-! ## 1. Parametric `orRun` Wrapper Linking & Framing (`wrap5Fuel_*`) -/

/-- Link any 5-argument fuel-reading base-0 wrapper `entry` onto `M` under `Γ_inner`, producing
`ModuleOk Γ_det (linkEntry M entry ext)` and canonical base-0 pass-through `Func.wp`. -/
public theorem wrap5Fuel_orRun_moduleOk {M : Module} {Γ_inner : Env}
    {entryNm callee : Sym}
    {f : Func [i64, i64, i64, i64, i64, i64] [i64]}
    (hM : ModuleOk Γ_inner M) (hEx : M.exits = [])
    (hFresh : entryNm ∉ M.names)
    (hSig : (fiWrap5FuelExtern callee).sig ∈ M.sigs)
    (hCalls : (⟨entryNm, [i64, i64, i64, i64, i64, i64], [i64], f⟩ : Fn).callsOk
      [(fiWrap5FuelExtern callee).sig] [])
    (hren : f = Func.renorm f := by funext _ _ ⟨_, _, _, _, _, _, ⟨⟩⟩; rfl)
    (hreify : reifyFunc f = reifyFunc (fiWrap5FuelBody callee) := by rfl) :
    let entry : Fn := ⟨entryNm, [i64, i64, i64, i64, i64, i64], [i64], f⟩
    let ext := fiWrap5FuelExtern callee
    ∃ Γ_det : Env,
      ModuleOk Γ_det (linkEntry M entry ext) ∧
      ∀ (bs1 bs2 : List UInt8) (n : Nat) (Q : Post [i64]),
        16 ≤ bs1.length →
        fiInnerWorkPad bs1.length bs2.length ≤ n →
        bs1.length + bs2.length + n < 2 ^ 64 →
        Γ_inner callee [i64, i64, i64, i64, i64] [i64]
          (fiInnerInPtr, BitVec.ofNat 64 (bs1.length - 16),
            fiInnerWorkPtr bs1.length bs2.length,
            BitVec.ofNat 64 (fiInnerWorkCap bs1.length bs2.length n),
            readU64LE bs1 0, ())
          ((bs1 ++ bs2 ++ List.replicate n 0).At 0#64) Q (fun _ _ _ _ => False) →
        Func.wp (Env.ofModule (linkEntry M entry ext) Γ_det) f
          (canonArgs bs1.length bs2.length n)
          ((bs1 ++ bs2 ++ List.replicate n 0).At 0#64) Q (fun _ _ _ _ => False) := by
  intro entry ext
  have hf : f.Wf := hren ▸ Func.renorm_wf f
  let entrySpec : Spec [i64, i64, i64, i64, i64, i64] [i64] :=
    fun (p1, len1, _p2, _len2, po, n, ()) m Q X =>
      ∃ (bs1 : List UInt8) (R : Mem 64 → Prop),
        p1 = 0#64 ∧
        len1 = BitVec.ofNat 64 bs1.length ∧
        bs1.length < 2 ^ 64 ∧
        po.toNat + n.toNat < 2 ^ 64 ∧
        (bytes 0#64 bs1 ⋆ region po n.toNat ⋆ R) m ∧
        ((bs1.length < 16 ∨ n.toNat < fiAlign64PadNat po.toNat) → Q (0#64, ()) m) ∧
        (16 ≤ bs1.length → fiAlign64PadNat po.toNat ≤ n.toNat →
          Γ_inner callee [i64, i64, i64, i64, i64] [i64]
            (fiInnerInPtr, BitVec.ofNat 64 (bs1.length - 16), fiAlign64Bv po,
              BitVec.ofNat 64 (n.toNat - fiAlign64PadNat po.toNat),
              readU64LE bs1 0, ()) m Q X)
  let Γ_det := linkEntryEnv M Γ_inner entry ext entrySpec
  have hOk : ModuleOk Γ_det (linkEntry M entry ext) := by
    refine moduleOk_linkEntry hM hEx hFresh hSig hf hCalls ?_
    rintro ⟨p1, len1, p2, len2, po, n, ⟨⟩⟩ m Q X
      ⟨bs1, R, rfl, rfl, hbs_lt, hpo_fit, hm, hEarly, hInner⟩
    refine wp_of_reifyFunc_eq hren (fiWrap5FuelBody_wf callee) hreify ?_
    exact fiWrap5FuelBody_wp_pass _ bs1 p2 len2 po n R m Q X hbs_lt hpo_fit hm hEarly
      fun h16 hpad =>
        fiEntryWrapEnv_has_ext entry ext entrySpec _ _ m Q X (hInner h16 hpad)
  refine ⟨Γ_det, hOk, fun bs1 bs2 n Q h16 hpad hfit hInner => ?_⟩
  have hMem : entry ∈ (linkEntry M entry ext).fns := entry_mem_linkEntry M entry ext
  have hpo_eq : po bs1.length bs2.length = fiPtrOut bs1.length bs2.length := rfl
  have hpo : (po bs1.length bs2.length).toNat = bs1.length + bs2.length := by
    unfold po; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hn : (BitVec.ofNat 64 n).toNat = n := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hpo_n : (po bs1.length bs2.length).toNat + (BitVec.ofNat 64 n).toNat < 2 ^ 64 := by
    rw [hpo, hn]; exact hfit
  have hm_reg := fiInitMem_to_regions (bs1 := bs1) (bs2 := bs2) (n := n) (by omega)
  have hsp : entrySpec (canonArgs bs1.length bs2.length n)
      ((bs1 ++ bs2 ++ List.replicate n 0).At 0#64) Q (fun _ _ _ _ => False) := by
    refine ⟨bs1, bytes (fiPtr2 bs1.length) bs2, rfl, rfl, by omega, hpo_n, ?_, ?_, ?_⟩
    · rw [hn, hpo_eq]; exact sep_cast hm_reg (by ac_rfl)
    · intro hbad; rw [hpo, hn] at hbad; unfold fiInnerWorkPad at hpad; omega
    · intro _ _; rw [hpo, hn, hpo_eq]; exact hInner
  exact hOk.ofModule.wp_mem hMem
    ⟨List.mem_append_left _ (List.mem_map_of_mem hMem), linkEntryEnv_entry hsp⟩

private theorem lookupFn_of_mem_cast {M : Module} {fn : Fn}
    (hnd : M.namesNodup) (hfn : fn ∈ M.fns)
    {nm : Sym} {as rs : List Ty}
    (hnm : fn.name = nm) (has : fn.as = as) (hrs : fn.rs = rs) :
    lookupFn M nm as rs = some (has ▸ hrs ▸ fn.body) := by
  subst hnm; subst has; subst hrs
  exact lookupFn_of_mem hnd hfn

/-- Frame any inner 5-argument solver `detOutcome` termination across the outer `FiHdr` + `bs2` +
alignment-gap frame at canonical base-0 into `(Γ_in.orRun M_in)`. -/
public theorem wrap5Fuel_inner_orRun_framed {M_in : Module} [ModuleNoStackAlloc M_in]
    {Γ_in : Env}
    {callee : Sym} {fnIn : Fn}
    (hMin : ModuleOk Γ_in M_in) (hextIn : M_in.externs = [])
    (hfnIn : fnIn ∈ M_in.fns)
    (hnmIn : fnIn.name = callee)
    (hasIn : fnIn.as = [i64, i64, i64, i64, i64])
    (hrsIn : fnIn.rs = [i64])
    {bs1 bs2 : List UInt8} {n : Nat}
    (h16 : 16 ≤ bs1.length) (hpad : fiInnerWorkPad bs1.length bs2.length ≤ n)
    (h56 : bs1.length + bs2.length + n < 2 ^ 56)
    (hQ_sub : Γ_in callee [i64, i64, i64, i64, i64] [i64]
      (fiInnerInPtr, BitVec.ofNat 64 (FiHdr.payload bs1).length,
        fiInnerWorkPtr bs1.length bs2.length,
        BitVec.ofNat 64 (fiInnerWorkCap bs1.length bs2.length n),
        readU64LE bs1 0, ())
      (((FiHdr.payload bs1).At fiInnerInPtr).union
        ((List.replicate (fiInnerWorkCap bs1.length bs2.length n) 0).At
          (fiInnerWorkPtr bs1.length bs2.length)))
      (fun _ _ => True) (fun _ _ _ _ => False)) :
    let payload := FiHdr.payload bs1
    let pad := fiInnerWorkPad bs1.length bs2.length
    let w := fiInnerWorkPtr bs1.length bs2.length
    let cap := fiInnerWorkCap bs1.length bs2.length n
    let fuel := readU64LE bs1 0
    let m_sub := (payload.At fiInnerInPtr).union ((List.replicate cap 0).At w)
    let inner := detOutcome M_in fnIn
      (hasIn ▸ (fiInnerInPtr, BitVec.ofNat 64 payload.length, w, BitVec.ofNat 64 cap, fuel, ()))
      m_sub
    let F_outer : Mem 64 → Prop :=
      bytes 0#64 (bs1.take 16) ⋆ bytes (fiPtr2 bs1.length) bs2 ⋆
        bytes (fiPtrOut bs1.length bs2.length) (List.replicate pad 0)
    ∃ m_full' : Mem 64,
      (Eq inner.2 ⋆ F_outer) m_full' ∧
      (Γ_in.orRun M_in) callee [i64, i64, i64, i64, i64] [i64]
        (fiInnerInPtr, BitVec.ofNat 64 (bs1.length - 16), w, BitVec.ofNat 64 cap, fuel, ())
        ((bs1 ++ bs2 ++ List.replicate n 0).At 0#64)
        (fun r m' => r = hrsIn ▸ inner.1 ∧ m' = m_full') (fun _ _ _ _ => False) := by
  rcases fnIn with ⟨fnNm, fnAs, fnRs, fnBody⟩
  dsimp only at hnmIn hasIn hrsIn
  subst hnmIn; subst hasIn; subst hrsIn
  intro payload pad w cap fuel m_sub inner F_outer
  have hpay_len : payload.length = bs1.length - 16 := by simp [payload, FiHdr.payload, fiHdrSize]
  obtain ⟨_, fuel_i, hrun_sub⟩ := detOutcome_spec hMin hextIn hfnIn hQ_sub
  have hF := fiInnerPlacement_twoBuf_frame_split h16 hpad h56
  obtain ⟨m_full', hrun_full, hF'⟩ := interpFn_frame_sep hF hrun_sub
  refine ⟨m_full', hF', Or.inr ?_⟩
  rw [← hpay_len]
  exact ⟨fnBody, fuel_i, .ok inner.1 m_full',
    lookupFn_of_mem hMin.nodup hfnIn, hrun_full, (fun h => by cases h), ⟨rfl, rfl⟩⟩

/-- Generic IR-level wrapper framing theorem: `detOutcome` of `linkEntry M entry ext` at base-0
matches inner `detOutcome M_in fnIn` at `(16, fiInnerWorkPtr len1 len2, cap)` while preserving
`F_outer` untouched. -/
public theorem wrap5Fuel_detOutcome_eq_inner {M_in M : Module}
    [ModuleNoStackAlloc M_in] [ModuleNoStackAlloc M] {Γ_in : Env}
    {entryNm callee : Sym} {fnIn : Fn}
    {f : Func [i64, i64, i64, i64, i64, i64] [i64]}
    (hMin : ModuleOk Γ_in M_in) (hextIn : M_in.externs = [])
    (hfnIn : fnIn ∈ M_in.fns)
    (hnmIn : fnIn.name = callee)
    (hasIn : fnIn.as = [i64, i64, i64, i64, i64])
    (hrsIn : fnIn.rs = [i64])
    (hM : ModuleOk (Γ_in.orRun M_in) M)
    (hExt : M.externs = []) (hEx : M.exits = [])
    (hFresh : entryNm ∉ M.names)
    (hSig : (fiWrap5FuelExtern callee).sig ∈ M.sigs)
    (hCalls : (⟨entryNm, [i64, i64, i64, i64, i64, i64], [i64], f⟩ : Fn).callsOk
      [(fiWrap5FuelExtern callee).sig] [])
    (hren : f = Func.renorm f := by funext _ _ ⟨_, _, _, _, _, _, ⟨⟩⟩; rfl)
    (hreify : reifyFunc f = reifyFunc (fiWrap5FuelBody callee) := by rfl)
    (bs1 bs2 : List UInt8) (n : Nat)
    (h16 : 16 ≤ bs1.length) (hpad : fiInnerWorkPad bs1.length bs2.length ≤ n)
    (h56 : bs1.length + bs2.length + n < 2 ^ 56)
    (hQ_sub : Γ_in callee [i64, i64, i64, i64, i64] [i64]
      (fiInnerInPtr, BitVec.ofNat 64 (FiHdr.payload bs1).length,
        fiInnerWorkPtr bs1.length bs2.length,
        BitVec.ofNat 64 (fiInnerWorkCap bs1.length bs2.length n),
        readU64LE bs1 0, ())
      (((FiHdr.payload bs1).At fiInnerInPtr).union
        ((List.replicate (fiInnerWorkCap bs1.length bs2.length n) 0).At
          (fiInnerWorkPtr bs1.length bs2.length)))
      (fun _ _ => True) (fun _ _ _ _ => False)) :
    let entry : Fn := ⟨entryNm, [i64, i64, i64, i64, i64, i64], [i64], f⟩
    let ext := fiWrap5FuelExtern callee
    let payload := FiHdr.payload bs1
    let pad := fiInnerWorkPad bs1.length bs2.length
    let w := fiInnerWorkPtr bs1.length bs2.length
    let cap := fiInnerWorkCap bs1.length bs2.length n
    let fuel := readU64LE bs1 0
    let m_sub := (payload.At fiInnerInPtr).union ((List.replicate cap 0).At w)
    let inner := detOutcome M_in fnIn
      (hasIn ▸ (fiInnerInPtr, BitVec.ofNat 64 payload.length, w, BitVec.ofNat 64 cap, fuel, ()))
      m_sub
    let outer := detOutcome (linkEntry M entry ext) entry
      (canonArgs bs1.length bs2.length n) ((bs1 ++ bs2 ++ List.replicate n 0).At 0#64)
    let F_outer : Mem 64 → Prop :=
      bytes 0#64 (bs1.take 16) ⋆ bytes (fiPtr2 bs1.length) bs2 ⋆
        bytes (fiPtrOut bs1.length bs2.length) (List.replicate pad 0)
    (outer.1 : Tup Val [i64]) = (hrsIn ▸ inner.1 : Tup Val [i64]) ∧
      (Eq inner.2 ⋆ F_outer) outer.2 := by
  intro entry ext payload pad w cap fuel m_sub inner outer F_outer
  obtain ⟨Γ_det, hOk, hwp_of⟩ :=
    wrap5Fuel_orRun_moduleOk hM hEx hFresh hSig hCalls hren hreify
  obtain ⟨m_full', hF', hInner⟩ :=
    wrap5Fuel_inner_orRun_framed hMin hextIn hfnIn hnmIn hasIn hrsIn h16 hpad h56 hQ_sub
  have hwp := hwp_of bs1 bs2 n (fun r m' => r = (hrsIn ▸ inner.1 : Tup Val [i64]) ∧ m' = m_full')
    h16 hpad (by omega) hInner
  have hMem : entry ∈ (linkEntry M entry ext).fns := entry_mem_linkEntry M entry ext
  have hEntryNoSa : (reifyFunc entry.body).noStackAlloc = true := by
    change (reifyFunc f).noStackAlloc = true; rw [hreify]; rfl
  haveI : ModuleNoStackAlloc (linkEntry M entry ext) :=
    linkEntry_noStackAlloc entry ext hEntryNoSa
  obtain ⟨_, r_fi, m_fi', hrun_fi, hr_eq, hm_eq⟩ :=
    interpFn_terminates_of_wp hOk (by simpa [linkEntry_externs] using hExt) hMem hwp
  have hdet := detOutcome_eq_of_interpFn hrun_fi
  change outer = (r_fi, m_fi') at hdet
  rw [hdet, hr_eq, hm_eq]
  exact ⟨rfl, hF'⟩

/-! ## 2. Parametric `Verified6` Inner-Workspace Extraction Bridge -/

/-- Generic `Verified6` Theorem B lifting theorem for any 5-argument fuel-reading wrapper:
composes `wrap5Fuel_orRun_moduleOk`, `wrap5Fuel_inner_orRun_framed`, `runFastInterpWith_wp_unique`,
and `MemRefines` extraction to relate `runFastInterpWith V` directly to the inner post-workspace
`wOut` (`wOut.length = cap`, `(bytes 16 payload ⋆ bytes w wOut) inner.2`). -/
public theorem wrap5Fuel_runFastInterpWith_inner_bytes {α : Type} {M_in M : Module}
    [ModuleNoStackAlloc M_in] {Γ_in : Env}
    {entryNm callee : Sym} {fnIn : Fn}
    {f : Func [i64, i64, i64, i64, i64, i64] [i64]}
    (hMin : ModuleOk Γ_in M_in) (hextIn : M_in.externs = [])
    (hfnIn : fnIn ∈ M_in.fns)
    (hnmIn : fnIn.name = callee)
    (hasIn : fnIn.as = [i64, i64, i64, i64, i64])
    (hrsIn : fnIn.rs = [i64])
    (hM : ModuleOk (Γ_in.orRun M_in) M)
    (hExt : M.externs = []) (hEx : M.exits = [])
    (hFresh : entryNm ∉ M.names)
    (hSig : (fiWrap5FuelExtern callee).sig ∈ M.sigs)
    (hCalls : (⟨entryNm, [i64, i64, i64, i64, i64, i64], [i64], f⟩ : Fn).callsOk
      [(fiWrap5FuelExtern callee).sig] [])
    (hren : f = Func.renorm f := by funext _ _ ⟨_, _, _, _, _, _, ⟨⟩⟩; rfl)
    (hreify : reifyFunc f = reifyFunc (fiWrap5FuelBody callee) := by rfl)
    (V : Verified6)
    (hVM : V.M = linkEntry M ⟨entryNm, [i64, i64, i64, i64, i64, i64], [i64], f⟩
      (fiWrap5FuelExtern callee))
    (hVfn : V.fn = ⟨entryNm, [i64, i64, i64, i64, i64, i64], [i64], f⟩)
    (bs1 bs2 : ByteArray) (n : Nat)
    (hPre : V.Pre bs1.data.toList bs2.data.toList n)
    (h16 : 16 ≤ bs1.size) (hpad : fiInnerWorkPad bs1.size bs2.size ≤ n)
    (h56 : bs1.size + bs2.size + n < 2 ^ 56)
    (hFit : bs1.size + bs2.size + n < USize.size)
    (k : UInt64 → ByteArray → α)
    (hQ_sub : Γ_in callee [i64, i64, i64, i64, i64] [i64]
      (fiInnerInPtr, BitVec.ofNat 64 (FiHdr.payload bs1.data.toList).length,
        fiInnerWorkPtr bs1.size bs2.size,
        BitVec.ofNat 64 (fiInnerWorkCap bs1.size bs2.size n),
        readU64LE bs1.data.toList 0, ())
      (((FiHdr.payload bs1.data.toList).At fiInnerInPtr).union
        ((List.replicate (fiInnerWorkCap bs1.size bs2.size n) 0).At
          (fiInnerWorkPtr bs1.size bs2.size)))
      (fun _ _ => True) (fun _ _ _ _ => False))
    {wOut : List UInt8}
    (hw_len : wOut.length = fiInnerWorkCap bs1.size bs2.size n)
    (hm_cw : (bytes fiInnerInPtr (FiHdr.payload bs1.data.toList) ⋆
      bytes (fiInnerWorkPtr bs1.size bs2.size) wOut)
      (detOutcome M_in fnIn
        (hasIn ▸ (fiInnerInPtr, BitVec.ofNat 64 (FiHdr.payload bs1.data.toList).length,
          fiInnerWorkPtr bs1.size bs2.size,
          BitVec.ofNat 64 (fiInnerWorkCap bs1.size bs2.size n),
          readU64LE bs1.data.toList 0, ()))
        (((FiHdr.payload bs1.data.toList).At fiInnerInPtr).union
          ((List.replicate (fiInnerWorkCap bs1.size bs2.size n) 0).At
            (fiInnerWorkPtr bs1.size bs2.size)))).2) :
    let payload := FiHdr.payload bs1.data.toList
    let pad := fiInnerWorkPad bs1.size bs2.size
    let w := fiInnerWorkPtr bs1.size bs2.size
    let wNat := fiInnerWorkPtrNat bs1.size bs2.size
    let cap := fiInnerWorkCap bs1.size bs2.size n
    let fuel := readU64LE bs1.data.toList 0
    let inner := detOutcome M_in fnIn
      (hasIn ▸ (fiInnerInPtr, BitVec.ofNat 64 payload.length, w, BitVec.ofNat 64 cap, fuel, ()))
      ((payload.At fiInnerInPtr).union ((List.replicate cap 0).At w))
    ∃ (rc : UInt64) (mem' : ByteArray),
      runFastInterpWith V bs1 bs2 n hPre hFit k = k rc mem' ∧
      mem'.size = bs1.size + bs2.size + n ∧
      rc.toBitVec = (hrsIn ▸ inner.1).1 ∧
      (mem'.extract wNat (wNat + cap)).data.toList = wOut ∧
      (extractOut bs1.size bs2.size n mem').data.toList = List.replicate pad 0 ++ wOut ∧
      (extractOut bs1.size bs2.size n mem').data.toList.drop pad = wOut := by
  rcases V with ⟨M_v, P_v, fn_v, idx_v, info_v, Pre_v, Post_v, hComp_v, hfn_v, hSig_v,
    hFind_v, hEntry_v, hHalts_v, hSound_v⟩
  dsimp only at hVM hVfn hPre
  subst hVM; subst hVfn
  intro payload pad w wNat cap fuel inner
  have hl1 : bs1.data.toList.length = bs1.size := Array.length_toList
  have hl2 : bs2.data.toList.length = bs2.size := Array.length_toList
  have h16L : 16 ≤ bs1.data.toList.length := hl1 ▸ h16
  have hpadL : fiInnerWorkPad bs1.data.toList.length bs2.data.toList.length ≤ n :=
    hl1 ▸ hl2 ▸ hpad
  have h56L : bs1.data.toList.length + bs2.data.toList.length + n < 2 ^ 56 :=
    hl1 ▸ hl2 ▸ h56
  have hcap_eq : fiInnerWorkCap bs1.data.toList.length bs2.data.toList.length n = cap := by
    rw [hl1, hl2]
  have hw_eq : fiInnerWorkPtr bs1.data.toList.length bs2.data.toList.length = w := by
    rw [hl1, hl2]
  have hpad_eq : fiInnerWorkPad bs1.data.toList.length bs2.data.toList.length = pad := by
    rw [hl1, hl2]
  obtain ⟨Γ_det, hOk, hwp_of⟩ :=
    wrap5Fuel_orRun_moduleOk hM hEx hFresh hSig hCalls hren hreify
  obtain ⟨m_full', hF', hInner⟩ :=
    wrap5Fuel_inner_orRun_framed hMin hextIn hfnIn hnmIn hasIn hrsIn h16L hpadL h56L
      (by simpa only [hcap_eq, hw_eq] using hQ_sub)
  have hwp0 := hwp_of bs1.data.toList bs2.data.toList n
    (fun r m' => r = hrsIn ▸ inner.1 ∧ m' = m_full') h16L hpadL (by omega)
    (by simpa only [hcap_eq, hw_eq] using hInner)
  rw [hl1, hl2] at hwp0
  let entry : Fn := ⟨entryNm, [i64, i64, i64, i64, i64, i64], [i64], f⟩
  let ext := fiWrap5FuelExtern callee
  have hExt' : (linkEntry M entry ext).externs = [] := hExt
  let V' : Verified6 :=
    ⟨linkEntry M entry ext, P_v, entry, idx_v, info_v, Pre_v, Post_v, hComp_v, hfn_v,
      hSig_v, hFind_v, hEntry_v, hHalts_v, hSound_v⟩
  obtain ⟨rc, mem', m', r, hrun, hsz, href, hrc_r, hr_eq, hm_eq⟩ :=
    runFastInterpWith_wp_unique V' hOk hExt' bs1 bs2 n hPre hFit k hwp0
  rw [hm_eq] at href
  have hrc_inner : rc.toBitVec = (hrsIn ▸ inner.1).1 := by
    have h1 : rc.toBitVec = r.1 := hrc_r.symm
    rw [h1, hr_eq]
  have hF'_sz : (Eq inner.2 ⋆
      (bytes 0#64 (bs1.data.toList.take 16) ⋆ bytes (fiPtr2 bs1.size) bs2.data.toList ⋆
        bytes (fiPtrOut bs1.size bs2.size) (List.replicate pad 0))) m_full' := by
    simpa only [hl1, hl2, hcap_eq, hw_eq, hpad_eq] using hF'
  have hm_all : ((bytes fiInnerInPtr payload ⋆ bytes w wOut) ⋆
      (bytes 0#64 (bs1.data.toList.take 16) ⋆ bytes (fiPtr2 bs1.size) bs2.data.toList ⋆
        bytes (fiPtrOut bs1.size bs2.size) (List.replicate pad 0))) m_full' :=
    sep_mono (fun x hx => by rw [← hx]; exact hm_cw) hF'_sz
  have hpo : (fiPtrOut bs1.size bs2.size).toNat = bs1.size + bs2.size := by
    unfold fiPtrOut; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hw_add : w = fiPtrOut bs1.size bs2.size + BitVec.ofNat 64 pad := by
    have hpo_fit : (fiPtrOut bs1.size bs2.size).toNat + (BitVec.ofNat 64 n).toNat < 2 ^ 64 := by
      rw [hpo, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega
    have hle := (fiAlign64Bv_sub_le_iff hpo_fit).mpr (by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), hpo]; exact hpad)
    have heq := fiAlign64Bv_eq_add_pad_of_le hpo_fit hle
    simpa [w, pad, fiInnerWorkPtr, fiInnerWorkPad, hpo] using heq
  have hpad_cap : pad + cap = n := by dsimp only [pad, cap, fiInnerWorkCap]; omega
  have hm_out_bytes : (bytes (fiPtrOut bs1.size bs2.size) (List.replicate pad 0 ++ wOut) ⋆
      (bytes 0#64 (bs1.data.toList.take 16) ⋆ bytes (fiPtr2 bs1.size) bs2.data.toList ⋆
        bytes fiInnerInPtr payload)) m_full' := by
    have hm_flat : (bytes (fiPtrOut bs1.size bs2.size) (List.replicate pad 0) ⋆ bytes w wOut ⋆
        (bytes 0#64 (bs1.data.toList.take 16) ⋆ bytes (fiPtr2 bs1.size) bs2.data.toList ⋆
          bytes fiInnerInPtr payload)) m_full' := sep_cast hm_all (by ac_rfl)
    exact bytes_join_sep (by rw [List.length_replicate, hw_len]; omega)
      (by rw [List.length_replicate, ← hw_add]; exact hm_flat)
  have hw_toNat : w.toNat = wNat := by
    unfold w wNat fiInnerWorkPtr fiInnerWorkPtrNat
    rw [fiAlign64Bv_toNat _ (by rw [hpo]; omega), hpo]
  have hw_end : wNat + cap = bs1.size + bs2.size + n := by
    have ha := fiAlign64Nat_eq_add_pad (bs1.size + bs2.size)
    change fiAlign64Nat (bs1.size + bs2.size) + cap = bs1.size + bs2.size + n
    have hpad_def : fiAlign64PadNat (bs1.size + bs2.size) = pad := rfl
    omega
  have hm_w_sep : (bytes w wOut ⋆
      (bytes 0#64 (bs1.data.toList.take 16) ⋆ bytes (fiPtr2 bs1.size) bs2.data.toList ⋆
        bytes (fiPtrOut bs1.size bs2.size) (List.replicate pad 0) ⋆
        bytes fiInnerInPtr payload)) m_full' := sep_cast hm_all (by ac_rfl)
  have hex_w : (mem'.extract wNat (wNat + cap)).data.toList = wOut := by
    have h0 := memRefines_extract_of_bytes href (by omega)
      (by rw [hw_toNat, hw_len, hsz]; omega) hm_w_sep
    rwa [hw_toNat, hw_len] at h0
  have hload_out : m_full'.loadBytes (po bs1.size bs2.size) n =
      some (List.replicate pad 0 ++ wOut) := by
    have hlen_out : (List.replicate pad 0 ++ wOut).length = n := by
      rw [List.length_append, List.length_replicate, hw_len, hpad_cap]
    have hl := loadBytes_sep_At (by omega : (List.replicate pad 0 ++ wOut).length ≤ 2 ^ 64)
      hm_out_bytes
    simpa [po, fiPtrOut, hlen_out] using hl
  have hex_out_ba : extractOut bs1.size bs2.size n mem' =
      ⟨(List.replicate pad 0 ++ wOut).toArray⟩ :=
    extractOut_of_loadBytes href (by omega) (by omega) hload_out
  have hex_out : (extractOut bs1.size bs2.size n mem').data.toList =
      List.replicate pad 0 ++ wOut := by
    rw [hex_out_ba]
  have hdrop : (extractOut bs1.size bs2.size n mem').data.toList.drop pad = wOut := by
    rw [hex_out, List.drop_append_of_le_length (by rw [List.length_replicate]; exact Nat.le_refl _)]
    simp
  exact ⟨rc, mem', hrun, hsz, hrc_inner, hex_w, hex_out, hdrop⟩

/-! ## 3. Parametric Arch-Free Native Agreement (`Target` & `ArchKissatAbi`) -/

/-- Generic `Target`-level zero-workspace determinism lift from `Target.FnSpec` + `detOutcome` to
`Eventually (T.mach.step hh)` with extracted post-workspace bytes `wOut`. -/
public theorem det_zero_work_eventually_of_fnSpec {T : Target} [PostPairOk T]
    {M_nat : Module} [ModuleNoStackAlloc M_nat] {Γ_nat Γ_spec : Env} {callee : Sym} {fnNat : Fn}
    (hM : ModuleOk Γ_nat M_nat) (hext : M_nat.externs = [])
    (hfn : fnNat ∈ M_nat.fns)
    (hnm : fnNat.name = callee)
    (has : fnNat.as = [i64, i64, i64, i64, i64])
    (hrs : fnNat.rs = [i64])
    (hh : T.mach.Host) {bnd nX : Nat}
    (hfnSpec : T.FnSpec hh callee
      ((Γ_spec.orRun M_nat) callee [i64, i64, i64, i64, i64] [i64]) bnd nX)
    (hsub_env : ∀ xs m Q X,
      Γ_spec callee [i64, i64, i64, i64, i64] [i64] xs m Q X →
      Γ_nat callee [i64, i64, i64, i64, i64] [i64] xs m Q X)
    {inPtr workPtr fuel : BitVec 64} {pbs : List UInt8} {cap : Nat}
    (hw_fit : workPtr.toNat + cap < 2 ^ 64)
    {NatPost : BitVec 64 → Prop}
    (hQ_nat : Γ_spec callee [i64, i64, i64, i64, i64] [i64]
      (inPtr, BitVec.ofNat 64 pbs.length, workPtr, BitVec.ofNat 64 cap, fuel, ())
      ((pbs.At inPtr).union ((List.replicate cap 0).At workPtr))
      (fun r m' => NatPost r.1 ∧ (bytes inPtr pbs ⋆ region workPtr cap) m')
      (fun _ _ _ _ => False))
    (s : T.mach.MData) (ra : T.mach.Addr) (R : Mem 64 → Prop)
    (hargs : T.ArgsIn (as := [i64, i64, i64, i64, i64])
      (inPtr, BitVec.ofNat 64 pbs.length, workPtr, BitVec.ofNat 64 cap, fuel, ()) s)
    (hra : T.frameSpec.raReg s ra)
    (hsp : T.frameSpec.spEntry (T.mach.getGpr s T.frame.sp))
    (hmem : (T.mach.mem s =⋆
      Eq ((pbs.At inPtr).union ((List.replicate cap 0).At workPtr)) ⋆
      T.Entry (T.mach.getGpr s T.frame.sp) ra bnd ⋆ R))
    {Goal : T.mach.State → Prop}
    (hGoal : ∀ st (wOut : List UInt8),
      let res_nat := detOutcome M_nat fnNat
        (has ▸ (inPtr, BitVec.ofNat 64 pbs.length, workPtr, BitVec.ofNat 64 cap, fuel, ()))
        ((pbs.At inPtr).union ((List.replicate cap 0).At workPtr))
      T.mach.pc st = ra →
      T.RetsIn (bs := [i64]) (hrs ▸ res_nat.1) (T.mach.data st) →
      T.Restored s (T.mach.data st) →
      NatPost (hrs ▸ res_nat.1).1 →
      wOut.length = cap →
      (bytes inPtr pbs ⋆ bytes workPtr wOut) res_nat.2 →
      (Mem.loadBytes res_nat.2 workPtr cap).getD [] = wOut →
      (T.mach.mem (T.mach.data st) =⋆
        bytes inPtr pbs ⋆ bytes workPtr wOut ⋆
        T.Exit (T.mach.getGpr s T.frame.sp) bnd ⋆ R) →
      Goal st) :
    Eventually (T.mach.step hh) Goal (T.mach.mkState s (T.mach.labelAddr hh callee)) := by
  rcases fnNat with ⟨fnNm, fnAs, fnRs, fnBody⟩
  dsimp only at hnm has hrs
  subst hnm; subst has; subst hrs
  let fn0 : Fn := ⟨fnNm, [i64, i64, i64, i64, i64], [i64], fnBody⟩
  let m0 := (pbs.At inPtr).union ((List.replicate cap 0).At workPtr)
  let args0 : Tup Val [i64, i64, i64, i64, i64] :=
    (inPtr, BitVec.ofNat 64 pbs.length, workPtr, BitVec.ofNat 64 cap, fuel, ())
  let res0 := detOutcome M_nat fn0 args0 m0
  have hev := Target.FnSpec.det_eventually hfnSpec (detOutcome M_nat fn0)
    (fun args' m' Q' hQ' => by
      obtain ⟨hq, f', hrun'⟩ := detOutcome_spec hM hext hfn (hsub_env args' m' Q' _ hQ')
      exact Or.inr ⟨fnBody, f',
        .ok (detOutcome M_nat fn0 args' m').1 (detOutcome M_nat fn0 args' m').2,
        lookupFn_of_mem hM.nodup hfn, hrun', (fun h => by cases h), ⟨hq, rfl, rfl⟩⟩)
    args0 m0 _ hQ_nat s ra R hargs hra hsp hmem
  refine eventually_weaken _ _ _ _ (fun st hst => ?_) hev
  rcases hst with ⟨hpc, ⟨hpost_nat, hm_post⟩, hrets, hrest, hmem'⟩
  have hrev : (region workPtr cap ⋆ bytes inPtr pbs) res0.2 := by
    change (bytes inPtr pbs ⋆ region workPtr cap) res0.2 at hm_post
    rw [sep_comm]; exact hm_post
  obtain ⟨wOut, hw_len, hm_w⟩ := region_sep_elim hrev
  have hm_cw : (bytes inPtr pbs ⋆ bytes workPtr wOut) res0.2 := by
    change (bytes workPtr wOut ⋆ bytes inPtr pbs) res0.2 at hm_w
    rw [sep_comm]; exact hm_w
  have hload : (Mem.loadBytes res0.2 workPtr cap).getD [] = wOut := by
    have hl := loadBytes_sep_At (bs := wOut) (by omega) (by rw [sep_comm]; exact hm_cw)
    rw [← hw_len, hl]; rfl
  refine hGoal st wOut hpc hrets hrest hpost_nat hw_len hm_cw hload ?_
  rw [sep_assoc, sep_iff] at hmem'
  rcases hmem' with ⟨_, b, hu, hdj_b, rfl, hb⟩
  have hm_out : ((bytes inPtr pbs ⋆ bytes workPtr wOut) ⋆
      (T.Exit (T.mach.getGpr s T.frame.sp) bnd ⋆ R))
      (T.mach.mem (T.mach.data st)) :=
    sep_iff.mpr ⟨_, b, hu, hdj_b, hm_cw, hb⟩
  simpa only [sep_assoc] using hm_out

/-- Generic `ArchKissatAbi` native-equivalence lift for any 5-argument zero-workspace solver call:
converts `A.args5Ok`, `A.stackPre`, and `A.entryFrame` into `det_zero_work_eventually_of_fnSpec`
and delivers `A.calleeSpOk`, `A.retGpr`, `A.exitFrame`, and extracted `wOut` to `hGoal`. -/
public theorem wrap5Fuel_native_eventually_of_fnSpec
    (A : ArchKissatAbi) [PostPairOk A.T]
    {M_nat : Module} [ModuleNoStackAlloc M_nat] {Γ_nat Γ_spec : Env} {callee : Sym} {fnNat : Fn}
    (hM : ModuleOk Γ_nat M_nat) (hext : M_nat.externs = [])
    (hfn : fnNat ∈ M_nat.fns)
    (hnm : fnNat.name = callee)
    (has : fnNat.as = [i64, i64, i64, i64, i64])
    (hrs : fnNat.rs = [i64])
    (hh : A.T.mach.Host) {bnd nX : Nat}
    (hfnSpec : A.T.FnSpec hh callee
      ((Γ_spec.orRun M_nat) callee [i64, i64, i64, i64, i64] [i64]) bnd nX)
    (hsub_env : ∀ xs m Q X,
      Γ_spec callee [i64, i64, i64, i64, i64] [i64] xs m Q X →
      Γ_nat callee [i64, i64, i64, i64, i64] [i64] xs m Q X)
    {inPtr workPtr fuel : BitVec 64} {pbs : List UInt8} {cap : Nat}
    (hw_fit : workPtr.toNat + cap < 2 ^ 64)
    {NatPost : BitVec 64 → Prop}
    (hQ_nat : Γ_spec callee [i64, i64, i64, i64, i64] [i64]
      (inPtr, BitVec.ofNat 64 pbs.length, workPtr, BitVec.ofNat 64 cap, fuel, ())
      ((pbs.At inPtr).union ((List.replicate cap 0).At workPtr))
      (fun r m' => NatPost r.1 ∧ (bytes inPtr pbs ⋆ region workPtr cap) m')
      (fun _ _ _ _ => False))
    (s : A.T.mach.MData) (ra : A.T.mach.Addr) (R : Mem 64 → Prop)
    (hargs : A.args5Ok s inPtr (BitVec.ofNat 64 pbs.length) workPtr (BitVec.ofNat 64 cap) fuel)
    (hsp : A.stackPre s ra)
    (hmem : (A.T.mach.mem s =⋆
      Eq ((pbs.At inPtr).union ((List.replicate cap 0).At workPtr)) ⋆
      A.entryFrame s ra bnd ⋆ R))
    {Goal : A.T.mach.State → Prop}
    (hGoal : ∀ st (wOut : List UInt8),
      let res_nat := detOutcome M_nat fnNat
        (has ▸ (inPtr, BitVec.ofNat 64 pbs.length, workPtr, BitVec.ofNat 64 cap, fuel, ()))
        ((pbs.At inPtr).union ((List.replicate cap 0).At workPtr))
      A.T.mach.pc st = ra →
      A.calleeSpOk s (A.T.mach.data st) →
      A.retGpr (A.T.mach.data st) = (hrs ▸ res_nat.1).1 →
      NatPost (hrs ▸ res_nat.1).1 →
      wOut.length = cap →
      (bytes inPtr pbs ⋆ bytes workPtr wOut) res_nat.2 →
      (Mem.loadBytes res_nat.2 workPtr cap).getD [] = wOut →
      (A.T.mach.mem (A.T.mach.data st) =⋆
        bytes inPtr pbs ⋆ bytes workPtr wOut ⋆ A.exitFrame s bnd ⋆ R) →
      Goal st) :
    Eventually (A.T.mach.step hh) Goal (A.T.mach.mkState s (A.T.mach.labelAddr hh callee)) := by
  have ⟨hra, hspE⟩ := A.raReg_spEntry_of_stackPre hsp
  have hmem_e : (A.T.mach.mem s =⋆
      Eq ((pbs.At inPtr).union ((List.replicate cap 0).At workPtr)) ⋆
      A.T.Entry (A.T.mach.getGpr s A.T.frame.sp) ra bnd ⋆ R) :=
    sep_mono_mid (fun _ he => A.entry_of_entryFrame he) hmem
  refine det_zero_work_eventually_of_fnSpec hM hext hfn hnm has hrs hh hfnSpec hsub_env hw_fit
    hQ_nat s ra R (A.argsIn_of_args5 hargs) hra hspE hmem_e
    fun st wOut hpc hrets hrest hpost hw_len hm_cw hload hmem' => ?_
  have hret_gpr : A.retGpr (A.T.mach.data st) = _ := A.retGpr_eq_of_retsIn hrets
  refine hGoal st wOut hpc (A.calleeSpOk_of_restored hrest) hret_gpr hpost hw_len hm_cw hload ?_
  rw [sep_assoc, sep_iff] at hmem'
  rcases hmem' with ⟨_, b, hu, hdj_b, hm_cw', hb⟩
  have hb' : (A.exitFrame s bnd ⋆ R) b :=
    sep_mono (fun _ hex => A.exitFrame_of_exit hex) hb
  have hm_out : ((bytes inPtr pbs ⋆ bytes workPtr wOut) ⋆ (A.exitFrame s bnd ⋆ R))
      (A.T.mach.mem (A.T.mach.data st)) :=
    sep_iff.mpr ⟨_, b, hu, hdj_b, hm_cw', hb'⟩
  simpa only [sep_assoc] using hm_out

end LeanQbe.T.Examples.FastInterp
