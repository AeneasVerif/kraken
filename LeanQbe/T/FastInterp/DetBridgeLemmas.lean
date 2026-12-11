/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.FastInterp.Entry
public import LeanQbe.T.Det.FlatInterpDet
public import LeanQbe.T.Det.Frame
public import LeanQbe.T.Native.Portable
public import LeanQbe.T.Native.Interp
import LeanQbe.T.FastInterp.Descr
import LeanQbe.T.FastInterp.CodeLemmas
import LeanQbe.T.FastInterp.CompileSoundCall
import LeanQbe.T.FastInterp.LayoutLemmas

/-!
# FastInterp Determinism & `detOutcome` Bridge Lemmas (`LeanQbe.T.FastInterp.DetBridgeLemmas`)

Proofs (`<= std3`, zero FFI, strict module imports) connecting `runFastInterpWith`,
`runFastInterpRc`, and `runFastInterp` (`LeanQbe.T.FastInterp.Entry`) to:
- `detOutcome` (`LeanQbe.T.Det.FlatInterpDet`): `runFastInterpWith_eq_detOutcome`,
  `runFastInterp_eq_detOutcome`, `runFastInterp_eq_detOutcome_of_spec`,
  `runFastInterp_out_eq_detOutcome`.
- Arbitrary `Func.wp` singleton determinism (`runFastInterpWith_wp_unique`).
- `Det.Frame` module-extension and heap-framing (`runFastInterp_eq_detOutcome_mono_mod`,
  `runFastInterp_inner_frame_detOutcome`).
- `Native.Portable` / `Native.Interp` (`Spec6At.ofQbeCallSpec`, `runFastInterp_qbeCallSpec_post`,
  `runFastInterp_eq_interpFlatCallBA_of_func`).
-/

set_option autoImplicit false

namespace LeanQbe.T.FastInterp

open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.Native

/-! ## 1. Direct `detOutcome` Agreement (`runFastInterp_eq_detOutcome`) -/

private theorem u64_ofNat_mod64_det (k : Nat) :
    UInt64.ofNat (k % 2 ^ 64) = UInt64.ofNat k := by
  apply UInt64.eq_of_toBitVec_eq
  apply BitVec.eq_of_toNat_eq
  simp [UInt64.toNat_ofNat']

private theorem encTup_canonArgs_det (len1 len2 outlen : Nat) :
    encTup (canonArgs len1 len2 outlen) = canonArgsList len1 len2 outlen := by
  simp only [canonArgs, canonArgsList, encTup, encVal, p1, p2, po, p1U64, p2U64, poU64,
    BitVec.toNat_ofNat, u64_ofNat_mod64_det]
  rfl

private theorem encTup_cast_eq_det {ts : List Ty} (h : ts = [i64, i64, i64, i64, i64, i64])
    (xs : Tup Val [i64, i64, i64, i64, i64, i64]) :
    encTup (h ▸ xs) = encTup xs := by
  cases h; rfl

private theorem encTup_ret_i64_det {rs : List Ty} (h : rs = [i64]) (r : Tup Val rs) :
    encTup r = [UInt64.ofBitVec (h ▸ r).1] := by
  cases h
  rcases r with ⟨v, ⟨⟩⟩
  simp only [encTup, encVal]
  congr 1
  apply UInt64.eq_of_toBitVec_eq
  apply BitVec.eq_of_toNat_eq
  simp

private theorem u64_ofBitVec_toBitVec_det (x : BitVec 64) : (UInt64.ofBitVec x).toBitVec = x := rfl

/-- Core `detOutcome` agreement for `runFastInterpWith`: whenever `interpFn V.M` terminates on the
canonical base-0 call, `runFastInterpWith` passes `(UInt64.ofBitVec (detOutcome ...).1.1, mem')`
to `k` with `mem'.size = bs1.size + bs2.size + n` and `MemRefines mem' (detOutcome ...).2`. -/
public theorem runFastInterpWith_eq_detOutcome {α : Type} (V : Verified6)
    (bs1 bs2 : ByteArray) (n : Nat)
    (hPre : V.Pre bs1.data.toList bs2.data.toList n)
    (hFit : bs1.size + bs2.size + n < USize.size)
    (k : UInt64 → ByteArray → α)
    (hTerm : ∃ fuel res m',
      interpFn V.M fuel V.fn (V.hSig.1 ▸ canonArgs bs1.size bs2.size n)
        ((bs1.data.toList ++ bs2.data.toList ++ List.replicate n 0).At 0#64) = .ok res m') :
    let args0 := V.hSig.1 ▸ canonArgs bs1.size bs2.size n
    let m0 := (bs1.data.toList ++ bs2.data.toList ++ List.replicate n 0).At 0#64
    let out := detOutcome V.M V.fn args0 m0
    ∃ mem' : ByteArray,
      runFastInterpWith V bs1 bs2 n hPre hFit k =
        k (UInt64.ofBitVec (V.hSig.2 ▸ out.1).1) mem' ∧
      mem'.size = bs1.size + bs2.size + n ∧
      MemRefines mem' out.2 := by
  obtain ⟨fuel, res, m', hrun⟩ := hTerm
  have hdet := detOutcome_eq_of_interpFn hrun
  have hAVM := V.hComp.compileSound V.hfn hrun
  rw [encTup_cast_eq_det V.hSig.1, encTup_canonArgs_det] at hAVM
  obtain ⟨steps, hrunAVM⟩ := hAVM
  have hwf := V.hComp.wf
  have hclosed := V.hComp.closed
  obtain ⟨idx', info', hfind', hpfns', harEq⟩ := V.hComp.fnSpec V.hfn
  have hidxEq : V.entryIdx = idx' := Option.some.inj (V.hFind.symm.trans hfind')
  have hEntry' := V.hEntry
  rw [hidxEq] at hEntry'
  have hinfoEq : V.entryInfo = info' :=
    Option.some.inj (hEntry'.symm.trans hpfns')
  have hargsLen : (canonArgsList bs1.size bs2.size n).length ≤ V.entryInfo.arity.toNat := by
    rw [hinfoEq, harEq, V.hSig.1]; exact Nat.le_refl _
  have hmemSz : (initMemRaw bs1 bs2 n).size < USize.size := by
    rw [initMemRaw_size]; exact hFit
  have hmemRef : MemRefines (initMemRaw bs1 bs2 n)
      ((bs1.data.toList ++ bs2.data.toList ++ List.replicate n 0).At 0#64) := by
    simpa [p1] using initMemRaw_refines bs1 bs2 n hFit
  have hRel := stateRel_of_init hwf hclosed V.hFind V.hEntry hargsLen hmemSz hmemRef
  obtain ⟨hs0, hrs0, href0⟩ := vm_refines hwf hRel hrunAVM
  let s0 := initVMState V.entryInfo (canonArgsList bs1.size bs2.size n) (initMemRaw bs1 bs2 n)
  have hs := V.hHalts bs1 bs2 n hPre hFit
  have hirr := runSafe_irrel hs hs0
  have hsz : (VM.runSafe V.P s0.pc s0.lo s0.hi s0.mem s0.stk s0.retCount hs).2.size =
      bs1.size + bs2.size + n := by
    rw [runSafe_mem_size hs]
    exact initMemRaw_size bs1 bs2 n
  have hrs : (VM.runSafe V.P s0.pc s0.lo s0.hi s0.mem s0.stk s0.retCount hs).1 =
      [UInt64.ofBitVec (V.hSig.2 ▸ res).1] := by
    exact (congrArg Prod.fst hirr).trans (hrs0.trans (encTup_ret_i64_det V.hSig.2 res))
  have href : MemRefines
      (VM.runSafe V.P s0.pc s0.lo s0.hi s0.mem s0.stk s0.retCount hs).2 m' :=
    (congrArg Prod.snd hirr) ▸ href0
  dsimp only
  rw [hdet]
  refine ⟨(VM.runSafe V.P s0.pc s0.lo s0.hi s0.mem s0.stk s0.retCount hs).2, ?_, hsz, href⟩
  dsimp only [runFastInterpWith]
  change k ((VM.runSafe V.P s0.pc s0.lo s0.hi s0.mem s0.stk s0.retCount hs).1.headD 0) _ = _
  rw [hrs]
  rfl

/-- `runFastInterpRc` computes the exact `detOutcome` return code at canonical `base = 0`. -/
public theorem runFastInterp_eq_detOutcome (V : Verified6)
    (bs1 bs2 : ByteArray) (n : Nat)
    (hPre : V.Pre bs1.data.toList bs2.data.toList n)
    (hFit : bs1.size + bs2.size + n < USize.size)
    (hTerm : ∃ fuel res m',
      interpFn V.M fuel V.fn (V.hSig.1 ▸ canonArgs bs1.size bs2.size n)
        ((bs1.data.toList ++ bs2.data.toList ++ List.replicate n 0).At 0#64) = .ok res m') :
    (runFastInterpRc V bs1 bs2 n hPre hFit).toBitVec =
      (V.hSig.2 ▸ (detOutcome V.M V.fn (V.hSig.1 ▸ canonArgs bs1.size bs2.size n)
        ((bs1.data.toList ++ bs2.data.toList ++ List.replicate n 0).At 0#64)).1).1 := by
  obtain ⟨_, heq, _, _⟩ :=
    runFastInterpWith_eq_detOutcome V bs1 bs2 n hPre hFit (fun rc _ => rc) hTerm
  have hrc : runFastInterpRc V bs1 bs2 n hPre hFit =
      UInt64.ofBitVec (V.hSig.2 ▸ (detOutcome V.M V.fn
        (V.hSig.1 ▸ canonArgs bs1.size bs2.size n)
        ((bs1.data.toList ++ bs2.data.toList ++ List.replicate n 0).At 0#64)).1).1 := heq
  exact congrArg UInt64.toBitVec hrc

/-- `Spec6At` specialization of `runFastInterp_eq_detOutcome`: discharges termination directly
from `ModuleOk` + `Spec6At`. -/
public theorem runFastInterp_eq_detOutcome_of_spec {Γ : Env} {M : Module} {fn : Fn}
    {Pre : List UInt8 → List UInt8 → Nat → Prop}
    {Post : List UInt8 → List UInt8 → Nat → BitVec 64 → Mem 64 → Prop}
    (hM : ModuleOk Γ M) (hext : M.externs = []) (hfn : fn ∈ M.fns)
    (hspec : Spec6At Γ M fn Pre Post)
    {P : Prog} (hc : compile M = .ok P)
    (bs1 bs2 : ByteArray) (n : Nat)
    (hPre : Pre bs1.data.toList bs2.data.toList n)
    (hFit : bs1.size + bs2.size + n < USize.size) :
    let V := Verified6.ofSpec hM hext hfn hspec hc
    (runFastInterpRc V bs1 bs2 n hPre hFit).toBitVec =
      (hspec.sig.2 ▸ (detOutcome M fn (hspec.sig.1 ▸ canonArgs bs1.size bs2.size n)
        ((bs1.data.toList ++ bs2.data.toList ++ List.replicate n 0).At 0#64)).1).1 := by
  have husize : USize.size ≤ 2 ^ 64 := USize.size_le
  have hl1 : bs1.data.toList.length = bs1.size := Array.length_toList
  have hl2 : bs2.data.toList.length = bs2.size := Array.length_toList
  have hfit64 : bs1.data.toList.length + bs2.data.toList.length + n < 2 ^ 64 := by omega
  have hwp := hspec.wp bs1.data.toList bs2.data.toList n hPre hfit64
  rw [hl1, hl2] at hwp
  haveI := compile_noStackAlloc hc
  obtain ⟨fuel, res, m', hrun, _⟩ := interpFn_terminates_of_wp hM hext hfn hwp
  exact runFastInterp_eq_detOutcome (Verified6.ofSpec hM hext hfn hspec hc)
    bs1 bs2 n hPre hFit ⟨fuel, res, m', hrun⟩

/-- Whenever `detOutcome` maps the output slice `[len1 + len2 .. len1 + len2 + n)`,
`runFastInterp` returns the exact `(rc, out)` pair of `detOutcome`. -/
public theorem runFastInterp_out_eq_detOutcome (V : Verified6)
    (bs1 bs2 : ByteArray) (n : Nat)
    (hPre : V.Pre bs1.data.toList bs2.data.toList n)
    (hFit : bs1.size + bs2.size + n < USize.size)
    (hTerm : ∃ fuel res m',
      interpFn V.M fuel V.fn (V.hSig.1 ▸ canonArgs bs1.size bs2.size n)
        ((bs1.data.toList ++ bs2.data.toList ++ List.replicate n 0).At 0#64) = .ok res m')
    {out : List UInt8}
    (hload : (detOutcome V.M V.fn (V.hSig.1 ▸ canonArgs bs1.size bs2.size n)
      ((bs1.data.toList ++ bs2.data.toList ++ List.replicate n 0).At 0#64)).2.loadBytes
        (po bs1.size bs2.size) n = some out) :
    runFastInterp V bs1 bs2 n hPre hFit =
      (UInt64.ofBitVec (V.hSig.2 ▸ (detOutcome V.M V.fn
        (V.hSig.1 ▸ canonArgs bs1.size bs2.size n)
        ((bs1.data.toList ++ bs2.data.toList ++ List.replicate n 0).At 0#64)).1).1,
       ⟨out.toArray⟩) := by
  obtain ⟨mem', heq, hsz, href⟩ := runFastInterpWith_eq_detOutcome V bs1 bs2 n hPre hFit
    (fun rc mem' => (rc, extractOut bs1.size bs2.size n mem')) hTerm
  have hmemLt : mem'.size < USize.size := by omega
  have hle : bs1.size + bs2.size + n ≤ mem'.size := by omega
  have hout := extractOut_of_loadBytes href hmemLt hle hload
  have hres : runFastInterp V bs1 bs2 n hPre hFit = _ := heq
  rw [hres, hout]

/-! ## 2. `Func.wp` Singleton Determinism, Module Extension & Heap Framing -/

/-- Singleton determinism: `runFastInterpWith` satisfies ANY sound `Func.wp` postcondition `Q`
for `V.fn` under any alternative `ModuleOk Γ' V.M` (`V.M.externs = []`). -/
public theorem runFastInterpWith_wp_unique {α : Type} {Γ' : Env} (V : Verified6)
    (hM' : ModuleOk Γ' V.M) (hext' : V.M.externs = [])
    (bs1 bs2 : ByteArray) (n : Nat)
    (hPre : V.Pre bs1.data.toList bs2.data.toList n)
    (hFit : bs1.size + bs2.size + n < USize.size)
    (k : UInt64 → ByteArray → α)
    {Q : Post V.fn.rs}
    (hwp : Func.wp (Env.ofModule V.M Γ') V.fn.body
      (V.hSig.1 ▸ canonArgs bs1.size bs2.size n)
      ((bs1.data.toList ++ bs2.data.toList ++ List.replicate n 0).At 0#64)
      Q (fun _ _ _ _ => False)) :
    ∃ (rc : UInt64) (mem' : ByteArray) (m' : Mem 64) (r : Tup Val V.fn.rs),
      runFastInterpWith V bs1 bs2 n hPre hFit k = k rc mem' ∧
      mem'.size = bs1.size + bs2.size + n ∧
      MemRefines mem' m' ∧
      (V.hSig.2 ▸ r).1 = rc.toBitVec ∧
      Q r m' := by
  haveI := V.hComp.noStackAlloc
  obtain ⟨fuel, res, m', hrun, hq⟩ := interpFn_terminates_of_wp hM' hext' V.hfn hwp
  have hdet := detOutcome_eq_of_interpFn hrun
  obtain ⟨mem', heq, hsz, href⟩ :=
    runFastInterpWith_eq_detOutcome V bs1 bs2 n hPre hFit k ⟨fuel, res, m', hrun⟩
  have heq' : runFastInterpWith V bs1 bs2 n hPre hFit k =
      k (UInt64.ofBitVec (V.hSig.2 ▸ res).1) mem' := by
    rw [hdet] at heq; exact heq
  have href' : MemRefines mem' m' := by
    rw [hdet] at href; exact href
  refine ⟨UInt64.ofBitVec (V.hSig.2 ▸ res).1, mem', m', res, heq', hsz, href', ?_, hq⟩
  exact u64_ofBitVec_toBitVec_det _

/-- Module-extension agreement via `Det.Frame.detOutcome_mono_mod`: if `V.M` extends a smaller
sub-module `M₀` containing `V.fn`, then `runFastInterpRc` matches `detOutcome M₀ V.fn`. -/
public theorem runFastInterp_eq_detOutcome_mono_mod (V : Verified6) (M₀ : Module)
    (hnd : V.M.namesNodup) (hsub : ∀ g ∈ M₀.fns, g ∈ V.M.fns)
    (bs1 bs2 : ByteArray) (n : Nat)
    (hPre : V.Pre bs1.data.toList bs2.data.toList n)
    (hFit : bs1.size + bs2.size + n < USize.size)
    (hTerm0 : ∃ fuel res m',
      interpFn M₀ fuel V.fn (V.hSig.1 ▸ canonArgs bs1.size bs2.size n)
        ((bs1.data.toList ++ bs2.data.toList ++ List.replicate n 0).At 0#64) = .ok res m') :
    (runFastInterpRc V bs1 bs2 n hPre hFit).toBitVec =
      (V.hSig.2 ▸ (detOutcome M₀ V.fn (V.hSig.1 ▸ canonArgs bs1.size bs2.size n)
        ((bs1.data.toList ++ bs2.data.toList ++ List.replicate n 0).At 0#64)).1).1 := by
  obtain ⟨fuel, res, m', hrun0⟩ := hTerm0
  have hrunV := interpFn_mono_mod hnd hsub hrun0
  have hrc := runFastInterp_eq_detOutcome V bs1 bs2 n hPre hFit ⟨fuel, res, m', hrunV⟩
  have hmono := detOutcome_mono_mod hnd hsub ⟨fuel, res, m', hrun0⟩
  rw [← hmono]
  exact hrc

/-- Framing bridge via `Det.Frame.detOutcome_frame_sep`: whenever the base-0 memory splits as
`(Eq m_sub ⋆ F)` and `V.fn` already terminates on `m_sub`, `runFastInterpRc` equals the return
code of `detOutcome V.M V.fn _ m_sub`. -/
public theorem runFastInterp_inner_frame_detOutcome (V : Verified6)
    (bs1 bs2 : ByteArray) (n : Nat)
    (hPre : V.Pre bs1.data.toList bs2.data.toList n)
    (hFit : bs1.size + bs2.size + n < USize.size)
    {m_sub : Mem 64} {F : Mem 64 → Prop}
    (hF : (Eq m_sub ⋆ F) ((bs1.data.toList ++ bs2.data.toList ++ List.replicate n 0).At 0#64))
    (hTermSub : ∃ fuel res m_sub',
      interpFn V.M fuel V.fn (V.hSig.1 ▸ canonArgs bs1.size bs2.size n) m_sub = .ok res m_sub') :
    (runFastInterpRc V bs1 bs2 n hPre hFit).toBitVec =
      (V.hSig.2 ▸ (detOutcome V.M V.fn (V.hSig.1 ▸ canonArgs bs1.size bs2.size n) m_sub).1).1 := by
  obtain ⟨fuel, res, m_sub', hrunSub⟩ := hTermSub
  obtain ⟨m', hrunFull, _⟩ := interpFn_frame_sep hF hrunSub
  have hrc := runFastInterp_eq_detOutcome V bs1 bs2 n hPre hFit ⟨fuel, res, m', hrunFull⟩
  have hframe := detOutcome_frame_sep hF ⟨fuel, res, m_sub', hrunSub⟩
  rw [hrc, hframe.1]

/-! ## 3. Native `QbeCallSpec` & `interpFlatCallBA` Agreement Bridge -/

private theorem arenaMatchesInputs_two (bs1 bs2 : List UInt8) :
    ArenaMatchesInputs [(p1, bs1), (p2 bs1.length, bs2)] #[bs1, bs2] :=
  ⟨rfl, fun i hi => by
    rcases i with _ | _ | k
    · rfl
    · rfl
    · have : #[bs1, bs2].size = 2 := rfl; omega⟩

private theorem arenaMatchesScratch_one (po0 : BitVec 64) (n : Nat) :
    ArenaMatchesScratch [(po0, List.replicate n 0)] #[n] :=
  ⟨rfl, fun j hj => by
    rcases j with _ | k
    · rfl
    · have : #[n].size = 1 := rfl; omega⟩

private theorem arenaNoWrap_two (bs1 bs2 : List UInt8) (n : Nat)
    (hfit : bs1.length + bs2.length + n < 2 ^ 64) :
    ArenaNoWrap [(p1, bs1), (p2 bs1.length, bs2)] := by
  intro b hb
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
  rcases hb with rfl | rfl
  · change 0 + bs1.length < 2 ^ 64; omega
  · simp only [p2, BitVec.toNat_ofNat]
    rw [Nat.mod_eq_of_lt (by omega)]
    omega

private theorem arenaNoWrap_one (len1 len2 n : Nat)
    (hfit : len1 + len2 + n < 2 ^ 64) :
    ArenaNoWrap [(po len1 len2, List.replicate n 0)] := by
  intro b hb
  simp only [List.mem_singleton] at hb
  subst hb
  rw [po, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), List.length_replicate]
  exact hfit

private theorem arenaMem_base0 (bs1 bs2 : List UInt8) (n : Nat)
    (hfit : bs1.length + bs2.length + n < 2 ^ 64) :
    (arenaMem [(p1, bs1), (p2 bs1.length, bs2)] ⋆
      arenaMem [(po bs1.length bs2.length, List.replicate n 0)])
      ((bs1 ++ bs2 ++ List.replicate n 0).At 0#64) := by
  have h1 := Mem.At_append_sep bs1 bs2 p1 (by omega)
  have h2 := Mem.At_append_sep (bs1 ++ bs2) (List.replicate n 0) p1
    (by rw [List.length_append, List.length_replicate]; omega)
  have haddr : p1 + BitVec.ofNat 64 (bs1 ++ bs2).length = po bs1.length bs2.length := by
    simp only [p1, po, List.length_append]
    apply BitVec.eq_of_toNat_eq; simp
  have hp2 : p1 + BitVec.ofNat 64 bs1.length = p2 bs1.length := by
    simp only [p1, p2]
    apply BitVec.eq_of_toNat_eq; simp
  have hm0 : Eq ((bs1 ++ bs2 ++ List.replicate n 0).At p1)
      ((bs1 ++ bs2 ++ List.replicate n 0).At 0#64) := rfl
  rw [h2, h1, haddr, hp2] at hm0
  simp only [arenaMem, sep_emp]
  exact sep_cast hm0 (by ac_rfl)

/-- Standard 3-buffer 6-argument `NativeAbi` (`(p1, len1, p2, len2, po, outlen)`). -/
@[expose] public def canon3BufAbi (n : Nat) : NativeAbi :=
  { args := #[.ptr 0, .len 0, .ptr 1, .len 1, .scratchPtr 0, .scratchLen 0]
    scratch := #[n]
    outs := #[⟨0, n⟩] }

private theorem nativeArgs_canon3Buf (bs1 bs2 : List UInt8) (n : Nat) :
    nativeArgs [(p1, bs1), (p2 bs1.length, bs2)] [(po bs1.length bs2.length, List.replicate n 0)]
      (canon3BufAbi n).args.toList =
    canonArgs bs1.length bs2.length n := by
  simp [canon3BufAbi, nativeArgs, evalNativeArg, canonArgs, List.getD, p2]
  rfl

private theorem arenaReadsOuts_canon3Buf {m' : Mem 64} {len1 len2 n : Nat} {outs : NativeOutputs}
    (hreads : ArenaReadsOuts m' [(po len1 len2, List.replicate n 0)] (canon3BufAbi n).outs outs) :
    ∃ out, outs = #[out] ∧ m'.loadBytes (po len1 len2) n = some out := by
  have h0 := hreads.2 0 (by simp [canon3BufAbi])
  dsimp only [canon3BufAbi, List.getD] at h0
  have hsz : outs.size = 1 := hreads.1
  let out := outs[0]'(by omega)
  have harr : outs = #[out] := by
    apply Array.ext
    · exact hsz
    · intro i hi1 hi2
      have hi0 : i = 0 := by omega
      subst hi0
      rfl
  exact ⟨out, harr, h0⟩

/-- Convert any 3-buffer `QbeCallSpec` into `Spec6At` for `Verified6.ofSpec`. -/
public theorem Spec6At.ofQbeCallSpec {U : QbeUnit} {fnNm : Sym} {n : Nat}
    {dom : NativeDom} {post : NativePost}
    (hspec : QbeCallSpec U fnNm (canon3BufAbi n) dom post) :
    ∃ body : Func [i64, i64, i64, i64, i64, i64] [i64],
      let fn : Fn := ⟨fnNm, [i64, i64, i64, i64, i64, i64], [i64], body⟩
      fn ∈ U.mod.fns ∧
      Spec6At U.env U.mod fn
        (fun bs1 bs2 n' => n' = n ∧ dom #[bs1, bs2] = true)
        (fun bs1 bs2 n' rc m' =>
          ∃ out, m'.loadBytes (po bs1.length bs2.length) n' = some out ∧
            post #[bs1, bs2] ⟨rc, #[out]⟩) := by
  rcases hspec with ⟨body, hmem, _, _, hwp⟩
  refine ⟨body, hmem, ⟨⟨rfl, rfl⟩, ?_⟩⟩
  intro bs1 bs2 n' ⟨hn', hdom⟩ hfit
  cases hn'
  have hwp0 := hwp #[bs1, bs2] hdom [(p1, bs1), (p2 bs1.length, bs2)]
    [(po bs1.length bs2.length, List.replicate n 0)]
    (arenaMatchesInputs_two bs1 bs2)
    (arenaMatchesScratch_one (po bs1.length bs2.length) n)
    (arenaNoWrap_two bs1 bs2 n hfit)
    (arenaNoWrap_one bs1.length bs2.length n hfit)
    ((bs1 ++ bs2 ++ List.replicate n 0).At 0#64)
    (arenaMem_base0 bs1 bs2 n hfit)
  rw [nativeArgs_canon3Buf] at hwp0
  unfold Func.wp at hwp0
  rcases List.mem_iff_append.mp hmem with ⟨pre, post', hsplit⟩
  have ⟨hwf, hcalls, _⟩ :=
    U.modOk.fnsOk pre ⟨fnNm, [i64, i64, i64, i64, i64, i64], [i64], body⟩ post' hsplit
  have hwpMod : LeanQbe.T.wp (Env.ofModule U.mod U.env) (rs := [i64])
      (fun (rets : Tup Val [i64]) (m' : Mem 64) => ∃ outs : NativeOutputs,
        ArenaReadsOuts m' [(po bs1.length bs2.length, List.replicate n 0)]
          (canon3BufAbi n).outs outs ∧
          post #[bs1, bs2] ⟨rets.1, outs⟩)
      (fun _ _ _ _ => False)
      (body Val Cont (canonArgs bs1.length bs2.length n))
      ((bs1 ++ bs2 ++ List.replicate n 0).At 0#64) :=
    wp_env_agree_of_callsOk
      (hwf Val (fun _ => Unit) Cont (fun _ => Unit) (canonArgs bs1.length bs2.length n)
        (Tup.units _))
      hcalls (fun g as bs hmem_g xs m Q X hg => ⟨by
        rcases List.mem_append.mp hmem_g with hp | he
        · exact List.mem_append_left _ (by
            rw [hsplit, List.map_append]; exact List.mem_append_left _ hp)
        · exact List.mem_append_right _ he, hg⟩)
      ((bs1 ++ bs2 ++ List.replicate n 0).At 0#64) hwp0
  unfold Func.wp
  exact wp_mono
    (Q' := fun (r : Tup Val [i64]) (m' : Mem 64) =>
      ∃ out, m'.loadBytes (po bs1.length bs2.length) n = some out ∧
        post #[bs1, bs2] ⟨r.1, #[out]⟩)
    (X' := fun _ _ _ _ => False)
    (fun rets m' ⟨outs, hreads, hpost⟩ => by
      obtain ⟨out, rfl, hload⟩ := arenaReadsOuts_canon3Buf hreads
      exact ⟨out, hload, hpost⟩)
    (fun _ _ _ _ h => h)
    (body Val Cont (canonArgs bs1.length bs2.length n))
    ((bs1 ++ bs2 ++ List.replicate n 0).At 0#64) hwpMod

/-- `runFastInterp` satisfies the `QbeCallSpec` postcondition `post #[bs1, bs2] ⟨rc, #[out]⟩`. -/
public theorem runFastInterp_qbeCallSpec_post {U : QbeUnit} {fnNm : Sym} {n : Nat}
    {dom : NativeDom} {post : NativePost}
    (hext : U.mod.externs = [])
    (hspec : QbeCallSpec U fnNm (canon3BufAbi n) dom post)
    {P : Prog} (hc : compile U.mod = .ok P)
    (bs1 bs2 : ByteArray)
    (hdom : dom #[bs1.data.toList, bs2.data.toList] = true)
    (hFit : bs1.size + bs2.size + n < USize.size) :
    let h := Spec6At.ofQbeCallSpec hspec
    let V := Verified6.ofSpec U.modOk hext h.choose_spec.1 h.choose_spec.2 hc
    let res := runFastInterp V bs1 bs2 n ⟨rfl, hdom⟩ hFit
    post #[bs1.data.toList, bs2.data.toList] ⟨res.1.toBitVec, #[res.2.data.toList]⟩ := by
  intro h V res
  obtain ⟨mem', m', hout, hsz, href, out, hload, hpost⟩ :=
    runFastInterp_post V bs1 bs2 n ⟨rfl, hdom⟩ hFit
  have hmemLt : mem'.size < USize.size := by omega
  have hle : bs1.size + bs2.size + n ≤ mem'.size := by omega
  have houtEq := extractOut_of_loadBytes href hmemLt hle hload
  have hres2 : res.2.data.toList = out := by
    change (runFastInterp V bs1 bs2 n ⟨rfl, hdom⟩ hFit).2.data.toList = out
    rw [hout, houtEq]
  rw [hres2]
  exact hpost

/-- Agreement between `runFastInterp` and `interpFlatCallBA` for any functional `NativeProc`
over the 3-buffer ABI `canon3BufAbi n`. -/
public theorem runFastInterp_eq_interpFlatCallBA_of_func (np : NativeProc) (n : Nat)
    (hext : np.unit.mod.externs = []) (habi : np.abi = canon3BufAbi n)
    (expected : List UInt8 → List UInt8 → NativeObs)
    (hFunc : ∀ ins obs, np.post ins obs →
      ins = #[ins.getD 0 [], ins.getD 1 []] → obs = expected (ins.getD 0 []) (ins.getD 1 []))
    {P : Prog} (hc : compile np.unit.mod = .ok P)
    (bs1 bs2 : ByteArray)
    (hdom : np.dom #[bs1.data.toList, bs2.data.toList] = true)
    (hFit : bs1.size + bs2.size + n < USize.size)
    (hArenaFit : arenaFitsList #[bs1.data.toList, bs2.data.toList] np.abi.scratch = true) :
    let hspec : QbeCallSpec np.unit np.fn (canon3BufAbi n) np.dom np.post := habi ▸ np.spec
    let h := Spec6At.ofQbeCallSpec hspec
    let V := Verified6.ofSpec np.unit.modOk hext h.choose_spec.1 h.choose_spec.2 hc
    let res := runFastInterp V bs1 bs2 n ⟨rfl, hdom⟩ hFit
    ∃ fuel obs,
      (interpFlatCallBA (FlatModule.ofModule np.unit.mod) np.fn np.abi
        (inputsToByteArrays #[bs1.data.toList, bs2.data.toList]) fuel).toCallResult = .ok obs ∧
      np.Returns #[bs1.data.toList, bs2.data.toList] obs ∧
      obs = ⟨res.1.toBitVec, #[res.2.data.toList]⟩ := by
  intro hspec h V res
  have hpostFI := runFastInterp_qbeCallSpec_post hext hspec hc bs1 bs2 hdom hFit
  have heqFI : (⟨res.1.toBitVec, #[res.2.data.toList]⟩ : NativeObs) =
      expected bs1.data.toList bs2.data.toList :=
    hFunc #[bs1.data.toList, bs2.data.toList] _ hpostFI rfl
  haveI := compile_noStackAlloc hc
  obtain ⟨fuel, obs, hcall, hret, hpostBA⟩ :=
    interpFlatCallBA_exists_of_dom (P := np) hext hdom hArenaFit
  have heqBA : obs = expected bs1.data.toList bs2.data.toList :=
    hFunc #[bs1.data.toList, bs2.data.toList] obs hpostBA rfl
  exact ⟨fuel, obs, hcall, hret, heqBA.trans heqFI.symm⟩

/-! ## 4. `Pack64` Determinism & `detOutcome` Agreement Corollaries -/

/-- `Pack64` `detOutcome` agreement for `runFastInterpPackedWith`. -/
public theorem runFastInterpPackedWith_eq_detOutcome {α : Type} (V : Verified6)
    (pp : PackedProg := V.pack64) (bs1 bs2 : ByteArray) (n : Nat)
    (hPre : V.Pre bs1.data.toList bs2.data.toList n)
    (hFit : bs1.size + bs2.size + n < USize.size)
    (k : UInt64 → ByteArray → α)
    (hTerm : ∃ fuel res m',
      interpFn V.M fuel V.fn (V.hSig.1 ▸ canonArgs bs1.size bs2.size n)
        ((bs1.data.toList ++ bs2.data.toList ++ List.replicate n 0).At 0#64) = .ok res m') :
    let args0 := V.hSig.1 ▸ canonArgs bs1.size bs2.size n
    let m0 := (bs1.data.toList ++ bs2.data.toList ++ List.replicate n 0).At 0#64
    let out := detOutcome V.M V.fn args0 m0
    ∃ mem' : ByteArray,
      runFastInterpPackedWith V pp bs1 bs2 n hPre hFit k =
        k (UInt64.ofBitVec (V.hSig.2 ▸ out.1).1) mem' ∧
      mem'.size = bs1.size + bs2.size + n ∧
      MemRefines mem' out.2 := by
  rw [runFastInterpPackedWith_eq]
  exact runFastInterpWith_eq_detOutcome V bs1 bs2 n hPre hFit k hTerm

/-- `Pack64` return-code agreement with `detOutcome` for `runFastInterpPackedRc`. -/
public theorem runFastInterpPackedRc_eq_detOutcome (V : Verified6)
    (pp : PackedProg := V.pack64) (bs1 bs2 : ByteArray) (n : Nat)
    (hPre : V.Pre bs1.data.toList bs2.data.toList n)
    (hFit : bs1.size + bs2.size + n < USize.size)
    (hTerm : ∃ fuel res m',
      interpFn V.M fuel V.fn (V.hSig.1 ▸ canonArgs bs1.size bs2.size n)
        ((bs1.data.toList ++ bs2.data.toList ++ List.replicate n 0).At 0#64) = .ok res m') :
    (runFastInterpPackedRc V pp bs1 bs2 n hPre hFit).toBitVec =
      (V.hSig.2 ▸ (detOutcome V.M V.fn (V.hSig.1 ▸ canonArgs bs1.size bs2.size n)
        ((bs1.data.toList ++ bs2.data.toList ++ List.replicate n 0).At 0#64)).1).1 := by
  rw [runFastInterpPackedRc_eq]
  exact runFastInterp_eq_detOutcome V bs1 bs2 n hPre hFit hTerm

/-- `Pack64` slice-returning `(rc, out)` agreement with `detOutcome` for `runFastInterpPacked`. -/
public theorem runFastInterpPacked_out_eq_detOutcome (V : Verified6)
    (pp : PackedProg := V.pack64) (bs1 bs2 : ByteArray) (n : Nat)
    (hPre : V.Pre bs1.data.toList bs2.data.toList n)
    (hFit : bs1.size + bs2.size + n < USize.size)
    (hTerm : ∃ fuel res m',
      interpFn V.M fuel V.fn (V.hSig.1 ▸ canonArgs bs1.size bs2.size n)
        ((bs1.data.toList ++ bs2.data.toList ++ List.replicate n 0).At 0#64) = .ok res m')
    {outBytes : List UInt8}
    (hOut : (detOutcome V.M V.fn (V.hSig.1 ▸ canonArgs bs1.size bs2.size n)
        ((bs1.data.toList ++ bs2.data.toList ++ List.replicate n 0).At 0#64)).2.loadBytes
        (po bs1.size bs2.size) n = some outBytes) :
    runFastInterpPacked V pp bs1 bs2 n hPre hFit =
      (UInt64.ofBitVec (V.hSig.2 ▸ (detOutcome V.M V.fn
          (V.hSig.1 ▸ canonArgs bs1.size bs2.size n)
          ((bs1.data.toList ++ bs2.data.toList ++ List.replicate n 0).At 0#64)).1).1,
        ⟨outBytes.toArray⟩) := by
  rw [runFastInterpPacked_eq]
  exact runFastInterp_out_eq_detOutcome V bs1 bs2 n hPre hFit hTerm hOut

/-- `Pack64` singleton determinism: `runFastInterpPackedWith` satisfies any sound `Func.wp`
postcondition `Q` on the canonical base-0 initial memory. -/
public theorem runFastInterpPackedWith_wp_unique {α : Type} {Γ' : Env} (V : Verified6)
    (pp : PackedProg := V.pack64)
    (hM' : ModuleOk Γ' V.M) (hext' : V.M.externs = [])
    (bs1 bs2 : ByteArray) (n : Nat)
    (hPre : V.Pre bs1.data.toList bs2.data.toList n)
    (hFit : bs1.size + bs2.size + n < USize.size)
    (k : UInt64 → ByteArray → α)
    {Q : Post V.fn.rs}
    (hwp : Func.wp (Env.ofModule V.M Γ') V.fn.body
      (V.hSig.1 ▸ canonArgs bs1.size bs2.size n)
      ((bs1.data.toList ++ bs2.data.toList ++ List.replicate n 0).At 0#64)
      Q (fun _ _ _ _ => False)) :
    ∃ (rc : UInt64) (mem' : ByteArray) (m' : Mem 64) (r : Tup Val V.fn.rs),
      runFastInterpPackedWith V pp bs1 bs2 n hPre hFit k = k rc mem' ∧
      mem'.size = bs1.size + bs2.size + n ∧
      MemRefines mem' m' ∧
      (V.hSig.2 ▸ r).1 = rc.toBitVec ∧
      Q r m' := by
  rw [runFastInterpPackedWith_eq]
  exact runFastInterpWith_wp_unique V hM' hext' bs1 bs2 n hPre hFit k hwp

/-- `Pack64` `QbeCallSpec` postcondition soundness for `runFastInterpPacked`. -/
public theorem runFastInterpPacked_qbeCallSpec_post {U : QbeUnit} {fnNm : Sym} {n : Nat}
    {dom : Array (List UInt8) → Bool} {post : Array (List UInt8) → NativeObs → Prop}
    (hext : U.mod.externs = [])
    (hspec : QbeCallSpec U fnNm (canon3BufAbi n) dom post)
    {P : Prog} (hc : compile U.mod = .ok P)
    (bs1 bs2 : ByteArray)
    (hdom : dom #[bs1.data.toList, bs2.data.toList] = true)
    (hFit : bs1.size + bs2.size + n < USize.size) :
    let h := Spec6At.ofQbeCallSpec hspec
    let V := Verified6.ofSpec U.modOk hext h.choose_spec.1 h.choose_spec.2 hc
    let res := runFastInterpPacked V V.pack64 bs1 bs2 n ⟨rfl, hdom⟩ hFit
    post #[bs1.data.toList, bs2.data.toList] ⟨res.1.toBitVec, #[res.2.data.toList]⟩ := by
  intro h V res
  have heq : res = runFastInterp V bs1 bs2 n ⟨rfl, hdom⟩ hFit :=
    runFastInterpPacked_eq V V.pack64 bs1 bs2 n ⟨rfl, hdom⟩ hFit
  rw [heq]
  exact runFastInterp_qbeCallSpec_post hext hspec hc bs1 bs2 hdom hFit

/-! ## 5. Zero-Output (`NativeAbi.buf2Work`) `Spec6At` & `Pack64` Bridges -/

/-- Zero-output 3-buffer 6-argument `NativeAbi` (`(p1, len1, p2, len2, pw, wlen)`, `outs := #[]`),
definitionally equal (`rfl`) to `LeanQbe.T.Exec.NativeAbi.buf2Work n`. -/
@[expose] public def buf2WorkAbi (n : Nat) : NativeAbi :=
  { args := #[.ptr 0, .len 0, .ptr 1, .len 1, .scratchPtr 0, .scratchLen 0]
    scratch := #[n]
    outs := #[] }

private theorem nativeArgs_buf2Work (bs1 bs2 : List UInt8) (n : Nat) :
    nativeArgs [(p1, bs1), (p2 bs1.length, bs2)] [(po bs1.length bs2.length, List.replicate n 0)]
      (buf2WorkAbi n).args.toList =
    canonArgs bs1.length bs2.length n := by
  simp [buf2WorkAbi, nativeArgs, evalNativeArg, canonArgs, List.getD, p2]
  rfl

private theorem arenaReadsOuts_buf2Work {m' : Mem 64} {len1 len2 n : Nat} {outs : NativeOutputs}
    (hreads : ArenaReadsOuts m' [(po len1 len2, List.replicate n 0)] (buf2WorkAbi n).outs outs) :
    outs = #[] := by
  have hsz : outs.size = 0 := hreads.1
  exact Array.ext_iff.mpr ⟨hsz, fun _ hi1 _ => by omega⟩

private theorem fn_eq_of_names_nodup_det :
    ∀ {fns : List Fn} {f1 f2 : Fn},
      (fns.map Fn.name).Nodup → f1 ∈ fns → f2 ∈ fns → f1.name = f2.name → f1 = f2
  | [], _, _, _, h1, _, _ => by cases h1
  | _ :: _, f1, f2, hnd, hf1, hf2, hnm => by
    simp only [List.map_cons, List.nodup_cons, List.mem_map, not_exists, not_and] at hnd
    rcases List.mem_cons.mp hf1 with rfl | hf1'
    · rcases List.mem_cons.mp hf2 with rfl | hf2'
      · rfl
      · exact False.elim (hnd.1 f2 hf2' hnm.symm)
    · rcases List.mem_cons.mp hf2 with rfl | hf2'
      · exact False.elim (hnd.1 f1 hf1' hnm)
      · exact fn_eq_of_names_nodup_det hnd.2 hf1' hf2' hnm

/-- Lift any zero-output `NativeAbi.buf2Work n` (`buf2WorkAbi n`) `QbeCallSpec` directly into a
`FastInterp` `Spec6At` without an intermediate `canon3BufAbi` proof (`<= std3`). -/
public theorem Spec6At.ofNativeAbiBuf2Work {U : QbeUnit} {fnNm : Sym} {n : Nat}
    {dom : NativeDom} {post : NativePost}
    (hspec : QbeCallSpec U fnNm (buf2WorkAbi n) dom post) :
    ∃ body : Func [i64, i64, i64, i64, i64, i64] [i64],
      let fn : Fn := ⟨fnNm, [i64, i64, i64, i64, i64, i64], [i64], body⟩
      fn ∈ U.mod.fns ∧
      Spec6At U.env U.mod fn
        (fun bs1 bs2 n' => n' = n ∧ dom #[bs1, bs2] = true)
        (fun bs1 bs2 _ rc _ => post #[bs1, bs2] ⟨rc, #[]⟩) := by
  rcases hspec with ⟨body, hmem, _, _, hwp⟩
  change { name := fnNm, as := [i64, i64, i64, i64, i64, i64], rs := [i64], body := body } ∈
    U.mod.fns at hmem
  refine ⟨body, hmem, ⟨⟨rfl, rfl⟩, ?_⟩⟩
  intro bs1 bs2 n' ⟨hn', hdom⟩ hfit
  cases hn'
  have hwp0 := hwp #[bs1, bs2] hdom [(p1, bs1), (p2 bs1.length, bs2)]
    [(po bs1.length bs2.length, List.replicate n 0)]
    (arenaMatchesInputs_two bs1 bs2)
    (arenaMatchesScratch_one (po bs1.length bs2.length) n)
    (arenaNoWrap_two bs1 bs2 n hfit)
    (arenaNoWrap_one bs1.length bs2.length n hfit)
    ((bs1 ++ bs2 ++ List.replicate n 0).At 0#64)
    (arenaMem_base0 bs1 bs2 n hfit)
  rw [nativeArgs_buf2Work] at hwp0
  unfold Func.wp at hwp0
  rcases List.mem_iff_append.mp hmem with ⟨pre, post', hsplit⟩
  have ⟨hwf, hcalls, _⟩ :=
    U.modOk.fnsOk pre ⟨fnNm, [i64, i64, i64, i64, i64, i64], [i64], body⟩ post' hsplit
  have hwpMod : LeanQbe.T.wp (Env.ofModule U.mod U.env) (rs := [i64])
      (fun (rets : Tup Val [i64]) (m' : Mem 64) => ∃ outs : NativeOutputs,
        ArenaReadsOuts m' [(po bs1.length bs2.length, List.replicate n 0)]
          (buf2WorkAbi n).outs outs ∧
          post #[bs1, bs2] ⟨rets.1, outs⟩)
      (fun _ _ _ _ => False)
      (body Val Cont (canonArgs bs1.length bs2.length n))
      ((bs1 ++ bs2 ++ List.replicate n 0).At 0#64) :=
    wp_env_agree_of_callsOk
      (hwf Val (fun _ => Unit) Cont (fun _ => Unit) (canonArgs bs1.length bs2.length n)
        (Tup.units _))
      hcalls (fun g as bs hmem_g xs m Q X hg => ⟨by
        rcases List.mem_append.mp hmem_g with hp | he
        · exact List.mem_append_left _ (by
            rw [hsplit, List.map_append]; exact List.mem_append_left _ hp)
        · exact List.mem_append_right _ he, hg⟩)
      ((bs1 ++ bs2 ++ List.replicate n 0).At 0#64) hwp0
  unfold Func.wp
  exact wp_mono
    (Q' := fun (r : Tup Val [i64]) (_ : Mem 64) => post #[bs1, bs2] ⟨r.1, #[]⟩)
    (X' := fun _ _ _ _ => False)
    (fun rets _ ⟨outs, hreads, hpost⟩ => by
      have hout := arenaReadsOuts_buf2Work hreads
      subst hout
      exact hpost)
    (fun _ _ _ _ h => h)
    (body Val Cont (canonArgs bs1.length bs2.length n))
    ((bs1 ++ bs2 ++ List.replicate n 0).At 0#64) hwpMod

/-- Computable-entry `Spec6At` transport for `buf2WorkAbi n` (`NativeAbi.buf2Work n`) without
`Classical.choose` (`<= std3`). -/
public theorem Spec6At.ofNativeAbiBuf2WorkAtFn {U : QbeUnit} {fnNm : Sym} {n : Nat} {fn : Fn}
    (hmemFn : fn ∈ U.mod.fns) (hnameFn : fn.name = fnNm)
    {dom : NativeDom} {post : NativePost}
    (hspec : QbeCallSpec U fnNm (buf2WorkAbi n) dom post) :
    Spec6At U.env U.mod fn
      (fun bs1 bs2 n' => n' = n ∧ dom #[bs1, bs2] = true)
      (fun bs1 bs2 _ rc _ => post #[bs1, bs2] ⟨rc, #[]⟩) := by
  obtain ⟨body, hmemEx, hspecEx⟩ := Spec6At.ofNativeAbiBuf2Work hspec
  have heq : fn = ⟨fnNm, [i64, i64, i64, i64, i64, i64], [i64], body⟩ :=
    fn_eq_of_names_nodup_det (List.nodup_append.mp U.modOk.nodup).1 hmemFn hmemEx hnameFn
  cases heq
  exact hspecEx

/-- `Pack64` zero-output `QbeCallSpec` postcondition soundness for `runFastInterpPackedRc` over
`buf2WorkAbi n` (`NativeAbi.buf2Work n`, `<= std3`). -/
public theorem runFastInterpPackedRc_buf2Work_post {U : QbeUnit} {fnNm : Sym} {n : Nat}
    {dom : NativeDom} {post : NativePost}
    (hext : U.mod.externs = [])
    (hspec : QbeCallSpec U fnNm (buf2WorkAbi n) dom post)
    {P : Prog} (hc : compile U.mod = .ok P)
    (bs1 bs2 : ByteArray)
    (hdom : dom #[bs1.data.toList, bs2.data.toList] = true)
    (hFit : bs1.size + bs2.size + n < USize.size) :
    let h := Spec6At.ofNativeAbiBuf2Work hspec
    let V := Verified6.ofSpec U.modOk hext h.choose_spec.1 h.choose_spec.2 hc
    let rc := runFastInterpPackedRc V V.pack64 bs1 bs2 n ⟨rfl, hdom⟩ hFit
    post #[bs1.data.toList, bs2.data.toList] ⟨rc.toBitVec, #[]⟩ := by
  intro h V rc
  obtain ⟨_, _, _, _, hpost⟩ :=
    runFastInterpPackedRc_post V V.pack64 bs1 bs2 n ⟨rfl, hdom⟩ hFit
  exact hpost

end LeanQbe.T.FastInterp
