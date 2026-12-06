/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.FastInterp.VibesatFiLemmas
public import LeanQbe.T.Examples.FastInterp.VibesatFiDetOrRun
public import LeanQbe.T.Examples.FastInterp.KissatFiDet
public import LeanQbe.T.Examples.Vibesat.DetReloc.Target
public import LeanQbe.T.Examples.Kissat.KissatAbiCommon
public import LeanQbe.T.Det.Frame
import LeanQbe.T.FastInterp.DetBridgeLemmas
import LeanQbe.T.FastInterp.LayoutLemmas
import LeanQbe.T.FlatLemmas
import LeanQbe.T.Logic.C0HeadStep
import LeanQbe.T.Logic.ControlComb
import LeanQbe.T.Logic.MemLemmas

/-!
# Theorem B Agreement Bridge for Vibesat FastInterp (`FastInterp.VibesatFiDet`)

Proofs only (`0` definitions, `<= std3` axioms, `0` unsafe, `0` `Amd64`/`Arm64` imports, `0` edits
to `Vibesat/` or `Kissat/`) proving that verified base-0 pure-Lean `FastInterp` execution of
`vibesat_solve_fi` computes the exact same address-independent function `F` as verified native
x86-64 and Arm64 `vibesat_solve_bytes` (parametric over any relocated acyclic Wasm guest):

1. **Wrapper Framing (`vibesatFi_detOutcome_eq_inner`):** links `vibesatFiModOf M` under
   `((vibesatFullEnv topoMod).orRun (vibesatLinkedMod topoMod))` and shows `detOutcome` matches
   inner `detOutcome (vibesatLinkedMod topoMod) fnVibesatSolveBytes` at `(16, fiInnerWorkPtr)`
   while preserving the outer `FiHdr` + `bs2` + alignment-gap frame untouched.
2. **IR & `Verified6` Theorem B Lifting (`vibesatFi_runFastInterpWith_eq_inner`,
   `vibesatFi_run_eq_irDet`):** proves zero-copy `runFastInterpWith (vibesatFi_verified6 ... hc)`
   matches `vibesat_solve_bytes_ir_det` bit-for-bit on return code `rc`, masked scalar bytes
   `maskVibesatScalars wOut` (`vibesatScalarBytesEq`), and SAT model bytes `vibesatFiObs`.
3. **Arch-Free Native Agreement (`vibesatFi_eq_native_zero_work` &
   `vibesatFiLinkedModOf_eq_native_zero_work`):** over `ArchKissatAbi` (`0` ISA imports), composes
   any `guestCert : LinkedCertScc` + `hostCert : LinkedCert vibesatHostInlMod` via
   `VibesatFiDetOrRun.vibesat_linked_solve_bytes_fnSpec_orRun`, proving every compliant native
   execution at any valid 64-aligned disjoint placement with a zero-filled workspace of length
   `cap` halts with `Solver.SolveBytesPostDual` and the EXACT SAME `rc`, scalar output bytes
   (`maskVibesatScalars wOut` / `vibesatScalarBytesEq wOut fiWork`), and SAT model bytes as our
   verified `FastInterp` run.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.FastInterp

open Std Std.Sat Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.Wasm
open LeanQbe.T.C0HeadStep
open LeanQbe.T.FastInterp
open LeanQbe.T.Examples.Kissat
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Proofs.Full
open LeanQbe.T.Examples.Kissat.DetReloc
open LeanQbe.T.Examples.Kissat.KissatCertCommon
open LeanQbe.T.Examples.Vibesat.Src
open LeanQbe.T.Examples.Vibesat.Src.Full
open LeanQbe.T.Examples.Vibesat.Src.Search
open LeanQbe.T.Examples.Vibesat.Spec
open LeanQbe.T.Examples.Vibesat.Proofs.Full
open LeanQbe.T.Examples.Vibesat.Link.Common
open LeanQbe.T.Examples.Vibesat.DetReloc

/-! ## 1. Helper Conversions & Wrapper `orRun` Framing -/

/-- Lift disjointness from `vibesatHostInlMod.fns` to `vibesatHostFns` via
`vibesatHostInlMod_names_eq`. -/
public theorem hdisj_host_of_inl {topoMod : Module}
    (hdisj : ∀ nm ∈ topoMod.fns.map Fn.name, nm ∉ vibesatHostInlMod.fns.map Fn.name) :
    ∀ nm ∈ topoMod.fns.map Fn.name, nm ∉ Full.vibesatHostFns.map Fn.name := by
  intro nm hmg hmh
  have hm' : nm ∈ vibesatHostInlMod.fns.map Fn.name := by
    rw [vibesatHostInlMod_names_eq]; exact hmh
  exact hdisj nm hmg hm'

private theorem bytesAt_get?_of_sep_vf {p : BitVec 64} {bs : List UInt8}
    {R : Mem 64 → Prop} {m : Mem 64} (hlen : bs.length ≤ 2 ^ 64)
    (hm : (bytes p bs ⋆ R) m) {i : Nat} (hi : i < bs.length) :
    m.get? (p + BitVec.ofNat 64 i) = some bs[i] := by
  rw [sep_iff] at hm
  rcases hm with ⟨_, rf, hu, hdj, rfl, _⟩
  have hnot : p + BitVec.ofNat 64 i ∉ rf := by
    intro hmr
    have hbot := Std.ExtHashMap.eq_empty_iff_forall_not_mem.mp hdj (p + BitVec.ofNat 64 i)
    rw [Std.ExtHashMap.inter_eq, Std.ExtHashMap.mem_inter_iff] at hbot
    exact hbot ⟨(mem_At_iff bs p _).mpr ⟨i, hi, rfl⟩, hmr⟩
  rw [← hu]
  change ((bs.At p).union rf)[p + BitVec.ofNat 64 i]? = _
  rw [Std.ExtHashMap.union_eq, Std.ExtHashMap.getElem?_union,
    Std.ExtHashMap.getElem?_eq_none hnot, Option.none_or,
    ← Std.ExtHashMap.get?_eq_getElem?, get?_At_idx bs p i (by omega) hlen,
    List.getElem?_eq_getElem hi]

private theorem memRefines_extract_of_bytes_vf {mem' : ByteArray} {m' : Mem 64}
    {p : BitVec 64} {bs : List UInt8} {R : Mem 64 → Prop}
    (href : MemRefines mem' m') (hsz : mem'.size < USize.size)
    (hfit : p.toNat + bs.length ≤ mem'.size)
    (hm : (bytes p bs ⋆ R) m') :
    (mem'.extract p.toNat (p.toNat + bs.length)).data.toList = bs := by
  have husize : USize.size ≤ 2 ^ 64 := USize.size_le
  have hlen64 : bs.length ≤ 2 ^ 64 := by omega
  have hex_eq : (mem'.extract p.toNat (p.toNat + bs.length)).data.toList =
      (mem'.data.toList.drop p.toNat).take bs.length := by
    rw [ByteArray.data_extract, Array.toList_extract, List.extract_eq_take_drop,
      Nat.add_sub_cancel_left]
  rw [hex_eq]
  have hlen_ex : ((mem'.data.toList.drop p.toNat).take bs.length).length = bs.length := by
    rw [List.length_take, List.length_drop, Array.length_toList]
    change min bs.length (mem'.size - p.toNat) = bs.length
    omega
  apply List.ext_getElem hlen_ex
  intro i hi1 hi2
  rw [List.getElem_take, List.getElem_drop]
  have hget : m'.get? (p + BitVec.ofNat 64 i) = some (bs[i]'hi2) :=
    bytesAt_get?_of_sep_vf hlen64 hm hi2
  obtain ⟨hlt, hbyte⟩ := href (p + BitVec.ofNat 64 i) (bs[i]'hi2) hget
  have htoNat : (p + BitVec.ofNat 64 i).toNat = p.toNat + i := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
      Nat.mod_eq_of_lt (by omega)]
  have hlt1 : p.toNat + i < mem'.data.size := by
    change p.toNat + i < mem'.size; omega
  have hidx : mem'.data.toList[p.toNat + i]'(by
      rw [Array.length_toList]; exact hlt1) =
      mem'[((p + BitVec.ofNat 64 i).toNat)]'hlt := by
    change mem'.data[p.toNat + i]'hlt1 = mem'.data[(p + BitVec.ofNat 64 i).toNat]'hlt
    congr 1; exact htoNat.symm
  exact hidx.trans hbyte

private theorem bytes_join_sep_vf {p : BitVec 64} {xs ys : List UInt8}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hlen : xs.length + ys.length ≤ 2 ^ 64)
    (hm : (bytes p xs ⋆ bytes (p + BitVec.ofNat 64 xs.length) ys ⋆ R) m) :
    (bytes p (xs ++ ys) ⋆ R) m := by
  have happ : Eq ((xs ++ ys).At p) = Eq (xs.At p) ⋆ Eq (ys.At (p + BitVec.ofNat 64 xs.length)) :=
    Mem.At_append_sep xs ys p hlen
  unfold bytes at hm ⊢
  rw [happ]
  exact sep_cast hm (by ac_rfl)

private theorem vibesatFi_orRun_moduleOk_of {topoMod M : Module}
    (hM : ModuleOk ((vibesatFullEnv topoMod).orRun (vibesatLinkedMod topoMod)) M)
    (hEx : M.exits = []) (hFresh : "vibesat_solve_fi" ∉ M.names)
    (hSig : vibesatSolveBytesExtern.sig ∈ M.sigs) :
    ∃ Γ_det : Env,
      ModuleOk Γ_det (vibesatFiModOf M) ∧
      ∀ (bs1 bs2 : List UInt8) (n : Nat) (Q : Post [i64]),
        16 ≤ bs1.length → fiInnerWorkPad bs1.length bs2.length ≤ n →
        bs1.length + bs2.length + n < 2 ^ 64 →
        ((vibesatFullEnv topoMod).orRun (vibesatLinkedMod topoMod))
          "vibesat_solve_bytes" [i64, i64, i64, i64, i64] [i64]
          (fiInnerInPtr, BitVec.ofNat 64 (bs1.length - 16),
            fiInnerWorkPtr bs1.length bs2.length,
            BitVec.ofNat 64 (fiInnerWorkCap bs1.length bs2.length n),
            readU64LE bs1 0, ())
          ((bs1 ++ bs2 ++ List.replicate n 0).At 0#64) Q (fun _ _ _ _ => False) →
        Func.wp (Env.ofModule (vibesatFiModOf M) Γ_det) vibesat_solve_fi.body
          (canonArgs bs1.length bs2.length n)
          ((bs1 ++ bs2 ++ List.replicate n 0).At 0#64) Q (fun _ _ _ _ => False) := by
  let Γ_base := (vibesatFullEnv topoMod).orRun (vibesatLinkedMod topoMod)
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
          Γ_base "vibesat_solve_bytes" [i64, i64, i64, i64, i64] [i64]
            (fiInnerInPtr, BitVec.ofNat 64 (bs1.length - 16), fiAlign64Bv po,
              BitVec.ofNat 64 (n.toNat - fiAlign64PadNat po.toNat),
              readU64LE bs1 0, ()) m Q X)
  let Γ_det := linkEntryEnv M Γ_base vibesat_solve_fi vibesatSolveBytesExtern entrySpec
  have hOk : ModuleOk Γ_det (vibesatFiModOf M) := by
    refine moduleOk_linkEntry hM hEx hFresh hSig vibesat_solve_fi_wf vibesat_solve_fi_callsOk ?_
    rintro ⟨p1, len1, p2, len2, po, n, ⟨⟩⟩ m Q X ⟨bs1, R, rfl, rfl, h3, h4, h5, h6, h7⟩
    exact vibesat_solve_fi_wp_pass _ bs1 p2 len2 po n R m Q X h3 h4 h5 h6 fun h16 hpad =>
      fiEntryWrapEnv_has_ext vibesat_solve_fi vibesatSolveBytesExtern entrySpec _ _ m Q X
        (h7 h16 hpad)
  refine ⟨Γ_det, hOk, fun bs1 bs2 n Q h16 hpad hfit hInner => ?_⟩
  have hMem : vibesat_solve_fi ∈ (vibesatFiModOf M).fns :=
    entry_mem_linkEntry M vibesat_solve_fi vibesatSolveBytesExtern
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
    · intro _ _
      rw [hpo, hn, hpo_eq]
      exact hInner
  exact hOk.ofModule.wp_mem hMem
    ⟨List.mem_append_left _ (List.mem_map_of_mem hMem), linkEntryEnv_entry hsp⟩

private theorem vibesatFi_inner_runEnv_framed {wm : WModule} (hv : validateModule wm = true)
    {topoMod : Module} (hsub : ∀ f ∈ topoMod.fns, f ∈ (lowerModule wm).fns)
    (hacyc : topoMod.checkAcyclic = true) (hext : topoMod.externs = [])
    (hexits : topoMod.exits = [])
    {wf : WFunc} (hwf : wf ∈ wm.funcs) (hnm : wf.name = "vibesat_wasm_xorgauss")
    (hmem : wm.memory.isSome = true)
    (hty : (wm.types[wf.typeIdx]?).getD {} =
      { params := [WValTy.i32, WValTy.i32, WValTy.i32], results := [WValTy.i32] })
    (hfEntry : lowerFn wm wf ∈ topoMod.fns)
    (hdisj : ∀ nm ∈ topoMod.fns.map Fn.name, nm ∉ Full.vibesatHostFns.map Fn.name)
    {bs1 bs2 : List UInt8} {n : Nat}
    (h16 : 16 ≤ bs1.length) (hpad : fiInnerWorkPad bs1.length bs2.length ≤ n)
    (h56 : bs1.length + bs2.length + n < 2 ^ 56) :
    let cnf := FiHdr.payload bs1
    let pad := fiInnerWorkPad bs1.length bs2.length
    let w := fiInnerWorkPtr bs1.length bs2.length
    let cap := fiInnerWorkCap bs1.length bs2.length n
    let fuel := readU64LE bs1 0
    let m_sub := (cnf.At fiInnerInPtr).union ((List.replicate cap 0).At w)
    let res := detOutcome (vibesatLinkedMod topoMod) fnVibesatSolveBytes
      (fiInnerInPtr, BitVec.ofNat 64 cnf.length, w, BitVec.ofNat 64 cap, fuel, ()) m_sub
    let F_outer : Mem 64 → Prop :=
      bytes 0#64 (bs1.take 16) ⋆ bytes (fiPtr2 bs1.length) bs2 ⋆
        bytes (fiPtrOut bs1.length bs2.length) (List.replicate pad 0)
    ∃ m_full' : Mem 64,
      (Eq res.2 ⋆ F_outer) m_full' ∧
      ((vibesatFullEnv topoMod).orRun (vibesatLinkedMod topoMod))
        "vibesat_solve_bytes" [i64, i64, i64, i64, i64] [i64]
        (fiInnerInPtr, BitVec.ofNat 64 (bs1.length - 16), w, BitVec.ofNat 64 cap, fuel, ())
        ((bs1 ++ bs2 ++ List.replicate n 0).At 0#64)
        (fun r m' => r = res.1 ∧ m' = m_full') (fun _ _ _ _ => False) := by
  intro cnf pad w cap fuel m_sub res F_outer
  have hcnf_len : cnf.length = bs1.length - 16 := by simp [cnf, FiHdr.payload, fiHdrSize]
  have hbuf := kissatFi_inner_detBuffersOk h16 hpad h56
  have hdj := kissatFi_inner_disjointBytes h16 h56
  have hbuf' : DetBuffersOk fiInnerInPtr w cnf.length (List.replicate cap (0 : UInt8)).length := by
    rw [hcnf_len, List.length_replicate]; exact hbuf
  have hdj' : DisjointBytes fiInnerInPtr cnf.length w (List.replicate cap (0 : UInt8)).length := by
    rw [hcnf_len, List.length_replicate]; exact hdj
  have hm_sep : Solver.solveBytesMem fiInnerInPtr w cnf cap m_sub :=
    sep_iff.mpr ⟨_, _, rfl,
      bytes_At_inter_empty hbuf'.in_fit (by simpa using hbuf'.work_fit) (by simpa using hdj'),
      rfl, ⟨List.replicate cap 0, List.length_replicate, rfl⟩⟩
  have hFull := vibesatLinkedMod_moduleOk hv hsub hacyc hext hexits hwf hnm hmem hty hfEntry hdisj
  have hQ_sub : vibesatFullEnv topoMod "vibesat_solve_bytes" [i64, i64, i64, i64, i64] [i64]
      (fiInnerInPtr, BitVec.ofNat 64 cnf.length, w, BitVec.ofNat 64 cap, fuel, ()) m_sub
      (fun _ _ => True) (fun _ _ _ _ => False) :=
    Or.inr (vibesat_solve_bytes_dual_intro hbuf'.in_fit (by simpa using hbuf'.work_fit)
      (by rw [sep_emp]; exact hm_sep) (fun _ _ _ _ _ _ _ => trivial))
  obtain ⟨_, fuel_v, hrun_sub⟩ :=
    detOutcome_spec hFull rfl (fnVibesatSolveBytes_mem (topoMod := topoMod)) hQ_sub
  have hF := kissatFi_inner_frame_split h16 hpad h56
  obtain ⟨m_full', hrun_full, hF'⟩ := interpFn_frame_sep hF hrun_sub
  refine ⟨m_full', hF', Or.inr ?_⟩
  rw [← hcnf_len]
  refine ⟨fnVibesatSolveBytes.body, fuel_v, .ok res.1 m_full',
    lookupFn_of_mem hFull.nodup (fnVibesatSolveBytes_mem (topoMod := topoMod)), hrun_full,
    (fun h => by cases h), ⟨rfl, rfl⟩⟩

/-- **IR-Level Wrapper Framing Theorem (`vibesatFi_detOutcome_eq_inner`)**: for any module `M`
soundly implementing `(vibesatFullEnv topoMod).orRun (vibesatLinkedMod topoMod)` (in particular
`M = vibesatLinkedMod topoMod`), running `vibesat_solve_fi` at canonical base-0 yields the exact
return value and inner post-heap of `detOutcome (vibesatLinkedMod topoMod) fnVibesatSolveBytes` at
`(inPtr = 16, workPtr = fiInnerWorkPtr len1 len2, cap = n - pad)`, with the outer `FiHdr` + `bs2`
+ alignment-gap frame preserved untouched. -/
public theorem vibesatFi_detOutcome_eq_inner {wm : WModule} (hv : validateModule wm = true)
    {topoMod : Module} (hsub : ∀ f ∈ topoMod.fns, f ∈ (lowerModule wm).fns)
    (hacyc : topoMod.checkAcyclic = true) (hext : topoMod.externs = [])
    (hexits : topoMod.exits = [])
    {wf : WFunc} (hwf : wf ∈ wm.funcs) (hnm : wf.name = "vibesat_wasm_xorgauss")
    (hmem : wm.memory.isSome = true)
    (hty : (wm.types[wf.typeIdx]?).getD {} =
      { params := [WValTy.i32, WValTy.i32, WValTy.i32], results := [WValTy.i32] })
    (hfEntry : lowerFn wm wf ∈ topoMod.fns)
    (hdisj : ∀ nm ∈ topoMod.fns.map Fn.name, nm ∉ Full.vibesatHostFns.map Fn.name)
    {M : Module}
    (hM : ModuleOk ((vibesatFullEnv topoMod).orRun (vibesatLinkedMod topoMod)) M)
    (hExt : M.externs = []) (hEx : M.exits = [])
    (hFresh : "vibesat_solve_fi" ∉ M.names)
    (hSig : vibesatSolveBytesExtern.sig ∈ M.sigs)
    (bs1 bs2 : List UInt8) (n : Nat)
    (h16 : 16 ≤ bs1.length) (hpad : fiInnerWorkPad bs1.length bs2.length ≤ n)
    (h56 : bs1.length + bs2.length + n < 2 ^ 56) :
    let cnf := FiHdr.payload bs1
    let pad := fiInnerWorkPad bs1.length bs2.length
    let w := fiInnerWorkPtr bs1.length bs2.length
    let cap := fiInnerWorkCap bs1.length bs2.length n
    let fuel := readU64LE bs1 0
    let m_sub := (cnf.At fiInnerInPtr).union ((List.replicate cap 0).At w)
    let inner := detOutcome (vibesatLinkedMod topoMod) fnVibesatSolveBytes
      (fiInnerInPtr, BitVec.ofNat 64 cnf.length, w, BitVec.ofNat 64 cap, fuel, ()) m_sub
    let outer := detOutcome (vibesatFiModOf M) vibesat_solve_fi
      (canonArgs bs1.length bs2.length n) ((bs1 ++ bs2 ++ List.replicate n 0).At 0#64)
    let F_outer : Mem 64 → Prop :=
      bytes 0#64 (bs1.take 16) ⋆ bytes (fiPtr2 bs1.length) bs2 ⋆
        bytes (fiPtrOut bs1.length bs2.length) (List.replicate pad 0)
    outer.1 = inner.1 ∧ (Eq inner.2 ⋆ F_outer) outer.2 := by
  intro cnf pad w cap fuel m_sub inner outer F_outer
  obtain ⟨Γ_det, hOk, hwp_of⟩ := vibesatFi_orRun_moduleOk_of hM hEx hFresh hSig
  obtain ⟨m_full', hF', hInner⟩ := vibesatFi_inner_runEnv_framed hv hsub hacyc hext hexits hwf hnm
    hmem hty hfEntry hdisj h16 hpad h56
  have hwp := hwp_of bs1 bs2 n (fun r m' => r = inner.1 ∧ m' = m_full') h16 hpad (by omega) hInner
  have hMem : vibesat_solve_fi ∈ (vibesatFiModOf M).fns :=
    entry_mem_linkEntry M vibesat_solve_fi vibesatSolveBytesExtern
  obtain ⟨f_fi, r_fi, m_fi', hrun_fi, hr_eq, hm_eq⟩ :=
    interpFn_terminates_of_wp hOk (by simpa [vibesatFiModOf, linkEntry_externs] using hExt)
      hMem hwp
  have hdet := detOutcome_eq_of_interpFn hrun_fi
  change outer = (r_fi, m_fi') at hdet
  rw [hdet, hr_eq, hm_eq]
  exact ⟨rfl, hF'⟩

/-! ## 2. Composition with `Verified6` & `vibesat_solve_bytes_ir_det` -/

private theorem vibesatFi_inner_post_bytes {topoMod : Module}
    {F : List UInt8 → List UInt8 → BitVec 64 → BitVec 64 × List UInt8 × List UInt8}
    (hF_ir : ∀ (inPtr workPtr fuel : BitVec 64) (cnfBytes workInit : List UInt8) (m : Mem 64),
      DetBuffersOk inPtr workPtr cnfBytes.length workInit.length →
      (bytes inPtr cnfBytes ⋆ bytes workPtr workInit) m →
      let obs := F cnfBytes workInit fuel
      let res := detOutcome (vibesatLinkedMod topoMod) fnVibesatSolveBytes
        (inPtr, BitVec.ofNat 64 cnfBytes.length, workPtr, BitVec.ofNat 64 workInit.length,
          fuel, ()) m
      res.1 = (obs.1, ()) ∧
      ∃ workOut : List UInt8, workOut.length = workInit.length ∧
        (bytes inPtr cnfBytes ⋆ bytes workPtr workOut) res.2 ∧
        vibesatScalarBytesEq workOut obs.2.2 ∧
        (obs.1 = 10#64 → extractSolverModel workPtr workOut = obs.2.1))
    {bs1 bs2 : List UInt8} {n : Nat}
    (h16 : 16 ≤ bs1.length) (hpad : fiInnerWorkPad bs1.length bs2.length ≤ n)
    (h56 : bs1.length + bs2.length + n < 2 ^ 56) :
    let cnf := FiHdr.payload bs1
    let w := fiInnerWorkPtr bs1.length bs2.length
    let cap := fiInnerWorkCap bs1.length bs2.length n
    let fuel := readU64LE bs1 0
    let m_sub := (cnf.At fiInnerInPtr).union ((List.replicate cap 0).At w)
    let inner := detOutcome (vibesatLinkedMod topoMod) fnVibesatSolveBytes
      (fiInnerInPtr, BitVec.ofNat 64 cnf.length, w, BitVec.ofNat 64 cap, fuel, ()) m_sub
    let obs := F cnf (List.replicate cap 0) fuel
    inner.1 = (obs.1, ()) ∧
    ∃ wOut : List UInt8,
      wOut.length = cap ∧
      (bytes fiInnerInPtr cnf ⋆ bytes w wOut) inner.2 ∧
      vibesatScalarBytesEq wOut obs.2.2 ∧
      maskVibesatScalars wOut = maskVibesatScalars obs.2.2 ∧
      (obs.1 = 10#64 → extractSolverModel w wOut = obs.2.1) := by
  intro cnf w cap fuel m_sub inner obs
  have hcnf_len : cnf.length = bs1.length - 16 := by simp [cnf, FiHdr.payload, fiHdrSize]
  have hbuf := kissatFi_inner_detBuffersOk h16 hpad h56
  have hdj := kissatFi_inner_disjointBytes h16 h56
  have hbuf' : DetBuffersOk fiInnerInPtr w cnf.length (List.replicate cap (0 : UInt8)).length := by
    rw [hcnf_len, List.length_replicate]; exact hbuf
  have hdj' : DisjointBytes fiInnerInPtr cnf.length w (List.replicate cap (0 : UInt8)).length := by
    rw [hcnf_len, List.length_replicate]; exact hdj
  have hm_sub_sep : (bytes fiInnerInPtr cnf ⋆ bytes w (List.replicate cap (0 : UInt8))) m_sub :=
    sep_iff.mpr ⟨_, _, rfl,
      bytes_At_inter_empty hbuf'.in_fit (by simpa using hbuf'.work_fit) hdj', rfl, rfl⟩
  have hr := hF_ir fiInnerInPtr w fuel cnf (List.replicate cap (0 : UInt8)) m_sub hbuf' hm_sub_sep
  dsimp only at hr
  rw [List.length_replicate] at hr
  rcases hr with ⟨hr1, wOut, hwl, hm_cw, hsc, hmod⟩
  refine ⟨hr1, wOut, hwl, hm_cw, hsc, vibesatScalarBytesEq_iff_mask.mp hsc, hmod⟩

/-- Core `Verified6` Theorem B bridge for any `V : Verified6` wrapping `vibesat_solve_fi` over
`vibesatLinkedMod topoMod`: given any function `F` witnessing `vibesat_solve_bytes_ir_det`,
zero-copy `runFastInterpWith V` yields `(rc, mem')` whose inner workspace slice `wOut` at
`[w, w + cap)` matches `F (FiHdr.payload bs1) (replicate cap 0) fuel` bit-for-bit on `rc`,
`vibesatScalarBytesEq`, `maskVibesatScalars`, and `extractSolverModel` / `vibesatFiObs`. -/
public theorem vibesatFi_runFastInterpWith_eq_inner {α : Type} {wm : WModule}
    (hv : validateModule wm = true)
    {topoMod : Module} (hsub : ∀ f ∈ topoMod.fns, f ∈ (lowerModule wm).fns)
    (hacyc : topoMod.checkAcyclic = true) (hext : topoMod.externs = [])
    (hexits : topoMod.exits = [])
    {wf : WFunc} (hwf : wf ∈ wm.funcs) (hnm : wf.name = "vibesat_wasm_xorgauss")
    (hmem : wm.memory.isSome = true)
    (hty : (wm.types[wf.typeIdx]?).getD {} =
      { params := [WValTy.i32, WValTy.i32, WValTy.i32], results := [WValTy.i32] })
    (hfEntry : lowerFn wm wf ∈ topoMod.fns)
    (hdisj : ∀ nm ∈ topoMod.fns.map Fn.name, nm ∉ Full.vibesatHostFns.map Fn.name)
    {M : Module}
    (hM : ModuleOk ((vibesatFullEnv topoMod).orRun (vibesatLinkedMod topoMod)) M)
    (hExt : M.externs = []) (hEx : M.exits = [])
    (hFresh : "vibesat_solve_fi" ∉ M.names)
    (hSig : vibesatSolveBytesExtern.sig ∈ M.sigs)
    {F : List UInt8 → List UInt8 → BitVec 64 → BitVec 64 × List UInt8 × List UInt8}
    (hF_ir : ∀ (inPtr workPtr fuel : BitVec 64) (cnfBytes workInit : List UInt8) (m : Mem 64),
      DetBuffersOk inPtr workPtr cnfBytes.length workInit.length →
      (bytes inPtr cnfBytes ⋆ bytes workPtr workInit) m →
      let obs := F cnfBytes workInit fuel
      let res := detOutcome (vibesatLinkedMod topoMod) fnVibesatSolveBytes
        (inPtr, BitVec.ofNat 64 cnfBytes.length, workPtr, BitVec.ofNat 64 workInit.length,
          fuel, ()) m
      res.1 = (obs.1, ()) ∧
      ∃ workOut : List UInt8, workOut.length = workInit.length ∧
        (bytes inPtr cnfBytes ⋆ bytes workPtr workOut) res.2 ∧
        vibesatScalarBytesEq workOut obs.2.2 ∧
        (obs.1 = 10#64 → extractSolverModel workPtr workOut = obs.2.1))
    (V : Verified6) (hVM : V.M = vibesatFiModOf M) (hVfn : V.fn = vibesat_solve_fi)
    (bs1 bs2 : ByteArray) (n : Nat)
    (hPre : V.Pre bs1.data.toList bs2.data.toList n)
    (h16 : 16 ≤ bs1.size) (hpad : fiInnerWorkPad bs1.size bs2.size ≤ n)
    (h56 : bs1.size + bs2.size + n < 2 ^ 56)
    (hFit : bs1.size + bs2.size + n < USize.size)
    (k : UInt64 → ByteArray → α) :
    let cnf := FiHdr.payload bs1.data.toList
    let pad := fiInnerWorkPad bs1.size bs2.size
    let w := fiInnerWorkPtr bs1.size bs2.size
    let wNat := fiInnerWorkPtrNat bs1.size bs2.size
    let cap := fiInnerWorkCap bs1.size bs2.size n
    let fuel := readU64LE bs1.data.toList 0
    let obs := F cnf (List.replicate cap 0) fuel
    ∃ (rc : UInt64) (mem' : ByteArray) (wOut : List UInt8),
      runFastInterpWith V bs1 bs2 n hPre hFit k = k rc mem' ∧
      mem'.size = bs1.size + bs2.size + n ∧
      wOut.length = cap ∧
      (mem'.extract wNat (wNat + cap)).data.toList = wOut ∧
      (extractOut bs1.size bs2.size n mem').data.toList = List.replicate pad 0 ++ wOut ∧
      rc.toBitVec = obs.1 ∧
      vibesatScalarBytesEq wOut obs.2.2 ∧
      maskVibesatScalars wOut = maskVibesatScalars obs.2.2 ∧
      (obs.1 = 10#64 → extractSolverModel w wOut = obs.2.1) ∧
      (vibesatFiObs bs1.size bs2.size rc (extractOut bs1.size bs2.size n mem')).rc.toBitVec =
        obs.1 ∧
      (vibesatFiObs bs1.size bs2.size rc
        (extractOut bs1.size bs2.size n mem')).model.data.toList =
        (if obs.1 == 10#64 then obs.2.1 else []) := by
  rcases V with ⟨M_v, P_v, fn_v, idx_v, info_v, Pre_v, Post_v, hComp_v, hfn_v, hSig_v,
    hFind_v, hEntry_v, hHalts_v, hSound_v⟩
  dsimp only at hVM hVfn hPre
  subst hVM; subst hVfn
  intro cnf pad w wNat cap fuel obs
  have hl1 : bs1.data.toList.length = bs1.size := Array.length_toList
  have hl2 : bs2.data.toList.length = bs2.size := Array.length_toList
  have h16L : 16 ≤ bs1.data.toList.length := hl1 ▸ h16
  have hpadL : fiInnerWorkPad bs1.data.toList.length bs2.data.toList.length ≤ n :=
    hl1 ▸ hl2 ▸ hpad
  have h56L : bs1.data.toList.length + bs2.data.toList.length + n < 2 ^ 56 :=
    hl1 ▸ hl2 ▸ h56
  obtain ⟨Γ_det, hOk, hwp_of⟩ := vibesatFi_orRun_moduleOk_of hM hEx hFresh hSig
  obtain ⟨m_full', hF', hInner⟩ := vibesatFi_inner_runEnv_framed hv hsub hacyc hext hexits hwf
    hnm hmem hty hfEntry hdisj h16L hpadL h56L
  obtain ⟨hr1, wOut, hw_len, hm_cw, hsc, hmask, hmod⟩ :=
    vibesatFi_inner_post_bytes hF_ir h16L hpadL h56L
  have hcap_eq : fiInnerWorkCap bs1.data.toList.length bs2.data.toList.length n = cap := by
    rw [hl1, hl2]
  have hw_eq : fiInnerWorkPtr bs1.data.toList.length bs2.data.toList.length = w := by
    rw [hl1, hl2]
  have hpad_eq : fiInnerWorkPad bs1.data.toList.length bs2.data.toList.length = pad := by
    rw [hl1, hl2]
  rw [hcap_eq] at hw_len hsc hmask
  rw [hcap_eq, hw_eq] at hm_cw hr1 hmod
  let innerRes := detOutcome (vibesatLinkedMod topoMod) fnVibesatSolveBytes
    (fiInnerInPtr, BitVec.ofNat 64 cnf.length, w, BitVec.ofNat 64 cap, fuel, ())
    ((cnf.At fiInnerInPtr).union ((List.replicate cap 0).At w))
  have hwp0 := hwp_of bs1.data.toList bs2.data.toList n
    (fun r m' => r = innerRes.1 ∧ m' = m_full') h16L hpadL (by omega)
    (by simpa only [hcap_eq, hw_eq] using hInner)
  rw [hl1, hl2] at hwp0
  have hExt' : (vibesatFiModOf M).externs = [] := hExt
  let V' : Verified6 :=
    ⟨vibesatFiModOf M, P_v, vibesat_solve_fi, idx_v, info_v, Pre_v, Post_v, hComp_v, hfn_v,
      hSig_v, hFind_v, hEntry_v, hHalts_v, hSound_v⟩
  obtain ⟨rc, mem', m', r, hrun, hsz, href, hrc_r, hr_eq, hm_eq⟩ :=
    runFastInterpWith_wp_unique V' hOk hExt' bs1 bs2 n hPre hFit k hwp0
  rw [hm_eq] at href
  have hrc_eq : rc.toBitVec = obs.1 := by
    have h1 : rc.toBitVec = r.1 := hrc_r.symm
    have h2 : r.1 = innerRes.1.1 := congrArg Prod.fst hr_eq
    have h3 : innerRes.1.1 = obs.1 := congrArg Prod.fst hr1
    exact h1.trans (h2.trans h3)
  have hF'_sz : (Eq innerRes.2 ⋆
      (bytes 0#64 (bs1.data.toList.take 16) ⋆ bytes (fiPtr2 bs1.size) bs2.data.toList ⋆
        bytes (fiPtrOut bs1.size bs2.size) (List.replicate pad 0))) m_full' := by
    simpa only [hl1, hl2, hcap_eq, hw_eq, hpad_eq] using hF'
  have hm_all : ((bytes fiInnerInPtr cnf ⋆ bytes w wOut) ⋆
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
        bytes fiInnerInPtr cnf)) m_full' := by
    have hm_flat : (bytes (fiPtrOut bs1.size bs2.size) (List.replicate pad 0) ⋆ bytes w wOut ⋆
        (bytes 0#64 (bs1.data.toList.take 16) ⋆ bytes (fiPtr2 bs1.size) bs2.data.toList ⋆
          bytes fiInnerInPtr cnf)) m_full' :=
      sep_cast hm_all (by ac_rfl)
    exact bytes_join_sep_vf (by rw [List.length_replicate, hw_len]; omega)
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
        bytes fiInnerInPtr cnf)) m_full' :=
    sep_cast hm_all (by ac_rfl)
  have hex_w : (mem'.extract wNat (wNat + cap)).data.toList = wOut := by
    have h0 := memRefines_extract_of_bytes_vf href (by omega)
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
  have hobs_list := kissatFiObs_eq_list bs1.size bs2.size rc (extractOut bs1.size bs2.size n mem')
  have hdrop_wOut : vibesatFiInnerWork bs1.size bs2.size
      (extractOut bs1.size bs2.size n mem').data.toList = wOut := by
    unfold vibesatFiInnerWork kissatFiInnerWork
    rw [hex_out, List.drop_append_of_le_length (by rw [List.length_replicate]; exact Nat.le_refl _)]
    simp [pad]
  have hobs_mod : (vibesatFiObs bs1.size bs2.size rc
      (extractOut bs1.size bs2.size n mem')).model.data.toList =
      (if obs.1 == 10#64 then obs.2.1 else []) := by
    change (kissatFiObs bs1.size bs2.size rc
        (extractOut bs1.size bs2.size n mem')).model.data.toList = _
    rw [hobs_list.2]
    change (kissatFiObsList bs1.size bs2.size rc.toBitVec
      (extractOut bs1.size bs2.size n mem').data.toList).2 = _
    unfold kissatFiObsList kissatFiExtractModel
    rw [show kissatFiInnerWork bs1.size bs2.size
        (extractOut bs1.size bs2.size n mem').data.toList = wOut from hdrop_wOut,
      hrc_eq]
    by_cases h10 : (obs.1 == 10#64) = true
    · simp only [h10, ↓reduceIte]
      exact hmod (beq_iff_eq.mp h10)
    · simp only [h10, Bool.false_eq_true, ↓reduceIte]
  refine ⟨rc, mem', wOut, hrun, hsz, hw_len, hex_w, hex_out, hrc_eq, hsc, hmask, hmod, ?_, hobs_mod⟩
  rw [show (vibesatFiObs bs1.size bs2.size rc (extractOut bs1.size bs2.size n mem')).rc =
    (kissatFiObs bs1.size bs2.size rc (extractOut bs1.size bs2.size n mem')).rc from rfl,
    hobs_list.1]
  exact hrc_eq

/-- **Theorem B `FastInterp` <-> `vibesat_solve_bytes_ir_det` (`vibesatFi_run_eq_irDet`)**:
for any relocated acyclic Wasm guest `topoMod`, there exists ONE pure placement-independent
function `F` (from `vibesat_solve_bytes_ir_det`) such that:
1. Every compliant QBE-IR execution of `vibesat_solve_bytes` at any valid `(inPtr, workPtr)`
   matches `F cnfBytes workInit fuel`; AND
2. For every runtime-compiled `hc : FastInterp.compile (vibesatFiModOf (vibesatLinkedMod topoMod))
   = .ok prog`, zero-copy `runFastInterpWith (vibesatFi_verified6 ... hc)` computes the EXACT SAME
   `rc`, scalar output bytes (`maskVibesatScalars`), and SAT model bytes as
   `F cnf (List.replicate cap 0) fuel`! -/
public theorem vibesatFi_run_eq_irDet {cfg : WNormConfig} {bs : ByteArray}
    {wm : WModule} {qm topoMod : Module}
    {guestTbl : SigTable} {guestHints : Sym → BlockHints}
    (hdec : decodeNormalizeAndLowerWasm cfg bs = Except.ok (wm, qm))
    (hsub : ∀ f ∈ topoMod.fns, f ∈ qm.fns)
    (hacyc : topoMod.checkAcyclic = true) (hext : topoMod.externs = [])
    (hexits : topoMod.exits = [])
    {wf : WFunc} (hwf : wf ∈ wm.funcs) (hnm : wf.name = "vibesat_wasm_xorgauss")
    (hmem : wm.memory.isSome = true)
    (hty : (wm.types[wf.typeIdx]?).getD {} =
      { params := [WValTy.i32, WValTy.i32, WValTy.i32], results := [WValTy.i32] })
    (hfEntry : lowerFn wm wf ∈ topoMod.fns)
    (hdisj : ∀ nm ∈ topoMod.fns.map Fn.name, nm ∉ vibesatHostInlMod.fns.map Fn.name)
    (hGuestEntrySig : guestTbl.lookup "vibesat_wasm_xorgauss" = some vibesatWasmExtRelocSig)
    (hGuestReloc : fnsRelocChecked vibesatRelocCfg guestTbl guestHints topoMod.fns = true)
    (hFresh : "vibesat_solve_fi" ∉ topoMod.fns.map Fn.name) :
    ∃ F : List UInt8 → List UInt8 → BitVec 64 → BitVec 64 × List UInt8 × List UInt8,
      (∀ (inPtr workPtr fuel : BitVec 64) (cnfBytes workInit : List UInt8) (m : Mem 64),
        DetBuffersOk inPtr workPtr cnfBytes.length workInit.length →
        (bytes inPtr cnfBytes ⋆ bytes workPtr workInit) m →
        let obs := F cnfBytes workInit fuel
        let res := detOutcome (vibesatLinkedMod topoMod) fnVibesatSolveBytes
          (inPtr, BitVec.ofNat 64 cnfBytes.length, workPtr, BitVec.ofNat 64 workInit.length,
            fuel, ()) m
        res.1 = (obs.1, ()) ∧
        ∃ workOut : List UInt8, workOut.length = workInit.length ∧
          (bytes inPtr cnfBytes ⋆ bytes workPtr workOut) res.2 ∧
          vibesatScalarBytesEq workOut obs.2.2 ∧
          (obs.1 = 10#64 → extractSolverModel workPtr workOut = obs.2.1)) ∧
      (∀ {α : Type} {prog : Prog}
          (hc : FastInterp.compile (vibesatFiModOf (vibesatLinkedMod topoMod)) = .ok prog)
          (bs1 bs2 : ByteArray) (n : Nat),
          16 ≤ bs1.size → fiInnerWorkPad bs1.size bs2.size ≤ n →
          bs1.size + bs2.size + n < 2 ^ 56 →
          ∀ (hFit : bs1.size + bs2.size + n < USize.size)
            (k : UInt64 → ByteArray → α),
          let hv := (decodeNormalizeAndLowerWasm_ok hdec).1
          let hqm := (decodeNormalizeAndLowerWasm_ok hdec).2
          let hdisj_h := hdisj_host_of_inl hdisj
          let V := vibesatFi_verified6 hv (fun f hf => hqm ▸ hsub f hf) hacyc hext hexits
            hwf hnm hmem hty hfEntry hdisj_h hFresh hc
          let cnf := FiHdr.payload bs1.data.toList
          let pad := fiInnerWorkPad bs1.size bs2.size
          let w := fiInnerWorkPtr bs1.size bs2.size
          let wNat := fiInnerWorkPtrNat bs1.size bs2.size
          let cap := fiInnerWorkCap bs1.size bs2.size n
          let fuel := readU64LE bs1.data.toList 0
          let obs := F cnf (List.replicate cap 0) fuel
          ∃ (rc : UInt64) (mem' : ByteArray) (wOut : List UInt8),
            runFastInterpWith V bs1 bs2 n trivial hFit k = k rc mem' ∧
            mem'.size = bs1.size + bs2.size + n ∧
            wOut.length = cap ∧
            (mem'.extract wNat (wNat + cap)).data.toList = wOut ∧
            (extractOut bs1.size bs2.size n mem').data.toList = List.replicate pad 0 ++ wOut ∧
            rc.toBitVec = obs.1 ∧
            vibesatScalarBytesEq wOut obs.2.2 ∧
            maskVibesatScalars wOut = maskVibesatScalars obs.2.2 ∧
            (obs.1 = 10#64 → extractSolverModel w wOut = obs.2.1) ∧
            (vibesatFiObs bs1.size bs2.size rc
              (extractOut bs1.size bs2.size n mem')).rc.toBitVec = obs.1 ∧
            (vibesatFiObs bs1.size bs2.size rc
              (extractOut bs1.size bs2.size n mem')).model.data.toList =
              (if obs.1 == 10#64 then obs.2.1 else [])) := by
  have ⟨F, hF⟩ := vibesat_solve_bytes_ir_det hdec hsub hacyc hext hexits hwf hnm hmem hty hfEntry
    hdisj hGuestEntrySig hGuestReloc
  have ⟨hv, hqm⟩ := decodeNormalizeAndLowerWasm_ok hdec
  have hsub' : ∀ f ∈ topoMod.fns, f ∈ (lowerModule wm).fns := fun f hf => hqm ▸ hsub f hf
  have hdisj_h := hdisj_host_of_inl hdisj
  have hnd : ((topoMod.fns ++ Full.vibesatHostFns).map Fn.name).Nodup :=
    vibesatLinkedMod_namesNodup_of_disj hacyc hext hdisj_h
  have hnd_clean : (topoModClean topoMod).namesNodup := by
    have := Module.namesNodup_of_checkNamesNodup (Bool.and_eq_true_iff.mp hacyc).1
    simpa [Module.namesNodup, Module.names, topoModClean, hext] using this
  have hAcycClean : (topoModClean topoMod).checkAcyclic = true := by
    rw [Module.checkAcyclic, Bool.and_eq_true]
    exact ⟨listNodup_iff.mpr hnd_clean,
      by simpa [topoModClean, hext, hexits] using (Bool.and_eq_true_iff.mp hacyc).2⟩
  have hwf_clean : ∀ f ∈ topoMod.fns, f.Wf := fun f hf => lowerModule_wf wm f (hsub' f hf)
  have hGuestChk' := fnsRelocChecked_filterGuestTbl hAcycClean hwf_clean hGuestReloc
  have hops_g : topoMod.opsDet = true := Module.opsDet_of_relocCheck hGuestChk'
  have hFull :=
    vibesatLinkedMod_moduleOk hv hsub' hacyc hext hexits hwf hnm hmem hty hfEntry hdisj_h
  have hM := hFull.orRun (vibesatLinkedMod_opsDet hops_g)
  refine ⟨F, hF, fun {α} {prog} hc bs1 bs2 n h16 hpad h56 hFit k => ?_⟩
  exact vibesatFi_runFastInterpWith_eq_inner hv hsub' hacyc hext hexits hwf hnm hmem hty hfEntry
    hdisj_h hM rfl rfl (vibesatLinkedMod_fresh_fi hFresh)
    (vibesatSolveBytesExtern_sig_mem_linked topoMod) hF
    (vibesatFi_verified6 hv hsub' hacyc hext hexits hwf hnm hmem hty hfEntry hdisj_h hFresh hc)
    rfl rfl bs1 bs2 n trivial h16 hpad h56 hFit k

/-! ## 3. Arch-Free Machine Agreement Over `ArchKissatAbi` (`0` ISA Imports) -/

/-- **Theorem B Arch-Free Native Agreement (`vibesatFi_eq_native_zero_work`)**:
parameterized over any `A : ArchKissatAbi` (instantiable at both x86-64 and Arm64 with ZERO ISA
imports here!), composing ANY acyclic `LinkedCertScc` Wasm guest certificate with `hostCert`
(`vibesatHostInlMod`), at any valid non-null 64-aligned disjoint native buffer placement
`(inPtr, workPtr)` and zero-filled workspace of length `cap := fiInnerWorkCap bs1.size bs2.size n`,
the verified native binary halts (`Eventually (A.T.mach.step hh)`) with the **EXACT SAME**:
- return code (`A.retGpr (A.T.mach.data st) = fiRes.1.toBitVec`),
- dual SAT+UNSAT + `UnitUnsatForced` postcondition (`Solver.SolveBytesPostDual`),
- Vibesat 5-region scalar output bytes (`vibesatScalarBytesEq wOut fiWork` and
  `maskVibesatScalars wOut = maskVibesatScalars fiWork`),
- extracted SAT model bytes
  (`fiRes.1 = 10 → extractSolverModel workPtr wOut = fiObs.model.data.toList`),
as our verified pure-Lean `FastInterp` run on `vibesatFi_verified6`! -/
public theorem vibesatFi_eq_native_zero_work
    (A : ArchKissatAbi) [PostPairOk A.T] {maxBG maxBH guestBound : Nat}
    {cfg : WNormConfig} {bs : ByteArray} {wm : WModule} {qm topoMod : Module}
    {guestTbl : SigTable} {guestHints : Sym → BlockHints}
    (hdec : decodeNormalizeAndLowerWasm cfg bs = Except.ok (wm, qm))
    (hsub : ∀ f ∈ topoMod.fns, f ∈ qm.fns)
    {wf : WFunc} (hwf : wf ∈ wm.funcs) (hnm : wf.name = "vibesat_wasm_xorgauss")
    (hmem : wm.memory.isSome = true)
    (hty : (wm.types[wf.typeIdx]?).getD {} =
      { params := [WValTy.i32, WValTy.i32, WValTy.i32], results := [WValTy.i32] })
    (hfEntry : lowerFn wm wf ∈ topoMod.fns)
    (hdisj : ∀ nm ∈ topoMod.fns.map Fn.name, nm ∉ vibesatHostInlMod.fns.map Fn.name)
    (hGuestEntrySig : guestTbl.lookup "vibesat_wasm_xorgauss" = some vibesatWasmExtRelocSig)
    (hGuestReloc : fnsRelocChecked vibesatRelocCfg guestTbl guestHints topoMod.fns = true)
    (guestCert : LinkedCertScc A.T A.L A.lt A.hcl topoMod [] [] 0 maxBG [])
    (hacyc : ∀ c ∈ guestCert.chunks, ∃ cc, c = Chunk.acyc cc)
    (hble : guestCert.bound "vibesat_wasm_xorgauss" ≤ guestBound)
    (hmax : guestBound + A.T.frame.raBytes ≤ 2 ^ 64)
    (hostCert : LinkedCert A.T A.L A.lt A.hcl vibesatHostInlMod [(vibesatWasmExtSig, guestBound)]
      [] 0 maxBH)
    (h32 : A.lt.legalTys i32 = [i32]) (h64 : A.lt.legalTys i64 = [i64])
    (hFresh : "vibesat_solve_fi" ∉ topoMod.fns.map Fn.name)
    (hh : A.T.mach.Host) (k_g k_h : Nat)
    (hc_g : guestCert.code.IsInfixAt (A.T.mach.prog hh) k_g)
    (hc_h : hostCert.code.IsInfixAt (A.T.mach.prog hh) k_h)
    (hu : A.T.LabelsUnique hh)
    {prog : Prog}
    (hc : FastInterp.compile (vibesatFiModOf (vibesatLinkedMod (topoModClean topoMod))) =
      .ok prog)
    (bs1 bs2 : ByteArray) (n : Nat)
    (h16 : 16 ≤ bs1.size) (hpad : fiInnerWorkPad bs1.size bs2.size ≤ n)
    (h56 : bs1.size + bs2.size + n < 2 ^ 56)
    (hFit : bs1.size + bs2.size + n < USize.size)
    (inPtr workPtr : BitVec 64)
    (hbuf : DetBuffersOk inPtr workPtr (FiHdr.payload bs1.data.toList).length
      (fiInnerWorkCap bs1.size bs2.size n))
    (hdj : DisjointBytes inPtr (FiHdr.payload bs1.data.toList).length
      workPtr (fiInnerWorkCap bs1.size bs2.size n))
    (s : A.T.mach.MData) (ra : A.T.mach.Addr) (R : Mem 64 → Prop)
    (hargs : A.args5Ok s inPtr (BitVec.ofNat 64 (FiHdr.payload bs1.data.toList).length)
      workPtr (BitVec.ofNat 64 (fiInnerWorkCap bs1.size bs2.size n))
      (readU64LE bs1.data.toList 0))
    (hsp : A.stackPre s ra)
    (hmemPre : (A.T.mach.mem s =⋆
      Eq (((FiHdr.payload bs1.data.toList).At inPtr).union
        ((List.replicate (fiInnerWorkCap bs1.size bs2.size n) 0).At workPtr)) ⋆
      A.entryFrame s ra (hostCert.bound "vibesat_solve_bytes") ⋆ R)) :
    let hv := (decodeNormalizeAndLowerWasm_ok hdec).1
    let hqm := (decodeNormalizeAndLowerWasm_ok hdec).2
    let hAcycClean := topoModClean_checkAcyclic_of_certScc guestCert hacyc
    let hdisj_h := hdisj_host_of_inl hdisj
    let V := vibesatFi_verified6 (topoMod := topoModClean topoMod)
      hv (fun f hf => hqm ▸ hsub f hf) hAcycClean rfl rfl
      hwf hnm hmem hty hfEntry hdisj_h hFresh hc
    let fiRes := runFastInterp V bs1 bs2 n trivial hFit
    let fiWork := vibesatFiInnerWork bs1.size bs2.size fiRes.2.data.toList
    let fiObs := vibesatFiObs bs1.size bs2.size fiRes.1 fiRes.2
    let cnf := FiHdr.payload bs1.data.toList
    let cap := fiInnerWorkCap bs1.size bs2.size n
    let fuel := readU64LE bs1.data.toList 0
    Eventually (A.T.mach.step hh)
      (fun st =>
        A.T.mach.pc st = ra ∧
        A.calleeSpOk s (A.T.mach.data st) ∧
        A.retGpr (A.T.mach.data st) = fiRes.1.toBitVec ∧
        Solver.SolveBytesPostDual cnf inPtr workPtr fuel cap fiRes.1.toBitVec ∧
        ∃ wOut : List UInt8, wOut.length = cap ∧
          vibesatScalarBytesEq wOut fiWork ∧
          maskVibesatScalars wOut = maskVibesatScalars fiWork ∧
          (fiRes.1 = 10 → extractSolverModel workPtr wOut = fiObs.model.data.toList) ∧
          (A.T.mach.mem (A.T.mach.data st) =⋆
            bytes inPtr cnf ⋆ bytes workPtr wOut ⋆
            A.exitFrame s (hostCert.bound "vibesat_solve_bytes") ⋆ R))
      (A.T.mach.mkState s (A.T.mach.labelAddr hh "vibesat_solve_bytes")) := by
  intro hv hqm hAcycClean hdisj_h V fiRes fiWork fiObs cnf cap fuel
  have hsub' : ∀ f ∈ (topoModClean topoMod).fns, f ∈ (lowerModule wm).fns :=
    fun f hf => hqm ▸ hsub f hf
  have hwf_clean : ∀ f ∈ topoMod.fns, f.Wf := fun f hf => lowerModule_wf wm f (hsub' f hf)
  have hGuestChk' := fnsRelocChecked_filterGuestTbl hAcycClean hwf_clean hGuestReloc
  have hops_g : topoMod.opsDet = true := Module.opsDet_of_relocCheck hGuestChk'
  obtain ⟨F, hF_ir, hF_fi⟩ := vibesatFi_run_eq_irDet (topoMod := topoModClean topoMod)
    hdec hsub hAcycClean rfl rfl hwf hnm hmem hty hfEntry hdisj hGuestEntrySig hGuestReloc hFresh
  have hfi := hF_fi hc bs1 bs2 n h16 hpad h56 hFit
    (fun rc mem' => (rc, extractOut bs1.size bs2.size n mem'))
  obtain ⟨rc_fi, mem_fi, wOut_fi, hrun_fi, _, hwl_fi, _, hex_out_fi, hrc_fi, hsc_fi, hmask_fi,
    _, hobs_rc_fi, hobs_mod_fi⟩ := hfi
  have hfiRes_eq : fiRes = (rc_fi, extractOut bs1.size bs2.size n mem_fi) := hrun_fi
  have hfiWork_eq : fiWork = wOut_fi := by
    dsimp only [fiWork, vibesatFiInnerWork, kissatFiInnerWork]
    rw [hfiRes_eq]
    dsimp only
    rw [hex_out_fi,
      List.drop_append_of_le_length (by rw [List.length_replicate]; exact Nat.le_refl _)]
    simp
  let m_nat := (cnf.At inPtr).union ((List.replicate cap (0 : UInt8)).At workPtr)
  let args_nat : Tup Val [i64, i64, i64, i64, i64] :=
    (inPtr, BitVec.ofNat 64 cnf.length, workPtr, BitVec.ofNat 64 cap, fuel, ())
  let res_nat := detOutcome (vibesatLinkedMod (topoModClean topoMod)) fnVibesatSolveBytes
    args_nat m_nat
  have hm_nat_sep : (bytes inPtr cnf ⋆ bytes workPtr (List.replicate cap (0 : UInt8))) m_nat := by
    have hdj_n : DisjointBytes inPtr cnf.length workPtr
        (List.replicate cap (0 : UInt8)).length := by
      rw [List.length_replicate]; exact hdj
    exact sep_iff.mpr ⟨_, _, rfl,
      bytes_At_inter_empty hbuf.in_fit (by simpa using hbuf.work_fit) hdj_n, rfl, rfl⟩
  have hnat_ir := hF_ir inPtr workPtr fuel cnf (List.replicate cap (0 : UInt8)) m_nat
    (by rw [List.length_replicate]; exact hbuf) hm_nat_sep
  dsimp only at hnat_ir
  rw [List.length_replicate] at hnat_ir
  obtain ⟨hr_nat, wOut_nat, hwl_nat, hm_cw_nat, hsc_nat, hmod_nat⟩ := hnat_ir
  have ⟨hra, hspE⟩ := A.raReg_spEntry_of_stackPre hsp
  have hmem_e : (A.T.mach.mem s =⋆
      Eq m_nat ⋆
      A.T.Entry (A.T.mach.getGpr s A.T.frame.sp) ra (hostCert.bound "vibesat_solve_bytes") ⋆ R) :=
    sep_mono_mid (fun _ he => A.entry_of_entryFrame he) hmemPre
  have hFull := vibesatLinkedMod_moduleOk hv hsub' hAcycClean rfl rfl hwf hnm hmem hty
    hfEntry hdisj_h
  have hfnSpec := (vibesat_linked_solve_bytes_fnSpec_orRun hdec hsub hwf hnm hmem hty hfEntry
    hdisj hops_g guestCert hacyc hble hmax hostCert h32 h64 hh k_g k_h hc_g hc_h hu).2
  have hm_sep_nat : Solver.solveBytesMem inPtr workPtr cnf cap m_nat := by
    have hdj_m := bytes_At_inter_empty (bs₁ := cnf) (bs₂ := List.replicate cap (0 : UInt8))
      hbuf.in_fit (by rw [List.length_replicate]; exact hbuf.work_fit)
      (by rw [List.length_replicate]; exact hdj)
    exact sep_iff.mpr ⟨_, _, rfl, hdj_m, rfl, ⟨List.replicate cap 0, List.length_replicate, rfl⟩⟩
  have hQ_nat : vibesatHostEnv "vibesat_solve_bytes" [i64, i64, i64, i64, i64] [i64]
      args_nat m_nat (fun r m' =>
        Solver.SolveBytesPostDual cnf inPtr workPtr fuel cap r.1 ∧
        Solver.solveBytesMem inPtr workPtr cnf cap m')
      (fun _ _ _ _ => False) :=
    vibesat_solve_bytes_dual_intro hbuf.in_fit hbuf.work_fit (by rw [sep_emp]; exact hm_sep_nat)
      (fun r m' hdom h20 h10 hunit hm' =>
        ⟨⟨⟨hdom, h20, fun ⟨mv, nc, i0, hc0, hw0, hfl, hbd, hi0, hph, hut⟩ =>
            hunit mv nc i0 hc0 hw0 hfl hbd hi0 hph hut⟩,
          h10⟩, by rw [sep_emp] at hm'; exact hm'⟩)
  have hev_nat := Target.FnSpec.det_eventually hfnSpec
    (detOutcome (vibesatLinkedMod (topoModClean topoMod)) fnVibesatSolveBytes)
    (fun args' m' Q' hQ' => by
      obtain ⟨hq, f', hrun'⟩ := detOutcome_spec hFull rfl
        (fnVibesatSolveBytes_mem (topoMod := topoModClean topoMod)) (Or.inr hQ')
      exact Or.inr ⟨fnVibesatSolveBytes.body, f',
        .ok (detOutcome (vibesatLinkedMod (topoModClean topoMod))
            fnVibesatSolveBytes args' m').1
          (detOutcome (vibesatLinkedMod (topoModClean topoMod))
            fnVibesatSolveBytes args' m').2,
        lookupFn_of_mem hFull.nodup (fnVibesatSolveBytes_mem (topoMod := topoModClean topoMod)),
        hrun', (fun h => by cases h), ⟨hq, rfl, rfl⟩⟩)
    args_nat m_nat _ hQ_nat s ra R (A.argsIn_of_args5 hargs) hra hspE hmem_e
  refine eventually_weaken _ _ _ _ (fun st hst => ?_) hev_nat
  rcases hst with ⟨hpc, ⟨hpost_nat, hm_post_nat⟩, hrets, hrest, hmemPost⟩
  have hr_eq : res_nat.1.1 = fiRes.1.toBitVec := by
    have h1 : res_nat.1.1 = (F cnf (List.replicate cap 0) fuel).1 := congrArg Prod.fst hr_nat
    have h2 : fiRes.1 = rc_fi := congrArg Prod.fst hfiRes_eq
    exact h1.trans (hrc_fi.symm.trans (congrArg UInt64.toBitVec h2.symm))
  have hret_gpr : A.retGpr (A.T.mach.data st) = fiRes.1.toBitVec :=
    (A.retGpr_eq_of_retsIn (r := res_nat.1.1) hrets).trans hr_eq
  have hscal_eq : vibesatScalarBytesEq wOut_nat fiWork := by
    rw [hfiWork_eq]
    exact vibesatScalarBytesEq_trans hsc_nat (vibesatScalarBytesEq_symm hsc_fi)
  have hmask_eq : maskVibesatScalars wOut_nat = maskVibesatScalars fiWork :=
    vibesatScalarBytesEq_iff_mask.mp hscal_eq
  have hmod_eq : fiRes.1 = 10 → extractSolverModel workPtr wOut_nat = fiObs.model.data.toList := by
    intro h10
    have hfi1 : fiRes.1 = rc_fi := congrArg Prod.fst hfiRes_eq
    have hrc_10 : rc_fi = 10 := hfi1 ▸ h10
    have hobs_10 : (F cnf (List.replicate cap 0) fuel).1 = 10#64 := by
      rw [← hrc_fi, hrc_10]; rfl
    have hbeq : ((F cnf (List.replicate cap 0) fuel).1 == 10#64) = true := beq_iff_eq.mpr hobs_10
    have h1 := hmod_nat hobs_10
    have h2 : fiObs.model.data.toList = (F cnf (List.replicate cap 0) fuel).2.1 := by
      dsimp only [fiObs]
      rw [hfiRes_eq]
      dsimp only [cnf, cap, fuel] at hbeq ⊢
      simpa only [hbeq, ↓reduceIte] using hobs_mod_fi
    exact h1.trans h2.symm
  have hw_eq_mem : res_nat.2 = res_nat.2 := rfl
  refine ⟨hpc, A.calleeSpOk_of_restored hrest, hret_gpr, hr_eq ▸ hpost_nat,
    wOut_nat, hwl_nat, hscal_eq, hmask_eq, hmod_eq, ?_⟩
  rw [sep_assoc, sep_iff] at hmemPost
  rcases hmemPost with ⟨_, b, hu_b, hdj_b, rfl, hb⟩
  have hb' : (A.exitFrame s (hostCert.bound "vibesat_solve_bytes") ⋆ R) b :=
    sep_mono (fun _ hex => A.exitFrame_of_exit hex) hb
  have hm_out : ((bytes inPtr cnf ⋆ bytes workPtr wOut_nat) ⋆
      (A.exitFrame s (hostCert.bound "vibesat_solve_bytes") ⋆ R))
      (A.T.mach.mem (A.T.mach.data st)) :=
    sep_iff.mpr ⟨_, b, hu_b, hdj_b, hm_cw_nat, hb'⟩
  simpa only [sep_assoc] using hm_out

/-- Specialization of `vibesatFi_eq_native_zero_work` directly to `vibesatFiLinkedModOf qm.fns`
(`vibesatFiModOf (linkGuestWithHost qm.fns)`) for any relocated guest compiled from
`decodeNormalizeAndLowerWasm`. -/
public theorem vibesatFiLinkedModOf_eq_native_zero_work
    (A : ArchKissatAbi) [PostPairOk A.T] {maxBG maxBH guestBound : Nat}
    {cfg : WNormConfig} {bs : ByteArray} {wm : WModule} {qm : Module}
    {guestTbl : SigTable} {guestHints : Sym → BlockHints}
    (hdec : decodeNormalizeAndLowerWasm cfg bs = Except.ok (wm, qm))
    {wf : WFunc} (hwf : wf ∈ wm.funcs) (hnm : wf.name = "vibesat_wasm_xorgauss")
    (hmem : wm.memory.isSome = true)
    (hty : (wm.types[wf.typeIdx]?).getD {} =
      { params := [WValTy.i32, WValTy.i32, WValTy.i32], results := [WValTy.i32] })
    (hfEntry : lowerFn wm wf ∈ (vibesatTopoGuestMod qm.fns).fns)
    (hdisj : ∀ nm ∈ (vibesatTopoGuestMod qm.fns).fns.map Fn.name,
      nm ∉ vibesatHostInlMod.fns.map Fn.name)
    (hGuestEntrySig : guestTbl.lookup "vibesat_wasm_xorgauss" = some vibesatWasmExtRelocSig)
    (hGuestReloc : fnsRelocChecked vibesatRelocCfg guestTbl guestHints
      (vibesatTopoGuestMod qm.fns).fns = true)
    (guestCert : LinkedCertScc A.T A.L A.lt A.hcl (vibesatTopoGuestMod qm.fns) [] [] 0 maxBG [])
    (hacyc : ∀ c ∈ guestCert.chunks, ∃ cc, c = Chunk.acyc cc)
    (hble : guestCert.bound "vibesat_wasm_xorgauss" ≤ guestBound)
    (hmax : guestBound + A.T.frame.raBytes ≤ 2 ^ 64)
    (hostCert : LinkedCert A.T A.L A.lt A.hcl vibesatHostInlMod [(vibesatWasmExtSig, guestBound)]
      [] 0 maxBH)
    (h32 : A.lt.legalTys i32 = [i32]) (h64 : A.lt.legalTys i64 = [i64])
    (hFresh : "vibesat_solve_fi" ∉ (vibesatTopoGuestMod qm.fns).fns.map Fn.name)
    (hh : A.T.mach.Host) (k_g k_h : Nat)
    (hc_g : guestCert.code.IsInfixAt (A.T.mach.prog hh) k_g)
    (hc_h : hostCert.code.IsInfixAt (A.T.mach.prog hh) k_h)
    (hu : A.T.LabelsUnique hh)
    {prog : Prog} (hc : FastInterp.compile (vibesatFiLinkedModOf qm.fns) = .ok prog)
    (bs1 bs2 : ByteArray) (n : Nat)
    (h16 : 16 ≤ bs1.size) (hpad : fiInnerWorkPad bs1.size bs2.size ≤ n)
    (h56 : bs1.size + bs2.size + n < 2 ^ 56)
    (hFit : bs1.size + bs2.size + n < USize.size)
    (inPtr workPtr : BitVec 64)
    (hbuf : DetBuffersOk inPtr workPtr (FiHdr.payload bs1.data.toList).length
      (fiInnerWorkCap bs1.size bs2.size n))
    (hdj : DisjointBytes inPtr (FiHdr.payload bs1.data.toList).length
      workPtr (fiInnerWorkCap bs1.size bs2.size n))
    (s : A.T.mach.MData) (ra : A.T.mach.Addr) (R : Mem 64 → Prop)
    (hargs : A.args5Ok s inPtr (BitVec.ofNat 64 (FiHdr.payload bs1.data.toList).length)
      workPtr (BitVec.ofNat 64 (fiInnerWorkCap bs1.size bs2.size n))
      (readU64LE bs1.data.toList 0))
    (hsp : A.stackPre s ra)
    (hmemPre : (A.T.mach.mem s =⋆
      Eq (((FiHdr.payload bs1.data.toList).At inPtr).union
        ((List.replicate (fiInnerWorkCap bs1.size bs2.size n) 0).At workPtr)) ⋆
      A.entryFrame s ra (hostCert.bound "vibesat_solve_bytes") ⋆ R)) :
    let hAcyc := topoModClean_checkAcyclic_of_certScc guestCert hacyc
    let V := vibesatFiLinkedModOf_verified6 hdec hAcyc hwf hnm hmem hty hfEntry
      (hdisj_host_of_inl hdisj) hFresh hc
    let fiRes := runFastInterp V bs1 bs2 n trivial hFit
    let fiWork := vibesatFiInnerWork bs1.size bs2.size fiRes.2.data.toList
    let fiObs := vibesatFiObs bs1.size bs2.size fiRes.1 fiRes.2
    let cnf := FiHdr.payload bs1.data.toList
    let cap := fiInnerWorkCap bs1.size bs2.size n
    let fuel := readU64LE bs1.data.toList 0
    Eventually (A.T.mach.step hh)
      (fun st =>
        A.T.mach.pc st = ra ∧
        A.calleeSpOk s (A.T.mach.data st) ∧
        A.retGpr (A.T.mach.data st) = fiRes.1.toBitVec ∧
        Solver.SolveBytesPostDual cnf inPtr workPtr fuel cap fiRes.1.toBitVec ∧
        ∃ wOut : List UInt8, wOut.length = cap ∧
          vibesatScalarBytesEq wOut fiWork ∧
          maskVibesatScalars wOut = maskVibesatScalars fiWork ∧
          (fiRes.1 = 10 → extractSolverModel workPtr wOut = fiObs.model.data.toList) ∧
          (A.T.mach.mem (A.T.mach.data st) =⋆
            bytes inPtr cnf ⋆ bytes workPtr wOut ⋆
            A.exitFrame s (hostCert.bound "vibesat_solve_bytes") ⋆ R))
      (A.T.mach.mkState s (A.T.mach.labelAddr hh "vibesat_solve_bytes")) := by
  exact vibesatFi_eq_native_zero_work A hdec (fun _ hf => topoSortFns_mem hf)
    hwf hnm hmem hty hfEntry hdisj hGuestEntrySig hGuestReloc guestCert hacyc hble hmax
    hostCert h32 h64 hFresh hh k_g k_h hc_g hc_h hu hc bs1 bs2 n h16 hpad h56 hFit
    inPtr workPtr hbuf hdj s ra R hargs hsp hmemPre

/-! ## 4. Unified `Pack64` Theorem B Determinism Corollary -/

/-- `Pack64` `runFastInterpPackedWith` version of `vibesatFi_run_eq_irDet`. -/
public theorem vibesatFi_runPacked_eq_irDet
    {cfg : WNormConfig} {bs : ByteArray} {wm : WModule} {qm topoMod : Module}
    {guestTbl : SigTable} {guestHints : Sym → BlockHints}
    (hdec : decodeNormalizeAndLowerWasm cfg bs = Except.ok (wm, qm))
    (hsub : ∀ f ∈ topoMod.fns, f ∈ qm.fns)
    (hacyc : topoMod.checkAcyclic = true) (hext : topoMod.externs = [])
    (hexits : topoMod.exits = [])
    {wf : WFunc} (hwf : wf ∈ wm.funcs) (hnm : wf.name = "vibesat_wasm_xorgauss")
    (hmem : wm.memory.isSome = true)
    (hty : (wm.types[wf.typeIdx]?).getD {} =
      { params := [WValTy.i32, WValTy.i32, WValTy.i32], results := [WValTy.i32] })
    (hfEntry : lowerFn wm wf ∈ topoMod.fns)
    (hdisj : ∀ nm ∈ topoMod.fns.map Fn.name, nm ∉ vibesatHostInlMod.fns.map Fn.name)
    (hGuestEntrySig : guestTbl.lookup "vibesat_wasm_xorgauss" = some vibesatWasmExtRelocSig)
    (hGuestReloc : fnsRelocChecked vibesatRelocCfg guestTbl guestHints topoMod.fns = true)
    (hFresh : "vibesat_solve_fi" ∉ topoMod.fns.map Fn.name) :
    ∃ F : List UInt8 → List UInt8 → BitVec 64 → BitVec 64 × List UInt8 × List UInt8,
      (∀ (inPtr workPtr fuel : BitVec 64) (cnfBytes workInit : List UInt8) (m : Mem 64),
          DetBuffersOk inPtr workPtr cnfBytes.length workInit.length →
          (bytes inPtr cnfBytes ⋆ bytes workPtr workInit) m →
          let obs := F cnfBytes workInit fuel
          let res := detOutcome (vibesatLinkedMod topoMod) fnVibesatSolveBytes
            (inPtr, BitVec.ofNat 64 cnfBytes.length, workPtr, BitVec.ofNat 64 workInit.length,
              fuel, ()) m
          res.1 = (obs.1, ()) ∧
          ∃ workOut : List UInt8, workOut.length = workInit.length ∧
            (bytes inPtr cnfBytes ⋆ bytes workPtr workOut) res.2 ∧
            vibesatScalarBytesEq workOut obs.2.2 ∧
            (obs.1 = 10#64 → extractSolverModel workPtr workOut = obs.2.1)) ∧
      (∀ {α : Type} {prog : Prog}
          (hc : FastInterp.compile (vibesatFiModOf (vibesatLinkedMod topoMod)) = .ok prog)
          (bs1 bs2 : ByteArray) (n : Nat),
          16 ≤ bs1.size → fiInnerWorkPad bs1.size bs2.size ≤ n →
          bs1.size + bs2.size + n < 2 ^ 56 →
          ∀ (hFit : bs1.size + bs2.size + n < USize.size)
            (pp : PackedProg :=
              let hv := (decodeNormalizeAndLowerWasm_ok hdec).1
              let hqm := (decodeNormalizeAndLowerWasm_ok hdec).2
              (vibesatFi_verified6 hv (fun f hf => hqm ▸ hsub f hf) hacyc hext hexits
                hwf hnm hmem hty hfEntry (hdisj_host_of_inl hdisj) hFresh hc).pack64)
            (k : UInt64 → ByteArray → α),
          let hv := (decodeNormalizeAndLowerWasm_ok hdec).1
          let hqm := (decodeNormalizeAndLowerWasm_ok hdec).2
          let hdisj_h := hdisj_host_of_inl hdisj
          let V := vibesatFi_verified6 hv (fun f hf => hqm ▸ hsub f hf) hacyc hext hexits
            hwf hnm hmem hty hfEntry hdisj_h hFresh hc
          let cnf := FiHdr.payload bs1.data.toList
          let pad := fiInnerWorkPad bs1.size bs2.size
          let w := fiInnerWorkPtr bs1.size bs2.size
          let wNat := fiInnerWorkPtrNat bs1.size bs2.size
          let cap := fiInnerWorkCap bs1.size bs2.size n
          let fuel := readU64LE bs1.data.toList 0
          let obs := F cnf (List.replicate cap 0) fuel
          ∃ (rc : UInt64) (mem' : ByteArray) (wOut : List UInt8),
            runFastInterpPackedWith V pp bs1 bs2 n trivial hFit k = k rc mem' ∧
            mem'.size = bs1.size + bs2.size + n ∧
            wOut.length = cap ∧
            (mem'.extract wNat (wNat + cap)).data.toList = wOut ∧
            (extractOut bs1.size bs2.size n mem').data.toList = List.replicate pad 0 ++ wOut ∧
            rc.toBitVec = obs.1 ∧
            vibesatScalarBytesEq wOut obs.2.2 ∧
            maskVibesatScalars wOut = maskVibesatScalars obs.2.2 ∧
            (obs.1 = 10#64 → extractSolverModel w wOut = obs.2.1) ∧
            (vibesatFiObs bs1.size bs2.size rc
              (extractOut bs1.size bs2.size n mem')).rc.toBitVec = obs.1 ∧
            (vibesatFiObs bs1.size bs2.size rc
              (extractOut bs1.size bs2.size n mem')).model.data.toList =
              (if obs.1 == 10#64 then obs.2.1 else [])) := by
  obtain ⟨F, hF, hRun⟩ := vibesatFi_run_eq_irDet hdec hsub hacyc hext hexits hwf hnm hmem hty
    hfEntry hdisj hGuestEntrySig hGuestReloc hFresh
  refine ⟨F, hF, fun {α} {prog} hc bs1 bs2 n h16 hpad h56 hFit pp k => ?_⟩
  let hv := (decodeNormalizeAndLowerWasm_ok hdec).1
  let hqm := (decodeNormalizeAndLowerWasm_ok hdec).2
  have heq := runFastInterpPackedWith_eq
    (vibesatFi_verified6 hv (fun f hf => hqm ▸ hsub f hf) hacyc hext hexits
      hwf hnm hmem hty hfEntry (hdisj_host_of_inl hdisj) hFresh hc)
    pp bs1 bs2 n trivial hFit k
  dsimp only
  rw [heq]
  exact hRun hc bs1 bs2 n h16 hpad h56 hFit k

end LeanQbe.T.Examples.FastInterp
