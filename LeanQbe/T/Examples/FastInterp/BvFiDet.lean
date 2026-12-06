/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.FastInterp.SolverInstances
public import LeanQbe.T.Examples.FastInterp.KissatFiDet
public import LeanQbe.T.Examples.FastInterp.BvFiDetReloc
public import LeanQbe.T.Examples.Kissat.KissatAbiCommon
public import LeanQbe.T.Det.TargetLift
import LeanQbe.T.Det.Frame
import LeanQbe.T.FastInterp.DetBridgeLemmas
import LeanQbe.T.FastInterp.LayoutLemmas
import LeanQbe.T.FlatLemmas
import LeanQbe.T.Logic.C0HeadStep
import LeanQbe.T.Logic.ControlComb
import LeanQbe.T.Logic.MemLemmas

/-!
# Theorem B Agreement Bridge for Bitblast (`FastInterp.BvFiDet`)

Proofs only (`0` definitions, `<= std3` axioms, `0` ISA imports, `0` edits to `Bitblast/` or
`Kissat/`), composing `FastInterp.BvFiDetReloc` (`bv_solve_bytes_reloc` /
`bv_solve_bytes_pure_det` / `kbPlanLinkedMod_opsDet`) with `bvFi_verified6`:
1. `bvFiWorkMagicBA_toBitVec` & `bvFiObs_eq_list`: zero-copy `ByteArray` ↔ `List UInt8` bridges.
2. `bvFi_runFastInterpWith_eq_inner`, `bvFi_run_eq_pureDet`, and
   `bvFi_runFastInterp_obs_eq_inner`: proves zero-copy `runFastInterpWith (bvFi_verified6 hc)`
   computes `F ⟨(prog, zeros cap, fuel), _⟩` bit-for-bit on `rc`, `magic`, and SAT model bytes.
3. `bv_solve_bytes_zero_work_det_of_cert` & `bvFi_eq_native_zero_work`: arch-free over
   `ArchKissatAbi` (`0` `Amd64`/`Arm64` imports), proving any verified native execution of
   `kbPlanLinkedMod kissatUnsatPkg` at any valid non-null 64-aligned disjoint placement (with
   `workPtr + 2 * cap + 2^40 < 2^64`) and zero-filled workspace of length `cap` halts with the
   exact same `rc`, UNSAT soundness, `magic`, and SAT model bytes as our verified pure-Lean
   `FastInterp` run.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.FastInterp

open Std Std.ExtHashMap
open Std.Tactic.BVDecide
open LeanQbe.T
open LeanQbe.T.C0HeadStep
open LeanQbe.T.FastInterp
open LeanQbe.T.Examples.Kissat
open LeanQbe.T.Examples.Kissat.Proofs.Full
open LeanQbe.T.Examples.Kissat.DetReloc
open LeanQbe.T.Examples.Kissat.KissatCertCommon
open LeanQbe.T.Examples.Bitblast.Ref
open LeanQbe.T.Examples.Bitblast.Ref.BVProg
open LeanQbe.T.Examples.Bitblast.Src
open LeanQbe.T.Examples.Bitblast.Spec
open LeanQbe.T.Examples.Bitblast.Proofs.FullNvKb
open LeanQbe.T.Examples.Bitblast.FidelityBridgeLemmas
open LeanQbe.T.Examples.Bitblast.FidelityPlanBridge
open LeanQbe.T.Examples.Bitblast.DetReloc

/-! ## 1. `ByteArray` ↔ `List UInt8` Bridges & Outer-Frame Lifting -/

/-- `bvFiWorkMagicBA` on a `ByteArray` agrees bit-for-bit with `bvFiWorkMagic` on
`out.data.toList`. -/
public theorem bvFiWorkMagicBA_toBitVec (len1 len2 : Nat) (out : ByteArray) :
    (bvFiWorkMagicBA len1 len2 out).toBitVec = bvFiWorkMagic len1 len2 out.data.toList := by
  unfold bvFiWorkMagicBA bvFiWorkMagic kissatFiInnerWork
  rw [fiReadU64LEBA_toBitVec]
  unfold readU64LE
  simp only [List.getElem?_drop, Nat.add_zero]

/-- `bvFiObs` matches `bvFiObsList` on return code, magic word, and extracted SAT model bytes. -/
public theorem bvFiObs_eq_list (len1 len2 : Nat) (rc : UInt64) (out : ByteArray) :
    (bvFiObs len1 len2 rc out).rc = rc ∧
    (bvFiObs len1 len2 rc out).magic.toBitVec =
      (bvFiObsList len1 len2 rc.toBitVec out.data.toList).2.1 ∧
    (bvFiObs len1 len2 rc out).model.data.toList =
      (bvFiObsList len1 len2 rc.toBitVec out.data.toList).2.2 := by
  unfold bvFiObs bvFiObsList
  have hbeq_rc : (rc == 10) = (rc.toBitVec == 10#64) := by
    cases h : (rc == 10)
    · symm; rw [beq_eq_false_iff_ne]; intro heq
      have hr : rc = 10 := UInt64.toBitVec_inj.mp heq
      rw [hr] at h; cases h
    · symm; rw [beq_iff_eq]; exact congrArg UInt64.toBitVec (beq_iff_eq.mp h)
  rw [hbeq_rc]
  have hem : ByteArray.empty.data.toList = [] := by decide
  by_cases h10 : (rc.toBitVec == 10#64) = true
  · simp only [h10, ↓reduceIte]
    have hmag := bvFiWorkMagicBA_toBitVec len1 len2 out
    have hbeq_m : (bvFiWorkMagicBA len1 len2 out == UInt64.ofBitVec bvTrivialSatMagic) =
        (bvFiWorkMagic len1 len2 out.data.toList == bvTrivialSatMagic) := by
      rw [← hmag]
      cases h : (bvFiWorkMagicBA len1 len2 out == UInt64.ofBitVec bvTrivialSatMagic)
      · symm; rw [beq_eq_false_iff_ne]; intro heq
        have hm : bvFiWorkMagicBA len1 len2 out = UInt64.ofBitVec bvTrivialSatMagic :=
          UInt64.toBitVec_inj.mp heq
        rw [hm] at h; cases h
      · symm; rw [beq_iff_eq]
        exact congrArg UInt64.toBitVec (beq_iff_eq.mp h)
    rw [hbeq_m]
    by_cases htr : (bvFiWorkMagic len1 len2 out.data.toList == bvTrivialSatMagic) = true
    · simp only [htr, ↓reduceIte]; exact ⟨trivial, hmag, hem⟩
    · simp only [htr, Bool.false_eq_true, ↓reduceIte]
      exact ⟨trivial, hmag, kissatFiExtractModelBA_toList len1 len2 out⟩
  · simp only [h10, Bool.false_eq_true, ↓reduceIte]
    exact ⟨trivial, rfl, hem⟩

private theorem bv_solve_fi_not_mem_kbPlanLinked :
    "bv_solve_fi" ∉ (kbPlanLinkedMod kissatUnsatPkg).names := by
  have hnd : (bvFiModOf (kbPlanLinkedMod kissatUnsatPkg)).namesNodup := kbFiMod_moduleOk.nodup
  have hext : (kbPlanLinkedMod kissatUnsatPkg).externs = [] := rfl
  have hfns : (bvFiModOf (kbPlanLinkedMod kissatUnsatPkg)).fns =
      (kbPlanLinkedMod kissatUnsatPkg).fns ++ [bv_solve_fi] := rfl
  intro hm
  have hmem_fn : "bv_solve_fi" ∈ (kbPlanLinkedMod kissatUnsatPkg).fns.map Fn.name := by
    simpa [Module.names, hext] using hm
  have hfn_nd : ((bvFiModOf (kbPlanLinkedMod kissatUnsatPkg)).fns.map Fn.name).Nodup :=
    (List.nodup_append.mp hnd).1
  rw [hfns, List.map_append, List.map_cons, List.map_nil, List.nodup_append] at hfn_nd
  exact hfn_nd.2.2 "bv_solve_fi" hmem_fn "bv_solve_fi" List.mem_cons_self rfl

private theorem bvSolveBytes_sig_mem_kbPlanLinked :
    bvSolveBytesExtern.sig ∈ (kbPlanLinkedMod kissatUnsatPkg).sigs :=
  List.mem_append_left _
    (List.mem_map.mpr ⟨Driver.bv_solve_bytes, driver_bvSolveBytes_mem_kbPlanLinked, rfl⟩)

private theorem bv64_sub16_eq' {n : Nat} (h16 : 16 ≤ n) (hlt : n < 2 ^ 64) :
    BitVec.ofNat 64 n - 16#64 = BitVec.ofNat 64 (n - 16) := by
  apply BitVec.eq_of_toNat_eq
  have hn : (BitVec.ofNat 64 n).toNat = n := by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]
  have hle : (16#64 : BitVec 64) ≤ BitVec.ofNat 64 n := BitVec.le_def.mpr (by rw [hn]; exact h16)
  rw [BitVec.toNat_sub_of_le hle, hn, show (16#64 : BitVec 64).toNat = 16 from rfl,
    BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]

private theorem bv64_sub_pad_eq' {po n : BitVec 64}
    (hfit : po.toNat + n.toNat < 2 ^ 64) (hle : (fiAlign64Bv po - po).toNat ≤ n.toNat) :
    n - (fiAlign64Bv po - po) = BitVec.ofNat 64 (n.toNat - fiAlign64PadNat po.toNat) := by
  have hsub := fiAlign64Bv_sub_toNat_of_le hfit hle
  have hle_bv : fiAlign64Bv po - po ≤ n := BitVec.le_def.mpr hle
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_sub_of_le hle_bv, hsub, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by have := n.isLt; omega)]

private theorem bvFi_orRun_moduleOk :
    let M := kbPlanLinkedMod kissatUnsatPkg
    let Γ_inner := (kbPlanLinkedEnv kissatUnsatPkg).orRun M
    ∃ Γ_det : Env,
      ModuleOk Γ_det (bvFiModOf M) ∧
      ∀ (bs1 bs2 : List UInt8) (n : Nat) (Q : Post [i64]),
        16 ≤ bs1.length →
        fiInnerWorkPad bs1.length bs2.length ≤ n →
        bs1.length + bs2.length + n < 2 ^ 64 →
        Γ_inner "bv_solve_bytes" [i64, i64, i64, i64, i64] [i64]
          (fiInnerInPtr, BitVec.ofNat 64 (bs1.length - 16),
            fiInnerWorkPtr bs1.length bs2.length,
            BitVec.ofNat 64 (fiInnerWorkCap bs1.length bs2.length n),
            readU64LE bs1 0, ())
          ((bs1 ++ bs2 ++ List.replicate n 0).At 0#64) Q (fun _ _ _ _ => False) →
        Func.wp (Env.ofModule (bvFiModOf M) Γ_det) bv_solve_fi.body
          (canonArgs bs1.length bs2.length n)
          ((bs1 ++ bs2 ++ List.replicate n 0).At 0#64) Q (fun _ _ _ _ => False) := by
  intro M Γ_inner
  let specPass : Spec [i64, i64, i64, i64, i64, i64] [i64] :=
    fun (p1, len1, p2, len2, po, n, ()) m Q X =>
      ∃ (bs1 bs2 : List UInt8) (nNat : Nat),
        p1 = 0#64 ∧ len1 = BitVec.ofNat 64 bs1.length ∧
        p2 = fiPtr2 bs1.length ∧ len2 = BitVec.ofNat 64 bs2.length ∧
        po = fiPtrOut bs1.length bs2.length ∧ n = BitVec.ofNat 64 nNat ∧
        16 ≤ bs1.length ∧ fiInnerWorkPad bs1.length bs2.length ≤ nNat ∧
        bs1.length + bs2.length + nNat < 2 ^ 64 ∧
        m = (bs1 ++ bs2 ++ List.replicate nNat 0).At 0#64 ∧
        Γ_inner "bv_solve_bytes" [i64, i64, i64, i64, i64] [i64]
          (fiInnerInPtr, BitVec.ofNat 64 (bs1.length - 16),
            fiInnerWorkPtr bs1.length bs2.length,
            BitVec.ofNat 64 (fiInnerWorkCap bs1.length bs2.length nNat),
            readU64LE bs1 0, ()) m Q X
  let Γ_det := linkEntryEnv M Γ_inner bv_solve_fi bvSolveBytesExtern specPass
  have hM_or : ModuleOk Γ_inner M :=
    (kbPlanLinked_moduleOk kissatUnsatPkg rfl rfl).orRun (kbPlanLinkedMod_opsDet kissatUnsatPkg rfl)
  have hOk : ModuleOk Γ_det (bvFiModOf M) := by
    refine moduleOk_linkEntry hM_or rfl bv_solve_fi_not_mem_kbPlanLinked
      bvSolveBytes_sig_mem_kbPlanLinked bv_solve_fi_wf bv_solve_fi_callsOk ?_
    rintro ⟨p1, len1, p2, len2, po, n, ⟨⟩⟩ m Q X
      ⟨bs1, bs2, nNat, rfl, rfl, rfl, rfl, rfl, rfl, h16, hpad, hfit, rfl, hcall⟩
    have hlen1 : (BitVec.ofNat 64 bs1.length).toNat = bs1.length := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    have hpo_nat : (fiPtrOut bs1.length bs2.length).toNat = bs1.length + bs2.length := by
      unfold fiPtrOut; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    have hn_nat : (BitVec.ofNat 64 nNat).toNat = nNat := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    have hpo_fit : (fiPtrOut bs1.length bs2.length).toNat +
        (BitVec.ofNat 64 nNat).toNat < 2 ^ 64 := by
      rw [hpo_nat, hn_nat]; exact hfit
    have hle : (fiAlign64Bv (fiPtrOut bs1.length bs2.length) -
        fiPtrOut bs1.length bs2.length).toNat ≤ (BitVec.ofNat 64 nNat).toNat :=
      (fiAlign64Bv_sub_le_iff hpo_fit).mpr (by rw [hpo_nat, hn_nat]; exact hpad)
    change Func.wp _ bv_solve_fi_body _ _ Q X
    unfold Func.wp bv_solve_fi_body
    c0_hstraight
    refine wp_jnz_iff (bs1.length < 16)
      (by dsimp only [Arg.val, BitVec.ult]; rw [decide_eq_true_eq, hlen1]; rfl)
      (fun hlt => by omega) fun _ => ?_
    c0_hstraight
    refine wp_jnz_iff ((BitVec.ofNat 64 nNat).toNat <
        (fiAlign64Bv (fiPtrOut bs1.length bs2.length) - fiPtrOut bs1.length bs2.length).toNat)
      (by dsimp only [Arg.val, BitVec.ult]; rw [decide_eq_true_eq]; rfl)
      (fun hgt => by omega) fun _ => ?_
    have hm0 : (bytes 0#64 bs1 ⋆ (bytes (fiPtr2 bs1.length) bs2 ⋆
        bytes (fiPtrOut bs1.length bs2.length) (List.replicate nNat 0)))
        ((bs1 ++ bs2 ++ List.replicate nNat 0).At 0#64) :=
      sep_cast ((congrFun (fiInitMem_split (bs1 := bs1) (bs2 := bs2) (n := nNat)
        (by omega)) _).mp rfl) (by ac_rfl)
    refine ⟨readU64LE bs1 0, loadVal_bytes_u64_zero_readU64LE (by omega) (by omega) hm0, ?_⟩
    c0_hstraight
    refine ⟨Q, X, ?_, fun r m' hq => by c0_hstraight; exact hq, fun _ _ _ _ hx => hx⟩
    dsimp only [Arg.val]
    have harg_in : (0#64 : BitVec 64) + 16#64 = fiInnerInPtr := rfl
    have harg_len : BitVec.ofNat 64 bs1.length - 16#64 = BitVec.ofNat 64 (bs1.length - 16) :=
      bv64_sub16_eq' h16 (by omega)
    have harg_w : fiAlign64Bv (fiPtrOut bs1.length bs2.length) =
        fiInnerWorkPtr bs1.length bs2.length := rfl
    have harg_cap : BitVec.ofNat 64 nNat -
        (fiAlign64Bv (fiPtrOut bs1.length bs2.length) - fiPtrOut bs1.length bs2.length) =
        BitVec.ofNat 64 (fiInnerWorkCap bs1.length bs2.length nNat) := by
      rw [bv64_sub_pad_eq' hpo_fit hle, hn_nat, hpo_nat]; rfl
    change fiEntryWrapEnv bv_solve_fi bvSolveBytesExtern specPass
      (Γ_inner "bv_solve_bytes" [i64, i64, i64, i64, i64] [i64]) "bv_solve_bytes"
      [i64, i64, i64, i64, i64] [i64]
      ((0#64 : BitVec 64) + 16#64, BitVec.ofNat 64 bs1.length - 16#64,
        fiAlign64Bv (fiPtrOut bs1.length bs2.length),
        BitVec.ofNat 64 nNat -
          (fiAlign64Bv (fiPtrOut bs1.length bs2.length) - fiPtrOut bs1.length bs2.length),
        readU64LE bs1 0, ()) _ Q X
    rw [harg_in, harg_len, harg_cap, harg_w]
    exact fiEntryWrapEnv_has_ext bv_solve_fi bvSolveBytesExtern specPass _ _ _ Q X hcall
  refine ⟨Γ_det, hOk, fun bs1 bs2 n Q h16 hpad hfit hcall => ?_⟩
  have hmem : bv_solve_fi ∈ (bvFiModOf M).fns := bvFiModOf_entry_mem M
  exact hOk.ofModule.wp_mem hmem
    ⟨List.mem_append_left _ (List.mem_map_of_mem hmem),
      linkEntryEnv_entry
        ⟨bs1, bs2, n, rfl, rfl, rfl, rfl, rfl, rfl, h16, hpad, hfit, rfl, hcall⟩⟩

private theorem bvFi_inner_runEnv_framed {bs1 bs2 : List UInt8} {n : Nat}
    (h16 : 16 ≤ bs1.length) (hpad : fiInnerWorkPad bs1.length bs2.length ≤ n)
    (h56 : bs1.length + bs2.length + n < 2 ^ 56) :
    let M := kbPlanLinkedMod kissatUnsatPkg
    let prog := FiHdr.payload bs1
    let pad := fiInnerWorkPad bs1.length bs2.length
    let w := fiInnerWorkPtr bs1.length bs2.length
    let cap := fiInnerWorkCap bs1.length bs2.length n
    let fuel := readU64LE bs1 0
    let m_sub := (prog.At fiInnerInPtr).union ((List.replicate cap 0).At w)
    let inner := detOutcome M Driver.bv_solve_bytes
      (fiInnerInPtr, BitVec.ofNat 64 prog.length, w, BitVec.ofNat 64 cap, fuel, ()) m_sub
    ∃ m_full' : Mem 64,
      (Eq inner.2 ⋆
        (bytes 0#64 (bs1.take 16) ⋆ bytes (fiPtr2 bs1.length) bs2 ⋆
          bytes (fiPtrOut bs1.length bs2.length) (List.replicate pad 0))) m_full' ∧
      ((kbPlanLinkedEnv kissatUnsatPkg).orRun M) "bv_solve_bytes"
        [i64, i64, i64, i64, i64] [i64]
        (fiInnerInPtr, BitVec.ofNat 64 (bs1.length - 16), w, BitVec.ofNat 64 cap, fuel, ())
        ((bs1 ++ bs2 ++ List.replicate n 0).At 0#64)
        (fun r m' => r = inner.1 ∧ m' = m_full') (fun _ _ _ _ => False) := by
  intro M prog pad w cap fuel m_sub inner
  have hprog_len : prog.length = bs1.length - 16 := by simp [prog, FiHdr.payload, fiHdrSize]
  have hbuf := kissatFi_inner_detBuffersOk h16 hpad h56
  have hdj := kissatFi_inner_disjointBytes h16 h56
  have hbuf' : DetBuffersOk fiInnerInPtr w prog.length cap := by rw [hprog_len]; exact hbuf
  have hdj' : DisjointBytes fiInnerInPtr prog.length w cap := by rw [hprog_len]; exact hdj
  have hm_sep : (bytes fiInnerInPtr prog ⋆
      region w (BitVec.ofNat 64 cap).toNat ⋆ (emp : Mem 64 → Prop)) m_sub := by
    have hcap_nat : (BitVec.ofNat 64 cap).toNat = cap := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by have := hbuf'.work_fit; omega)]
    rw [hcap_nat, sep_assoc, sep_emp]
    have hd_m := bytes_At_inter_empty (bs₁ := prog) (bs₂ := List.replicate cap (0 : UInt8))
      hbuf'.in_fit (by rw [List.length_replicate]; exact hbuf'.work_fit)
      (by rw [List.length_replicate]; exact hdj')
    exact sep_iff.mpr ⟨_, _, rfl, hd_m, rfl, ⟨List.replicate cap 0, List.length_replicate, rfl⟩⟩
  have hQ_sub : kbPlanLinkedEnv kissatUnsatPkg "bv_solve_bytes"
      [i64, i64, i64, i64, i64] [i64]
      (fiInnerInPtr, BitVec.ofNat 64 prog.length, w, BitVec.ofNat 64 cap, fuel, ()) m_sub
      (fun _ _ => True) (fun _ _ _ _ => False) :=
    bitblastLinked_bvSolveBytesSpec kissatUnsatPkg
      ⟨prog, emp, by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by have := hbuf'.in_fit; omega)],
        hm_sep, fun _ _ _ _ _ => trivial⟩
  obtain ⟨_, fuel_b, hrun_sub⟩ := detOutcome_spec
    (kbPlanLinked_moduleOk kissatUnsatPkg rfl rfl) rfl
    driver_bvSolveBytes_mem_kbPlanLinked hQ_sub
  have hF := kissatFi_inner_frame_split h16 hpad h56
  obtain ⟨m_full', hrun_full, hF'⟩ := interpFn_frame_sep hF hrun_sub
  refine ⟨m_full', hF', ?_⟩
  rw [← hprog_len]
  change ((kbPlanLinkedEnv kissatUnsatPkg).orRun (kbPlanLinkedMod kissatUnsatPkg))
    Driver.bv_solve_bytes.name Driver.bv_solve_bytes.as Driver.bv_solve_bytes.rs _ _ _ _
  exact Or.inr ⟨Driver.bv_solve_bytes.body, fuel_b, .ok inner.1 m_full',
    lookupFn_of_mem kbPlanLinked_namesNodup driver_bvSolveBytes_mem_kbPlanLinked,
    hrun_full, (fun h => by cases h), ⟨rfl, rfl⟩⟩

private theorem bytesAt_get?_of_sep' {p : BitVec 64} {bs : List UInt8}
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

private theorem memRefines_extract_of_bytes' {mem' : ByteArray} {m' : Mem 64}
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
    change min bs.length (mem'.size - p.toNat) = bs.length; omega
  apply List.ext_getElem hlen_ex
  intro i hi1 hi2
  rw [List.getElem_take, List.getElem_drop]
  have hget := bytesAt_get?_of_sep' hlen64 hm hi2
  obtain ⟨hlt, hbyte⟩ := href (p + BitVec.ofNat 64 i) (bs[i]'hi2) hget
  have htoNat : (p + BitVec.ofNat 64 i).toNat = p.toNat + i := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
      Nat.mod_eq_of_lt (by omega)]
  have hlt1 : p.toNat + i < mem'.data.size := by change p.toNat + i < mem'.size; omega
  have hidx : mem'.data.toList[p.toNat + i]'(by rw [Array.length_toList]; exact hlt1) =
      mem'[((p + BitVec.ofNat 64 i).toNat)]'hlt := by
    change mem'.data[p.toNat + i]'hlt1 = mem'.data[(p + BitVec.ofNat 64 i).toNat]'hlt
    congr 1; exact htoNat.symm
  exact hidx.trans hbyte

private theorem bvFi_inner_post_bytes {bs1 bs2 : List UInt8} {n : Nat}
    (h16 : 16 ≤ bs1.length) (hpad : fiInnerWorkPad bs1.length bs2.length ≤ n)
    (h56 : bs1.length + bs2.length + n < 2 ^ 56) :
    let prog := FiHdr.payload bs1
    let w := fiInnerWorkPtr bs1.length bs2.length
    let cap := fiInnerWorkCap bs1.length bs2.length n
    let fuel := readU64LE bs1 0
    let m_sub := (prog.At fiInnerInPtr).union ((List.replicate cap 0).At w)
    let inner := detOutcome (kbPlanLinkedMod kissatUnsatPkg) Driver.bv_solve_bytes
      (fiInnerInPtr, BitVec.ofNat 64 prog.length, w, BitVec.ofNat 64 cap, fuel, ()) m_sub
    ∃ wOut : List UInt8,
      wOut.length = cap ∧
      (bytes fiInnerInPtr prog ⋆ bytes w wOut) inner.2 ∧
      (Mem.loadBytes inner.2 w cap).getD [] = wOut := by
  intro prog w cap fuel m_sub inner
  have hprog_len : prog.length = bs1.length - 16 := by simp [prog, FiHdr.payload, fiHdrSize]
  have hbuf := kissatFi_inner_detBuffersOk h16 hpad h56
  have hdj := kissatFi_inner_disjointBytes h16 h56
  have hbuf' : DetBuffersOk fiInnerInPtr w prog.length (List.replicate cap (0 : UInt8)).length := by
    rw [hprog_len, List.length_replicate]; exact hbuf
  have hdj' : DisjointBytes fiInnerInPtr prog.length w (List.replicate cap (0 : UInt8)).length := by
    rw [hprog_len, List.length_replicate]; exact hdj
  have hw_fit2 : w.toNat + 2 * (List.replicate cap (0 : UInt8)).length + relocSlack < 2 ^ 64 := by
    have hreloc : relocSlack = 2 ^ 40 := rfl
    have hpo : (fiPtrOut bs1.length bs2.length).toNat = bs1.length + bs2.length := by
      unfold fiPtrOut; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    have hw_nat : w.toNat = fiAlign64Nat (bs1.length + bs2.length) := by
      unfold w fiInnerWorkPtr; rw [fiAlign64Bv_toNat _ (by rw [hpo]; omega), hpo]
    have ha := fiAlign64Nat_eq_add_pad (bs1.length + bs2.length)
    have hpad_lt : fiAlign64PadNat (bs1.length + bs2.length) < 64 := fiAlign64PadNat_lt64 _
    rw [List.length_replicate, hw_nat]
    dsimp only [cap, fiInnerWorkCap]; omega
  obtain ⟨_, wOut, _, hw_len, _, hm_cw, _, _, _⟩ :=
    bv_solve_bytes_reloc (fuel := fuel) hbuf' hdj' hbuf' hdj' hw_fit2 hw_fit2
      (by rw [hprog_len, List.length_replicate]; dsimp only [cap, fiInnerWorkCap]; omega)
  rw [List.length_replicate] at hw_len hm_cw
  have hload : (Mem.loadBytes inner.2 w cap).getD [] = wOut := by
    have hl := loadBytes_sep_At (by rw [hw_len]; have := hbuf.work_fit; omega)
      (by rw [sep_comm]; exact hm_cw)
    rw [← hw_len, hl]; rfl
  exact ⟨wOut, hw_len, hm_cw, hload⟩

/-! ## 2. Composition with `bvFi_verified6` & `bv_solve_bytes_pure_det` -/

/-- Core `Verified6` Theorem B bridge for `bvFi_verified6`: zero-copy `runFastInterpWith` yields
`(rc, mem')` whose inner workspace slice `wOut` at `[w, w + cap)` matches `detOutcome` of
`Driver.bv_solve_bytes` on `kbPlanLinkedMod kissatUnsatPkg` bit-for-bit on `rc`, `magic`, and
`extractSolverModel` / `bvFiObs`. -/
public theorem bvFi_runFastInterpWith_eq_inner {α : Type} {prog : Prog}
    (hc : FastInterp.compile (bvFiModOf (kbPlanLinkedMod kissatUnsatPkg)) = .ok prog)
    (bs1 bs2 : ByteArray) (n : Nat)
    (h16 : 16 ≤ bs1.size) (hpad : fiInnerWorkPad bs1.size bs2.size ≤ n)
    (h56 : bs1.size + bs2.size + n < 2 ^ 56)
    (hFit : bs1.size + bs2.size + n < USize.size)
    (k : UInt64 → ByteArray → α) :
    let V := bvFi_verified6 hc
    let pbs := FiHdr.payload bs1.data.toList
    let pad := fiInnerWorkPad bs1.size bs2.size
    let w := fiInnerWorkPtr bs1.size bs2.size
    let wNat := fiInnerWorkPtrNat bs1.size bs2.size
    let cap := fiInnerWorkCap bs1.size bs2.size n
    let fuel := readU64LE bs1.data.toList 0
    let inner := detOutcome (kbPlanLinkedMod kissatUnsatPkg) Driver.bv_solve_bytes
      (fiInnerInPtr, BitVec.ofNat 64 pbs.length, w, BitVec.ofNat 64 cap, fuel, ())
      ((pbs.At fiInnerInPtr).union ((List.replicate cap 0).At w))
    let wInner := (Mem.loadBytes inner.2 w cap).getD []
    let magicInner := if inner.1.1 == 10#64 then readU64LE wInner 0 else 0#64
    let modelInner := if inner.1.1 == 10#64 then
        if magicInner == bvTrivialSatMagic then [] else extractSolverModel w wInner
      else []
    ∃ (rc : UInt64) (mem' : ByteArray) (wOut : List UInt8),
      runFastInterpWith V bs1 bs2 n trivial hFit k = k rc mem' ∧
      mem'.size = bs1.size + bs2.size + n ∧
      wOut.length = cap ∧
      wOut = wInner ∧
      (mem'.extract wNat (wNat + cap)).data.toList = wOut ∧
      (extractOut bs1.size bs2.size n mem').data.toList = List.replicate pad 0 ++ wOut ∧
      rc.toBitVec = inner.1.1 ∧
      (bvFiObs bs1.size bs2.size rc (extractOut bs1.size bs2.size n mem')).rc.toBitVec =
        inner.1.1 ∧
      (bvFiObs bs1.size bs2.size rc (extractOut bs1.size bs2.size n mem')).magic.toBitVec =
        magicInner ∧
      (bvFiObs bs1.size bs2.size rc (extractOut bs1.size bs2.size n mem')).model.data.toList =
        modelInner := by
  intro V pbs pad w wNat cap fuel inner wInner magicInner modelInner
  have hl1 : bs1.data.toList.length = bs1.size := Array.length_toList
  have hl2 : bs2.data.toList.length = bs2.size := Array.length_toList
  have h16L : 16 ≤ bs1.data.toList.length := hl1 ▸ h16
  have hpadL : fiInnerWorkPad bs1.data.toList.length bs2.data.toList.length ≤ n :=
    hl1 ▸ hl2 ▸ hpad
  have h56L : bs1.data.toList.length + bs2.data.toList.length + n < 2 ^ 56 := hl1 ▸ hl2 ▸ h56
  obtain ⟨Γ_det, hOk, hwp_of⟩ := bvFi_orRun_moduleOk
  obtain ⟨m_full', hF', hInner⟩ := bvFi_inner_runEnv_framed h16L hpadL h56L
  obtain ⟨wOut, hw_len, hm_cw, hload⟩ := bvFi_inner_post_bytes h16L hpadL h56L
  have hcap_eq : fiInnerWorkCap bs1.data.toList.length bs2.data.toList.length n = cap := by
    rw [hl1, hl2]
  have hw_eq : fiInnerWorkPtr bs1.data.toList.length bs2.data.toList.length = w := by
    rw [hl1, hl2]
  have hpad_eq : fiInnerWorkPad bs1.data.toList.length bs2.data.toList.length = pad := by
    rw [hl1, hl2]
  rw [hcap_eq] at hw_len
  rw [hcap_eq, hw_eq] at hm_cw hload
  have hwp0 := hwp_of bs1.data.toList bs2.data.toList n
    (fun r m' => r = inner.1 ∧ m' = m_full') h16L hpadL (by omega)
    (by simpa only [hcap_eq, hw_eq] using hInner)
  rw [hl1, hl2] at hwp0
  obtain ⟨rc, mem', m', r, hrun, hsz, href, hrc_r, hr_eq, hm_eq⟩ :=
    runFastInterpWith_wp_unique V hOk rfl bs1 bs2 n trivial hFit k hwp0
  rw [hm_eq] at href
  have hrc_eq : rc.toBitVec = inner.1.1 := by
    have h1 : rc.toBitVec = r.1 := hrc_r.symm
    rw [h1, hr_eq]
  have hF'_sz : (Eq inner.2 ⋆
      (bytes 0#64 (bs1.data.toList.take 16) ⋆ bytes (fiPtr2 bs1.size) bs2.data.toList ⋆
        bytes (fiPtrOut bs1.size bs2.size) (List.replicate pad 0))) m_full' := by
    simpa only [hl1, hl2, hcap_eq, hw_eq, hpad_eq] using hF'
  have hm_all : ((bytes fiInnerInPtr pbs ⋆ bytes w wOut) ⋆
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
        bytes fiInnerInPtr pbs)) m_full' := by
    have hm_flat : (bytes (fiPtrOut bs1.size bs2.size) (List.replicate pad 0) ⋆ bytes w wOut ⋆
        (bytes 0#64 (bs1.data.toList.take 16) ⋆ bytes (fiPtr2 bs1.size) bs2.data.toList ⋆
          bytes fiInnerInPtr pbs)) m_full' := sep_cast hm_all (by ac_rfl)
    exact bytes_append_join (a := fiPtrOut bs1.size bs2.size)
      (by rw [List.length_replicate, hw_len]; omega)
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
        bytes fiInnerInPtr pbs)) m_full' := sep_cast hm_all (by ac_rfl)
  have hex_w : (mem'.extract wNat (wNat + cap)).data.toList = wOut := by
    have h0 := memRefines_extract_of_bytes' href (by omega)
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
  have hdrop_wOut : kissatFiInnerWork bs1.size bs2.size
      (extractOut bs1.size bs2.size n mem').data.toList = wOut := by
    unfold kissatFiInnerWork
    rw [hex_out, List.drop_append_of_le_length (by rw [List.length_replicate]; exact Nat.le_refl _)]
    simp [pad]
  have hobs_l := bvFiObs_eq_list bs1.size bs2.size rc (extractOut bs1.size bs2.size n mem')
  have hobs_rc : (bvFiObs bs1.size bs2.size rc (extractOut bs1.size bs2.size n mem')).rc.toBitVec =
      inner.1.1 := by
    rw [hobs_l.1, hrc_eq]
  have hobs_mag : (bvFiObs bs1.size bs2.size rc
      (extractOut bs1.size bs2.size n mem')).magic.toBitVec = magicInner := by
    rw [hobs_l.2.1]
    have hw_eq : wInner = wOut := hload
    dsimp only [bvFiObsList, bvFiWorkMagic, magicInner]
    change (if rc.toBitVec == 10#64 then
        if readU64LE (kissatFiInnerWork bs1.size bs2.size
            (extractOut bs1.size bs2.size n mem').data.toList) 0 == bvTrivialSatMagic then
          (rc.toBitVec, readU64LE (kissatFiInnerWork bs1.size bs2.size
            (extractOut bs1.size bs2.size n mem').data.toList) 0, [])
        else
          (rc.toBitVec, readU64LE (kissatFiInnerWork bs1.size bs2.size
            (extractOut bs1.size bs2.size n mem').data.toList) 0,
            kissatFiExtractModel bs1.size bs2.size
              (extractOut bs1.size bs2.size n mem').data.toList)
      else (rc.toBitVec, 0#64, [])).2.1 =
      if inner.1.1 == 10#64 then readU64LE wInner 0 else 0#64
    rw [hrc_eq, hdrop_wOut, hw_eq]
    by_cases h10 : (inner.1.1 == 10#64) = true
    · simp only [h10, ↓reduceIte]
      by_cases htr : (readU64LE wOut 0 == bvTrivialSatMagic) = true <;>
        simp only [htr, ↓reduceIte, Bool.false_eq_true]
    · simp only [h10, Bool.false_eq_true, ↓reduceIte]
  have hobs_mod : (bvFiObs bs1.size bs2.size rc
      (extractOut bs1.size bs2.size n mem')).model.data.toList = modelInner := by
    rw [hobs_l.2.2]
    have hw_eq : wInner = wOut := hload
    dsimp only [bvFiObsList, bvFiWorkMagic, kissatFiExtractModel, modelInner, magicInner]
    change (if rc.toBitVec == 10#64 then
        if readU64LE (kissatFiInnerWork bs1.size bs2.size
            (extractOut bs1.size bs2.size n mem').data.toList) 0 == bvTrivialSatMagic then
          (rc.toBitVec, readU64LE (kissatFiInnerWork bs1.size bs2.size
            (extractOut bs1.size bs2.size n mem').data.toList) 0, [])
        else
          (rc.toBitVec, readU64LE (kissatFiInnerWork bs1.size bs2.size
            (extractOut bs1.size bs2.size n mem').data.toList) 0,
            extractSolverModel (fiInnerWorkPtr bs1.size bs2.size)
              (kissatFiInnerWork bs1.size bs2.size
                (extractOut bs1.size bs2.size n mem').data.toList))
      else (rc.toBitVec, 0#64, [])).2.2 =
      if inner.1.1 == 10#64 then
        if (if inner.1.1 == 10#64 then readU64LE wInner 0 else 0#64) == bvTrivialSatMagic then []
        else extractSolverModel w wInner
      else []
    rw [hrc_eq, hdrop_wOut, hw_eq]
    by_cases h10 : (inner.1.1 == 10#64) = true
    · simp only [h10, ↓reduceIte]
      by_cases htr : (readU64LE wOut 0 == bvTrivialSatMagic) = true <;>
        simp only [htr, ↓reduceIte, Bool.false_eq_true, w]
    · simp only [h10, Bool.false_eq_true, ↓reduceIte]
  exact ⟨rc, mem', wOut, hrun, hsz, hw_len, hload.symm, hex_w, hex_out, hrc_eq, hobs_rc,
    hobs_mag, hobs_mod⟩

/-- **Theorem B (`bvFi_run_eq_pureDet`)**: There exists a single placement-independent pure
function `F` (the exact function of `bv_solve_bytes_pure_det`) such that our verified pure-Lean
`FastInterp` run on `bvFi_verified6` yields `(rc, magic, model)` equal to
`F ⟨(prog, zeros cap, fuel), _⟩` bit-for-bit! -/
public theorem bvFi_run_eq_pureDet :
    ∃ F : { x : List UInt8 × List UInt8 × BitVec 64 // x.1.length + x.2.1.length < 2 ^ 56 } →
        BitVec 64 × BitVec 64 × List UInt8,
      (∀ (progBytes wInit : List UInt8) (fuel progPtr workPtr : BitVec 64)
          (hfit : progBytes.length + wInit.length < 2 ^ 56),
          DetBuffersOk progPtr workPtr progBytes.length wInit.length →
          DisjointBytes progPtr progBytes.length workPtr wInit.length →
          workPtr.toNat + 2 * wInit.length + relocSlack < 2 ^ 64 →
          (let res := detOutcome (kbPlanLinkedMod kissatUnsatPkg) Driver.bv_solve_bytes
              (progPtr, BitVec.ofNat 64 progBytes.length, workPtr,
                BitVec.ofNat 64 wInit.length, fuel, ())
              ((progBytes.At progPtr).union (wInit.At workPtr))
           let wOut := (Mem.loadBytes res.2 workPtr wInit.length).getD []
           let magic := if res.1.1 == 10#64 then readU64LE wOut 0 else 0#64
           let model := if res.1.1 == 10#64 then
               if magic == bvTrivialSatMagic then [] else extractSolverModel workPtr wOut
             else []
           (res.1.1, magic, model)) = F ⟨(progBytes, wInit, fuel), hfit⟩) ∧
      (∀ {α : Type} {prog : Prog}
          (hc : FastInterp.compile (bvFiModOf (kbPlanLinkedMod kissatUnsatPkg)) = .ok prog)
          (bs1 bs2 : ByteArray) (n : Nat)
          (h16 : 16 ≤ bs1.size) (hpad : fiInnerWorkPad bs1.size bs2.size ≤ n)
          (h56 : bs1.size + bs2.size + n < 2 ^ 56)
          (hFit : bs1.size + bs2.size + n < USize.size)
          (k : UInt64 → ByteArray → α),
          let V := bvFi_verified6 hc
          let pbs := FiHdr.payload bs1.data.toList
          let pad := fiInnerWorkPad bs1.size bs2.size
          let wNat := fiInnerWorkPtrNat bs1.size bs2.size
          let cap := fiInnerWorkCap bs1.size bs2.size n
          let fuel := readU64LE bs1.data.toList 0
          let obs := F ⟨(pbs, List.replicate cap 0, fuel), by
            have hpl : pbs.length = bs1.size - 16 := by
              simp [pbs, FiHdr.payload, fiHdrSize, Array.length_toList]
            have hcap_le : cap ≤ n := Nat.sub_le _ _
            rw [List.length_replicate, hpl]; omega⟩
          ∃ (rc : UInt64) (mem' : ByteArray) (wOut : List UInt8),
            runFastInterpWith V bs1 bs2 n trivial hFit k = k rc mem' ∧
            mem'.size = bs1.size + bs2.size + n ∧
            wOut.length = cap ∧
            (mem'.extract wNat (wNat + cap)).data.toList = wOut ∧
            (extractOut bs1.size bs2.size n mem').data.toList = List.replicate pad 0 ++ wOut ∧
            rc.toBitVec = obs.1 ∧
            (bvFiObs bs1.size bs2.size rc (extractOut bs1.size bs2.size n mem')).rc.toBitVec =
              obs.1 ∧
            (bvFiObs bs1.size bs2.size rc (extractOut bs1.size bs2.size n mem')).magic.toBitVec =
              obs.2.1 ∧
            (bvFiObs bs1.size bs2.size rc
              (extractOut bs1.size bs2.size n mem')).model.data.toList = obs.2.2) := by
  obtain ⟨F, hF⟩ := bv_solve_bytes_pure_det
  refine ⟨F, hF, fun {α} {prog} hc bs1 bs2 n h16 hpad h56 hFit k => ?_⟩
  obtain ⟨rc, mem', wOut, hrun, hsz, hw_len, _, hex_w, hex_out, hrc, hobs_rc, hobs_mag,
      hobs_mod⟩ := bvFi_runFastInterpWith_eq_inner hc bs1 bs2 n h16 hpad h56 hFit k
  have hpl : (FiHdr.payload bs1.data.toList).length = bs1.size - 16 := by
    simp [FiHdr.payload, fiHdrSize, Array.length_toList]
  have hbuf : DetBuffersOk fiInnerInPtr (fiInnerWorkPtr bs1.size bs2.size)
      (FiHdr.payload bs1.data.toList).length
      (List.replicate (fiInnerWorkCap bs1.size bs2.size n) (0 : UInt8)).length := by
    rw [hpl, List.length_replicate]; exact kissatFi_inner_detBuffersOk h16 hpad h56
  have hdj : DisjointBytes fiInnerInPtr (FiHdr.payload bs1.data.toList).length
      (fiInnerWorkPtr bs1.size bs2.size)
      (List.replicate (fiInnerWorkCap bs1.size bs2.size n) (0 : UInt8)).length := by
    rw [hpl, List.length_replicate]; exact kissatFi_inner_disjointBytes h16 h56
  have hfit_in : (FiHdr.payload bs1.data.toList).length +
      (List.replicate (fiInnerWorkCap bs1.size bs2.size n) (0 : UInt8)).length < 2 ^ 56 := by
    rw [hpl, List.length_replicate]; unfold fiInnerWorkCap; omega
  have hw_fit2 : (fiInnerWorkPtr bs1.size bs2.size).toNat +
      2 * (List.replicate (fiInnerWorkCap bs1.size bs2.size n) (0 : UInt8)).length +
      relocSlack < 2 ^ 64 := by
    have hreloc : relocSlack = 2 ^ 40 := rfl
    have hpo : (fiPtrOut bs1.size bs2.size).toNat = bs1.size + bs2.size := by
      unfold fiPtrOut; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    have hw_nat : (fiInnerWorkPtr bs1.size bs2.size).toNat =
        fiAlign64Nat (bs1.size + bs2.size) := by
      unfold fiInnerWorkPtr; rw [fiAlign64Bv_toNat _ (by rw [hpo]; omega), hpo]
    have ha := fiAlign64Nat_eq_add_pad (bs1.size + bs2.size)
    have hpad_lt : fiAlign64PadNat (bs1.size + bs2.size) < 64 := fiAlign64PadNat_lt64 _
    rw [List.length_replicate, hw_nat]; unfold fiInnerWorkCap; omega
  have hobs_F := hF (FiHdr.payload bs1.data.toList)
    (List.replicate (fiInnerWorkCap bs1.size bs2.size n) 0)
    (readU64LE bs1.data.toList 0) fiInnerInPtr (fiInnerWorkPtr bs1.size bs2.size)
    hfit_in hbuf hdj hw_fit2
  rw [List.length_replicate] at hobs_F
  refine ⟨rc, mem', wOut, hrun, hsz, hw_len, hex_w, hex_out, ?_, ?_, ?_, ?_⟩
  · exact hrc.trans (congrArg Prod.fst hobs_F)
  · exact hobs_rc.trans (congrArg Prod.fst hobs_F)
  · exact hobs_mag.trans (congrArg (fun p : BitVec 64 × BitVec 64 × List UInt8 => p.2.1) hobs_F)
  · exact hobs_mod.trans (congrArg (fun p : BitVec 64 × BitVec 64 × List UInt8 => p.2.2) hobs_F)

/-- `runFastInterp` specialization of `bvFi_runFastInterpWith_eq_inner`. -/
public theorem bvFi_runFastInterp_obs_eq_inner {prog : Prog}
    (hc : FastInterp.compile (bvFiModOf (kbPlanLinkedMod kissatUnsatPkg)) = .ok prog)
    (bs1 bs2 : ByteArray) (n : Nat)
    (h16 : 16 ≤ bs1.size) (hpad : fiInnerWorkPad bs1.size bs2.size ≤ n)
    (h56 : bs1.size + bs2.size + n < 2 ^ 56)
    (hFit : bs1.size + bs2.size + n < USize.size) :
    let res := runFastInterp (bvFi_verified6 hc) bs1 bs2 n trivial hFit
    let obs := bvFiObs bs1.size bs2.size res.1 res.2
    let pbs := FiHdr.payload bs1.data.toList
    let w := fiInnerWorkPtr bs1.size bs2.size
    let cap := fiInnerWorkCap bs1.size bs2.size n
    let fuel := readU64LE bs1.data.toList 0
    let inner := detOutcome (kbPlanLinkedMod kissatUnsatPkg) Driver.bv_solve_bytes
      (fiInnerInPtr, BitVec.ofNat 64 pbs.length, w, BitVec.ofNat 64 cap, fuel, ())
      ((pbs.At fiInnerInPtr).union ((List.replicate cap 0).At w))
    let wInner := (Mem.loadBytes inner.2 w cap).getD []
    let magicInner := if inner.1.1 == 10#64 then readU64LE wInner 0 else 0#64
    let modelInner := if inner.1.1 == 10#64 then
        if magicInner == bvTrivialSatMagic then [] else extractSolverModel w wInner
      else []
    res.1.toBitVec = inner.1.1 ∧
    (obs.rc.toBitVec, obs.magic.toBitVec, obs.model.data.toList) =
      (inner.1.1, magicInner, modelInner) := by
  intro res obs pbs w cap fuel inner wInner magicInner modelInner
  obtain ⟨rc, mem', _, hrun, _, _, _, _, _, hrc, hobs_rc, hobs_mag, hobs_mod⟩ :=
    bvFi_runFastInterpWith_eq_inner hc bs1 bs2 n h16 hpad h56 hFit
      (fun rc mem' => (rc, extractOut bs1.size bs2.size n mem'))
  have hres_eq : res = (rc, extractOut bs1.size bs2.size n mem') := hrun
  have h1 : res.1 = rc := congrArg Prod.fst hres_eq
  have h2 : res.2 = extractOut bs1.size bs2.size n mem' := congrArg Prod.snd hres_eq
  refine ⟨h1 ▸ hrc, ?_⟩
  dsimp only [obs]
  rw [h1, h2, hobs_rc, hobs_mag, hobs_mod]

/-! ## 3. Arch-Free Native Agreement Over `ArchKissatAbi` (`0` ISA Imports) -/

/-- Arch-free native-code determinism for any verified `LinkedCert` of
`kbPlanLinkedMod kissatUnsatPkg` (zero `Amd64`/`Arm64` imports). -/
public theorem bv_solve_bytes_zero_work_det_of_cert
    {T : Target} [PostPairOk T] {L : TargetLayout T} {lt : LegalTarget}
    {hcl : Rega.LabelClean T.toIsa} {nX maxBound : Nat}
    (cert : LinkedCert T L lt hcl (kbPlanLinkedMod kissatUnsatPkg) [] [] nX maxBound)
    (hleg : LegalSigAll lt (kbPlanLinkedMod kissatUnsatPkg).fns) :
    ∃ solveDet : { x : List UInt8 × Nat × BitVec 64 // x.1.length + x.2.1 < 2 ^ 56 } →
        BitVec 64 × BitVec 64 × List UInt8,
      ∀ (h : T.mach.Host) (k₀ : Nat),
        cert.code.IsInfixAt (T.mach.prog h) k₀ → T.LabelsUnique h →
        ∀ (progBytes : List UInt8) (wlen : Nat) (fuel progPtr workPtr : BitVec 64)
          (hfit : progBytes.length + wlen < 2 ^ 56),
          DetBuffersOk progPtr workPtr progBytes.length wlen →
          DisjointBytes progPtr progBytes.length workPtr wlen →
          workPtr.toNat + 2 * wlen + relocSlack < 2 ^ 64 →
          ∀ (s : T.mach.MData) (ra : T.mach.Addr) (R : Mem 64 → Prop),
            T.ArgsIn (as := [i64, i64, i64, i64, i64])
              (progPtr, BitVec.ofNat 64 progBytes.length, workPtr,
                BitVec.ofNat 64 wlen, fuel, ()) s →
            T.frameSpec.raReg s ra →
            T.frameSpec.spEntry (T.mach.getGpr s T.frame.sp) →
            (T.mach.mem s =⋆
              Eq ((progBytes.At progPtr).union ((List.replicate wlen 0).At workPtr)) ⋆
              T.Entry (T.mach.getGpr s T.frame.sp) ra (cert.bound "bv_solve_bytes") ⋆ R) →
            Eventually (T.mach.step h)
              (fun st =>
                T.mach.pc st = ra ∧
                T.RetsIn (bs := [i64]) ((solveDet ⟨(progBytes, wlen, fuel), hfit⟩).1, ())
                  (T.mach.data st) ∧
                T.Restored s (T.mach.data st) ∧
                ((solveDet ⟨(progBytes, wlen, fuel), hfit⟩).1 = 20#64 →
                  ∀ prog : BVLogicalExpr, BVProg.parse progBytes = some prog → prog.Unsat) ∧
                ∃ wOut : List UInt8, wOut.length = wlen ∧
                  ((solveDet ⟨(progBytes, wlen, fuel), hfit⟩).1 = 10#64 →
                    readU64LE wOut 0 = (solveDet ⟨(progBytes, wlen, fuel), hfit⟩).2.1) ∧
                  ((solveDet ⟨(progBytes, wlen, fuel), hfit⟩).1 = 10#64 →
                    readU64LE wOut 0 ≠ bvTrivialSatMagic →
                    extractSolverModel workPtr wOut =
                      (solveDet ⟨(progBytes, wlen, fuel), hfit⟩).2.2) ∧
                  (T.mach.mem (T.mach.data st) =⋆
                    bytes progPtr progBytes ⋆ bytes workPtr wOut ⋆
                    T.Exit (T.mach.getGpr s T.frame.sp) (cert.bound "bv_solve_bytes") ⋆ R))
              (T.mach.mkState s (T.mach.labelAddr h "bv_solve_bytes")) := by
  obtain ⟨F, hF⟩ := bv_solve_bytes_pure_det
  refine ⟨fun ⟨⟨p, w, fl⟩, hf⟩ => F ⟨(p, List.replicate w 0, fl), by
    rw [List.length_replicate]; exact hf⟩, fun h k₀ hcode hu progBytes wlen fuel progPtr workPtr
      hfit hbuf hdj hwfit2 s ra R hargs hra hsp hmem => ?_⟩
  have hM := kbPlanLinked_moduleOk kissatUnsatPkg rfl rfl
  have hdet := kbPlanLinkedMod_opsDet kissatUnsatPkg rfl
  have hfnSpec := (cert.fnSpec_orRun h (kbPlanLinkedEnv kissatUnsatPkg) k₀ hcode hu hM rfl hdet
    hleg driver_bvSolveBytes_mem_kbPlanLinked
    (fun _ _ _ _ _ h1 => bitblastLinkedEnv_noExit kissatUnsatPkg _ _ _ _ _ _ _ _ h1)).2
  let m0 := (progBytes.At progPtr).union ((List.replicate wlen (0 : UInt8)).At workPtr)
  let args0 : Tup Val [i64, i64, i64, i64, i64] :=
    (progPtr, BitVec.ofNat 64 progBytes.length, workPtr, BitVec.ofNat 64 wlen, fuel, ())
  let res0 := detOutcome (kbPlanLinkedMod kissatUnsatPkg) Driver.bv_solve_bytes args0 m0
  have hdj_m := bytes_At_inter_empty (bs₁ := progBytes) (bs₂ := List.replicate wlen (0 : UInt8))
    hbuf.in_fit (by rw [List.length_replicate]; exact hbuf.work_fit)
    (by rw [List.length_replicate]; exact hdj)
  have hm_sep : (bytes progPtr progBytes ⋆
      region workPtr (BitVec.ofNat 64 wlen).toNat ⋆ (emp : Mem 64 → Prop)) m0 := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by have := hbuf.work_fit; omega), sep_assoc, sep_emp]
    exact sep_iff.mpr ⟨_, _, rfl, hdj_m, rfl, ⟨List.replicate wlen 0, List.length_replicate, rfl⟩⟩
  have hQ0 : kbPlanLinkedEnv kissatUnsatPkg "bv_solve_bytes" [i64, i64, i64, i64, i64] [i64]
      args0 m0 (fun r m' =>
        (r.1 = 20#64 → ∀ prog : BVLogicalExpr, BVProg.parse progBytes = some prog → prog.Unsat) ∧
        (bytes progPtr progBytes ⋆ region workPtr wlen) m')
      (fun _ _ _ _ => False) :=
    bitblastLinked_bvSolveBytesSpec kissatUnsatPkg
      ⟨progBytes, emp,
        by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by have := hbuf.in_fit; omega)],
        hm_sep, fun r m' hm' hunsat _ =>
          ⟨hunsat, by
            rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by have := hbuf.work_fit; omega),
              sep_assoc, sep_emp] at hm'
            exact hm'⟩⟩
  have hev := Target.FnSpec.det_eventually hfnSpec
    (detOutcome (kbPlanLinkedMod kissatUnsatPkg) Driver.bv_solve_bytes)
    (fun args' m' Q' hQ' => by
      obtain ⟨hq, f', hrun'⟩ := detOutcome_spec hM rfl driver_bvSolveBytes_mem_kbPlanLinked hQ'
      exact Or.inr ⟨Driver.bv_solve_bytes.body, f',
        .ok (detOutcome (kbPlanLinkedMod kissatUnsatPkg) Driver.bv_solve_bytes args' m').1
          (detOutcome (kbPlanLinkedMod kissatUnsatPkg) Driver.bv_solve_bytes args' m').2,
        lookupFn_of_mem hM.nodup driver_bvSolveBytes_mem_kbPlanLinked, hrun',
        (fun h => by cases h), ⟨hq, rfl, rfl⟩⟩)
    args0 m0 _ hQ0 s ra R hargs hra hsp hmem
  have hobs_F :
      (let wOut := (Mem.loadBytes res0.2 workPtr wlen).getD []
       let magic := if res0.1.1 == 10#64 then readU64LE wOut 0 else 0#64
       let model := if res0.1.1 == 10#64 then
           if magic == bvTrivialSatMagic then [] else extractSolverModel workPtr wOut
         else []
       (res0.1.1, magic, model)) =
      F ⟨(progBytes, List.replicate wlen 0, fuel), by rw [List.length_replicate]; exact hfit⟩ := by
    have h0 := hF progBytes (List.replicate wlen (0 : UInt8)) fuel progPtr workPtr
      (by rw [List.length_replicate]; exact hfit)
      (by rw [List.length_replicate]; exact hbuf)
      (by rw [List.length_replicate]; exact hdj)
      (by rw [List.length_replicate]; exact hwfit2)
    have hlhs :
        (let wOut := (Mem.loadBytes res0.2 workPtr wlen).getD []
         let magic := if res0.1.1 == 10#64 then readU64LE wOut 0 else 0#64
         let model := if res0.1.1 == 10#64 then
             if magic == bvTrivialSatMagic then [] else extractSolverModel workPtr wOut
           else []
         (res0.1.1, magic, model)) =
        (let res := detOutcome (kbPlanLinkedMod kissatUnsatPkg) Driver.bv_solve_bytes
            (progPtr, BitVec.ofNat 64 progBytes.length, workPtr,
              BitVec.ofNat 64 (List.replicate wlen (0 : UInt8)).length, fuel, ())
            ((progBytes.At progPtr).union ((List.replicate wlen (0 : UInt8)).At workPtr))
         let wOut := (Mem.loadBytes res.2 workPtr (List.replicate wlen (0 : UInt8)).length).getD []
         let magic := if res.1.1 == 10#64 then readU64LE wOut 0 else 0#64
         let model := if res.1.1 == 10#64 then
             if magic == bvTrivialSatMagic then [] else extractSolverModel workPtr wOut
           else []
         (res.1.1, magic, model)) := by
      rw [List.length_replicate]
    exact hlhs.trans h0
  refine eventually_weaken _ _ _ _ (fun st hst => ?_) hev
  rcases hst with ⟨hpc, ⟨hunsat, hm_post⟩, hrets, hrest, hmem'⟩
  have hrev : (region workPtr wlen ⋆ bytes progPtr progBytes) res0.2 := by
    rw [sep_comm]; exact hm_post
  obtain ⟨wOut, hw_len, hm_w⟩ := region_sep_elim hrev
  have hm_cw : (bytes progPtr progBytes ⋆ bytes workPtr wOut) res0.2 := by
    rw [sep_comm]; exact hm_w
  have hload : (Mem.loadBytes res0.2 workPtr wlen).getD [] = wOut := by
    have hl := loadBytes_sep_At (by rw [hw_len]; have := hbuf.work_fit; omega)
      (by rw [sep_comm]; exact hm_cw)
    rw [← hw_len, hl]; rfl
  have hrc_eq : res0.1.1 = (F ⟨(progBytes, List.replicate wlen 0, fuel),
      by rw [List.length_replicate]; exact hfit⟩).1 := congrArg Prod.fst hobs_F
  have hret_eq : res0.1 = ((F ⟨(progBytes, List.replicate wlen 0, fuel),
      by rw [List.length_replicate]; exact hfit⟩).1, ()) := Prod.ext hrc_eq rfl
  refine ⟨hpc, hret_eq ▸ hrets, hrest, fun h20 => hunsat (hrc_eq.trans h20), wOut, hw_len,
    ?_, ?_, ?_⟩
  · intro h10
    have h10' : res0.1.1 = 10#64 := hrc_eq.trans h10
    have h2 := congrArg (fun p : BitVec 64 × BitVec 64 × List UInt8 => p.2.1) hobs_F
    dsimp only at h2; rw [hload, h10'] at h2; simpa using h2
  · intro h10 hnm
    have h10' : res0.1.1 = 10#64 := hrc_eq.trans h10
    have h2 := congrArg (fun p : BitVec 64 × BitVec 64 × List UInt8 => p.2.2) hobs_F
    have hbeq : (readU64LE wOut 0 == bvTrivialSatMagic) = false := beq_eq_false_iff_ne.mpr hnm
    dsimp only at h2; rw [hload, h10'] at h2
    simp only [beq_self_eq_true, ↓reduceIte, hbeq, Bool.false_eq_true] at h2
    exact h2
  · rw [sep_assoc, sep_iff] at hmem'
    rcases hmem' with ⟨_, b, hu, hdj_b, rfl, hb⟩
    have hm_out : ((bytes progPtr progBytes ⋆ bytes workPtr wOut) ⋆
        (T.Exit (T.mach.getGpr s T.frame.sp) (cert.bound "bv_solve_bytes") ⋆ R))
        (T.mach.mem (T.mach.data st)) :=
      sep_iff.mpr ⟨_, b, hu, hdj_b, hm_cw, hb⟩
    simpa only [sep_assoc] using hm_out

/-- **Theorem B Arch-Free Native Agreement (`bvFi_eq_native_zero_work`)**:
Parameterized over any `A : ArchKissatAbi` (instantiable at both x86-64 and Arm64 with ZERO ISA
imports here!), for any verified `LinkedCert` of `kbPlanLinkedMod kissatUnsatPkg`, any valid
non-null 64-aligned disjoint native buffer placement `(progPtr, workPtr)` (with `workPtr + 2 * cap
+ 2^40 < 2^64`) and zero-filled workspace of length `cap := fiInnerWorkCap bs1.size bs2.size n`,
the native binary halts (`Eventually (A.T.mach.step hh)`) with the **EXACT SAME**:
- return code (`A.retGpr (A.T.mach.data st) = fiRes.1.toBitVec`),
- `BVProg.Unsat` soundness (`A.retGpr ... = 20#64 → prog.Unsat`),
- trivial-SAT magic word (`fiRes.1 = 10 → readU64LE wOut_native 0 = fiObs.magic.toBitVec`),
- SAT model bytes (`fiRes.1 = 10 → fiObs.magic ≠ UInt64.ofBitVec bvTrivialSatMagic →
  extractSolverModel workPtr wOut_native = fiObs.model.data.toList`),
as our verified pure-Lean `FastInterp` run on `bvFi_verified6 hc`! -/
public theorem bvFi_eq_native_zero_work
    (A : ArchKissatAbi) [PostPairOk A.T] {nX maxBound : Nat}
    (cert : LinkedCert A.T A.L A.lt A.hcl (kbPlanLinkedMod kissatUnsatPkg) [] [] nX maxBound)
    (hleg : LegalSigAll A.lt (kbPlanLinkedMod kissatUnsatPkg).fns)
    (hh : A.T.mach.Host) (k₀ : Nat)
    (hcode : cert.code.IsInfixAt (A.T.mach.prog hh) k₀) (hu : A.T.LabelsUnique hh)
    {prog : Prog}
    (hc : FastInterp.compile (bvFiModOf (kbPlanLinkedMod kissatUnsatPkg)) = .ok prog)
    (bs1 bs2 : ByteArray) (n : Nat)
    (h16 : 16 ≤ bs1.size) (hpad : fiInnerWorkPad bs1.size bs2.size ≤ n)
    (h56 : bs1.size + bs2.size + n < 2 ^ 56)
    (hFit : bs1.size + bs2.size + n < USize.size)
    (progPtr workPtr : BitVec 64)
    (hbuf : DetBuffersOk progPtr workPtr (FiHdr.payload bs1.data.toList).length
      (fiInnerWorkCap bs1.size bs2.size n))
    (hdj : DisjointBytes progPtr (FiHdr.payload bs1.data.toList).length
      workPtr (fiInnerWorkCap bs1.size bs2.size n))
    (hw_fit2 : workPtr.toNat + 2 * fiInnerWorkCap bs1.size bs2.size n + relocSlack < 2 ^ 64)
    (s : A.T.mach.MData) (ra : A.T.mach.Addr) (R : Mem 64 → Prop)
    (hargs : A.args5Ok s progPtr (BitVec.ofNat 64 (FiHdr.payload bs1.data.toList).length)
      workPtr (BitVec.ofNat 64 (fiInnerWorkCap bs1.size bs2.size n))
      (readU64LE bs1.data.toList 0))
    (hsp : A.stackPre s ra)
    (hmem : (A.T.mach.mem s =⋆
      Eq (((FiHdr.payload bs1.data.toList).At progPtr).union
        ((List.replicate (fiInnerWorkCap bs1.size bs2.size n) 0).At workPtr)) ⋆
      A.entryFrame s ra (cert.bound "bv_solve_bytes") ⋆ R)) :
    let V := bvFi_verified6 hc
    let fiRes := runFastInterp V bs1 bs2 n trivial hFit
    let fiObs := bvFiObs bs1.size bs2.size fiRes.1 fiRes.2
    let pbs := FiHdr.payload bs1.data.toList
    let cap := fiInnerWorkCap bs1.size bs2.size n
    Eventually (A.T.mach.step hh)
      (fun st =>
        A.T.mach.pc st = ra ∧
        A.calleeSpOk s (A.T.mach.data st) ∧
        A.retGpr (A.T.mach.data st) = fiRes.1.toBitVec ∧
        (A.retGpr (A.T.mach.data st) = 20#64 →
          ∀ p : BVLogicalExpr, BVProg.parse pbs = some p → p.Unsat) ∧
        ∃ wOut : List UInt8, wOut.length = cap ∧
          (fiRes.1 = 10 → readU64LE wOut 0 = fiObs.magic.toBitVec) ∧
          (fiRes.1 = 10 → fiObs.magic ≠ UInt64.ofBitVec bvTrivialSatMagic →
            extractSolverModel workPtr wOut = fiObs.model.data.toList) ∧
          (A.T.mach.mem (A.T.mach.data st) =⋆
            bytes progPtr pbs ⋆ bytes workPtr wOut ⋆
            A.exitFrame s (cert.bound "bv_solve_bytes") ⋆ R))
      (A.T.mach.mkState s (A.T.mach.labelAddr hh "bv_solve_bytes")) := by
  intro V fiRes fiObs pbs cap
  obtain ⟨_, hfi_obs⟩ := bvFi_runFastInterp_obs_eq_inner hc bs1 bs2 n h16 hpad h56 hFit
  have hpl : pbs.length = bs1.size - 16 := by
    simp [pbs, FiHdr.payload, fiHdrSize, Array.length_toList]
  have hfit_in : pbs.length + cap < 2 ^ 56 := by
    rw [hpl]; dsimp only [cap, fiInnerWorkCap]; omega
  have hbuf_fi : DetBuffersOk fiInnerInPtr (fiInnerWorkPtr bs1.size bs2.size)
      pbs.length (List.replicate cap (0 : UInt8)).length := by
    rw [hpl, List.length_replicate]; exact kissatFi_inner_detBuffersOk h16 hpad h56
  have hdj_fi : DisjointBytes fiInnerInPtr pbs.length (fiInnerWorkPtr bs1.size bs2.size)
      (List.replicate cap (0 : UInt8)).length := by
    rw [hpl, List.length_replicate]; exact kissatFi_inner_disjointBytes h16 h56
  have hw_fit_fi : (fiInnerWorkPtr bs1.size bs2.size).toNat +
      2 * (List.replicate cap (0 : UInt8)).length + relocSlack < 2 ^ 64 := by
    have hreloc : relocSlack = 2 ^ 40 := rfl
    have hpo : (fiPtrOut bs1.size bs2.size).toNat = bs1.size + bs2.size := by
      unfold fiPtrOut; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    have hw_nat : (fiInnerWorkPtr bs1.size bs2.size).toNat =
        fiAlign64Nat (bs1.size + bs2.size) := by
      unfold fiInnerWorkPtr; rw [fiAlign64Bv_toNat _ (by rw [hpo]; omega), hpo]
    have ha := fiAlign64Nat_eq_add_pad (bs1.size + bs2.size)
    have hpad_lt : fiAlign64PadNat (bs1.size + bs2.size) < 64 := fiAlign64PadNat_lt64 _
    rw [List.length_replicate, hw_nat]; dsimp only [cap, fiInnerWorkCap]; omega
  let m_nat := (pbs.At progPtr).union ((List.replicate cap (0 : UInt8)).At workPtr)
  let args_nat : Tup Val [i64, i64, i64, i64, i64] :=
    (progPtr, BitVec.ofNat 64 pbs.length, workPtr, BitVec.ofNat 64 cap,
      readU64LE bs1.data.toList 0, ())
  let res_nat := detOutcome (kbPlanLinkedMod kissatUnsatPkg) Driver.bv_solve_bytes args_nat m_nat
  obtain ⟨F_pure, hF_pure⟩ := bv_solve_bytes_pure_det
  have hobs_nat_eq_fi :
      (let wOut := (Mem.loadBytes res_nat.2 workPtr cap).getD []
       let magic := if res_nat.1.1 == 10#64 then readU64LE wOut 0 else 0#64
       let model := if res_nat.1.1 == 10#64 then
           if magic == bvTrivialSatMagic then [] else extractSolverModel workPtr wOut
         else []
       (res_nat.1.1, magic, model)) =
      (fiObs.rc.toBitVec, fiObs.magic.toBitVec, fiObs.model.data.toList) := by
    have h1 := hF_pure pbs (List.replicate cap (0 : UInt8)) (readU64LE bs1.data.toList 0)
      progPtr workPtr (by rw [List.length_replicate]; exact hfit_in)
      (by rw [List.length_replicate]; exact hbuf)
      (by rw [List.length_replicate]; exact hdj)
      (by rw [List.length_replicate]; exact hw_fit2)
    have h2 := hF_pure pbs (List.replicate cap (0 : UInt8)) (readU64LE bs1.data.toList 0)
      fiInnerInPtr (fiInnerWorkPtr bs1.size bs2.size)
      (by rw [List.length_replicate]; exact hfit_in) hbuf_fi hdj_fi hw_fit_fi
    have h12 := h1.trans h2.symm
    rw [List.length_replicate] at h12
    exact h12.trans hfi_obs.symm
  have ⟨hra, hspE⟩ := A.raReg_spEntry_of_stackPre hsp
  have hmem_e : (A.T.mach.mem s =⋆
      Eq ((pbs.At progPtr).union ((List.replicate cap 0).At workPtr)) ⋆
      A.T.Entry (A.T.mach.getGpr s A.T.frame.sp) ra (cert.bound "bv_solve_bytes") ⋆ R) :=
    sep_mono_mid (fun _ he => A.entry_of_entryFrame he) hmem
  have hM := kbPlanLinked_moduleOk kissatUnsatPkg rfl rfl
  have hdet := kbPlanLinkedMod_opsDet kissatUnsatPkg rfl
  have hfnSpec := (cert.fnSpec_orRun hh (kbPlanLinkedEnv kissatUnsatPkg) k₀ hcode hu hM rfl hdet
    hleg driver_bvSolveBytes_mem_kbPlanLinked
    (fun _ _ _ _ _ h1 => bitblastLinkedEnv_noExit kissatUnsatPkg _ _ _ _ _ _ _ _ h1)).2
  have hdj_m := bytes_At_inter_empty (bs₁ := pbs) (bs₂ := List.replicate cap (0 : UInt8))
    hbuf.in_fit (by rw [List.length_replicate]; exact hbuf.work_fit)
    (by rw [List.length_replicate]; exact hdj)
  have hm_sep_nat : (bytes progPtr pbs ⋆
      region workPtr (BitVec.ofNat 64 cap).toNat ⋆ (emp : Mem 64 → Prop)) m_nat := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by have := hbuf.work_fit; omega), sep_assoc, sep_emp]
    exact sep_iff.mpr ⟨_, _, rfl, hdj_m, rfl, ⟨List.replicate cap 0, List.length_replicate, rfl⟩⟩
  have hQ_nat : kbPlanLinkedEnv kissatUnsatPkg "bv_solve_bytes" [i64, i64, i64, i64, i64] [i64]
      args_nat m_nat (fun r m' =>
        (r.1 = 20#64 → ∀ p : BVLogicalExpr, BVProg.parse pbs = some p → p.Unsat) ∧
        (bytes progPtr pbs ⋆ region workPtr cap) m')
      (fun _ _ _ _ => False) :=
    bitblastLinked_bvSolveBytesSpec kissatUnsatPkg
      ⟨pbs, emp,
        by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by have := hbuf.in_fit; omega)],
        hm_sep_nat, fun r m' hm' hunsat _ =>
          ⟨hunsat, by
            rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by have := hbuf.work_fit; omega),
              sep_assoc, sep_emp] at hm'
            exact hm'⟩⟩
  have hev_nat := Target.FnSpec.det_eventually hfnSpec
    (detOutcome (kbPlanLinkedMod kissatUnsatPkg) Driver.bv_solve_bytes)
    (fun args' m' Q' hQ' => by
      obtain ⟨hq, f', hrun'⟩ := detOutcome_spec hM rfl driver_bvSolveBytes_mem_kbPlanLinked hQ'
      exact Or.inr ⟨Driver.bv_solve_bytes.body, f',
        .ok (detOutcome (kbPlanLinkedMod kissatUnsatPkg) Driver.bv_solve_bytes args' m').1
          (detOutcome (kbPlanLinkedMod kissatUnsatPkg) Driver.bv_solve_bytes args' m').2,
        lookupFn_of_mem hM.nodup driver_bvSolveBytes_mem_kbPlanLinked, hrun',
        (fun h => by cases h), ⟨hq, rfl, rfl⟩⟩)
    args_nat m_nat _ hQ_nat s ra R (A.argsIn_of_args5 hargs) hra hspE hmem_e
  refine eventually_weaken _ _ _ _ (fun st hst => ?_) hev_nat
  rcases hst with ⟨hpc, ⟨hunsat, hm_post_nat⟩, hrets, hrest, hmem'⟩
  have hrev : (region workPtr cap ⋆ bytes progPtr pbs) res_nat.2 := by
    rw [sep_comm]; exact hm_post_nat
  obtain ⟨wOut, hw_len, hm_w⟩ := region_sep_elim hrev
  have hm_cw : (bytes progPtr pbs ⋆ bytes workPtr wOut) res_nat.2 := by
    rw [sep_comm]; exact hm_w
  have hload : (Mem.loadBytes res_nat.2 workPtr cap).getD [] = wOut := by
    have hl := loadBytes_sep_At (by rw [hw_len]; have := hbuf.work_fit; omega)
      (by rw [sep_comm]; exact hm_cw)
    rw [← hw_len, hl]; rfl
  have hfi_obs_rc : fiObs.rc = fiRes.1 := (bvFiObs_eq_list bs1.size bs2.size fiRes.1 fiRes.2).1
  have hr_eq : res_nat.1.1 = fiRes.1.toBitVec :=
    (congrArg Prod.fst hobs_nat_eq_fi).trans (congrArg UInt64.toBitVec hfi_obs_rc)
  have hret_gpr : A.retGpr (A.T.mach.data st) = fiRes.1.toBitVec :=
    (A.retGpr_eq_of_retsIn (r := res_nat.1.1) hrets).trans hr_eq
  refine ⟨hpc, A.calleeSpOk_of_restored hrest, hret_gpr,
    fun h20 => hunsat (hr_eq.trans (hret_gpr.symm.trans h20)), wOut, hw_len, ?_, ?_, ?_⟩
  · intro h10
    have h10_nat : res_nat.1.1 = 10#64 := by rw [hr_eq, h10]; rfl
    have h2 := congrArg (fun p : BitVec 64 × BitVec 64 × List UInt8 => p.2.1) hobs_nat_eq_fi
    dsimp only at h2; rw [hload, h10_nat] at h2; simpa using h2
  · intro h10 hnm
    have h10_nat : res_nat.1.1 = 10#64 := by rw [hr_eq, h10]; rfl
    have hmag_eq : readU64LE wOut 0 = fiObs.magic.toBitVec := by
      have h2 := congrArg (fun p : BitVec 64 × BitVec 64 × List UInt8 => p.2.1) hobs_nat_eq_fi
      dsimp only at h2; rw [hload, h10_nat] at h2; simpa using h2
    have hnm_bv : readU64LE wOut 0 ≠ bvTrivialSatMagic := by
      rw [hmag_eq]
      intro hbv
      exact hnm (UInt64.toBitVec_inj.mp hbv)
    have hbeq : (readU64LE wOut 0 == bvTrivialSatMagic) = false := beq_eq_false_iff_ne.mpr hnm_bv
    have h3 := congrArg (fun p : BitVec 64 × BitVec 64 × List UInt8 => p.2.2) hobs_nat_eq_fi
    dsimp only at h3; rw [hload, h10_nat] at h3
    simp only [beq_self_eq_true, ↓reduceIte, hbeq, Bool.false_eq_true] at h3
    exact h3
  · rw [sep_assoc, sep_iff] at hmem'
    rcases hmem' with ⟨_, b, hu, hdj_b, rfl, hb⟩
    have hb' : (A.exitFrame s (cert.bound "bv_solve_bytes") ⋆ R) b :=
      sep_mono (fun _ hex => A.exitFrame_of_exit hex) hb
    have hm_out : ((bytes progPtr pbs ⋆ bytes workPtr wOut) ⋆
        (A.exitFrame s (cert.bound "bv_solve_bytes") ⋆ R))
        (A.T.mach.mem (A.T.mach.data st)) :=
      sep_iff.mpr ⟨_, b, hu, hdj_b, hm_cw, hb'⟩
    simpa only [sep_assoc] using hm_out

/-! ## 4. Unified `Pack64` Theorem B Determinism Corollaries -/

/-- `Pack64` `runFastInterpPackedWith` version of `bvFi_run_eq_pureDet`. -/
public theorem bvFi_runPacked_eq_pureDet :
    ∃ F : { x : List UInt8 × List UInt8 × BitVec 64 //
        x.1.length + x.2.1.length < 2 ^ 56 } → BitVec 64 × BitVec 64 × List UInt8,
      (∀ (progBytes wInit : List UInt8) (fuel progPtr workPtr : BitVec 64)
          (hfit : progBytes.length + wInit.length < 2 ^ 56),
          DetBuffersOk progPtr workPtr progBytes.length wInit.length →
          DisjointBytes progPtr progBytes.length workPtr wInit.length →
          workPtr.toNat + 2 * wInit.length + relocSlack < 2 ^ 64 →
          (let res := detOutcome (kbPlanLinkedMod kissatUnsatPkg) Driver.bv_solve_bytes
              (progPtr, BitVec.ofNat 64 progBytes.length, workPtr,
                BitVec.ofNat 64 wInit.length, fuel, ())
              ((progBytes.At progPtr).union (wInit.At workPtr))
           let wOut := (Mem.loadBytes res.2 workPtr wInit.length).getD []
           let magic := if res.1.1 == 10#64 then readU64LE wOut 0 else 0#64
           let model := if res.1.1 == 10#64 then
               if magic == bvTrivialSatMagic then [] else extractSolverModel workPtr wOut
             else []
           (res.1.1, magic, model)) = F ⟨(progBytes, wInit, fuel), hfit⟩) ∧
      (∀ {α : Type} {prog : Prog}
          (hc : FastInterp.compile (bvFiModOf (kbPlanLinkedMod kissatUnsatPkg)) = .ok prog)
          (pp : PackedProg := (bvFi_verified6 hc).pack64)
          (bs1 bs2 : ByteArray) (n : Nat)
          (h16 : 16 ≤ bs1.size) (hpad : fiInnerWorkPad bs1.size bs2.size ≤ n)
          (h56 : bs1.size + bs2.size + n < 2 ^ 56)
          (hFit : bs1.size + bs2.size + n < USize.size)
          (k : UInt64 → ByteArray → α),
          let V := bvFi_verified6 hc
          let pbs := FiHdr.payload bs1.data.toList
          let pad := fiInnerWorkPad bs1.size bs2.size
          let wNat := fiInnerWorkPtrNat bs1.size bs2.size
          let cap := fiInnerWorkCap bs1.size bs2.size n
          let fuel := readU64LE bs1.data.toList 0
          let obs := F ⟨(pbs, List.replicate cap 0, fuel), by
            have hpl : pbs.length = bs1.size - 16 := by
              simp [pbs, FiHdr.payload, fiHdrSize, Array.length_toList]
            have hcap_le : cap ≤ n := Nat.sub_le _ _
            rw [List.length_replicate, hpl]; omega⟩
          ∃ (rc : UInt64) (mem' : ByteArray) (wOut : List UInt8),
            runFastInterpPackedWith V pp bs1 bs2 n trivial hFit k = k rc mem' ∧
            mem'.size = bs1.size + bs2.size + n ∧
            wOut.length = cap ∧
            (mem'.extract wNat (wNat + cap)).data.toList = wOut ∧
            (extractOut bs1.size bs2.size n mem').data.toList = List.replicate pad 0 ++ wOut ∧
            rc.toBitVec = obs.1 ∧
            (bvFiObs bs1.size bs2.size rc (extractOut bs1.size bs2.size n mem')).rc.toBitVec =
              obs.1 ∧
            (bvFiObs bs1.size bs2.size rc (extractOut bs1.size bs2.size n mem')).magic.toBitVec =
              obs.2.1 ∧
            (bvFiObs bs1.size bs2.size rc
              (extractOut bs1.size bs2.size n mem')).model.data.toList = obs.2.2) := by
  obtain ⟨F, hF, hRun⟩ := bvFi_run_eq_pureDet
  refine ⟨F, hF, fun {α} {prog} hc pp bs1 bs2 n h16 hpad h56 hFit k => ?_⟩
  have heq := runFastInterpPackedWith_eq (bvFi_verified6 hc) pp bs1 bs2 n trivial hFit k
  dsimp only
  rw [heq]
  exact hRun hc bs1 bs2 n h16 hpad h56 hFit k

/-- `Pack64` `runFastInterpPacked` specialization of `bvFi_runFastInterp_obs_eq_inner`. -/
public theorem bvFi_runFastInterpPacked_obs_eq_inner {prog : Prog}
    (hc : FastInterp.compile (bvFiModOf (kbPlanLinkedMod kissatUnsatPkg)) = .ok prog)
    (pp : PackedProg := (bvFi_verified6 hc).pack64)
    (bs1 bs2 : ByteArray) (n : Nat)
    (h16 : 16 ≤ bs1.size) (hpad : fiInnerWorkPad bs1.size bs2.size ≤ n)
    (h56 : bs1.size + bs2.size + n < 2 ^ 56)
    (hFit : bs1.size + bs2.size + n < USize.size) :
    let res := runFastInterpPacked (bvFi_verified6 hc) pp bs1 bs2 n trivial hFit
    let obs := bvFiObs bs1.size bs2.size res.1 res.2
    let pbs := FiHdr.payload bs1.data.toList
    let w := fiInnerWorkPtr bs1.size bs2.size
    let cap := fiInnerWorkCap bs1.size bs2.size n
    let fuel := readU64LE bs1.data.toList 0
    let inner := detOutcome (kbPlanLinkedMod kissatUnsatPkg) Driver.bv_solve_bytes
      (fiInnerInPtr, BitVec.ofNat 64 pbs.length, w, BitVec.ofNat 64 cap, fuel, ())
      ((pbs.At fiInnerInPtr).union ((List.replicate cap 0).At w))
    let wInner := (Mem.loadBytes inner.2 w cap).getD []
    let magicInner := if inner.1.1 == 10#64 then readU64LE wInner 0 else 0#64
    let modelInner := if inner.1.1 == 10#64 then
        if magicInner == bvTrivialSatMagic then [] else extractSolverModel w wInner
      else []
    res.1.toBitVec = inner.1.1 ∧
    (obs.rc.toBitVec, obs.magic.toBitVec, obs.model.data.toList) =
      (inner.1.1, magicInner, modelInner) := by
  have heq := runFastInterpPacked_eq (bvFi_verified6 hc) pp bs1 bs2 n trivial hFit
  dsimp only
  rw [heq]
  exact bvFi_runFastInterp_obs_eq_inner hc bs1 bs2 n h16 hpad h56 hFit

end LeanQbe.T.Examples.FastInterp
