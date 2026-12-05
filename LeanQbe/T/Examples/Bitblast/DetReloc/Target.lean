/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Det.TargetLift
public import LeanQbe.T.Examples.Bitblast.DetReloc.Overlay
import LeanQbe.T.Examples.Kissat.Proofs.Full
import LeanQbe.T.Examples.Bitblast.Proofs.Full
import LeanQbe.T.Examples.Bitblast.Proofs.Driver.bv_solve_bytes
import LeanQbe.T.Logic.C0HeadStep
import LeanQbe.T.FlatLemmas
import Kraken.Mem

/-!
# Target-Parametric Machine-Level Determinism for Bitblast + Kissat (`Bitblast.DetReloc.Target`)

100% architecture-parametric (`0` `Amd64` or `Arm64` imports): lifts
`Overlay.bv_solve_bytes_reloc_kbMod` through `LinkedCert` (`KLinked.kbCert`) via
`LinkedCert.det_eventually` and `detFunc_of_reloc`:
- `kbLinkedMod_opsDet`: `kbLinkedMod.opsDet = true`.
- `bv_solve_bytes_pure_det` / `bv_solve_bytes_ir_det`: buffer-address-free pure observable `F`
  and QBE-IR determinism over all `DetBuffersOk` placements.
- `bv_solve_bytes_det_of_cert` & `bv_solve_bytes_zero_work_det_of_cert`: arbitrary-`Host`
  machine operational determinism (`Eventually (T.mach.step h)`) across any compliant
  `LinkedCert` over `kbLinkedMod` (both SysV x86-64 and AAPCS64 Arm64).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Bitblast.DetReloc

open Std Std.Sat Std.ExtHashMap Std.Tactic.BVDecide
open LeanQbe.T
open LeanQbe.T.C0HeadStep
open LeanQbe.T.Examples.Kissat
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Src.Full
open LeanQbe.T.Examples.Kissat.Proofs.Full
open LeanQbe.T.Examples.Kissat.Build.Inl.Full
open LeanQbe.T.Examples.Kissat.DetReloc
open LeanQbe.T.Examples.Bitblast.Src
open LeanQbe.T.Examples.Bitblast.Src.Full
open LeanQbe.T.Examples.Bitblast.Src.Split
open LeanQbe.T.Examples.Bitblast.Spec.Driver
open LeanQbe.T.Examples.Bitblast.Proofs.Driver
open LeanQbe.T.Examples.Bitblast.FidelityBridgeLemmas
open LeanQbe.T.Examples.Bitblast.FidelityPlanBridge
open Kraken

public section

private theorem bitblastModule_opsDet : bitblastModule.opsDet = true := by
  t_kernel_rfl

private theorem full_moduleOk_wf : ∀ f ∈ kissatModule.fns, f.Wf := by
  intro f hf
  obtain ⟨pre, post, hsp⟩ := List.append_of_mem hf
  exact (full_moduleOk.fnsOk pre f post hsp).1

/-- `kbLinkedMod` (`(kissatModule.inlinePlan fullPlan).fns ++ bitblastModule.fns`) has
100% deterministic ops (`opsDet = true`). -/
theorem kbLinkedMod_opsDet : kbLinkedMod.opsDet = true := by
  rw [Module.opsDet, kbLinkedMod, bitblastPlanLinkedModOfPkg, List.all_append, Bool.and_eq_true]
  refine ⟨?_, bitblastModule_opsDet⟩
  exact Module.inlinePlan_opsDet fullPlan full_moduleOk_wf kissatModule_opsDet

/-- Caller-visible observable of `bv_solve_bytes` at `(progPtr, workPtr)`: return code `r`,
`readU64LE wOut 0` when `r = 10#64` (detecting `bvTrivialSatMagic`), and `extractSolverModel`
when `r = 10#64` and non-trivial SAT. -/
@[expose] noncomputable def bvSolveBytesObs
    (progBytes workInit : List UInt8) (fuel progPtr workPtr : BitVec 64) :
    BitVec 64 × BitVec 64 × List UInt8 :=
  let m := (progBytes.At progPtr).union (workInit.At workPtr)
  let res := detOutcome kbLinkedMod bvSolveBytesFn
    (progPtr, BitVec.ofNat 64 progBytes.length, workPtr, BitVec.ofNat 64 workInit.length,
      fuel, ()) m
  let wOut := (Mem.loadBytes res.2 workPtr workInit.length).getD []
  (res.1.1,
    if res.1.1 == 10#64 then readU64LE wOut 0 else 0#64,
    if res.1.1 == 10#64 && readU64LE wOut 0 != bvTrivialSatMagic then
      extractSolverModel workPtr wOut
    else [])

private theorem readU64LE_trivialSatMagic_ne_eq {bs : List UInt8} (h128 : 128 ≤ bs.length)
    (hne : readU64LE bs 0 ≠ bvTrivialSatMagic) :
    bs.take 8 ≠ Int.toBytes 8 bvTrivialSatMagic.toInt := by
  intro heq
  apply hne
  have h8 : 0 + 8 ≤ bs.length := by omega
  have hsub : (bs.drop 0).take 8 = Int.toBytes 8 bvTrivialSatMagic.toInt := by
    rw [List.drop_zero]; exact heq
  rw [← loadWord64LE_eq_readU64LE h8, loadWord64LE, hsub]
  decide

private theorem bvSolveBytes_lt128_eq {progPtr workPtr fuel : BitVec 64}
    {progBytes workInit : List UInt8} {m : Mem 64}
    (hbuf : DetBuffersOk progPtr workPtr progBytes.length workInit.length)
    (hlt : workInit.length < 128) :
    detOutcome kbLinkedMod bvSolveBytesFn
      (progPtr, BitVec.ofNat 64 progBytes.length, workPtr, BitVec.ofNat 64 workInit.length,
        fuel, ()) m = ((0#64, ()), m) := by
  have hwfit := hbuf.work_fit
  have halign : 64 ∣ workPtr.toNat := Nat.dvd_of_mod_eq_zero hbuf.2.2.1
  have hgen : ∀ (nm : Sym) (as rs : List Ty) (bd : Func as rs)
      (has : as = [i64, i64, i64, i64, i64]) (hrs : rs = [i64]),
      (⟨nm, as, rs, bd⟩ : Fn) =
        ⟨"bv_solve_bytes", [i64, i64, i64, i64, i64], [i64], Driver.bv_solve_bytes_body⟩ →
      (⟨nm, as, rs, bd⟩ : Fn) ∈ kbLinkedMod.fns →
      detOutcome kbLinkedMod ⟨nm, as, rs, bd⟩
        (has ▸ ((progPtr, BitVec.ofNat 64 progBytes.length, workPtr,
          BitVec.ofNat 64 workInit.length, fuel, ()) : Tup Val [i64, i64, i64, i64, i64])) m =
        hrs ▸ (((0#64, ()), m) : Tup Val [i64] × Mem 64) := by
    rintro _ _ _ bd rfl rfl heq hf0_mem
    cases heq
    have hwp : Func.wp (Env.ofModule kbLinkedMod (bitblastLinkedEnvOfPkg kissatUnsatPkg))
        Driver.bv_solve_bytes_body
        (progPtr, BitVec.ofNat 64 progBytes.length, workPtr, BitVec.ofNat 64 workInit.length,
          fuel, ()) m
        (fun r m' => r = (0#64, ()) ∧ m' = m) (fun _ _ _ _ => False) := by
      unfold Func.wp Driver.bv_solve_bytes_body
      c0_hstraight
      c0_hsplit
      · c0_hstraight; exact ⟨rfl, rfl⟩
      · clear hc; c0_hstraight
        c0_hsplit
        · exact absurd hc hbuf.1
        · clear hc; c0_hstraight
          c0_hsplit
          · exact absurd hc hbuf.2.1
          · clear hc; c0_hstraight
            refine head_wp_jnz rfl
              (fun hc => False.elim
                (bv64_sub_max_contra workPtr (BitVec.ofNat 64 workInit.length) hc
                  (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; exact hwfit)))
              (fun hc => ?_)
            clear hc; c0_hstraight
            rw [bv64_pad_zero_of_dvd halign]
            have h128_lt : (BitVec.ofNat 64 workInit.length).ult (0#64 + 128#64) = true := by
              simp only [BitVec.zero_add, BitVec.ult, BitVec.toNat_ofNat,
                show (128#64 : BitVec 64).toNat = 128 from rfl,
                Nat.mod_eq_of_lt (by omega : workInit.length < 2 ^ 64), decide_eq_true_eq]
              omega
            exact head_wp_jnz h128_lt (fun _ => by c0_hstraight; exact ⟨rfl, rfl⟩)
              (fun hc => by cases hc)
    have ⟨fuel', res, m', hrun, hr, hm'⟩ :=
      interpFn_terminates_of_wp kbLinkedMod_moduleOk rfl hf0_mem hwp
    rw [detOutcome_eq_of_interpFn hrun, hr, hm']
  exact hgen bvSolveBytesFn.name bvSolveBytesFn.as bvSolveBytesFn.rs bvSolveBytesFn.body
    rfl rfl bvSolveBytesFn_eq kbLinkedMod_bvSolveBytes_mem

private theorem bvSolveBytesObs_reloc
    {progBytes workInit : List UInt8} {fuel progPtr₁ workPtr₁ progPtr₂ workPtr₂ : BitVec 64}
    (hbuf₁ : DetBuffersOk progPtr₁ workPtr₁ progBytes.length workInit.length)
    (hdj₁ : DisjointBytes progPtr₁ progBytes.length workPtr₁ workInit.length)
    (hbuf₂ : DetBuffersOk progPtr₂ workPtr₂ progBytes.length workInit.length)
    (hdj₂ : DisjointBytes progPtr₂ progBytes.length workPtr₂ workInit.length) :
    bvSolveBytesObs progBytes workInit fuel progPtr₁ workPtr₁ =
      bvSolveBytesObs progBytes workInit fuel progPtr₂ workPtr₂ := by
  let m₁ := (progBytes.At progPtr₁).union (workInit.At workPtr₁)
  let m₂ := (progBytes.At progPtr₂).union (workInit.At workPtr₂)
  let args₁ : Tup Val [i64, i64, i64, i64, i64] :=
    (progPtr₁, BitVec.ofNat 64 progBytes.length, workPtr₁, BitVec.ofNat 64 workInit.length,
      fuel, ())
  let args₂ : Tup Val [i64, i64, i64, i64, i64] :=
    (progPtr₂, BitVec.ofNat 64 progBytes.length, workPtr₂, BitVec.ofNat 64 workInit.length,
      fuel, ())
  by_cases h128 : 128 ≤ workInit.length
  · have hm₁_sep : (bytes progPtr₁ progBytes ⋆ bytes workPtr₁ workInit ⋆ emp) m₁ := by
      rw [sep_emp]
      exact sep_iff.mpr ⟨_, _, rfl, bytes_At_inter_empty hbuf₁.in_fit hbuf₁.work_fit hdj₁, rfl, rfl⟩
    have hm₂_sep : (bytes progPtr₂ progBytes ⋆ bytes workPtr₂ workInit ⋆ emp) m₂ := by
      rw [sep_emp]
      exact sep_iff.mpr ⟨_, _, rfl, bytes_At_inter_empty hbuf₂.in_fit hbuf₂.work_fit hdj₂, rfl, rfl⟩
    obtain ⟨hr_eq, workOut₁, workOut₂, hwl1, hwl2, hm1', hm2', _, h10⟩ :=
      bv_solve_bytes_reloc_kbMod (fuel := fuel) h128 hbuf₁ hbuf₂ hm₁_sep hm₂_sep
    dsimp only [bvSolveBytesObs]
    let res₁ := detOutcome kbLinkedMod bvSolveBytesFn
      (progPtr₁, BitVec.ofNat 64 progBytes.length, workPtr₁, BitVec.ofNat 64 workInit.length,
        fuel, ()) ((progBytes.At progPtr₁).union (workInit.At workPtr₁))
    let res₂ := detOutcome kbLinkedMod bvSolveBytesFn
      (progPtr₂, BitVec.ofNat 64 progBytes.length, workPtr₂, BitVec.ofNat 64 workInit.length,
        fuel, ()) ((progBytes.At progPtr₂).union (workInit.At workPtr₂))
    have hrs₁ : detOutcome kbLinkedMod bvSolveBytesFn
        (progPtr₁, BitVec.ofNat 64 progBytes.length, workPtr₁, BitVec.ofNat 64 workInit.length,
          fuel, ()) ((progBytes.At progPtr₁).union (workInit.At workPtr₁)) = res₁ := rfl
    have hrs₂ : detOutcome kbLinkedMod bvSolveBytesFn
        (progPtr₂, BitVec.ofNat 64 progBytes.length, workPtr₂, BitVec.ofNat 64 workInit.length,
          fuel, ()) ((progBytes.At progPtr₂).union (workInit.At workPtr₂)) = res₂ := rfl
    change res₁.1 = res₂.1 at hr_eq
    change (bytes progPtr₁ progBytes ⋆ bytes workPtr₁ workOut₁ ⋆ emp) res₁.2 at hm1'
    change (bytes progPtr₂ progBytes ⋆ bytes workPtr₂ workOut₂ ⋆ emp) res₂.2 at hm2'
    rw [sep_emp] at hm1' hm2'
    have hl1 : (Mem.loadBytes res₁.2 workPtr₁ workInit.length).getD [] = workOut₁ := by
      have hld := loadBytes_sep_At (by rw [hwl1]; have := hbuf₁.work_fit; omega)
        (by rw [sep_comm]; exact hm1')
      rw [← hwl1, hld]; rfl
    have hl2 : (Mem.loadBytes res₂.2 workPtr₂ workInit.length).getD [] = workOut₂ := by
      have hld := loadBytes_sep_At (by rw [hwl2]; have := hbuf₂.work_fit; omega)
        (by rw [sep_comm]; exact hm2')
      rw [← hwl2, hld]; rfl
    have hr11 : res₁.1.1 = res₂.1.1 := congrArg Prod.fst hr_eq
    rw [hrs₁, hrs₂, hl1, hl2, ← hr11]
    by_cases hr10 : res₁.1.1 = 10#64
    · have hbeq : (res₁.1.1 == 10#64) = true := beq_iff_eq.mpr hr10
      obtain ⟨htake8, hbr⟩ := h10 hr10
      have hmagic_eq : readU64LE workOut₁ 0 = readU64LE workOut₂ 0 := by
        apply readU64LE_congr
        intro k hk
        have ht := congrArg (fun xs : List UInt8 => xs[k]?) htake8
        rw [List.getElem?_take, List.getElem?_take] at ht
        simpa only [Nat.zero_add, hk, ↓reduceIte] using ht
      simp only [hbeq, Bool.true_and, ↓reduceIte, hmagic_eq]
      by_cases hne : readU64LE workOut₂ 0 = bvTrivialSatMagic
      · have hbn : (readU64LE workOut₂ 0 != bvTrivialSatMagic) = false := by simp [hne]
        simp only [hbn, Bool.false_eq_true, ↓reduceIte]
      · have hbn : (readU64LE workOut₂ 0 != bvTrivialSatMagic) = true := by simp [bne, hne]
        simp only [hbn, ↓reduceIte]
        refine Prod.ext rfl (Prod.ext rfl ?_)
        have hntake : workOut₁.take 8 ≠ Int.toBytes 8 bvTrivialSatMagic.toInt :=
          readU64LE_trivialSatMagic_ne_eq (by rw [hwl1]; exact h128) (hmagic_eq ▸ hne)
        rcases hbr with ⟨hbad, _⟩ |
            ⟨kcap, _, h3456, hkdl, _, h_mv, h_3456_k, h_k_end, h2376, hvals_ge, hvals_eq⟩
        · exact absurd hbad hntake
        · have hmv : readU64LE workOut₁ 2304 = readU64LE workOut₂ 2304 :=
            readU64LE_congr fun k hk => h_mv (2304 + k) (by omega) (by omega)
          have hvp1_len : 2368 + 8 ≤ workOut₁.length := h2376
          have hvp2_len : 2368 + 8 ≤ workOut₂.length := by omega
          have hvals_ge' : 3456 ≤ (readU64LE workOut₁ 2368 - workPtr₁).toNat := by
            rwa [← loadWord64LE_eq_readU64LE hvp1_len]
          have hvals_eq' :
              readU64LE workOut₁ 2368 - workPtr₁ = readU64LE workOut₂ 2368 - workPtr₂ := by
            rwa [← loadWord64LE_eq_readU64LE hvp1_len, ← loadWord64LE_eq_readU64LE hvp2_len]
          unfold extractSolverModel
          dsimp only
          rw [hmv, hvals_eq']
          have hlen_ext : (workOut₁.extract (readU64LE workOut₂ 2368 - workPtr₂).toNat
                ((readU64LE workOut₂ 2368 - workPtr₂).toNat +
                  2 * (readU64LE workOut₂ 2304).toNat)).length =
              (workOut₂.extract (readU64LE workOut₂ 2368 - workPtr₂).toNat
                ((readU64LE workOut₂ 2368 - workPtr₂).toNat +
                  2 * (readU64LE workOut₂ 2304).toNat)).length := by
            simp [List.extract, List.length_take, List.length_drop, hwl1, hwl2]
          apply List.ext_getElem?
          intro k
          by_cases hk : k < (workOut₁.extract (readU64LE workOut₂ 2368 - workPtr₂).toNat
              ((readU64LE workOut₂ 2368 - workPtr₂).toNat +
                2 * (readU64LE workOut₂ 2304).toNat)).length
          · rw [List.getElem?_eq_getElem hk, List.getElem?_eq_getElem (hlen_ext ▸ hk)]
            simp only [List.extract, List.getElem_take, List.getElem_drop]
            have hoff_lt : (readU64LE workOut₂ 2368 - workPtr₂).toNat + k < workInit.length := by
              simp only [List.extract, List.length_take, List.length_drop] at hk; omega
            have hoff_ge : 3456 ≤ (readU64LE workOut₂ 2368 - workPtr₂).toNat + k := by
              rw [← hvals_eq']; omega
            have heq := if hlt_k : (readU64LE workOut₂ 2368 - workPtr₂).toNat + k < kcap then
                h_3456_k _ hoff_ge hlt_k
              else
                h_k_end _ (by omega) hoff_lt
            rw [List.getElem?_eq_getElem (by omega), List.getElem?_eq_getElem (by omega)] at heq
            exact heq
          · rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by omega)]
    · have hbeq : (res₁.1.1 == 10#64) = false := beq_false_of_ne hr10
      simp only [hbeq, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
  · have hlt : workInit.length < 128 := by omega
    have hr1 := bvSolveBytes_lt128_eq (fuel := fuel) (m := m₁) hbuf₁ hlt
    have hr2 := bvSolveBytes_lt128_eq (fuel := fuel) (m := m₂) hbuf₂ hlt
    dsimp only [bvSolveBytesObs]
    change ((detOutcome kbLinkedMod bvSolveBytesFn args₁ m₁).1.1, _, _) =
      ((detOutcome kbLinkedMod bvSolveBytesFn args₂ m₂).1.1, _, _)
    rw [hr1, hr2]
    simp

private theorem exists_bv_valid_placement {progLen wlen : Nat} (hfit : progLen + wlen < 2 ^ 56) :
    ∃ p : BitVec 64 × BitVec 64,
      DetBuffersOk p.1 p.2 progLen wlen ∧ DisjointBytes p.1 progLen p.2 wlen := by
  let progPtr₀ : BitVec 64 := 0x100000#64
  let workNat := 0x100000 + ((progLen + 63) / 64) * 64
  let workPtr₀ : BitVec 64 := BitVec.ofNat 64 workNat
  have hwork_lt : workNat < 2 ^ 64 := by dsimp only [workNat]; omega
  have hw_nat : workPtr₀.toNat = workNat := by
    dsimp only [workPtr₀]; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hwork_lt]
  have hwork_ub : workNat ≤ 0x100000 + progLen + 63 := by dsimp only [workNat]; omega
  have hp_nat : progPtr₀.toNat = 0x100000 := rfl
  refine ⟨(progPtr₀, workPtr₀), ?_, .inr (.inr (.inl ?_))⟩
  · refine ⟨by dsimp only [progPtr₀]; decide, ?_, ?_, ?_, ?_, hfit⟩
    · intro h0
      have h1 := congrArg BitVec.toNat h0
      have h2 : (0#64 : BitVec 64).toNat = 0 := rfl
      have hge : 0x100000 ≤ workNat := Nat.le_add_right _ _
      rw [hw_nat, h2] at h1; omega
    · rw [hw_nat]; dsimp only [workNat]; rw [Nat.add_mul_mod_self_right]
    · rw [hp_nat]; omega
    · rw [hw_nat]; omega
  · rw [hw_nat, hp_nat]; dsimp only [workNat]; omega

/-- Pure buffer-address-free Bitblast+Kissat observable via `detFunc_of_reloc`: depends solely on
`(progBytes, workInit, fuel)`, invariant across all `DetBuffersOk` + `DisjointBytes` pairs. -/
theorem bv_solve_bytes_pure_det :
    ∃ F : List UInt8 → List UInt8 → BitVec 64 → BitVec 64 × BitVec 64 × List UInt8,
      ∀ (progBytes workInit : List UInt8) (fuel progPtr workPtr : BitVec 64),
        DetBuffersOk progPtr workPtr progBytes.length workInit.length →
        DisjointBytes progPtr progBytes.length workPtr workInit.length →
        bvSolveBytesObs progBytes workInit fuel progPtr workPtr = F progBytes workInit fuel := by
  let In := { x : List UInt8 × List UInt8 × BitVec 64 // x.1.length + x.2.1.length < 2 ^ 56 }
  let Valid : In → BitVec 64 × BitVec 64 → Prop := fun x p =>
    DetBuffersOk p.1 p.2 x.1.1.length x.1.2.1.length ∧
    DisjointBytes p.1 x.1.1.length p.2 x.1.2.1.length
  let Obs : In → BitVec 64 × BitVec 64 → BitVec 64 × BitVec 64 × List UInt8 :=
    fun x p => bvSolveBytesObs x.1.1 x.1.2.1 x.1.2.2 p.1 p.2
  have hcan : ∀ x : In, ∃ p, Valid x p := fun x => exists_bv_valid_placement x.2
  have hinv : ∀ x p₁ p₂, Valid x p₁ → Valid x p₂ → Obs x p₁ = Obs x p₂ :=
    fun _ _ _ h1 h2 => bvSolveBytesObs_reloc h1.1 h1.2 h2.1 h2.2
  obtain ⟨F_sub, hF⟩ := detFunc_of_reloc Valid Obs hcan hinv
  let F : List UInt8 → List UInt8 → BitVec 64 → BitVec 64 × BitVec 64 × List UInt8 :=
    fun pb wi fl =>
      if h : pb.length + wi.length < 2 ^ 56 then F_sub ⟨(pb, wi, fl), h⟩ else (0#64, 0#64, [])
  refine ⟨F, fun progBytes workInit fuel progPtr workPtr hbuf hdj => ?_⟩
  have hfit := hbuf.2.2.2.2.2
  dsimp only [F]
  simp only [hfit, ↓reduceDIte]
  exact hF ⟨(progBytes, workInit, fuel), hfit⟩ (progPtr, workPtr) ⟨hbuf, hdj⟩

private theorem disjointBytes_of_bytes_sep {p1 p2 : BitVec 64} {b1 b2 : List UInt8}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hp1 : p1.toNat + b1.length < 2 ^ 64) (hp2 : p2.toNat + b2.length < 2 ^ 64)
    (hm : (bytes p1 b1 ⋆ bytes p2 b2 ⋆ R) m) :
    DisjointBytes p1 b1.length p2 b2.length := by
  by_cases h1 : b1.length = 0
  · exact Or.inl h1
  · by_cases h2 : b2.length = 0
    · exact Or.inr (Or.inl h2)
    · right; right
      obtain ⟨m12, _, _, _, hm12, _⟩ := sep_iff.mp hm
      obtain ⟨m1, m2, _, hdj, h1eq, h2eq⟩ := sep_iff.mp hm12
      change b1.At p1 = m1 at h1eq
      change b2.At p2 = m2 at h2eq
      subst h1eq; subst h2eq
      exact Classical.byContradiction fun hnot => by
        have hlt1 : p1.toNat < p2.toNat + b2.length :=
          Classical.byContradiction fun hge => hnot (.inr (by omega))
        have hlt2 : p2.toNat < p1.toNat + b1.length :=
          Classical.byContradiction fun hge => hnot (.inl (by omega))
        let k := max p1.toNat p2.toNat
        have hk1 : BitVec.ofNat 64 k ∈ b1.At p1 := (mem_At_iff b1 p1 (BitVec.ofNat 64 k)).mpr
          ⟨k - p1.toNat, by omega, by
            apply BitVec.eq_of_toNat_eq
            rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
              Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega),
              Nat.mod_eq_of_lt (by omega)]
            omega⟩
        have hk2 : BitVec.ofNat 64 k ∈ b2.At p2 := (mem_At_iff b2 p2 (BitVec.ofNat 64 k)).mpr
          ⟨k - p2.toNat, by omega, by
            apply BitVec.eq_of_toNat_eq
            rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
              Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega),
              Nat.mod_eq_of_lt (by omega)]
            omega⟩
        have hbot := eq_empty_iff_forall_not_mem.mp hdj (BitVec.ofNat 64 k)
        rw [inter_eq, mem_inter_iff] at hbot
        exact hbot ⟨hk1, hk2⟩

private theorem bvSolveBytes_sep_mem_post {progPtr workPtr fuel : BitVec 64}
    {progBytes workInit : List UInt8}
    (hbuf : DetBuffersOk progPtr workPtr progBytes.length workInit.length)
    (hdj : DisjointBytes progPtr progBytes.length workPtr workInit.length) :
    let m := (progBytes.At progPtr).union (workInit.At workPtr)
    let args : Tup Val [i64, i64, i64, i64, i64] :=
      (progPtr, BitVec.ofNat 64 progBytes.length, workPtr, BitVec.ofNat 64 workInit.length,
        fuel, ())
    bitblastLinkedEnvOfPkg kissatUnsatPkg "bv_solve_bytes" [i64, i64, i64, i64, i64] [i64]
      args m (fun _ m' => (bytes progPtr progBytes ⋆ region workPtr workInit.length) m')
      (fun _ _ _ _ => False) := by
  intro m args
  have hsig : ("bv_solve_bytes", [i64, i64, i64, i64, i64], [i64]) ∈
      bitblastModule.fns.map Fn.sig := by
    refine List.mem_map.mpr ⟨Proofs.Full.bvSolveBytesFn, ?_, by decide⟩
    change Proofs.Full.bvSolveBytesFn ∈ bitblastModule.fns
    simp [bitblastModule, bitblastFns, Driver.fns, Driver.driver_fns,
      Proofs.Full.bvSolveBytesFn, Driver.bv_solve_bytes]
  refine Or.inr ⟨hsig, ?_⟩
  have hw_toNat : (BitVec.ofNat 64 workInit.length).toNat = workInit.length := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by have := hbuf.work_fit; omega)]
  have hm_sep : (bytes progPtr progBytes ⋆ region workPtr workInit.length ⋆ emp) m := by
    rw [sep_emp]
    exact sep_iff.mpr ⟨_, _, rfl, bytes_At_inter_empty hbuf.in_fit hbuf.work_fit hdj,
      rfl, ⟨workInit, rfl, rfl⟩⟩
  refine Proofs.Full.bitblastEnv_row_at 63
    ⟨"bv_solve_bytes", [i64, i64, i64, i64, i64], [i64], bvSolveBytesSpec, true⟩
    (by rfl) (by intro _ _ _ _ h; exact h) args m _ _ ?_
  refine ⟨progBytes, emp, ?_, by rw [hw_toNat]; exact hm_sep, fun r m' hm' _ _ => ?_⟩
  · rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by have := hbuf.in_fit; omega)]
  · rw [sep_emp, hw_toNat] at hm'; exact hm'

/-- Arch-free QBE-IR determinism for `kbLinkedMod` (`bv_solve_bytes`). -/
theorem bv_solve_bytes_ir_det :
    ∃ F : List UInt8 → List UInt8 → BitVec 64 → BitVec 64 × BitVec 64 × List UInt8,
      ∀ (progPtr workPtr fuel : BitVec 64) (progBytes workInit : List UInt8) (m : Mem 64),
        DetBuffersOk progPtr workPtr progBytes.length workInit.length →
        (bytes progPtr progBytes ⋆ bytes workPtr workInit) m →
        let obs := F progBytes workInit fuel
        let res := detOutcome kbLinkedMod bvSolveBytesFn
          (progPtr, BitVec.ofNat 64 progBytes.length, workPtr, BitVec.ofNat 64 workInit.length,
            fuel, ()) m
        res.1 = (obs.1, ()) ∧
        ∃ workOut : List UInt8, workOut.length = workInit.length ∧
          (bytes progPtr progBytes ⋆ bytes workPtr workOut) res.2 ∧
          (obs.1 = 10#64 →
            readU64LE workOut 0 = obs.2.1 ∧
            (readU64LE workOut 0 ≠ bvTrivialSatMagic →
              extractSolverModel workPtr workOut = obs.2.2)) := by
  obtain ⟨F, hF⟩ := bv_solve_bytes_pure_det
  refine ⟨F, fun progPtr workPtr fuel progBytes workInit m hbuf hm => ?_⟩
  have hm_emp : (bytes progPtr progBytes ⋆ bytes workPtr workInit ⋆ emp) m := by
    rw [sep_emp]; exact hm
  have hdj := disjointBytes_of_bytes_sep hbuf.in_fit hbuf.work_fit hm_emp
  have hm_eq : m = (progBytes.At progPtr).union (workInit.At workPtr) := by
    obtain ⟨m1, m2, hu, _, h1, h2⟩ := sep_iff.mp hm
    change progBytes.At progPtr = m1 at h1; change workInit.At workPtr = m2 at h2
    subst h1; subst h2; exact hu.symm
  subst hm_eq
  have hobs := hF progBytes workInit fuel progPtr workPtr hbuf hdj
  let args : Tup Val [i64, i64, i64, i64, i64] :=
    (progPtr, BitVec.ofNat 64 progBytes.length, workPtr, BitVec.ofNat 64 workInit.length,
      fuel, ())
  let m₀ := (progBytes.At progPtr).union (workInit.At workPtr)
  have hQ : bitblastLinkedEnvOfPkg kissatUnsatPkg "bv_solve_bytes" [i64, i64, i64, i64, i64]
      [i64] args m₀ (fun _ m' => (bytes progPtr progBytes ⋆ region workPtr workInit.length) m')
      (fun _ _ _ _ => False) := bvSolveBytes_sep_mem_post (fuel := fuel) hbuf hdj
  obtain ⟨hq, _, _⟩ := detOutcome_spec kbLinkedMod_moduleOk rfl kbLinkedMod_bvSolveBytes_mem hQ
  have hrev : (region workPtr workInit.length ⋆ bytes progPtr progBytes)
      (detOutcome kbLinkedMod bvSolveBytesFn args m₀).2 := by
    rw [sep_comm]; exact hq
  obtain ⟨workOut, hwl, hm_wo⟩ := region_sep_elim hrev
  have hm_out : (bytes progPtr progBytes ⋆ bytes workPtr workOut)
      (detOutcome kbLinkedMod bvSolveBytesFn args m₀).2 := by
    rw [sep_comm]; exact hm_wo
  have hload : (Mem.loadBytes
      (detOutcome kbLinkedMod bvSolveBytesFn args m₀).2 workPtr workInit.length).getD [] =
      workOut := by
    have hl := loadBytes_sep_At (by rw [hwl]; have := hbuf.work_fit; omega)
      (by rw [sep_comm]; exact hm_out)
    rw [← hwl, hl]; rfl
  have hr1 : (detOutcome kbLinkedMod bvSolveBytesFn args m₀).1.1 =
      (F progBytes workInit fuel).1 :=
    congrArg Prod.fst hobs
  refine ⟨Prod.ext hr1 rfl, workOut, hwl, hm_out, fun h10 => ?_⟩
  have h10_res : (detOutcome kbLinkedMod bvSolveBytesFn args m₀).1.1 = 10#64 :=
    hr1.trans h10
  have hbeq : ((detOutcome kbLinkedMod bvSolveBytesFn args m₀).1.1 == 10#64) = true :=
    beq_iff_eq.mpr h10_res
  have hm21 : readU64LE workOut 0 = (F progBytes workInit fuel).2.1 := by
    have h21 := congrArg (fun p : BitVec 64 × BitVec 64 × List UInt8 => p.2.1) hobs
    dsimp only [bvSolveBytesObs] at h21
    rw [hload, hbeq] at h21
    simpa only [↓reduceIte] using h21
  refine ⟨hm21, fun hnt => ?_⟩
  have h22 := congrArg (fun p : BitVec 64 × BitVec 64 × List UInt8 => p.2.2) hobs
  dsimp only [bvSolveBytesObs] at h22
  have hbn : (readU64LE workOut 0 != bvTrivialSatMagic) = true := by simp [bne, hnt]
  rw [hload, hbeq, hbn] at h22
  simpa only [Bool.true_and, ↓reduceIte] using h22

private theorem kbSolveBytesFn_det_eventually
    {T : Target} [PostPairOk T] {L : TargetLayout T} {lt : LegalTarget}
    {hcl : Rega.LabelClean T.toIsa} {nX maxBound : Nat}
    (cert : LinkedCert T L lt hcl kbLinkedMod [] [] nX maxBound)
    (hleg : LegalSigAll lt kbLinkedMod.fns)
    (h : T.mach.Host) (k₀ : Nat)
    (hc : cert.code.IsInfixAt (T.mach.prog h) k₀) (hu : T.LabelsUnique h)
    {args : Tup Val [i64, i64, i64, i64, i64]} {m : Mem 64} {Q : Post [i64]}
    (hQ : bitblastLinkedEnvOfPkg kissatUnsatPkg "bv_solve_bytes" [i64, i64, i64, i64, i64]
      [i64] args m Q (fun _ _ _ _ => False))
    {s : T.mach.MData} {ra : T.mach.Addr} {R : Mem 64 → Prop}
    (ha : T.ArgsIn args s) (hra : T.frameSpec.raReg s ra)
    (hsp : T.frameSpec.spEntry (T.mach.getGpr s T.frame.sp))
    (hmem : (T.mach.mem s =⋆ Eq m ⋆
      T.Entry (T.mach.getGpr s T.frame.sp) ra (cert.bound "bv_solve_bytes") ⋆ R)) :
    Eventually (T.mach.step h)
      (fun st =>
        T.mach.pc st = ra ∧
        Q (detOutcome kbLinkedMod bvSolveBytesFn args m).1
          (detOutcome kbLinkedMod bvSolveBytesFn args m).2 ∧
        T.RetsIn (detOutcome kbLinkedMod bvSolveBytesFn args m).1 (T.mach.data st) ∧
        T.Restored s (T.mach.data st) ∧
        (T.mach.mem (T.mach.data st) =⋆
          Eq (detOutcome kbLinkedMod bvSolveBytesFn args m).2 ⋆
          T.Exit (T.mach.getGpr s T.frame.sp) (cert.bound "bv_solve_bytes") ⋆ R))
      (T.mach.mkState s (T.mach.labelAddr h "bv_solve_bytes")) := by
  have hfnSpec := (cert.fnSpec_orRun h (bitblastLinkedEnvOfPkg kissatUnsatPkg) k₀ hc hu
    kbLinkedMod_moduleOk rfl kbLinkedMod_opsDet hleg kbLinkedMod_bvSolveBytes_mem
    (fun _ _ _ _ _ he => bitblastLinkedEnv_noExit kissatUnsatPkg _ _ _ _ _ _ _ _ he)).2
  refine Target.FnSpec.det_eventually hfnSpec (detOutcome kbLinkedMod bvSolveBytesFn)
    (fun args' m' Q' hQ' => ?_) args m Q hQ s ra R ha hra hsp hmem
  obtain ⟨hq, fuel, hrun⟩ :=
    detOutcome_spec kbLinkedMod_moduleOk rfl kbLinkedMod_bvSolveBytes_mem hQ'
  refine Or.inr ⟨bvSolveBytesFn.body, fuel,
    .ok (detOutcome kbLinkedMod bvSolveBytesFn args' m').1
      (detOutcome kbLinkedMod bvSolveBytesFn args' m').2,
    lookupFn_of_mem kbLinkedMod_moduleOk.nodup kbLinkedMod_bvSolveBytes_mem,
    hrun, (fun h' => by cases h'), ⟨hq, rfl, rfl⟩⟩

/-- **Theorem B PR-3b Arch-Parametric Machine Determinism (`bv_solve_bytes_det_of_cert`)**:
for any `LinkedCert` over `kbLinkedMod` (x86-64 or AArch64 `KLinked.kbCert`), there exists a
pure address-independent function `F` of `(progBytes, workInit, fuel)` such that every compliant
arbitrary-`Host` execution returns `F.1`, preserves `progBytes`, and on `10#64` agrees on
`readU64LE workOut 0 = F.2.1` and (when non-trivial SAT) `extractSolverModel` = `F.2.2`. -/
theorem bv_solve_bytes_det_of_cert
    {T : Target} [PostPairOk T] {L : TargetLayout T} {lt : LegalTarget}
    {hcl : Rega.LabelClean T.toIsa} {nX maxBound : Nat}
    (cert : LinkedCert T L lt hcl kbLinkedMod [] [] nX maxBound)
    (hleg : LegalSigAll lt kbLinkedMod.fns) :
    ∃ F : List UInt8 → List UInt8 → BitVec 64 → BitVec 64 × BitVec 64 × List UInt8,
      ∀ (h : T.mach.Host) (k₀ : Nat),
        cert.code.IsInfixAt (T.mach.prog h) k₀ → T.LabelsUnique h →
        ∀ (progBytes workInit : List UInt8) (fuel progPtr workPtr : BitVec 64),
          DetBuffersOk progPtr workPtr progBytes.length workInit.length →
          ∀ (s : T.mach.MData) (ra : T.mach.Addr) (R : Mem 64 → Prop),
            T.ArgsIn (as := [i64, i64, i64, i64, i64])
              (progPtr, BitVec.ofNat 64 progBytes.length, workPtr,
                BitVec.ofNat 64 workInit.length, fuel, ()) s →
            T.frameSpec.raReg s ra →
            T.frameSpec.spEntry (T.mach.getGpr s T.frame.sp) →
            (T.mach.mem s =⋆
              bytes progPtr progBytes ⋆ bytes workPtr workInit ⋆
              T.Entry (T.mach.getGpr s T.frame.sp) ra
                (cert.bound "bv_solve_bytes") ⋆ R) →
            Eventually (T.mach.step h)
              (fun st =>
                let obs := F progBytes workInit fuel
                T.mach.pc st = ra ∧
                T.RetsIn (bs := [i64]) (obs.1, ()) (T.mach.data st) ∧
                T.Restored s (T.mach.data st) ∧
                ∃ workOut : List UInt8, workOut.length = workInit.length ∧
                  (obs.1 = 10#64 →
                    readU64LE workOut 0 = obs.2.1 ∧
                    (readU64LE workOut 0 ≠ bvTrivialSatMagic →
                      extractSolverModel workPtr workOut = obs.2.2)) ∧
                  (T.mach.mem (T.mach.data st) =⋆
                    bytes progPtr progBytes ⋆ bytes workPtr workOut ⋆
                    T.Exit (T.mach.getGpr s T.frame.sp)
                      (cert.bound "bv_solve_bytes") ⋆ R))
              (T.mach.mkState s (T.mach.labelAddr h "bv_solve_bytes")) := by
  obtain ⟨F, hF_ir⟩ := bv_solve_bytes_ir_det
  refine ⟨F, fun h k₀ hc hu progBytes workInit fuel progPtr workPtr hbuf s ra R
      ha hra hsp hmem => ?_⟩
  let m₀ := (progBytes.At progPtr).union (workInit.At workPtr)
  have hdj : DisjointBytes progPtr progBytes.length workPtr workInit.length :=
    disjointBytes_of_bytes_sep hbuf.in_fit hbuf.work_fit (by rw [sep_assoc] at hmem; exact hmem)
  have hmem_re : (T.mach.mem s =⋆
      Eq m₀ ⋆ T.Entry (T.mach.getGpr s T.frame.sp) ra (cert.bound "bv_solve_bytes") ⋆ R) := by
    obtain ⟨m12e, mr, hu_r, hdj_r, hm12e, hmr⟩ := sep_iff.mp hmem
    obtain ⟨m12, me, hu_e, hdj_e, hm12, hme⟩ := sep_iff.mp hm12e
    obtain ⟨m1, m2, hu12, _, h1, h2⟩ := sep_iff.mp hm12
    change progBytes.At progPtr = m1 at h1; change workInit.At workPtr = m2 at h2
    subst h1; subst h2; rw [← hu12] at hu_e hdj_e
    exact sep_iff.mpr ⟨m12e, mr, hu_r, hdj_r, sep_iff.mpr ⟨m₀, me, hu_e, hdj_e, rfl, hme⟩, hmr⟩
  have hm₀_sep : (bytes progPtr progBytes ⋆ bytes workPtr workInit) m₀ :=
    sep_iff.mpr ⟨_, _, rfl, bytes_At_inter_empty hbuf.in_fit hbuf.work_fit hdj, rfl, rfl⟩
  have hQ := bvSolveBytes_sep_mem_post (fuel := fuel) hbuf hdj
  have hev := kbSolveBytesFn_det_eventually cert hleg h k₀ hc hu hQ ha hra hsp hmem_re
  obtain ⟨hr_ir, workOut, hwl, hm_wo, h10_ir⟩ :=
    hF_ir progPtr workPtr fuel progBytes workInit m₀ hbuf hm₀_sep
  refine eventually_weaken _ _ _ _ (fun st hst => ?_) hev
  rcases hst with ⟨hpc, _, hrets, hrest, hmem'⟩
  refine ⟨hpc, hr_ir ▸ hrets, hrest, workOut, hwl, h10_ir, ?_⟩
  rw [sep_assoc, sep_iff] at hmem'
  rcases hmem' with ⟨_, b, hu_b, hdj_b, rfl, hb⟩
  have hm_out : ((bytes progPtr progBytes ⋆ bytes workPtr workOut) ⋆
      (T.Exit (T.mach.getGpr s T.frame.sp) (cert.bound "bv_solve_bytes") ⋆ R))
      (T.mach.mem (T.mach.data st)) :=
    sep_iff.mpr ⟨_, b, hu_b, hdj_b, hm_wo, hb⟩
  simpa only [sep_assoc] using hm_out

/-- Zero-initialized work buffer (`workInit := List.replicate wlen 0`) specialization ready for
`Claims/{X64,Arm64}/Determinism.lean`. -/
theorem bv_solve_bytes_zero_work_det_of_cert
    {T : Target} [PostPairOk T] {L : TargetLayout T} {lt : LegalTarget}
    {hcl : Rega.LabelClean T.toIsa} {nX maxBound : Nat}
    (cert : LinkedCert T L lt hcl kbLinkedMod [] [] nX maxBound)
    (hleg : LegalSigAll lt kbLinkedMod.fns) :
    ∃ F : List UInt8 → Nat → BitVec 64 → BitVec 64 × BitVec 64 × List UInt8,
      ∀ (h : T.mach.Host) (k₀ : Nat),
        cert.code.IsInfixAt (T.mach.prog h) k₀ → T.LabelsUnique h →
        ∀ (progBytes : List UInt8) (wlen : Nat) (fuel progPtr workPtr : BitVec 64),
          DetBuffersOk progPtr workPtr progBytes.length wlen →
          ∀ (s : T.mach.MData) (ra : T.mach.Addr) (R : Mem 64 → Prop),
            T.ArgsIn (as := [i64, i64, i64, i64, i64])
              (progPtr, BitVec.ofNat 64 progBytes.length, workPtr,
                BitVec.ofNat 64 wlen, fuel, ()) s →
            T.frameSpec.raReg s ra →
            T.frameSpec.spEntry (T.mach.getGpr s T.frame.sp) →
            (T.mach.mem s =⋆
              bytes progPtr progBytes ⋆ bytes workPtr (List.replicate wlen 0) ⋆
              T.Entry (T.mach.getGpr s T.frame.sp) ra
                (cert.bound "bv_solve_bytes") ⋆ R) →
            Eventually (T.mach.step h)
              (fun st =>
                let obs := F progBytes wlen fuel
                T.mach.pc st = ra ∧
                T.RetsIn (bs := [i64]) (obs.1, ()) (T.mach.data st) ∧
                T.Restored s (T.mach.data st) ∧
                ∃ workOut : List UInt8, workOut.length = wlen ∧
                  (obs.1 = 10#64 →
                    readU64LE workOut 0 = obs.2.1 ∧
                    (readU64LE workOut 0 ≠ bvTrivialSatMagic →
                      extractSolverModel workPtr workOut = obs.2.2)) ∧
                  (T.mach.mem (T.mach.data st) =⋆
                    bytes progPtr progBytes ⋆ bytes workPtr workOut ⋆
                    T.Exit (T.mach.getGpr s T.frame.sp)
                      (cert.bound "bv_solve_bytes") ⋆ R))
              (T.mach.mkState s (T.mach.labelAddr h "bv_solve_bytes")) := by
  obtain ⟨F0, hdet0⟩ := bv_solve_bytes_det_of_cert cert hleg
  refine ⟨fun pb wl fl => F0 pb (List.replicate wl 0) fl,
    fun h k₀ hc hu progBytes wlen fuel progPtr workPtr hbuf s ra R ha hra hsp hmem => ?_⟩
  have hw_len : (List.replicate wlen (0 : UInt8)).length = wlen := List.length_replicate
  have hev := hdet0 h k₀ hc hu progBytes (List.replicate wlen 0) fuel progPtr workPtr
    (by rw [hw_len]; exact hbuf) s ra R (by rw [hw_len]; exact ha) hra hsp hmem
  refine eventually_weaken _ _ _ _ (fun st hst => ?_) hev
  rcases hst with ⟨hpc, hrets, hrest, workOut, hwo_l, h10, hmem'⟩
  exact ⟨hpc, hrets, hrest, workOut, hwo_l.trans hw_len, h10, hmem'⟩

end

end LeanQbe.T.Examples.Bitblast.DetReloc
