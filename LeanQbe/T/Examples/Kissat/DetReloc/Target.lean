/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Det.TargetLift
public import LeanQbe.T.Examples.Kissat.DetReloc.Boundary
public import LeanQbe.T.Examples.Kissat.Build.Inl.Full
import Kraken.Mem

/-!
# Target-Parametric Machine-Level Determinism for Kissat (`Kissat.DetReloc.Target`)

100% architecture-parametric (`0` `Amd64` or `Arm64` imports, `0` `Kissat.Proof.*` imports):
lifts `Boundary.lean`'s `kissat_solve_bytes_reloc` & `kissat_solve_bytes_reloc_indep_of_ext0`
through `LinkedCert` (`kissatModule.inlinePlan Build.Inl.Full.fullPlan`) and
`Target.FnSpec.det_eventually` / `detFunc_of_reloc`:
- `kissat_solve_bytes_pure_det`: pure buffer-address-free solver observable `F_pure` via
  `detFunc_of_reloc`, invariant across valid placements and scalar-equivalent initial buffers.
- `kissat_solve_bytes_det_of_cert`: arbitrary-`Host` machine operational determinism
  (`Eventually (T.mach.step h)`) with unified `F_pure`, `Solver.SolveBytesPostDual`, preserved
  `cnfBytes`, scalar-equivalent output work buffer, and matching `extractSolverModel` on `10#64`.
- `kissat_solve_bytes_ext0_det_of_cert`: Bitblast `[0, 2304)` overlay machine corollary (identical
  post `[0, 2304)` `M6HdrExt` bytes alongside return code, scalars, and model when
  `kissat_init_workspace` succeeds, e.g. `ret = 10#64` / `20#64`).
- `kissat_solve_bytes_zero_work_det_of_cert`: `workInit := List.replicate wlen 0` specialization
  ready for `Claims/{X64,Arm64}/Determinism.lean`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Kissat.DetReloc

open Std.Sat Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.Examples.Kissat
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Src.Full
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Proofs.Full
open LeanQbe.T.Examples.Kissat.Build.Inl.Full

public section

/-- Observable IR outcome of `kissat_solve_bytes` at concrete placement `(inPtr, workPtr)`:
return code `r.1`, masked scalar output bytes `maskKissatScalars wOut`, and extracted SAT model
(`extractSolverModel workPtr wOut`) when `r.1 = 10#64` (else `[]`). -/
@[expose] noncomputable def kissatSolveObs
    (cnfBytes wInit : List UInt8) (fuel inPtr workPtr : BitVec 64) :
    BitVec 64 × List UInt8 × List UInt8 :=
  let m := (cnfBytes.At inPtr).union (wInit.At workPtr)
  let res := detOutcome kissatModule fnSolveBytes
    (inPtr, BitVec.ofNat 64 cnfBytes.length, workPtr, BitVec.ofNat 64 wInit.length, fuel, ()) m
  let wOut := (Mem.loadBytes res.2 workPtr wInit.length).getD []
  (res.1.1, maskKissatScalars wOut,
    if res.1.1 == 10#64 then extractSolverModel workPtr wOut else [])

private theorem exists_valid_placement {inLen wlen : Nat} (hfit : inLen + wlen < 2 ^ 56) :
    ∃ p : BitVec 64 × BitVec 64,
      DetBuffersOk p.1 p.2 inLen wlen ∧ DisjointBytes p.1 inLen p.2 wlen := by
  let inPtr₀ : BitVec 64 := 0x100000#64
  let workNat := 0x100000 + ((inLen + 63) / 64) * 64
  let workPtr₀ : BitVec 64 := BitVec.ofNat 64 workNat
  have hwork_lt : workNat < 2 ^ 64 := by dsimp only [workNat]; omega
  have hw_nat : workPtr₀.toNat = workNat := by
    dsimp only [workPtr₀]; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hwork_lt]
  have hwork_ub : workNat ≤ 0x100000 + inLen + 63 := by
    dsimp only [workNat]; omega
  have hin_nat : inPtr₀.toNat = 0x100000 := rfl
  refine ⟨(inPtr₀, workPtr₀), ?_, .inr (.inr (.inl ?_))⟩
  · refine ⟨by dsimp only [inPtr₀]; decide, ?_, ?_, ?_, ?_, hfit⟩
    · intro h0
      have h1 := congrArg BitVec.toNat h0
      have h2 : (0#64 : BitVec 64).toNat = 0 := rfl
      have hge : 0x100000 ≤ workNat := Nat.le_add_right _ _
      rw [hw_nat, h2] at h1; omega
    · rw [hw_nat]; dsimp only [workNat]; rw [Nat.add_mul_mod_self_right]
    · rw [hin_nat]; omega
    · rw [hw_nat]; omega
  · rw [hw_nat, hin_nat]; dsimp only [workNat]; omega

private theorem kissatSolveObs_reloc
    {cnfBytes wInit₁ wInit₂ : List UInt8} {fuel inPtr₁ workPtr₁ inPtr₂ workPtr₂ : BitVec 64}
    (hbuf₁ : DetBuffersOk inPtr₁ workPtr₁ cnfBytes.length wInit₁.length)
    (hdj₁ : DisjointBytes inPtr₁ cnfBytes.length workPtr₁ wInit₁.length)
    (hbuf₂ : DetBuffersOk inPtr₂ workPtr₂ cnfBytes.length wInit₂.length)
    (hdj₂ : DisjointBytes inPtr₂ cnfBytes.length workPtr₂ wInit₂.length)
    (hw_len : wInit₁.length = wInit₂.length) (hscal : kissatScalarBytesEq wInit₁ wInit₂) :
    kissatSolveObs cnfBytes wInit₁ fuel inPtr₁ workPtr₁ =
      kissatSolveObs cnfBytes wInit₂ fuel inPtr₂ workPtr₂ := by
  let res₁ := detOutcome kissatModule fnSolveBytes
    (inPtr₁, BitVec.ofNat 64 cnfBytes.length, workPtr₁, BitVec.ofNat 64 wInit₁.length, fuel, ())
    ((cnfBytes.At inPtr₁).union (wInit₁.At workPtr₁))
  let res₂ := detOutcome kissatModule fnSolveBytes
    (inPtr₂, BitVec.ofNat 64 cnfBytes.length, workPtr₂, BitVec.ofNat 64 wInit₂.length, fuel, ())
    ((cnfBytes.At inPtr₂).union (wInit₂.At workPtr₂))
  obtain ⟨hr_eq, wOut₁, wOut₂, hl₁, hl₂, hm₁, hm₂, hscal_out, hmod⟩ :=
    kissat_solve_bytes_reloc (fuel := fuel) hbuf₁ hdj₁ hbuf₂ hdj₂ hw_len hscal
  change res₁.1 = res₂.1 at hr_eq
  change (bytes inPtr₁ cnfBytes ⋆ bytes workPtr₁ wOut₁) res₁.2 at hm₁
  change (bytes inPtr₂ cnfBytes ⋆ bytes workPtr₂ wOut₂) res₂.2 at hm₂
  have hl1' : (Mem.loadBytes res₁.2 workPtr₁ wInit₁.length).getD [] = wOut₁ := by
    have hload := loadBytes_sep_At (by rw [hl₁]; have := hbuf₁.work_fit; omega)
      (by rw [sep_comm]; exact hm₁)
    rw [← hl₁, hload]; rfl
  have hl2' : (Mem.loadBytes res₂.2 workPtr₂ wInit₂.length).getD [] = wOut₂ := by
    have hload := loadBytes_sep_At (by rw [hl₂]; have := hbuf₂.work_fit; omega)
      (by rw [sep_comm]; exact hm₂)
    rw [← hl₂, hload]; rfl
  have hmask_eq : maskKissatScalars wOut₁ = maskKissatScalars wOut₂ :=
    kissatScalarBytesEq_iff_mask.mp hscal_out
  dsimp only [kissatSolveObs]
  change (res₁.1.1, maskKissatScalars ((Mem.loadBytes res₁.2 workPtr₁ wInit₁.length).getD []),
      if res₁.1.1 == 10#64 then
        extractSolverModel workPtr₁ ((Mem.loadBytes res₁.2 workPtr₁ wInit₁.length).getD [])
      else []) =
    (res₂.1.1, maskKissatScalars ((Mem.loadBytes res₂.2 workPtr₂ wInit₂.length).getD []),
      if res₂.1.1 == 10#64 then
        extractSolverModel workPtr₂ ((Mem.loadBytes res₂.2 workPtr₂ wInit₂.length).getD [])
      else [])
  have hr11 : res₁.1.1 = res₂.1.1 := congrArg Prod.fst hr_eq
  rw [hl1', hl2', ← hr11, hmask_eq]
  by_cases h10 : res₁.1.1 = 10#64
  · have hbeq : (res₁.1.1 == 10#64) = true := beq_iff_eq.mpr h10
    simp only [hbeq, ↓reduceIte, hmod h10]
  · have hbeq : (res₁.1.1 == 10#64) = false := beq_false_of_ne h10
    simp only [hbeq, Bool.false_eq_true, ↓reduceIte]

/-- Pure buffer-address-free solver observable obtained via `detFunc_of_reloc`: depends solely on
`(cnfBytes, maskKissatScalars wInit, fuel)`, invariant across valid placements `(inPtr, workPtr)`
and scalar-equivalent initial work buffers. -/
theorem kissat_solve_bytes_pure_det :
    ∃ F : { x : List UInt8 × List UInt8 × BitVec 64 //
        x.1.length + x.2.1.length < 2 ^ 56 } → BitVec 64 × List UInt8 × List UInt8,
      ∀ (cnfBytes wInit : List UInt8) (fuel inPtr workPtr : BitVec 64)
        (hfit : cnfBytes.length + wInit.length < 2 ^ 56),
        DetBuffersOk inPtr workPtr cnfBytes.length wInit.length →
        DisjointBytes inPtr cnfBytes.length workPtr wInit.length →
        kissatSolveObs cnfBytes wInit fuel inPtr workPtr =
          F ⟨(cnfBytes, maskKissatScalars wInit, fuel),
            by rw [maskKissatScalars_length]; exact hfit⟩ := by
  let In := { x : List UInt8 × List UInt8 × BitVec 64 // x.1.length + x.2.1.length < 2 ^ 56 }
  let Valid : In → BitVec 64 × BitVec 64 → Prop := fun x p =>
    DetBuffersOk p.1 p.2 x.1.1.length x.1.2.1.length ∧
    DisjointBytes p.1 x.1.1.length p.2 x.1.2.1.length
  let Obs : In → BitVec 64 × BitVec 64 → BitVec 64 × List UInt8 × List UInt8 :=
    fun x p => kissatSolveObs x.1.1 x.1.2.1 x.1.2.2 p.1 p.2
  have hcan : ∀ x : In, ∃ p, Valid x p := fun x => exists_valid_placement x.2
  have hinv : ∀ x p₁ p₂, Valid x p₁ → Valid x p₂ → Obs x p₁ = Obs x p₂ :=
    fun _ _ _ h1 h2 => kissatSolveObs_reloc h1.1 h1.2 h2.1 h2.2 rfl (kissatScalarBytesEq_refl _)
  obtain ⟨F, hF⟩ := detFunc_of_reloc Valid Obs hcan hinv
  refine ⟨F, fun cnfBytes wInit fuel inPtr workPtr hfit hbuf hdj => ?_⟩
  let xMask : In := ⟨(cnfBytes, maskKissatScalars wInit, fuel),
    by rw [maskKissatScalars_length]; exact hfit⟩
  obtain ⟨p₀, hp₀⟩ := hcan xMask
  have h1 : kissatSolveObs cnfBytes wInit fuel inPtr workPtr = Obs xMask p₀ :=
    kissatSolveObs_reloc hbuf hdj hp₀.1 hp₀.2 (maskKissatScalars_length wInit).symm
      (kissatScalarBytesEq_mask_self wInit)
  exact h1.trans (hF xMask p₀ hp₀)

private theorem fullSolveBytesFn_det_eventually
    {T : Target} [PostPairOk T] {L : TargetLayout T} {lt : LegalTarget}
    {hcl : Rega.LabelClean T.toIsa} {nX maxBound : Nat}
    (cert : LinkedCert T L lt hcl (kissatModule.inlinePlan fullPlan) [] [] nX maxBound)
    (hleg : LegalSigAll lt kissatModule.fns)
    (h : T.mach.Host) (k₀ : Nat)
    (hc : cert.code.IsInfixAt (T.mach.prog h) k₀) (hu : T.LabelsUnique h)
    {args : Tup Val [i64, i64, i64, i64, i64]} {m : Mem 64} {Q : Post [i64]}
    (hQ : fullEnv "kissat_solve_bytes" [i64, i64, i64, i64, i64] [i64]
      args m Q (fun _ _ _ _ => False))
    {s : T.mach.MData} {ra : T.mach.Addr} {R : Mem 64 → Prop}
    (ha : T.ArgsIn args s) (hra : T.frameSpec.raReg s ra)
    (hsp : T.frameSpec.spEntry (T.mach.getGpr s T.frame.sp))
    (hmem : (T.mach.mem s =⋆ Eq m ⋆
      T.Entry (T.mach.getGpr s T.frame.sp) ra (cert.bound "kissat_solve_bytes") ⋆ R)) :
    Eventually (T.mach.step h)
      (fun st =>
        T.mach.pc st = ra ∧
        Q (detOutcome kissatModule fnSolveBytes args m).1
          (detOutcome kissatModule fnSolveBytes args m).2 ∧
        T.RetsIn (detOutcome kissatModule fnSolveBytes args m).1 (T.mach.data st) ∧
        T.Restored s (T.mach.data st) ∧
        (T.mach.mem (T.mach.data st) =⋆
          Eq (detOutcome kissatModule fnSolveBytes args m).2 ⋆
          T.Exit (T.mach.getGpr s T.frame.sp) (cert.bound "kissat_solve_bytes") ⋆ R))
      (T.mach.mkState s (T.mach.labelAddr h "kissat_solve_bytes")) := by
  have hfnSpec := (cert.fnSpec_orRun_inlinePlan h fullEnv k₀ hc hu full_moduleOk
    kissatModule_noExit kissatModule_opsDet hleg fullSolveBytesFn_mem
    (fullEnv_noExit _ fullSolveBytesFn_mem)).2
  refine Target.FnSpec.det_eventually hfnSpec (detOutcome kissatModule fullSolveBytesFn)
    (fun args' m' Q' hQ' => ?_) args m Q hQ s ra R ha hra hsp hmem
  obtain ⟨hq, fuel, hrun⟩ := detOutcome_spec full_moduleOk rfl fullSolveBytesFn_mem hQ'
  refine Or.inr ⟨fullSolveBytesFn.body, fuel,
    .ok (detOutcome kissatModule fullSolveBytesFn args' m').1
      (detOutcome kissatModule fullSolveBytesFn args' m').2,
    lookupFn_of_mem full_moduleOk.nodup fullSolveBytesFn_mem, hrun, ?_, ⟨hq, rfl, rfl⟩⟩
  intro h'; cases h'

/-- **Theorem B PR-3a Arch-Parametric Machine Determinism (`kissat_solve_bytes_det_of_cert`)**:
for any `LinkedCert` over `kissatModule.inlinePlan fullPlan` (x86-64 or AArch64), there exists a
pure address-independent function `solveDet` of `(cnfBytes, maskKissatScalars wInit, fuel)` such
that every compliant machine execution from `(cnfBytes.At inPtr).union (wInit.At workPtr)` halts
with return code `(solveDet ...).1`, `Solver.SolveBytesPostDual`, preserved `cnfBytes`,
`kissatScalarBytesEq`-invariant output work buffer `wOut`, and matching `extractSolverModel` when
`ret = 10#64`. -/
theorem kissat_solve_bytes_det_of_cert
    {T : Target} [PostPairOk T] {L : TargetLayout T} {lt : LegalTarget}
    {hcl : Rega.LabelClean T.toIsa} {nX maxBound : Nat}
    (cert : LinkedCert T L lt hcl (kissatModule.inlinePlan fullPlan) [] [] nX maxBound)
    (hleg : LegalSigAll lt kissatModule.fns) :
    ∃ solveDet : { x : List UInt8 × List UInt8 × BitVec 64 //
        x.1.length + x.2.1.length < 2 ^ 56 } → BitVec 64 × List UInt8 × List UInt8,
      ∀ (h : T.mach.Host) (k₀ : Nat),
        cert.code.IsInfixAt (T.mach.prog h) k₀ → T.LabelsUnique h →
        ∀ (cnfBytes wInit : List UInt8) (fuel inPtr workPtr : BitVec 64)
          (hfit : cnfBytes.length + wInit.length < 2 ^ 56),
          DetBuffersOk inPtr workPtr cnfBytes.length wInit.length →
          DisjointBytes inPtr cnfBytes.length workPtr wInit.length →
          ∀ (s : T.mach.MData) (ra : T.mach.Addr) (R : Mem 64 → Prop),
            T.ArgsIn (as := [i64, i64, i64, i64, i64])
              (inPtr, BitVec.ofNat 64 cnfBytes.length, workPtr,
                BitVec.ofNat 64 wInit.length, fuel, ()) s →
            T.frameSpec.raReg s ra →
            T.frameSpec.spEntry (T.mach.getGpr s T.frame.sp) →
            (T.mach.mem s =⋆
              Eq ((cnfBytes.At inPtr).union (wInit.At workPtr)) ⋆
              T.Entry (T.mach.getGpr s T.frame.sp) ra
                (cert.bound "kissat_solve_bytes") ⋆ R) →
            Eventually (T.mach.step h)
              (fun st =>
                let obs := solveDet ⟨(cnfBytes, maskKissatScalars wInit, fuel),
                  by rw [maskKissatScalars_length]; exact hfit⟩
                T.mach.pc st = ra ∧
                Solver.SolveBytesPostDual cnfBytes inPtr workPtr fuel wInit.length obs.1 ∧
                T.RetsIn (bs := [i64]) (obs.1, ()) (T.mach.data st) ∧
                T.Restored s (T.mach.data st) ∧
                ∃ wOut : List UInt8, wOut.length = wInit.length ∧
                  maskKissatScalars wOut = obs.2.1 ∧
                  (obs.1 = 10#64 → extractSolverModel workPtr wOut = obs.2.2) ∧
                  (T.mach.mem (T.mach.data st) =⋆
                    bytes inPtr cnfBytes ⋆ bytes workPtr wOut ⋆
                    T.Exit (T.mach.getGpr s T.frame.sp)
                      (cert.bound "kissat_solve_bytes") ⋆ R))
              (T.mach.mkState s (T.mach.labelAddr h "kissat_solve_bytes")) := by
  obtain ⟨solveDet, hsolve⟩ := kissat_solve_bytes_pure_det
  refine ⟨solveDet, fun h k₀ hc hu cnfBytes wInit fuel inPtr workPtr hfit hbuf hdj
      s ra R ha hra hsp hmem => ?_⟩
  let m := (cnfBytes.At inPtr).union (wInit.At workPtr)
  let args : Tup Val [i64, i64, i64, i64, i64] :=
    (inPtr, BitVec.ofNat 64 cnfBytes.length, workPtr, BitVec.ofNat 64 wInit.length, fuel, ())
  let res := detOutcome kissatModule fnSolveBytes args m
  have hm_sep : Solver.solveBytesMem inPtr workPtr cnfBytes wInit.length m := by
    have hdj_m := bytes_At_inter_empty hbuf.in_fit hbuf.work_fit hdj
    exact sep_iff.mpr ⟨_, _, rfl, hdj_m, rfl, ⟨wInit, rfl, rfl⟩⟩
  have hQ : fullEnv "kissat_solve_bytes" [i64, i64, i64, i64, i64] [i64]
      args m (fun r m' =>
        Solver.SolveBytesPostDual cnfBytes inPtr workPtr fuel wInit.length r.1 ∧
        Solver.solveBytesMem inPtr workPtr cnfBytes wInit.length m')
      (fun _ _ _ _ => False) :=
    fullEnv_solve_bytes_dual_of ⟨(cnfBytes, wInit.length), emp,
      ⟨rfl, rfl, hbuf.in_fit, hbuf.work_fit⟩,
      by rw [sep_emp]; exact hm_sep,
      fun r _ m' hpost hm' => ⟨hpost, by rw [sep_emp] at hm'; exact hm'⟩⟩
  have hev := fullSolveBytesFn_det_eventually cert hleg h k₀ hc hu hQ ha hra hsp hmem
  have hobs := hsolve cnfBytes wInit fuel inPtr workPtr hfit hbuf hdj
  refine eventually_weaken _ _ _ _ (fun st hst => ?_) hev
  rcases hst with ⟨hpc, ⟨hpost, hm_post⟩, hrets, hrest, hmem'⟩
  have hrev : (region workPtr wInit.length ⋆ bytes inPtr cnfBytes) res.2 := by
    change (bytes inPtr cnfBytes ⋆ region workPtr wInit.length) res.2 at hm_post
    rw [sep_comm]; exact hm_post
  obtain ⟨wOut, hw_len, hm_w⟩ := region_sep_elim hrev
  have hm_cw : (bytes inPtr cnfBytes ⋆ bytes workPtr wOut) res.2 := by
    change (bytes workPtr wOut ⋆ bytes inPtr cnfBytes) res.2 at hm_w
    rw [sep_comm]; exact hm_w
  have hload : (Mem.loadBytes res.2 workPtr wInit.length).getD [] = wOut := by
    have hl := loadBytes_sep_At (by rw [hw_len]; have := hbuf.work_fit; omega)
      (by rw [sep_comm]; exact hm_cw)
    rw [← hw_len, hl]; rfl
  have hr1_eq : res.1.1 =
      (solveDet ⟨(cnfBytes, maskKissatScalars wInit, fuel),
        by rw [maskKissatScalars_length]; exact hfit⟩).1 :=
    congrArg Prod.fst hobs
  have hret_eq : res.1 =
      ((solveDet ⟨(cnfBytes, maskKissatScalars wInit, fuel),
        by rw [maskKissatScalars_length]; exact hfit⟩).1, ()) :=
    Prod.ext hr1_eq rfl
  have hm21 : maskKissatScalars wOut =
      (solveDet ⟨(cnfBytes, maskKissatScalars wInit, fuel),
        by rw [maskKissatScalars_length]; exact hfit⟩).2.1 := by
    have h21 := congrArg (fun p : BitVec 64 × List UInt8 × List UInt8 => p.2.1) hobs
    dsimp only [kissatSolveObs] at h21
    change maskKissatScalars ((Mem.loadBytes res.2 workPtr wInit.length).getD []) = _ at h21
    rw [hload] at h21; exact h21
  refine ⟨hpc, hr1_eq ▸ hpost, hret_eq ▸ hrets, hrest, wOut, hw_len, hm21, fun h10 => ?_, ?_⟩
  · have h10' : res.1.1 = 10#64 := hr1_eq.trans h10
    have h2 := congrArg (fun p : BitVec 64 × List UInt8 × List UInt8 => p.2.2) hobs
    dsimp only [kissatSolveObs] at h2
    change (if res.1.1 == 10#64 then
      extractSolverModel workPtr ((Mem.loadBytes res.2 workPtr wInit.length).getD []) else []) = _
      at h2
    have hbeq : (res.1.1 == 10#64) = true := beq_iff_eq.mpr h10'
    rw [hload, hbeq] at h2
    simpa only [↓reduceIte] using h2
  · rw [sep_assoc, sep_iff] at hmem'
    rcases hmem' with ⟨_, b, hu, hdj_b, rfl, hb⟩
    have hm_out : ((bytes inPtr cnfBytes ⋆ bytes workPtr wOut) ⋆
        (T.Exit (T.mach.getGpr s T.frame.sp) (cert.bound "kissat_solve_bytes") ⋆ R))
        (T.mach.mem (T.mach.data st)) :=
      sep_iff.mpr ⟨_, b, hu, hdj_b, hm_cw, hb⟩
    simpa only [sep_assoc] using hm_out

/-- Pairwise Bitblast `[0, 2304)` overlay corollary at machine level: for any two initial work
buffers `wInit₁, wInit₂` of length `wlen ≥ 3456` agreeing on `[2304, wlen)`, executing
`kissat_solve_bytes` at any two valid disjoint placements `(inPtr₁, workPtr₁)` and
`(inPtr₂, workPtr₂)` yields identical return code, identical scalar output bytes, identical model
when `r = 10#64`, and identical `[0, 2304)` `M6HdrExt` bytes whenever `fuel ≠ 0#64` and
`kissat_init_workspace` succeeds (covering all `r = 10#64` and `r = 20#64` runs). -/
theorem kissat_solve_bytes_ext0_det_of_cert
    {cnfBytes wInit₁ wInit₂ : List UInt8} {fuel inPtr₁ workPtr₁ inPtr₂ workPtr₂ : BitVec 64}
    (hbuf₁ : DetBuffersOk inPtr₁ workPtr₁ cnfBytes.length wInit₁.length)
    (hdj₁ : DisjointBytes inPtr₁ cnfBytes.length workPtr₁ wInit₁.length)
    (hbuf₂ : DetBuffersOk inPtr₂ workPtr₂ cnfBytes.length wInit₂.length)
    (hdj₂ : DisjointBytes inPtr₂ cnfBytes.length workPtr₂ wInit₂.length)
    (hw3456 : fullM6HdrBytes ≤ wInit₁.length) (hw_len : wInit₁.length = wInit₂.length)
    (htail : ∀ off, m6HdrExtBytes ≤ off → off < wInit₁.length → wInit₁[off]? = wInit₂[off]?) :
    let res₁ := detOutcome kissatModule fnSolveBytes
      (inPtr₁, BitVec.ofNat 64 cnfBytes.length, workPtr₁, BitVec.ofNat 64 wInit₁.length, fuel, ())
      ((cnfBytes.At inPtr₁).union (wInit₁.At workPtr₁))
    let res₂ := detOutcome kissatModule fnSolveBytes
      (inPtr₂, BitVec.ofNat 64 cnfBytes.length, workPtr₂, BitVec.ofNat 64 wInit₂.length, fuel, ())
      ((cnfBytes.At inPtr₂).union (wInit₂.At workPtr₂))
    let hiw₁ := detOutcome kissatModule fnInitWorkspace
      (inPtr₁, inPtr₁ + BitVec.ofNat 64 cnfBytes.length, workPtr₁,
        BitVec.ofNat 64 wInit₁.length, fuel, ())
      ((cnfBytes.At inPtr₁).union (wInit₁.At workPtr₁))
    res₁.1 = res₂.1 ∧
    ((fuel ≠ 0#64 ∧ hiw₁.1.1 ≠ 0#64) →
      ∃ wOut₁ wOut₂ : List UInt8,
        wOut₁.length = wInit₁.length ∧ wOut₂.length = wInit₂.length ∧
        (bytes inPtr₁ cnfBytes ⋆ bytes workPtr₁ wOut₁) res₁.2 ∧
        (bytes inPtr₂ cnfBytes ⋆ bytes workPtr₂ wOut₂) res₂.2 ∧
        wOut₁.take m6HdrExtBytes = wOut₂.take m6HdrExtBytes ∧
        kissatScalarBytesEq wOut₁ wOut₂ ∧
        (res₁.1.1 = 10#64 →
          extractSolverModel workPtr₁ wOut₁ = extractSolverModel workPtr₂ wOut₂)) := by
  intro res₁ res₂ hiw₁
  obtain ⟨hr, hok⟩ :=
    kissat_solve_bytes_reloc_indep_of_ext0 hbuf₁ hdj₁ hbuf₂ hdj₂ hw3456 hw_len htail
  refine ⟨hr, fun h => ?_⟩
  obtain ⟨_, wOut₁, wOut₂, hw1, hw2, hm1, hm2, hm6, hsc, hmod⟩ := hok h
  exact ⟨wOut₁, wOut₂, hw1, hw2, hm1, hm2, hm6, hsc, hmod⟩

/-- Zero-initialized work buffer (`workInit := List.replicate wlen 0`) specialization ready for
`Claims/{X64,Arm64}/Determinism.lean`. -/
theorem kissat_solve_bytes_zero_work_det_of_cert
    {T : Target} [PostPairOk T] {L : TargetLayout T} {lt : LegalTarget}
    {hcl : Rega.LabelClean T.toIsa} {nX maxBound : Nat}
    (cert : LinkedCert T L lt hcl (kissatModule.inlinePlan fullPlan) [] [] nX maxBound)
    (hleg : LegalSigAll lt kissatModule.fns) :
    ∃ solveDet : { x : List UInt8 × Nat × BitVec 64 // x.1.length + x.2.1 < 2 ^ 56 } →
        BitVec 64 × List UInt8 × List UInt8,
      ∀ (h : T.mach.Host) (k₀ : Nat),
        cert.code.IsInfixAt (T.mach.prog h) k₀ → T.LabelsUnique h →
        ∀ (cnfBytes : List UInt8) (wlen : Nat) (fuel inPtr workPtr : BitVec 64)
          (hfit : cnfBytes.length + wlen < 2 ^ 56),
          DetBuffersOk inPtr workPtr cnfBytes.length wlen →
          DisjointBytes inPtr cnfBytes.length workPtr wlen →
          ∀ (s : T.mach.MData) (ra : T.mach.Addr) (R : Mem 64 → Prop),
            T.ArgsIn (as := [i64, i64, i64, i64, i64])
              (inPtr, BitVec.ofNat 64 cnfBytes.length, workPtr,
                BitVec.ofNat 64 wlen, fuel, ()) s →
            T.frameSpec.raReg s ra →
            T.frameSpec.spEntry (T.mach.getGpr s T.frame.sp) →
            (T.mach.mem s =⋆
              Eq ((cnfBytes.At inPtr).union ((List.replicate wlen 0).At workPtr)) ⋆
              T.Entry (T.mach.getGpr s T.frame.sp) ra
                (cert.bound "kissat_solve_bytes") ⋆ R) →
            Eventually (T.mach.step h)
              (fun st =>
                let obs := solveDet ⟨(cnfBytes, wlen, fuel), hfit⟩
                T.mach.pc st = ra ∧
                Solver.SolveBytesPostDual cnfBytes inPtr workPtr fuel wlen obs.1 ∧
                T.RetsIn (bs := [i64]) (obs.1, ()) (T.mach.data st) ∧
                T.Restored s (T.mach.data st) ∧
                ∃ wOut : List UInt8, wOut.length = wlen ∧
                  maskKissatScalars wOut = obs.2.1 ∧
                  (obs.1 = 10#64 → extractSolverModel workPtr wOut = obs.2.2) ∧
                  (T.mach.mem (T.mach.data st) =⋆
                    bytes inPtr cnfBytes ⋆ bytes workPtr wOut ⋆
                    T.Exit (T.mach.getGpr s T.frame.sp)
                      (cert.bound "kissat_solve_bytes") ⋆ R))
              (T.mach.mkState s (T.mach.labelAddr h "kissat_solve_bytes")) := by
  obtain ⟨solveDet0, hdet0⟩ := kissat_solve_bytes_det_of_cert cert hleg
  refine ⟨fun x => solveDet0
      ⟨(x.1.1, maskKissatScalars (List.replicate x.1.2.1 0), x.1.2.2),
        by rw [maskKissatScalars_length, List.length_replicate]; exact x.2⟩,
    fun h k₀ hc hu cnfBytes wlen fuel inPtr workPtr hfit hbuf hdj s ra R ha hra hsp hmem => ?_⟩
  have hw_len : (List.replicate wlen (0 : UInt8)).length = wlen := List.length_replicate
  have hfit' : cnfBytes.length + (List.replicate wlen (0 : UInt8)).length < 2 ^ 56 := by
    rw [hw_len]; exact hfit
  have hbuf' :
      DetBuffersOk inPtr workPtr cnfBytes.length (List.replicate wlen (0 : UInt8)).length := by
    rw [hw_len]; exact hbuf
  have hdj' :
      DisjointBytes inPtr cnfBytes.length workPtr (List.replicate wlen (0 : UInt8)).length := by
    rw [hw_len]; exact hdj
  have ha' : T.ArgsIn (as := [i64, i64, i64, i64, i64])
      (inPtr, BitVec.ofNat 64 cnfBytes.length, workPtr,
        BitVec.ofNat 64 (List.replicate wlen (0 : UInt8)).length, fuel, ()) s := by
    rw [hw_len]; exact ha
  have hev := hdet0 h k₀ hc hu cnfBytes (List.replicate wlen 0) fuel inPtr workPtr hfit'
    hbuf' hdj' s ra R ha' hra hsp hmem
  refine eventually_weaken _ _ _ _ (fun st hst => ?_) hev
  rcases hst with ⟨hpc, hpost, hrets, hrest, wOut, hw_l, hmask, hmod, hmem'⟩
  rw [hw_len] at hpost hw_l
  exact ⟨hpc, hpost, hrets, hrest, wOut, hw_l, hmask, hmod, hmem'⟩

end

end LeanQbe.T.Examples.Kissat.DetReloc
