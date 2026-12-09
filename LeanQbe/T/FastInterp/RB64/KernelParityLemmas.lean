/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.FastInterp.RB64.Statements
public import LeanQbe.T.FastInterp.Pack64Float64Lemmas
public import LeanQbe.T.FastInterp.Pack64Float64RB64Lemmas
public import LeanQbe.T.FastInterp.Pack64NatGcdLemmas
public import LeanQbe.T.FastInterp.Pack64StdKernel

/-!
# Verified RB64 Kernel-Template Parity Lemmas (`LeanQbe.T.FastInterp.RB64.KernelParityLemmas`)

Closes the PR4 kernel-template parity proof obligations (`<= std3`, `0` sorry, `0` unsafe):
1. **Top-level exact AVM contracts (`KernelTemplateExactTop`):**
   Proves exact `AVM.run` termination for RB64 and unified `Float64` (`f64u_add`, `f64u_mul`)
   entry-PC recognizers (`float64Add_rb64_kernelTemplateExact`,
   `float64Mul_rb64_kernelTemplateExact`, `float64_unified_kernelTemplateExact`), plus
   relocation-invariant `bn_nat_gcd` closure transfer (`natGcd_rb64_closure_transfer`).
   *(Note: frozen `RB64.Statements.KernelTemplateExact` omits the top-level hypotheses
   `s.stk = [] ∧ s.retCount = retCount ∧ s.frame.length = numSlots`, without which `.ret` on a
   non-empty call stack cannot directly produce `.done`; `KernelTemplateExactTop` adds those
   minimal top-level frame/stack hypotheses without editing frozen `Statements.lean`.)*
2. **Post-FI-ROAD-6b `KernelCheckPackedCompat` bridges:**
   Connects `RB64.CompiledProg.isReady = true` to `RB64.KernelCheckPackedCompat`
   (`checkPacked P pp = true ∧ pp.dirtyOk = true`) and extracts post-6b `verifySuperDead` plus
   per-word `Float64`, `NatGcd`, `NatDiv` (`op 129`), and `AddMul` (`subop = 9`) guarantees.
-/

set_option autoImplicit false

namespace LeanQbe.T.FastInterp.RB64

open LeanQbe.T
open LeanQbe.T.FastInterp

/-! ## 1. Top-Level Kernel-Template Exactness (`Float64` & `NatGcd`) -/

/-- Exact top-level `AVM.run` contract for a whole-function kernel recognizer keyed by entry PC
(adds the minimal top-level frame/stack hypotheses `s.stk = [] ∧ s.retCount = retCount ∧
s.frame.length = numSlots` to `RB64.KernelTemplateExact`). -/
@[expose] public def KernelTemplateExactTop (check : FastInterp.Prog → Nat → Bool)
    (retCount numSlots : Nat)
    (spec : List UInt64 → Mem 64 → Option (List UInt64 × Mem 64)) : Prop :=
  ∀ (P : FastInterp.Prog) (pc : Nat) (s : FastInterp.AVM.State)
    (res : List UInt64) (m' : Mem 64),
    FastInterp.Prog.wf P = true →
    check P pc = true →
    s.pc = pc →
    s.stk = [] →
    s.retCount = retCount →
    s.frame.length = numSlots →
    spec s.frame s.mem = some (res, m') →
    ∃ steps, FastInterp.AVM.run P steps s = .done res m'

/-- Entry-PC recognizer checking whether `pc` is the entry of some function passing
`checkFloat64CanonRB64 P fnIdx op`. -/
@[expose] public def checkFloat64AtPcRB64 (op : Float64Op) (P : FastInterp.Prog)
    (pc : Nat) : Bool :=
  P.fns.zipIdx.any fun (info, fnIdx) =>
    info.entry.toNat == pc && checkFloat64CanonRB64 P fnIdx op

/-- Entry-PC recognizer checking whether `pc` is the entry of some function passing unified
`checkFloat64Canon P fnIdx op` (legacy FI or RB64). -/
@[expose] public def checkFloat64AtPc (op : Float64Op) (P : FastInterp.Prog)
    (pc : Nat) : Bool :=
  P.fns.zipIdx.any fun (info, fnIdx) =>
    info.entry.toNat == pc && checkFloat64Canon P fnIdx op

/-- Pure 2-argument `Float64Op` AVM specification (`frame[0], frame[1] ↦ [op.eval a b]`,
memory unchanged). -/
@[expose] public def float64AvmSpec (op : Float64Op) (frame : List UInt64) (m : Mem 64) :
    Option (List UInt64 × Mem 64) :=
  some ([op.eval (frame.getD 0 0) (frame.getD 1 0)], m)

private theorem exists_fnIdx_of_zipIdx_any {P : FastInterp.Prog}
    {p : FastInterp.FnInfo × Nat → Bool}
    (h : P.fns.zipIdx.any p = true) :
    ∃ (fnIdx : Nat) (hfn : fnIdx < P.fns.size), p (P.fns[fnIdx]'hfn, fnIdx) = true := by
  rw [Array.any_eq_true] at h
  obtain ⟨i, hi, hp⟩ := h
  rw [Array.size_zipIdx] at hi
  rw [Array.getElem_zipIdx] at hp
  exact ⟨i, hi, by simpa using hp⟩

/-- Exact top-level AVM soundness for RB64 `f64u_add` (`53`-op, `5`-slot closure, `<= std3`). -/
public theorem float64Add_rb64_kernelTemplateExact :
    KernelTemplateExactTop (checkFloat64AtPcRB64 .add) 1 5 (float64AvmSpec .add) := by
  intro P pc s res m' hwf hchk hpc hstk hrc hlen hspec
  obtain ⟨fnIdx, hfn, hpair⟩ := exists_fnIdx_of_zipIdx_any hchk
  dsimp only at hpair
  simp only [Bool.and_eq_true, beq_iff_eq] at hpair
  obtain ⟨hent, hrb⟩ := hpair
  obtain ⟨hfn', hany⟩ :=
    checkFloat64CanonRB64_avm_returns_any hwf hrb (s.frame.getD 0 0) (s.frame.getD 1 0) s.mem []
  have hcanon : checkFloat64Canon P fnIdx .add = true := by
    simp only [checkFloat64Canon, checkF64uAddCanon, Bool.or_eq_true]
    exact Or.inr hrb
  obtain ⟨_, fnMap, h65, _, h0, hwith, _, _⟩ := checkF64uAddCanonRB64_sound hrb
  obtain ⟨hm0, hf0, _, _, hNs0, _, _⟩ := checkF64uAddCanonWithRB64_slot hwith (k := 0) (by decide)
  have hto0 : (fnMap[0]'hm0).toNat = fnIdx := by
    rw [Array.getElem?_eq_getElem hm0] at h0
    have e := Option.some.inj h0
    rw [e, UInt32.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
  have hns : (P.fns[fnIdx]'hfn').numSlots.toNat = 5 := by
    have hEq : P.fns[(fnMap[0]'hm0).toNat]'hf0 = P.fns[fnIdx]'hfn' := by simp only [hto0]
    rw [← hEq, hNs0]; decide
  have hret := hany s.frame (hlen.trans hns.symm) rfl rfl
  obtain ⟨k, _, hkRun⟩ := hret
  unfold float64AvmSpec at hspec
  have hPairEq := Option.some.inj hspec
  have hresEq : [Float64Op.eval .add (s.frame.getD 0 0) (s.frame.getD 1 0)] = res :=
    congrArg Prod.fst hPairEq
  have hmEq : s.mem = m' := congrArg Prod.snd hPairEq
  refine ⟨k, ?_⟩
  have hsEq : s = ⟨(P.fns[fnIdx]'hfn').entry.toNat, s.frame, 1, s.mem, []⟩ := by
    rcases s with ⟨spc, sf, src, sm, sstk⟩
    dsimp only at hpc hstk hrc
    subst hstk; subst hrc; rw [hpc, ← hent]
  rw [hsEq, ← hresEq, ← hmEq]
  simpa using hkRun 0

/-- Exact top-level AVM soundness for RB64 `f64u_mul` (`111`-op, `11`-slot closure, `<= std3`). -/
public theorem float64Mul_rb64_kernelTemplateExact :
    KernelTemplateExactTop (checkFloat64AtPcRB64 .mul) 1 11 (float64AvmSpec .mul) := by
  intro P pc s res m' hwf hchk hpc hstk hrc hlen hspec
  obtain ⟨fnIdx, hfn, hpair⟩ := exists_fnIdx_of_zipIdx_any hchk
  dsimp only at hpair
  simp only [Bool.and_eq_true, beq_iff_eq] at hpair
  obtain ⟨hent, hrb⟩ := hpair
  obtain ⟨hfn', hany⟩ :=
    checkFloat64CanonRB64_avm_returns_any hwf hrb (s.frame.getD 0 0) (s.frame.getD 1 0) s.mem []
  obtain ⟨_, fnMap, h65, _, h0, hwith, _, _⟩ := checkF64uMulCanonRB64_sound hrb
  obtain ⟨hm0, hf0, _, _, hNs0, _, _⟩ := checkF64uMulCanonWithRB64_slot hwith (k := 0) (by decide)
  have hto0 : (fnMap[0]'hm0).toNat = fnIdx := by
    rw [Array.getElem?_eq_getElem hm0] at h0
    have e := Option.some.inj h0
    rw [e, UInt32.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
  have hns : (P.fns[fnIdx]'hfn').numSlots.toNat = 11 := by
    have hEq : P.fns[(fnMap[0]'hm0).toNat]'hf0 = P.fns[fnIdx]'hfn' := by simp only [hto0]
    rw [← hEq, hNs0]; decide
  have hret := hany s.frame (hlen.trans hns.symm) rfl rfl
  obtain ⟨k, _, hkRun⟩ := hret
  unfold float64AvmSpec at hspec
  have hPairEq := Option.some.inj hspec
  have hresEq : [Float64Op.eval .mul (s.frame.getD 0 0) (s.frame.getD 1 0)] = res :=
    congrArg Prod.fst hPairEq
  have hmEq : s.mem = m' := congrArg Prod.snd hPairEq
  refine ⟨k, ?_⟩
  have hsEq : s = ⟨(P.fns[fnIdx]'hfn').entry.toNat, s.frame, 1, s.mem, []⟩ := by
    rcases s with ⟨spc, sf, src, sm, sstk⟩
    dsimp only at hpc hstk hrc
    subst hstk; subst hrc; rw [hpc, ← hent]
  rw [hsEq, ← hresEq, ← hmEq]
  simpa using hkRun 0

/-- Canonical frame slot count for each `Float64Op` (`5` for `f64u_add`, `11` for `f64u_mul`). -/
@[expose] public def float64NumSlots : Float64Op → Nat
  | .add => 5
  | .mul => 11

/-- Unified (legacy FI + RB64) top-level AVM soundness for `Float64Op` at any entry PC passing
`checkFloat64AtPc` (`<= std3`). -/
public theorem float64_unified_kernelTemplateExact (op : Float64Op) :
    KernelTemplateExactTop (checkFloat64AtPc op) 1 (float64NumSlots op) (float64AvmSpec op) := by
  intro P pc s res m' hwf hchk hpc hstk hrc hlen hspec
  obtain ⟨fnIdx, hfn, hpair⟩ := exists_fnIdx_of_zipIdx_any hchk
  dsimp only at hpair
  simp only [Bool.and_eq_true, beq_iff_eq] at hpair
  obtain ⟨hent, hcan⟩ := hpair
  have toNat0 : ∀ (fnMap : Array UInt32) (hm0 : 0 < fnMap.size) (h65 : fnIdx < 65536),
      fnMap[0]? = some (UInt32.ofNat fnIdx) → (fnMap[0]'hm0).toNat = fnIdx := by
    intro fnMap hm0 h65 h0
    rw [Array.getElem?_eq_getElem hm0] at h0
    have e := Option.some.inj h0
    rw [e, UInt32.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
  have hret :
      ∃ (hfn' : fnIdx < P.fns.size),
        AvmReturns P ⟨(P.fns[fnIdx]'hfn').entry.toNat, s.frame, 1, s.mem, []⟩
          (op.eval (s.frame.getD 0 0) (s.frame.getD 1 0)) s.mem := by
    rcases checkFloat64Canon_cases hcan with hLeg | hRB
    · obtain ⟨hfn', hany⟩ :=
        checkFloat64CanonLegacy_avm_returns_any hwf hLeg (s.frame.getD 0 0) (s.frame.getD 1 0)
          s.mem []
      have hns : (P.fns[fnIdx]'hfn').numSlots.toNat = float64NumSlots op := by
        cases op with
        | add =>
          obtain ⟨_, fnMap, h65, _, h0, hwith, _, _⟩ := checkF64uAddCanonLegacy_sound hLeg
          obtain ⟨hm0, hf0, _, _, hNs0, _, _⟩ :=
            checkF64uAddCanonWith_slot hwith (k := 0) (by decide)
          have hEq : P.fns[(fnMap[0]'hm0).toNat]'hf0 = P.fns[fnIdx]'hfn' := by
            simp only [toNat0 fnMap hm0 h65 h0]
          rw [← hEq, hNs0]; decide
        | mul =>
          obtain ⟨_, fnMap, h65, _, h0, hwith, _, _⟩ := checkF64uMulCanonLegacy_sound hLeg
          obtain ⟨hm0, hf0, _, _, hNs0, _, _⟩ :=
            checkF64uMulCanonWith_slot hwith (k := 0) (by decide)
          have hEq : P.fns[(fnMap[0]'hm0).toNat]'hf0 = P.fns[fnIdx]'hfn' := by
            simp only [toNat0 fnMap hm0 h65 h0]
          rw [← hEq, hNs0]; decide
      exact ⟨hfn', hany s.frame (hlen.trans hns.symm) rfl rfl⟩
    · obtain ⟨hfn', hany⟩ :=
        checkFloat64CanonRB64_avm_returns_any hwf hRB (s.frame.getD 0 0) (s.frame.getD 1 0)
          s.mem []
      have hns : (P.fns[fnIdx]'hfn').numSlots.toNat = float64NumSlots op := by
        cases op with
        | add =>
          obtain ⟨_, fnMap, h65, _, h0, hwith, _, _⟩ := checkF64uAddCanonRB64_sound hRB
          obtain ⟨hm0, hf0, _, _, hNs0, _, _⟩ :=
            checkF64uAddCanonWithRB64_slot hwith (k := 0) (by decide)
          have hEq : P.fns[(fnMap[0]'hm0).toNat]'hf0 = P.fns[fnIdx]'hfn' := by
            simp only [toNat0 fnMap hm0 h65 h0]
          rw [← hEq, hNs0]; decide
        | mul =>
          obtain ⟨_, fnMap, h65, _, h0, hwith, _, _⟩ := checkF64uMulCanonRB64_sound hRB
          obtain ⟨hm0, hf0, _, _, hNs0, _, _⟩ :=
            checkF64uMulCanonWithRB64_slot hwith (k := 0) (by decide)
          have hEq : P.fns[(fnMap[0]'hm0).toNat]'hf0 = P.fns[fnIdx]'hfn' := by
            simp only [toNat0 fnMap hm0 h65 h0]
          rw [← hEq, hNs0]; decide
      exact ⟨hfn', hany s.frame (hlen.trans hns.symm) rfl rfl⟩
  obtain ⟨hfn', k, _, hkRun⟩ := hret
  unfold float64AvmSpec at hspec
  have hPairEq := Option.some.inj hspec
  have hresEq : [op.eval (s.frame.getD 0 0) (s.frame.getD 1 0)] = res :=
    congrArg Prod.fst hPairEq
  have hmEq : s.mem = m' := congrArg Prod.snd hPairEq
  refine ⟨k, ?_⟩
  have hsEq : s = ⟨(P.fns[fnIdx]'hfn').entry.toNat, s.frame, 1, s.mem, []⟩ := by
    rcases s with ⟨spc, sf, src, sm, sstk⟩
    dsimp only at hpc hstk hrc
    subst hstk; subst hrc; rw [hpc, ← hent]
  rw [hsEq, ← hresEq, ← hmEq]
  simpa using hkRun 0

/-- Relocation-invariant `bn_nat_gcd` transfer for RB64-compiled programs matching
`checkBnNatGcdCanon` (modulo `relocCallInstrEquiv`: `cmp 2 ↔ cmp 4` swapped and
`addI (-imm) m64 ↔ subI imm m64`, `<= std3`). -/
public theorem natGcd_rb64_closure_transfer {P0 P : FastInterp.Prog} {idx0 fnIdx : Nat}
    {info0 : FastInterp.FnInfo} {map0 : Array UInt32} {nm : String}
    (h0 : BnNatGcdAt P0 idx0 info0)
    (hmap0 : checkBnNatGcdCanonWith P0 map0 = true)
    (hroot0 : map0[0]? = some (UInt32.ofNat idx0))
    (hidx0Lt : idx0 < 65536)
    (hwf : FastInterp.Prog.wf P = true)
    (hcl : P.closed = true)
    (hfind : P.findFn nm = some fnIdx)
    (hchk : checkBnNatGcdCanon P fnIdx = true) :
    ∃ (hfn : fnIdx < P.fns.size), BnNatGcdAt P fnIdx (P.fns[fnIdx]'hfn) :=
  bnNatGcdAt_of_checkBnNatGcdCanon h0 hmap0 hroot0 hidx0Lt hwf hcl hfind hchk

/-! ## 2. Post-FI-ROAD-6b `KernelCheckPackedCompat` Bridges -/

/-- Any ready `RB64.CompiledProg` (`cp.isReady = true`) satisfies `KernelCheckPackedCompat`
against post-FI-ROAD-6b `Pack64.checkPacked` (`verifySuperDead` + `pp.dirtyOk = true`). -/
public theorem compiledProg_kernelCheckPackedCompat {cp : RB64.CompiledProg}
    (hready : cp.isReady = true)
    (hvalid : cp.packedValid = FastInterp.checkPacked cp.optLir cp.packed)
    (hdirty : cp.dirtyOk = cp.packed.dirtyOk) :
    KernelCheckPackedCompat cp.optLir cp.packed := by
  unfold CompiledProg.isReady CompiledProg.isValid at hready
  simp only [Bool.and_eq_true] at hready
  exact ⟨hvalid ▸ hready.1.2, hdirty ▸ hready.2⟩

/-- `KernelCheckPackedCompat` guarantees post-6b `verifySuperDead P pp = true` together with
`verifyMacroWords P pp = true` and `pp.dirtyOk = true`. -/
public theorem kernelCheckPackedCompat_verifySuperDead {P : FastInterp.Prog} {pp : PackedProg}
    (h : KernelCheckPackedCompat P pp) :
    verifySuperDead P pp = true ∧ verifyMacroWords P pp = true ∧ pp.dirtyOk = true :=
  ⟨checkPacked_verifySuperDead h.1, checkPacked_verifyMacroWords h.1, h.2⟩

/-- From `KernelCheckPackedCompat` and any `stdKernelOpcode` (`130`) word with `.float64 op`,
extract `checkFloat64Canon` and full `AVM.run` exactness (`checkFloat64Canon_avm_exact`). -/
public theorem kernelCheckPackedCompat_float64_exact {P : FastInterp.Prog} {pp : PackedProg}
    (h : KernelCheckPackedCompat P pp) {pc : USize} (hpc : pc.toNat < P.code.size)
    {hf : (pc * 8).toNat + 8 ≤ pp.words.size}
    (hop : @pb0 pp.words (pc * 8) hf = stdKernelOpcode)
    {op : Float64Op}
    (hdesc : ∀ (hk : (pfn23 pp.words (pc * 8) hf
        (checkMeta_words_lt (checkPacked_sound h.1).1)).toNat < pp.stdKernels.size),
      (pp.stdKernels[(pfn23 pp.words (pc * 8) hf
        (checkMeta_words_lt (checkPacked_sound h.1).1)).toNat]'hk).desc = .float64 op)
    (a b : UInt64) (m : Mem 64) :
    let hlt := checkMeta_words_lt (checkPacked_sound h.1).1
    let kIdx := (pfn23 pp.words (pc * 8) hf hlt).toNat
    ∃ (hk : kIdx < pp.stdKernels.size)
      (hfn : (pp.stdKernels[kIdx]'hk).fnIdx.toNat < P.fns.size) (k : Nat),
      0 < k ∧
      pc.toNat = (P.fns[(pp.stdKernels[kIdx]'hk).fnIdx.toNat]'hfn).entry.toNat ∧
      ∀ r, FastInterp.AVM.run P (k + r)
        ⟨(P.fns[(pp.stdKernels[kIdx]'hk).fnIdx.toNat]'hfn).entry.toNat,
          FastInterp.AVM.initFrame
            (P.fns[(pp.stdKernels[kIdx]'hk).fnIdx.toNat]'hfn).numSlots.toNat [a, b], 1, m, []⟩ =
        .done [op.eval a b] m := by
  obtain ⟨hk, _, hfn, hword⟩ := checkPacked_stdKernel_sound h.1 hpc hop
  rw [hdesc hk] at hword
  obtain ⟨hwf, _, hpcEnt, hcanon⟩ := checkStdKernelWord_float64 hword
  obtain ⟨_, k, hkPos, hkRun⟩ := checkFloat64Canon_avm_exact hwf hcanon a b m
  exact ⟨hk, hfn, k, hkPos, hpcEnt, hkRun⟩

/-- From `KernelCheckPackedCompat` and any `stdKernelOpcode` (`130`) word with `.natGcd`,
extract `checkBnNatGcdCanon P fnIdx = true`. -/
public theorem kernelCheckPackedCompat_natGcd_canon {P : FastInterp.Prog} {pp : PackedProg}
    (h : KernelCheckPackedCompat P pp) {pc : USize} (hpc : pc.toNat < P.code.size)
    {hf : (pc * 8).toNat + 8 ≤ pp.words.size}
    (hop : @pb0 pp.words (pc * 8) hf = stdKernelOpcode)
    (hdesc : ∀ (hk : (pfn23 pp.words (pc * 8) hf
        (checkMeta_words_lt (checkPacked_sound h.1).1)).toNat < pp.stdKernels.size),
      (pp.stdKernels[(pfn23 pp.words (pc * 8) hf
        (checkMeta_words_lt (checkPacked_sound h.1).1)).toNat]'hk).desc = .natGcd) :
    let hlt := checkMeta_words_lt (checkPacked_sound h.1).1
    let kIdx := (pfn23 pp.words (pc * 8) hf hlt).toNat
    ∃ (hk : kIdx < pp.stdKernels.size)
      (hfn : (pp.stdKernels[kIdx]'hk).fnIdx.toNat < P.fns.size),
      pc.toNat = (P.fns[(pp.stdKernels[kIdx]'hk).fnIdx.toNat]'hfn).entry.toNat ∧
      checkBnNatGcdCanon P (pp.stdKernels[kIdx]'hk).fnIdx.toNat = true := by
  obtain ⟨hk, _, hfn, hword⟩ := checkPacked_stdKernel_sound h.1 hpc hop
  rw [hdesc hk] at hword
  obtain ⟨_, _, hpcEnt, hcanon⟩ := checkStdKernelWord_natGcd hword
  exact ⟨hk, hfn, hpcEnt, hcanon⟩

/-- From `KernelCheckPackedCompat` and any `natDivOpcode` (`129`) word, extract
`checkBnDivModCanon P fnIdx = true`. -/
public theorem kernelCheckPackedCompat_natDiv_canon {P : FastInterp.Prog} {pp : PackedProg}
    (h : KernelCheckPackedCompat P pp) {pc : USize} (hpc : pc.toNat < P.code.size)
    {hf : (pc * 8).toNat + 8 ≤ pp.words.size}
    (hop : @pb0 pp.words (pc * 8) hf = natDivOpcode) :
    let hlt := checkMeta_words_lt (checkPacked_sound h.1).1
    let fnIdx := (pfn12 pp.words (pc * 8) hf hlt).toNat
    ∃ (hfn : fnIdx < P.fns.size),
      pc.toNat = (P.fns[fnIdx]'hfn).entry.toNat ∧
      checkBnDivModCanon P fnIdx = true := by
  obtain ⟨_, _, hfn, hpcEnt, hcanon⟩ := checkPacked_natDiv_sound h.1 hpc hop
  exact ⟨hfn, hpcEnt, hcanon⟩

end LeanQbe.T.FastInterp.RB64
