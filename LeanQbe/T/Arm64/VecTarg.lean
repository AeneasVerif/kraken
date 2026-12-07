module

public import LeanQbe.T.Arm64.Isa
public import LeanQbe.T.Arm64.IselVec
import LeanQbe.T.Arm64.Targ
import LeanQbe.T.Arm64.IselVecLemmas2
import LeanQbe.T.Arm64.IselCorePure
import LeanQbe.T.Arm64.IselLemmas31
import LeanQbe.T.Arm64.IselLemmas4
import LeanQbe.T.Arm64.FrameLemmas

/-!
# AAPCS64 Arm64 NEON `v128` `Target` Firewall (`armNeonTarget`)

Zero-conflict Phase-1 AArch64 NEON SIMD backend (`armNeonGpr`, `armNeonIsa`, `armNeonLegalTarget`,
`armNeonTarget`) combining:
* Existing verified scalar `armGpr` + `armFrame` (lifted verbatim onto `armNeonMach` via
  `maskOutsideHost`, with **zero edits** to scalar Arm64 proof files or scalar Arm64 certs).
* Verified Phase-1 128-bit NEON `armVec` (`v4i32` `.4s`, `v2i64` `.2d`, `v2i32` bridge,
  `v0..v7` + `v16..v29` allocatable, `v30..v31` scratch, **`v8..v15` completely untouched**).
* Strict module-system proof firewall (`public section` with private `*Lemmas*` imports and
  firewall theorems `armNeon_gprSpec`, `armNeon_frameSpec`, `armNeon_vecSpec`).
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Arm64

open Std Std.ExtHashMap
open LeanQbe.T

/-! ## 1. Scalar-to-NEON Adapter (`armNeonGpr`, `armNeonIsa`, `armNeonLegalTarget`) -/

/-- Drop a `VReg`-capable `PArg` to scalar `VReg := Empty` (returning `none` on `.vec _`). -/
@[expose] def unliftNeonPArg? {t : Ty} :
    PArg Reg VReg ArmCond t → Option (PArg Reg Empty ArmCond t)
  | .gpr r => some (.gpr r)
  | .vec _ => none
  | .flag c => some (.flag c)
  | .imm k => some (.imm k)

/-- Drop a tuple of `PArg`s to scalar `VReg := Empty` (returning `none` if any `.vec _`). -/
@[expose] def unliftNeonPArgs? :
    {ts : List Ty} → Tup (PArg Reg VReg ArmCond) ts → Option (Tup (PArg Reg Empty ArmCond) ts)
  | [], () => some ()
  | _ :: _, (a, as) => do
    let a' ← unliftNeonPArg? a
    let as' ← unliftNeonPArgs? as
    some (a', as')

/-- Drop a `VReg`-capable `PDst` to scalar `VReg := Empty` (returning `none` on `.vec _`). -/
@[expose] def unliftNeonPDst? {t : Ty} :
    PDst Reg VReg ArmCond t → Option (PDst Reg Empty ArmCond t)
  | .gpr r => some (.gpr r)
  | .vec _ => none
  | .flag c => some (.flag c)

/-- Drop a tuple of `PDst`s to scalar `VReg := Empty` (returning `none` if any `.vec _`). -/
@[expose] def unliftNeonPDsts? :
    {ts : List Ty} → Tup (PDst Reg VReg ArmCond) ts → Option (Tup (PDst Reg Empty ArmCond) ts)
  | [], () => some ()
  | _ :: _, (d, ds) => do
    let d' ← unliftNeonPDst? d
    let ds' ← unliftNeonPDsts? ds
    some (d', ds')

/-- AArch64 NEON scalar `GprIsa` wrapping `armGpr` (`VReg := VReg`, routing `.vec _` to `armVec`)
with core + loop-critical scalar hooks (`cbz`/`cbnz`, `tbz`/`tbnz`, `subs` zero-flags, `testOp`,
zero-extension). -/
@[expose] def armNeonGpr : GprIsa Reg VReg ArmCond Directive where
  condReads := armGpr.condReads
  negCond := armGpr.negCond
  zeroFlags := armGpr.zeroFlags
  clearFlags := armGpr.clearFlags
  mov := armGpr.mov
  movi := armGpr.movi
  setcc := armGpr.setcc
  jmp := armGpr.jmp
  jcc := armGpr.jcc
  jnzGpr := armGpr.jnzGpr
  op code pas dsts vh := do
    let pas' ← unliftNeonPArgs? pas
    let dsts' ← unliftNeonPDsts? dsts
    armGpr.op code pas' dsts' vh
  load := armGpr.load
  store t pa a := (unliftNeonPArg? pa).bind fun pa' => armGpr.store t pa' a
  supportsScalarOp := armGpr.supportsScalarOp
  cmpFlags := armGpr.cmpFlags
  zeroUpper32Load := true
  zeroExtLoad := true
  zeroUpper32Op code pas dsts :=
    match unliftNeonPArgs? pas, unliftNeonPDsts? dsts with
    | some pas', some dsts' => armGpr.zeroUpper32Op code pas' dsts'
    | _, _ => false
  elideZext32 := true
  testOp w neg pa pb pd := do
    let pa' ← unliftNeonPArg? pa
    let pb' ← unliftNeonPArg? pb
    let pd' ← unliftNeonPDst? pd
    armGpr.testOp w neg pa' pb' pd'
  cmpZeroJcc := armGpr.cmpZeroJcc
  testJcc := armGpr.testJcc
  jnzGprInv? := some armJnzGprInv
  condOfCmp? := some ∘ armCmpCond
  boolFlagOut? code pas pd := do
    let pas' ← unliftNeonPArgs? pas
    let pd' ← unliftNeonPDst? pd
    armGpr.boolFlagOut? code pas' pd'
  cmpFlagsOut? co w pa pb pd := do
    let pa' ← unliftNeonPArg? pa
    let pb' ← unliftNeonPArg? pb
    let pd' ← unliftNeonPDst? pd
    armGpr.cmpFlagsOut? co w pa' pb' pd'
  aluZeroOut? w code pd := (unliftNeonPDst? pd).bind (armGpr.aluZeroOut? w code)
  hasTestFlags := true
  addrCse := true
  zeroExtOp code pas dsts :=
    match unliftNeonPArgs? pas, unliftNeonPDsts? dsts with
    | some pas', some dsts' => armGpr.zeroExtOp code pas' dsts'
    | _, _ => false
  zeroExtBoolCmp := true
  zeroExtSetcc := true
  preferRegImm? := some armPreferRegImm
  preferStoreRegImm := armPreferStoreRegImm

/-- True iff `armLoad`/`armStore` or `armVload`/`armVstore` encodes `[base + disp]` in one
displacement operand (`LDR`/`STR`/`LDUR`/`STUR` scalar or `Q`/`D` NEON). -/
@[expose] def armNeonSupportsAddrDisp (t : Ty) (d : BitVec 64) : Bool :=
  match armMemScale t |>.orElse fun () => armVecMemScale t with
  | some sc =>
    let disp := Int64.ofBitVec d
    armFitsScaledOff sc disp || armFitsUnscaledOff disp
  | none => false

/-- True iff `armLoad`/`armStore` or `armVload`/`armVstore` encodes `[base + idx*scale + disp]`
with `armSetupAddrIns` (`[xb, xi]` / `[xb, xi, lsl #k]`). -/
@[expose] def armNeonSupportsAddrIdx (t : Ty) (sc : AddrScale) (d : BitVec 64) : Bool :=
  match armMemScale t |>.orElse fun () => armVecMemScale t with
  | some scale => armAddrIdxValid scale sc (Int64.ofBitVec d)
  | none => false

/-- Pure Phase-1 AAPCS64 Arm64 NEON `Isa` (`VReg := VReg`, `vec := armVec`, `postPair? := none`,
zero `*Lemmas*` imports). -/
@[expose, reducible] def armNeonIsa : Isa where
  Reg := Reg
  VReg := VReg
  Cond := ArmCond
  Directive := Directive
  gpr := armNeonGpr
  vec := armVec
  frame := armFrame
  supportsAddrDisp := armNeonSupportsAddrDisp
  supportsAddrIdx := armNeonSupportsAddrIdx
  supportsTestFuse := true

/-- Phase-1 AAPCS64 Arm64 NEON `LegalTarget`: 128-bit `i32`/`i64` packed `.pair` vectors
(`v4i32`, `v2i64`), pack/unpack bridge enabled, scalar `[8, 16, 32, 64]`, no floats. -/
@[expose] def armNeonLegalTarget : LegalTarget where
  oracle := PackOracle.g13 [128] [i32, i64]
  allowPackBridge := true
  bitWidths := [8, 16, 32, 64]
  floatFmts := []
  foldAddrDisp := true
  vecIntOpSupported {_as _rs} code t uniformImm :=
    match code with
    | .copy _ => armIs128Vec t
    | .add _ | .sub _ => armIs128Vec t
    | .and _ | .or _ | .xor _ | .not _ => armIs128Vec t
    | .shl _ | .lshr _ | .rotr _ => armIs128Vec t && uniformImm
    | .shufd _ imm => armIs128Vec t && armIsRotShufd imm
    | .blendw _ _ => armIs128Vec t
    | _ => false
  vecFloatOpSupported _ _ := false

theorem armNeonLegalTarget_valid : armNeonLegalTarget.valid = true := by
  decide

/-! ## 2. Private Lifting Helpers (`unliftNeon*`, `PureB`, & Scalar Branch Lift) -/

private theorem unliftNeonPArg_gprs {t : Ty} {pa : PArg Reg VReg ArmCond t}
    {pa' : PArg Reg Empty ArmCond t} (h : unliftNeonPArg? pa = some pa') :
    pa'.gprs = pa.gprs := by
  cases pa <;> simp [unliftNeonPArg?] at h; subst h; rfl
  all_goals (subst h; rfl)

private theorem unliftNeonPArgs_gprs :
    {ts : List Ty} → {pas : Tup (PArg Reg VReg ArmCond) ts} →
      {pas' : Tup (PArg Reg Empty ArmCond) ts} →
      unliftNeonPArgs? pas = some pas' → tupArgGprs pas' = tupArgGprs pas
  | [], (), (), _ => rfl
  | _ :: _, (a, as), (a', as'), h => by
    simp only [unliftNeonPArgs?, Bind.bind, Option.bind_eq_some_iff, Option.some.injEq,
      Prod.mk.injEq] at h
    obtain ⟨a0, ha, as0, has, rfl, rfl⟩ := h
    simp only [tupArgGprs_cons, unliftNeonPArg_gprs ha, unliftNeonPArgs_gprs has]

private theorem unliftNeonPDst_gprs {t : Ty} {pd : PDst Reg VReg ArmCond t}
    {pd' : PDst Reg Empty ArmCond t} (h : unliftNeonPDst? pd = some pd') :
    pd'.gprs = pd.gprs := by
  cases pd <;> simp [unliftNeonPDst?] at h <;> (subst h; rfl)

private theorem unliftNeonPDsts_gprs :
    {ts : List Ty} → {dsts : Tup (PDst Reg VReg ArmCond) ts} →
      {dsts' : Tup (PDst Reg Empty ArmCond) ts} →
      unliftNeonPDsts? dsts = some dsts' → tupDstGprs dsts' = tupDstGprs dsts
  | [], (), (), _ => rfl
  | _ :: _, (d, ds), (d', ds'), h => by
    simp only [unliftNeonPDsts?, Bind.bind, Option.bind_eq_some_iff, Option.some.injEq,
      Prod.mk.injEq] at h
    obtain ⟨d0, hd, ds0, hds, rfl, rfl⟩ := h
    simp only [tupDstGprs_cons, unliftNeonPDst_gprs hd, unliftNeonPDsts_gprs hds]

private theorem pargHolds_unlift {s : ArmNeonMData} {t : Ty}
    {pa : PArg Reg VReg ArmCond t} {pa' : PArg Reg Empty ArmCond t} {v : Val t}
    (h : unliftNeonPArg? pa = some pa') :
    armNeonMach.PArgHolds s t pa v ↔ armMach.PArgHolds s.base t pa' v := by
  cases pa <;> simp [unliftNeonPArg?] at h <;> (subst h; exact Iff.rfl)

private theorem pdstHolds_unlift {s : ArmNeonMData} {t : Ty}
    {pd : PDst Reg VReg ArmCond t} {pd' : PDst Reg Empty ArmCond t} {v : Val t}
    (h : unliftNeonPDst? pd = some pd') :
    armNeonMach.PDstHolds s t pd v ↔ armMach.PDstHolds s.base t pd' v := by
  cases pd <;> simp [unliftNeonPDst?] at h <;> (subst h; exact Iff.rfl)

private theorem trel_unliftPArg {s : ArmNeonMData} :
    {ts : List Ty} → {pas : Tup (PArg Reg VReg ArmCond) ts} →
      {pas' : Tup (PArg Reg Empty ArmCond) ts} → {vs : Tup Val ts} →
      unliftNeonPArgs? pas = some pas' →
      TRel (armNeonMach.PArgHolds s) pas vs →
      TRel (armMach.PArgHolds s.base) pas' vs
  | [], (), (), (), _, .nil => .nil
  | _ :: _, (_, _), (_, _), (_, _), h, .cons h1 h2 => by
    simp only [unliftNeonPArgs?, Bind.bind, Option.bind_eq_some_iff, Option.some.injEq,
      Prod.mk.injEq] at h
    obtain ⟨a0, ha, as0, has, rfl, rfl⟩ := h
    exact .cons ((pargHolds_unlift ha).mp h1) (trel_unliftPArg has h2)

private theorem trel_unliftPDst {s : ArmNeonMData} :
    {ts : List Ty} → {dsts : Tup (PDst Reg VReg ArmCond) ts} →
      {dsts' : Tup (PDst Reg Empty ArmCond) ts} → {vs : Tup Val ts} →
      unliftNeonPDsts? dsts = some dsts' →
      TRel (armMach.PDstHolds s.base) dsts' vs →
      TRel (armNeonMach.PDstHolds s) dsts vs
  | [], (), (), (), _, .nil => .nil
  | _ :: _, (_, _), (_, _), (_, _), h, .cons h1 h2 => by
    simp only [unliftNeonPDsts?, Bind.bind, Option.bind_eq_some_iff, Option.some.injEq,
      Prod.mk.injEq] at h
    obtain ⟨d0, hd, ds0, hds, rfl, rfl⟩ := h
    exact .cons ((pdstHolds_unlift hd).mpr h1) (trel_unliftPDst hds h2)

private theorem armNeonFallsTo_of_pureB {h : Host} {k : Nat} {c : List Directive}
    {gClob : List Reg} {fClob : FlagMask} {s : ArmNeonMData}
    {Q : MachineData → Prop} {post : ArmNeonState → Prop}
    (hp : PureB c)
    (harm : ∀ {h' : Host} {k' : Nat} {post' : MachineState → Prop},
      armMach.FallsTo armCondReads h' k' c gClob [] fClob s.base Q post') :
    armNeonMach.FallsTo armCondReads h k c gClob [] fClob s (fun s' => Q s'.base) post :=
  armNeonFallsTo_of_scalar
    (fun d hd => isNonNeonDir_of_isPureDir (hp.2 d hd))
    (fun d hd => by
      have hpd := hp.2 d hd
      cases d with | instr _ => rfl | label _ | byteArray _ | word _ _ => cases hpd)
    harm

private theorem armNeonFrame_of_armFrame {s : ArmNeonMData} {b' : MachineData}
    {gClob : List Reg} {fClob : FlagMask}
    (hfr : armMach.Frame armCondReads s.base b' gClob [] fClob)
    (hv : b'.vregs = s.base.vregs) :
    armNeonMach.Frame armCondReads s ⟨b', s.hi⟩ gClob [] fClob :=
  ⟨hfr.1, fun _ _ => by simp only [hv], hfr.2.2⟩

private theorem armJmp_nonNeon (l : Sym) :
    ∀ d ∈ armJmp l, isNonNeonDir d = true ∧ isArmWideSentinelDir d = false := by
  intro d hd
  simp only [armJmp, armJmpIns, emitClean_cons, emitClean_nil, List.mem_singleton] at hd
  subst hd; exact ⟨rfl, rfl⟩

private theorem armJcc_nonNeon (c : ArmCond) (l : Sym) :
    ∀ d ∈ armJcc c l, isNonNeonDir d = true ∧ isArmWideSentinelDir d = false := by
  intro d hd
  simp only [armJcc, armJccIns, emitClean_cons, emitClean_nil, List.mem_singleton] at hd
  subst hd; exact ⟨rfl, rfl⟩

private theorem armJnzGprInv_nonNeon (r : Reg) (inv : Bool) (l : Sym) :
    ∀ d ∈ (armJnzGprInv r inv l).1, isNonNeonDir d = true ∧ isArmWideSentinelDir d = false := by
  intro d hd
  cases r <;> cases inv <;>
    simp only [armJnzGprInv, armJnzBit0I, emitClean_cons, emitClean_nil,
      List.mem_cons, List.not_mem_nil, or_false] at hd <;>
    (try rcases hd with rfl | rfl) <;> (try subst hd) <;> exact ⟨rfl, rfl⟩

private theorem armCmpZeroCbIns_nonNeon (isNz : Bool) (n : Nat) (x : XReg) (l : Sym) :
    ∀ d ∈ emitClean (D := ConstExpr) (armCmpZeroCbIns isNz n x l),
      isNonNeonDir d = true ∧ isArmWideSentinelDir d = false := by
  intro d hd
  dsimp only [armCmpZeroCbIns] at hd
  split at hd
  · simp only [emitClean_cons, emitClean_nil, List.mem_singleton] at hd
    subst hd; cases isNz <;> exact ⟨rfl, rfl⟩
  · simp only [emitClean_cons, emitClean_nil, List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl
    · exact ⟨isNonNeonDir_of_isPureDir (armExt32I_pure false n .X16 x), rfl⟩
    · cases isNz <;> exact ⟨rfl, rfl⟩

private theorem armCmpZeroJcc_nonNeon {co : CmpOp} {n : Nat} {r : Reg} {l : Sym}
    {c : List Directive} {clob : FlagMask} (h : armCmpZeroJcc co n r l = some (c, clob)) :
    ∀ d ∈ c, isNonNeonDir d = true ∧ isArmWideSentinelDir d = false := by
  obtain ⟨ci, hci, rfl⟩ := emitCleanPair_eq_some.mp h
  dsimp only [armCmpZeroJccIns] at hci
  split at hci
  · cases hci
  · cases r with
    | SP => cases hci
    | reg x =>
      cases co <;> simp only [Option.some.injEq, Prod.mk.injEq] at hci
      case eq | ule =>
        rcases hci with ⟨rfl, rfl⟩; exact armCmpZeroCbIns_nonNeon false n x l
      case ne | ugt =>
        rcases hci with ⟨rfl, rfl⟩; exact armCmpZeroCbIns_nonNeon true n x l
      case slt | sge =>
        rcases hci with ⟨rfl, rfl⟩
        intro d hd; simp only [emitClean_cons, emitClean_nil, List.mem_singleton] at hd
        subst hd; exact ⟨rfl, rfl⟩
      all_goals cases hci

private theorem armTestJcc_nonNeon {neg : Bool} {n : Nat} {r : Reg} {mask : BitVec n} {l : Sym}
    {c : List Directive} {clob : FlagMask} (h : armTestJcc neg n r mask l = some (c, clob)) :
    ∀ d ∈ c, isNonNeonDir d = true ∧ isArmWideSentinelDir d = false := by
  obtain ⟨ci, hci, rfl⟩ := emitCleanPair_eq_some.mp h
  dsimp only [armTestJccIns] at hci
  split at hci
  · cases hci
  · cases r with
    | SP => cases hci
    | reg x =>
      cases hsb : armSingleBit? n mask with
      | none =>
        rw [hsb] at hci
        by_cases h1 : (n == 64 && mask == BitVec.ofNat n 0xFFFFFFFF) = true
        · simp only [h1, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hci
          rcases hci with ⟨rfl, rfl⟩
          intro d hd; simp only [emitClean_cons, emitClean_nil, List.mem_singleton] at hd
          subst hd; cases neg <;> exact ⟨rfl, rfl⟩
        · simp only [h1, Bool.false_eq_true, ↓reduceIte] at hci
          by_cases h2 : ((n == 32 || n == 64) && mask == ~~~0#n) = true
          · simp only [h2, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hci
            rcases hci with ⟨rfl, rfl⟩
            intro d hd; simp only [emitClean_cons, emitClean_nil, List.mem_singleton] at hd
            subst hd; cases neg <;> exact ⟨rfl, rfl⟩
          · simp only [h2, Bool.false_eq_true, ↓reduceIte, reduceCtorEq] at hci
      | some k =>
        rw [hsb] at hci; simp only [Option.some.injEq, Prod.mk.injEq] at hci
        rcases hci with ⟨rfl, rfl⟩
        intro d hd; simp only [emitClean_cons, emitClean_nil, List.mem_singleton] at hd
        subst hd; cases neg <;> exact ⟨rfl, rfl⟩

/-! ## 3. Private-Import Firewall Theorems (`armNeon_gprSpec`, `armNeon_frameSpec`,
`armNeon_vecSpec`) -/

private theorem armNeon_gprSpec_aux : GprTarget armNeonMach armNeonGpr armScratch where
  negCond_reads := arm_gprSpec.negCond_reads
  negCond_eval s c := arm_gprSpec.negCond_eval s.base c
  clearFlags_spec := armNeonFallsTo_of_pureB armClearFlags_pureB arm_gprSpec.clearFlags_spec
  mov_spec := @fun h k rd rs s post =>
    armNeonFallsTo_of_pureB (armMov_pureB rd rs) arm_gprSpec.mov_spec
  movi_spec := @fun h k rd c s post =>
    armNeonFallsTo_of_pureB (armMovi_pureB rd c) arm_gprSpec.movi_spec
  setcc_spec := @fun h k rd c s post hrd =>
    armNeonFallsTo_of_pureB (armSetcc_pureB rd c) (arm_gprSpec.setcc_spec hrd)
  jmp_spec := @fun h k j l s post hc hl hk => by
    let hm := maskOutsideHost h k (armJmp l).length
    have hcm : (armJmp l).IsInfixAt hm.prog k := maskOutsideHost_infix h hc
    have hlm : armMach.labelAddr hm l = armMach.addrOf hm j := by
      dsimp only [armMach, armNeonMach] at hl ⊢
      rw [maskOutsideHost_labelAddr, maskOutsideHost_addrOf]; exact hl
    have hev := arm_gprSpec.jmp_spec (h := hm) (k := k) (j := j) (l := l) (s := s.base)
      (post := fun st => st.pc = @Host.addrOf hm j ∧
        armMach.Frame armCondReads s.base st.data armScratch [] FlagMask.none ∧
        st.data.dmem = s.base.dmem)
      hcm hlm fun s' hfr hdm => Eventually.done _ ⟨rfl, hfr, hdm⟩
    exact armNeonRun_of_scalar hc rfl (fun d hd => (armJmp_nonNeon l d hd).1)
      (fun d hd => (armJmp_nonNeon l d hd).2) hev fun st ⟨hpc, hfr, hdm⟩ hv => by
        rw [hpc, maskOutsideHost_addrOf]
        exact hk ⟨st.data, s.hi⟩ (armNeonFrame_of_armFrame hfr hv) hdm
  jcc_spec := @fun h k j c l s post hc hl hk => by
    let hm := maskOutsideHost h k (armJcc c l).length
    have hcm : (armJcc c l).IsInfixAt hm.prog k := maskOutsideHost_infix h hc
    have hlm : armMach.labelAddr hm l = armMach.addrOf hm j := by
      dsimp only [armMach, armNeonMach] at hl ⊢
      rw [maskOutsideHost_labelAddr, maskOutsideHost_addrOf]; exact hl
    have hev := arm_gprSpec.jcc_spec (h := hm) (k := k) (j := j) (c := c) (l := l) (s := s.base)
      (post := fun st =>
        armMach.Frame armCondReads s.base st.data armScratch [] FlagMask.none ∧
        st.data.dmem = s.base.dmem ∧
        (armMach.evalCond s.base c = true → st.pc = @Host.addrOf hm j) ∧
        (armMach.evalCond s.base c = false → st.pc = @Host.addrOf hm (k + (armJcc c l).length)))
      hcm hlm fun s' hfr hdm =>
        ⟨fun ht => Eventually.done _
            ⟨hfr, hdm, (fun _ => rfl), (fun hf => by rw [ht] at hf; cases hf)⟩,
         fun hf => Eventually.done _
            ⟨hfr, hdm, (fun ht => by rw [hf] at ht; cases ht), (fun _ => rfl)⟩⟩
    exact armNeonRun_of_scalar hc rfl (fun d hd => (armJcc_nonNeon c l d hd).1)
      (fun d hd => (armJcc_nonNeon c l d hd).2) hev fun st ⟨hfr, hdm, htr, hfa⟩ hv => by
        have hstep := hk ⟨st.data, s.hi⟩ (armNeonFrame_of_armFrame hfr hv) hdm
        cases hevC : armNeonMach.evalCond s c
        · rw [hfa hevC, maskOutsideHost_addrOf]; exact hstep.2 hevC
        · rw [htr hevC, maskOutsideHost_addrOf]; exact hstep.1 hevC
  jnzGpr_spec := @fun h k j r l b s post hc hl hr hb hk => by
    let hm := maskOutsideHost h k (armJnzGpr r l).1.length
    have hcm : (armJnzGpr r l).1.IsInfixAt hm.prog k := maskOutsideHost_infix h hc
    have hlm : armMach.labelAddr hm l = armMach.addrOf hm j := by
      dsimp only [armMach, armNeonMach] at hl ⊢
      rw [maskOutsideHost_labelAddr, maskOutsideHost_addrOf]; exact hl
    have hev := arm_gprSpec.jnzGpr_spec (h := hm) (k := k) (j := j) (r := r) (l := l) (b := b)
      (s := s.base)
      (post := fun st =>
        armMach.Frame armCondReads s.base st.data armScratch [] (armJnzGpr r l).2 ∧
        st.data.dmem = s.base.dmem ∧
        (b = true → st.pc = @Host.addrOf hm j) ∧
        (b = false → st.pc = @Host.addrOf hm (k + (armJnzGpr r l).1.length)))
      hcm hlm hr hb fun s' hfr hdm =>
        ⟨fun ht => Eventually.done _
            ⟨hfr, hdm, (fun _ => rfl), (fun hf => by rw [ht] at hf; cases hf)⟩,
         fun hf => Eventually.done _
            ⟨hfr, hdm, (fun ht => by rw [hf] at ht; cases ht), (fun _ => rfl)⟩⟩
    exact armNeonRun_of_scalar hc rfl (fun d hd => (armJnzGprInv_nonNeon r false l d hd).1)
      (fun d hd => (armJnzGprInv_nonNeon r false l d hd).2) hev fun st ⟨hfr, hdm, htr, hfa⟩ hv => by
        have hstep := hk ⟨st.data, s.hi⟩ (armNeonFrame_of_armFrame hfr hv) hdm
        cases b
        · rw [hfa rfl, maskOutsideHost_addrOf]; exact hstep.2 rfl
        · rw [htr rfl, maskOutsideHost_addrOf]; exact hstep.1 rfl
  op_spec := @fun h k sig rs code pas dsts vh c clob vs P s post
      hop hargs hdst hvs hwp => by
    simp only [armNeonGpr, Bind.bind, Option.bind_eq_some_iff] at hop
    obtain ⟨pas', hpas, dsts', hdsts, hop'⟩ := hop
    have hargs' : ∀ r ∈ tupArgGprs pas', r ∉ armScratch := by
      rw [unliftNeonPArgs_gprs hpas]; exact hargs
    have hdst' : ∀ r ∈ tupDstGprs dsts', r ∉ armScratch := by
      rw [unliftNeonPDsts_gprs hdsts]; exact hdst
    have hft := armNeonFallsTo_of_pureB (h := h) (k := k) (s := s) (post := post)
      (armOp_pureB hop')
      (fun {_ _ _} => arm_gprSpec.op_spec hop' hargs' hdst' (trel_unliftPArg hpas hvs) hwp)
    rw [unliftNeonPDsts_gprs hdsts] at hft
    exact hft.conseq fun s' ⟨⟨rvs, hp, hpd⟩, hm⟩ _ =>
      ⟨⟨rvs, hp, trel_unliftPDst hdsts hpd⟩, hm⟩
  load_spec := @fun h k t rd a c clob v s post hld hrd ha hv =>
    armNeonFallsTo_of_pureB (armLoad_pureB hld) (arm_gprSpec.load_spec hld hrd ha hv)
  store_spec := @fun h k t pa a c clob v s post hst hargs hva hok => by
    simp only [armNeonGpr, Option.bind_eq_some_iff] at hst
    obtain ⟨pa', hpa, hst'⟩ := hst
    exact armNeonFallsTo_of_pureB (armStore_pureB hst')
      (arm_gprSpec.store_spec hst' (by rw [unliftNeonPArg_gprs hpa]; exact hargs)
        ((pargHolds_unlift hpa).mp hva) hok)
  load_zero32 _ := @fun h k rd a c clob s post v hld hrd ha hv =>
    armNeonFallsTo_of_pureB (armLoad_pureB hld) (arm_gprSpec.load_zero32 rfl hld hrd ha hv)
  load_zext _ := @fun h k t rd a c clob v s post hld hrd ha hv =>
    armNeonFallsTo_of_pureB (armLoad_pureB hld) (arm_gprSpec.load_zext rfl hld hrd ha hv)
  op_zero32 := @fun h k sig code pas dsts rd vh c clob vs P s post
      hz hop hdstEq hargs hrd hvs hwp => by
    subst hdstEq
    simp only [armNeonGpr, Bind.bind, Option.bind_eq_some_iff] at hop
    obtain ⟨pas', hpas, dsts', hdsts, hop'⟩ := hop
    have hdstEq' : dsts' = (.gpr rd, ()) := by
      simp only [unliftNeonPDsts?, unliftNeonPDst?, Bind.bind, Option.bind,
        Option.some.injEq] at hdsts
      exact hdsts.symm
    have hz' : armGpr.zeroUpper32Op code pas' dsts' = true := by
      dsimp only [armNeonGpr] at hz; rw [hpas, hdsts] at hz; exact hz
    have hargs' : ∀ r ∈ tupArgGprs pas', r ∉ armScratch := by
      rw [unliftNeonPArgs_gprs hpas]; exact hargs
    exact armNeonFallsTo_of_pureB (armOp_pureB hop')
      (arm_gprSpec.op_zero32 hz' hop' hdstEq' hargs' hrd (trel_unliftPArg hpas hvs) hwp)
  testOp_spec := @fun h k w neg pa pb pd c clob va vb s post hto hargs hdst hva hvb => by
    simp only [armNeonGpr, Bind.bind, Option.bind_eq_some_iff] at hto
    obtain ⟨pa', hpa, pb', hpb, pd', hpd, hto'⟩ := hto
    have hft := armNeonFallsTo_of_pureB (h := h) (k := k) (s := s) (post := post)
      (armTestOp_pureB hto')
      (fun {_ _ _} => arm_gprSpec.testOp_spec hto'
        (by rw [unliftNeonPArg_gprs hpa, unliftNeonPArg_gprs hpb]; exact hargs)
        (by rw [unliftNeonPDst_gprs hpd]; exact hdst)
        ((pargHolds_unlift hpa).mp hva) ((pargHolds_unlift hpb).mp hvb))
    rw [unliftNeonPDst_gprs hpd] at hft
    exact hft.conseq fun s' ⟨hr, hm⟩ _ => ⟨(pdstHolds_unlift hpd).mpr hr, hm⟩
  cmpZeroJcc_spec := @fun h k j co w r l c clob v s post hcz hc hl hr hv hk => by
    let hm := maskOutsideHost h k c.length
    have hcm : c.IsInfixAt hm.prog k := maskOutsideHost_infix h hc
    have hlm : armMach.labelAddr hm l = armMach.addrOf hm j := by
      dsimp only [armMach, armNeonMach] at hl ⊢
      rw [maskOutsideHost_labelAddr, maskOutsideHost_addrOf]; exact hl
    have hev := arm_gprSpec.cmpZeroJcc_spec (h := hm) (k := k) (j := j) (s := s.base)
      (post := fun st =>
        armMach.Frame armCondReads s.base st.data armScratch [] clob ∧
        st.data.dmem = s.base.dmem ∧
        (co.evalBits v 0#w = true → st.pc = @Host.addrOf hm j) ∧
        (co.evalBits v 0#w = false → st.pc = @Host.addrOf hm (k + c.length)))
      hcz hcm hlm hr hv fun s' hfr hdm =>
        ⟨fun ht => Eventually.done _
            ⟨hfr, hdm, (fun _ => rfl), (fun hf => by rw [ht] at hf; cases hf)⟩,
         fun hf => Eventually.done _
            ⟨hfr, hdm, (fun ht => by rw [hf] at ht; cases ht), (fun _ => rfl)⟩⟩
    exact armNeonRun_of_scalar hc rfl (fun d hd => (armCmpZeroJcc_nonNeon hcz d hd).1)
      (fun d hd => (armCmpZeroJcc_nonNeon hcz d hd).2) hev fun st ⟨hfr, hdm, htr, hfa⟩ hv' => by
        have hstep := hk ⟨st.data, s.hi⟩ (armNeonFrame_of_armFrame hfr hv') hdm
        cases hb : co.evalBits v 0#w
        · rw [hfa hb, maskOutsideHost_addrOf]; exact hstep.2 hb
        · rw [htr hb, maskOutsideHost_addrOf]; exact hstep.1 hb
  testJcc_spec := @fun h k j neg w r mask l c clob v s post ht hc hl hr hv hk => by
    let hm := maskOutsideHost h k c.length
    have hcm : c.IsInfixAt hm.prog k := maskOutsideHost_infix h hc
    have hlm : armMach.labelAddr hm l = armMach.addrOf hm j := by
      dsimp only [armMach, armNeonMach] at hl ⊢
      rw [maskOutsideHost_labelAddr, maskOutsideHost_addrOf]; exact hl
    have hev := arm_gprSpec.testJcc_spec (h := hm) (k := k) (j := j) (s := s.base)
      (post := fun st =>
        armMach.Frame armCondReads s.base st.data armScratch [] clob ∧
        st.data.dmem = s.base.dmem ∧
        ((if neg then CmpOp.ne else CmpOp.eq).evalBits (v &&& mask) 0#w = true →
          st.pc = @Host.addrOf hm j) ∧
        ((if neg then CmpOp.ne else CmpOp.eq).evalBits (v &&& mask) 0#w = false →
          st.pc = @Host.addrOf hm (k + c.length)))
      ht hcm hlm hr hv fun s' hfr hdm =>
        ⟨fun h1 => Eventually.done _
            ⟨hfr, hdm, (fun _ => rfl), (fun h2 => by rw [h1] at h2; cases h2)⟩,
         fun h2 => Eventually.done _
            ⟨hfr, hdm, (fun h1 => by rw [h2] at h1; cases h1), (fun _ => rfl)⟩⟩
    exact armNeonRun_of_scalar hc rfl (fun d hd => (armTestJcc_nonNeon ht d hd).1)
      (fun d hd => (armTestJcc_nonNeon ht d hd).2) hev fun st ⟨hfr, hdm, htr, hfa⟩ hv' => by
        have hstep := hk ⟨st.data, s.hi⟩ (armNeonFrame_of_armFrame hfr hv') hdm
        cases hb : (if neg then CmpOp.ne else CmpOp.eq).evalBits (v &&& mask) 0#w
        · rw [hfa hb, maskOutsideHost_addrOf]; exact hstep.2 hb
        · rw [htr hb, maskOutsideHost_addrOf]; exact hstep.1 hb
  jnzGprInv_spec := @fun fn h k j r inv l b s post hfn hc hl hr hb hk => by
    cases hfn
    let hm := maskOutsideHost h k (armJnzGprInv r inv l).1.length
    have hcm : (armJnzGprInv r inv l).1.IsInfixAt hm.prog k := maskOutsideHost_infix h hc
    have hlm : armMach.labelAddr hm l = armMach.addrOf hm j := by
      dsimp only [armMach, armNeonMach] at hl ⊢
      rw [maskOutsideHost_labelAddr, maskOutsideHost_addrOf]; exact hl
    have hev := arm_gprSpec.jnzGprInv_spec (h := hm) (k := k) (j := j) (s := s.base)
      (post := fun st =>
        armMach.Frame armCondReads s.base st.data armScratch [] (armJnzGprInv r inv l).2 ∧
        st.data.dmem = s.base.dmem ∧
        ((if inv then !b else b) = true → st.pc = @Host.addrOf hm j) ∧
        ((if inv then !b else b) = false →
          st.pc = @Host.addrOf hm (k + (armJnzGprInv r inv l).1.length)))
      rfl hcm hlm hr hb fun s' hfr hdm =>
        ⟨fun h1 => Eventually.done _
            ⟨hfr, hdm, (fun _ => rfl), (fun h2 => by rw [h1] at h2; cases h2)⟩,
         fun h2 => Eventually.done _
            ⟨hfr, hdm, (fun h1 => by rw [h2] at h1; cases h1), (fun _ => rfl)⟩⟩
    exact armNeonRun_of_scalar hc rfl (fun d hd => (armJnzGprInv_nonNeon r inv l d hd).1)
      (fun d hd => (armJnzGprInv_nonNeon r inv l d hd).2) hev fun st ⟨hfr, hdm, htr, hfa⟩ hv' => by
        have hstep := hk ⟨st.data, s.hi⟩ (armNeonFrame_of_armFrame hfr hv') hdm
        cases hb' : (if inv then !b else b)
        · rw [hfa hb', maskOutsideHost_addrOf]; exact hstep.2 hb'
        · rw [htr hb', maskOutsideHost_addrOf]; exact hstep.1 hb'
  op_boolFlag_spec := @fun h k sig code pas pd cond vh c clob vs P s post
      hbf hop hargs hdst hvs hwp => by
    simp only [armNeonGpr, Bind.bind, Option.bind_eq_some_iff] at hbf hop
    obtain ⟨pas1, hpas1, pd1, hpd1, hbf'⟩ := hbf
    obtain ⟨pas2, hpas2, dsts2, hdsts2, hop'⟩ := hop
    rw [hpas1] at hpas2; cases hpas2
    have hdstEq : dsts2 = (pd1, ()) := by
      simp only [unliftNeonPDsts?, Bind.bind, hpd1, Option.bind_some, Option.some.injEq] at hdsts2
      exact hdsts2.symm
    subst hdstEq
    have hft := armNeonFallsTo_of_pureB (h := h) (k := k) (s := s) (post := post)
      (armOp_pureB hop')
      (fun {_ _ _} => arm_gprSpec.op_boolFlag_spec hbf' hop'
        (by rw [unliftNeonPArgs_gprs hpas1]; exact hargs)
        (by rw [unliftNeonPDst_gprs hpd1]; exact hdst)
        (trel_unliftPArg hpas1 hvs) hwp)
    rw [unliftNeonPDst_gprs hpd1] at hft
    exact hft.conseq fun s' ⟨⟨b, hp, hpd', hev⟩, hm⟩ _ =>
      ⟨⟨b, hp, (pdstHolds_unlift hpd1).mpr hpd', hev⟩, hm⟩
  op_cmpFlags_spec := @fun h k co w pa pb pd lhsFirst vh c clob va vb s post
      hcf hop hargs hdst hva hvb => by
    simp only [armNeonGpr, Bind.bind, Option.bind_eq_some_iff] at hcf hop
    obtain ⟨pa1, hpa1, pb1, hpb1, pd1, hpd1, hcf'⟩ := hcf
    obtain ⟨pas2, hpas2, dsts2, hdsts2, hop'⟩ := hop
    have hpasEq : pas2 = (pa1, pb1, ()) := by
      simp only [unliftNeonPArgs?, Bind.bind, hpa1, hpb1, Option.bind_some,
        Option.some.injEq] at hpas2
      exact hpas2.symm
    have hdstEq : dsts2 = (pd1, ()) := by
      simp only [unliftNeonPDsts?, Bind.bind, hpd1, Option.bind_some, Option.some.injEq] at hdsts2
      exact hdsts2.symm
    subst hpasEq; subst hdstEq
    have hft := armNeonFallsTo_of_pureB (h := h) (k := k) (s := s) (post := post)
      (armOp_pureB hop')
      (fun {_ _ _} => arm_gprSpec.op_cmpFlags_spec hcf' hop'
        (by rw [unliftNeonPArg_gprs hpa1, unliftNeonPArg_gprs hpb1]; exact hargs)
        (by rw [unliftNeonPDst_gprs hpd1]; exact hdst)
        ((pargHolds_unlift hpa1).mp hva) ((pargHolds_unlift hpb1).mp hvb))
    rw [unliftNeonPDst_gprs hpd1] at hft
    exact hft.conseq fun s' ⟨hpd', hfc, hm⟩ _ =>
      ⟨(pdstHolds_unlift hpd1).mpr hpd', hfc, hm⟩
  op_aluZero_spec := @fun h k sig w code pas pd eqNe vh c clob vs P s post
      haz hne hop hargs hdst hvs hwp => by
    simp only [armNeonGpr, Bind.bind, Option.bind_eq_some_iff] at haz hop
    obtain ⟨pd1, hpd1, haz'⟩ := haz
    obtain ⟨pas2, hpas2, dsts2, hdsts2, hop'⟩ := hop
    have hdstEq : dsts2 = (pd1, ()) := by
      simp only [unliftNeonPDsts?, Bind.bind, hpd1, Option.bind_some, Option.some.injEq] at hdsts2
      exact hdsts2.symm
    subst hdstEq
    have hft := armNeonFallsTo_of_pureB (h := h) (k := k) (s := s) (post := post)
      (armOp_pureB hop')
      (fun {_ _ _} => arm_gprSpec.op_aluZero_spec haz' hne hop'
        (by rw [unliftNeonPArgs_gprs hpas2]; exact hargs)
        (by rw [unliftNeonPDst_gprs hpd1]; exact hdst)
        (trel_unliftPArg hpas2 hvs) hwp)
    rw [unliftNeonPDst_gprs hpd1] at hft
    exact hft.conseq fun s' ⟨⟨rv, hp, hpd', hz32, hfc⟩, hm⟩ _ =>
      ⟨⟨rv, hp, (pdstHolds_unlift hpd1).mpr hpd',
        fun rd hw hpdEq hz => by
          subst hw; subst hpdEq
          simp only [unliftNeonPDst?, Option.some.injEq] at hpd1; subst hpd1
          have hz' : armGpr.zeroUpper32Op code pas2 (.gpr rd, ()) = true := by
            dsimp only [armNeonGpr] at hz
            rw [hpas2] at hz
            simpa [unliftNeonPDsts?, unliftNeonPDst?] using hz
          exact hz32 rd rfl rfl hz',
        hfc⟩, hm⟩
  testOp_boolFlag_spec _ := @fun h k w neg pa pb pd c clob va vb cond s post
      hne hcc hto hargs hdst hva hvb => by
    simp only [armNeonGpr, Bind.bind, Option.bind_eq_some_iff] at hto
    obtain ⟨pa', hpa, pb', hpb, pd', hpd, hto'⟩ := hto
    have hft := armNeonFallsTo_of_pureB (h := h) (k := k) (s := s) (post := post)
      (armTestOp_pureB hto')
      (fun {_ _ _} => arm_gprSpec.testOp_boolFlag_spec rfl hne hcc hto'
        (by rw [unliftNeonPArg_gprs hpa, unliftNeonPArg_gprs hpb]; exact hargs)
        (by rw [unliftNeonPDst_gprs hpd]; exact hdst)
        ((pargHolds_unlift hpa).mp hva) ((pargHolds_unlift hpb).mp hvb))
    rw [unliftNeonPDst_gprs hpd] at hft
    exact hft.conseq fun s' ⟨hpd', hev, hm⟩ _ => ⟨(pdstHolds_unlift hpd).mpr hpd', hev, hm⟩
  setcc_zext _ := @fun h k rd c s post hrd =>
    armNeonFallsTo_of_pureB (armSetcc_pureB rd c) (arm_gprSpec.setcc_zext rfl hrd)
  op_zext := @fun h k sig t0 code pas rd vh c clob vs P s post hz hop hargs hrd hvs hwp => by
    simp only [armNeonGpr, Bind.bind, Option.bind_eq_some_iff] at hop
    obtain ⟨pas', hpas, dsts', hdsts, hop'⟩ := hop
    have hdstEq : dsts' = (.gpr rd, ()) := by
      simp only [unliftNeonPDsts?, unliftNeonPDst?, Bind.bind, Option.bind,
        Option.some.injEq] at hdsts
      exact hdsts.symm
    subst hdstEq
    have hz' : armGpr.zeroExtOp code pas' (.gpr rd, ()) = true := by
      dsimp only [armNeonGpr] at hz
      rw [hpas] at hz
      simpa [unliftNeonPDsts?, unliftNeonPDst?] using hz
    exact armNeonFallsTo_of_pureB (armOp_pureB hop')
      (arm_gprSpec.op_zext hz' hop' (by rw [unliftNeonPArgs_gprs hpas]; exact hargs) hrd
        (trel_unliftPArg hpas hvs) hwp)
  testOp_zext _ := @fun h k w neg pa pb rd c clob va vb s post hto hargs hrd hva hvb => by
    simp only [armNeonGpr, Bind.bind, Option.bind_eq_some_iff] at hto
    obtain ⟨pa', hpa, pb', hpb, pd', hpd, hto'⟩ := hto
    simp only [unliftNeonPDst?, Option.some.injEq] at hpd; subst hpd
    exact armNeonFallsTo_of_pureB (armTestOp_pureB hto')
      (arm_gprSpec.testOp_zext rfl hto'
        (by rw [unliftNeonPArg_gprs hpa, unliftNeonPArg_gprs hpb]; exact hargs) hrd
        ((pargHolds_unlift hpa).mp hva) ((pargHolds_unlift hpb).mp hvb))

/-- Firewall theorem exporting `GprTarget` for `armNeonGpr` over `armNeonMach` without leaking
`*Lemmas*` proof terms. -/
theorem armNeon_gprSpec : GprTarget armNeonMach armNeonGpr armScratch :=
  armNeon_gprSpec_aux

private theorem armNeon_frameSpec_aux :
    FrameSpec armNeonMach armFrame armCondReads armNeonFramePreds where
  sp_disj := arm_frameSpec.sp_disj
  scratch_disj := arm_frameSpec.scratch_disj
  cs_disj := arm_frameSpec.cs_disj
  ra_disj := arm_frameSpec.ra_disj
  argRegs_nodup := arm_frameSpec.argRegs_nodup
  retRegs_nodup := arm_frameSpec.retRegs_nodup
  retAddr_region := arm_frameSpec.retAddr_region
  raReg_of_raRegs s s' ra hr hra := arm_frameSpec.raReg_of_raRegs s.base s'.base ra hr hra
  slots_le_frameSize := arm_frameSpec.slots_le_frameSize
  spOk_frame := arm_frameSpec.spOk_frame
  spEntry_call := arm_frameSpec.spEntry_call
  labelAddr_eq := arm_frameSpec.labelAddr_eq
  label_spec := @fun h k l s post hget hrun => by
    letI := h
    have hsucc : Host.addrOf (k + 1) = Host.addrOf k := by
      have hsz : Host.layout.size k = 0 := by unfold Kraken.Layout.size; rw [hget]
      rw [Host.addrOf_succ hget, hsz]
      simp
    dsimp only [Machine.Run, armNeonMach] at hrun ⊢
    rwa [hsucc] at hrun
  prologue_spec := @fun h k ns s ra G post hra hsp hsz hmem =>
    armNeonFallsTo_of_pureB (armPrologue_pureB ns)
      (arm_frameSpec.prologue_spec hra hsp hsz hmem)
  epilogue_spec := @fun h k ns s ra G post hsp hsz hmem =>
    armNeonFallsTo_of_pureB (armEpilogue_pureB ns)
      (arm_frameSpec.epilogue_spec hsp hsz hmem)
  slotSt_spec := @fun h k i r s G post hr hsp hmem =>
    armNeonFallsTo_of_pureB (armSlotSt_pureB i r)
      (arm_frameSpec.slotSt_spec hr hsp hmem)
  slotLd_spec := @fun h k i rd v s G post hrd hsp hmem =>
    armNeonFallsTo_of_pureB (armSlotLd_pureB rd i)
      (arm_frameSpec.slotLd_spec hrd hsp hmem)
  canonAbi_spec := @fun h k t r v s post ht hr hv =>
    armNeonFallsTo_of_pureB (armCanonAbi_pureB t r)
      (arm_frameSpec.canonAbi_spec ht hr hv)
  call_spec := @fun h k sym s G post hc hmem hk => by
    let hm := maskOutsideHost h k (armFrame.call sym).length
    have hcm : (armFrame.call sym).IsInfixAt hm.prog k := maskOutsideHost_infix h hc
    have hev := arm_frameSpec.call_spec (h := hm) (k := k) (sym := sym) (s := s.base)
      (post := fun st =>
        st.pc = @hostLabel hm sym ∧
        armMach.getGpr st.data armFrame.sp = armMach.getGpr s.base armFrame.sp - BitVec.ofNat 64 0 ∧
        armMach.Frame armCondReads s.base st.data
          (armFrame.sp :: armFrame.raRegs ++ armFrame.scratch) [] FlagMask.all ∧
        armFramePreds.raReg st.data (@Host.addrOf hm (k + (armFrame.call sym).length)) ∧
        (st.data.dmem =⋆
          armFramePreds.RetAddr (armMach.getGpr st.data armFrame.sp)
            (@Host.addrOf hm (k + (armFrame.call sym).length)) ⋆ G))
      hcm hmem fun s' hsp hfr hra hm' => Eventually.done _ ⟨rfl, hsp, hfr, hra, hm'⟩
    exact armNeonRun_of_scalar hc rfl
      (fun d hd => by
        simp only [emitClean_cons, emitClean_nil, List.mem_singleton] at hd
        subst hd; rfl)
      (fun d hd => by
        simp only [emitClean_cons, emitClean_nil, List.mem_singleton] at hd
        subst hd; rfl)
      hev fun st ⟨hpc, hsp, hfr, hra, hm'⟩ hv => by
        rw [hpc, maskOutsideHost_labelAddr]
        rw [maskOutsideHost_addrOf] at hra hm'
        exact hk ⟨st.data, s.hi⟩ hsp (armNeonFrame_of_armFrame hfr hv) hra hm'
  exitJmp_spec := @fun h k sym s post hc hk => by
    let hm := maskOutsideHost h k (armFrame.exitJmp sym).length
    have hcm : (armFrame.exitJmp sym).IsInfixAt hm.prog k := maskOutsideHost_infix h hc
    have hev := arm_frameSpec.exitJmp_spec (h := hm) (k := k) (sym := sym) (s := s.base)
      (post := fun st =>
        st.pc = @hostLabel hm sym ∧
        armMach.Frame armCondReads s.base st.data armFrame.scratch [] FlagMask.none ∧
        st.data.dmem = s.base.dmem)
      hcm fun s' hfr hm' => Eventually.done _ ⟨rfl, hfr, hm'⟩
    exact armNeonRun_of_scalar hc rfl
      (fun d hd => by
        simp only [emitClean_cons, emitClean_nil, List.mem_singleton] at hd
        subst hd; rfl)
      (fun d hd => by
        simp only [emitClean_cons, emitClean_nil, List.mem_singleton] at hd
        subst hd; rfl)
      hev fun st ⟨hpc, hfr, hm'⟩ hv => by
        rw [hpc, maskOutsideHost_labelAddr]
        exact hk ⟨st.data, s.hi⟩ (armNeonFrame_of_armFrame hfr hv) hm'
  ret_spec := @fun h k s ra R post hc hra hmem hk => by
    let hm := maskOutsideHost h k armFrame.ret.length
    have hcm : armFrame.ret.IsInfixAt hm.prog k := maskOutsideHost_infix h hc
    have hev := arm_frameSpec.ret_spec (h := hm) (k := k) (s := s.base) (ra := ra)
      (post := fun st =>
        st.pc = ra ∧
        armMach.KeepsGpr s.base st.data (armFrame.sp :: armFrame.scratch) ∧
        armMach.getGpr st.data armFrame.sp = armMach.getGpr s.base armFrame.sp + BitVec.ofNat 64 0 ∧
        st.data.dmem = s.base.dmem)
      hcm hra hmem fun s' hkg _ hsp hm' => Eventually.done _ ⟨rfl, hkg, hsp, hm'⟩
    exact armNeonRun_of_scalar hc rfl
      (fun d hd => by
        simp only [emitClean_cons, emitClean_nil, List.mem_singleton] at hd
        subst hd; rfl)
      (fun d hd => by
        simp only [emitClean_cons, emitClean_nil, List.mem_singleton] at hd
        subst hd; rfl)
      hev fun st ⟨hpc, hkg, hsp, hm'⟩ hv => by
        rw [hpc]
        exact hk ⟨st.data, s.hi⟩ hkg (fun _ _ => by simp only [hv]) hsp hm'
  enterFn_spec := @fun fn h k nslots saved s ra G post hfn hra hsp hnd hsub hsz hmem => by
    cases hfn
    exact armNeonFallsTo_of_pureB (armEnterFn_pureB hnd hsub)
      (arm_frameSpec.enterFn_spec rfl hra hsp hnd hsub hsz hmem)
  leaveFn_spec := @fun fn h k nslots saved s₀ s ra G post hfn hnd hsub hsp hsz hmem => by
    cases hfn
    exact armNeonFallsTo_of_pureB (armLeaveFn_pureB hnd hsub)
      (arm_frameSpec.leaveFn_spec rfl hnd hsub hsp hsz hmem)

/-- Firewall theorem exporting `FrameSpec` over `armNeonFramePreds` without leaking
`FrameLemmas`. -/
theorem armNeon_frameSpec :
    FrameSpec armNeonMach armFrame armCondReads armNeonFramePreds :=
  armNeon_frameSpec_aux

/-- Firewall theorem exporting `VecTarget` for `armVec` without leaking `IselVecLemmas*`. -/
theorem armNeon_vecSpec :
    VecTarget armNeonMach armVec armCondReads armFrame.sp armScratch armNeonFramePreds.spOk :=
  armVecSpec

/-- AAPCS64 Arm64 NEON `FrameTarget` built from `armNeonFramePreds` and `armNeon_frameSpec`. -/
@[expose] def armNeonFrameTarget : FrameTarget armNeonMach armFrame armCondReads where
  toFramePreds := armNeonFramePreds
  spec := armNeon_frameSpec

/-- Verified Phase-1 AAPCS64 Arm64 NEON `Target` (`armNeonIsa` + `armNeonMach`, zero-conflict
with scalar `armTarget`). -/
@[expose, reducible] def armNeonTarget : Target where
  toIsa := armNeonIsa
  mach := armNeonMach
  gprSpec := armNeon_gprSpec
  frameSpec := armNeonFrameTarget
  vecSpec := armNeon_vecSpec
  gprSpecExt := {}

theorem armNeonTarget_toIsa : armNeonTarget.toIsa = armNeonIsa :=
  rfl

/-! ## 4. Kernel `rfl` Parity Checks (`armNeonLegalTarget` ↔ `armNeonTarget.toIsa`) -/

/-- Kernel `rfl` check suite aligning `armNeonLegalTarget` and `armNeonTarget.toIsa` on 128-bit
`v4i32`/`v2i64` ops, `v2i32` bridge ops, and scalar `[8, 16, 32, 64]` ops. -/
theorem armNeonSupportsOp_checks :
    armNeonLegalTarget.valid = true ∧
    armNeonLegalTarget.keepsPacked v4i32 = true ∧
    armNeonLegalTarget.keepsPacked (.pair i64 i64) = true ∧
    armNeonLegalTarget.keepsPacked (.pair i32 i32) = false ∧
    armNeonLegalTarget.supportsTy (.float .s) = false ∧
    armNeonTarget.toIsa.vec.supportsVecOp (.add v4i32) (.var (), .var (), ()) = true ∧
    armNeonTarget.toIsa.vec.supportsVecOp (.sub (.pair i64 i64)) (.var (), .var (), ()) = true ∧
    armNeonTarget.toIsa.vec.supportsVecOp (.xor v4i32) (.var (), .var (), ()) = true ∧
    armNeonTarget.toIsa.vec.supportsVecOp (.not v4i32) (.var (), ()) = true ∧
    armNeonTarget.toIsa.vec.supportsVecOp (.lshr v4i32)
      (.var (), .imm ((7#32, 7#32), (7#32, 7#32)), ()) = true ∧
    armNeonTarget.toIsa.vec.supportsVecOp (.rotr v4i32)
      (.var (), .imm ((20#32, 20#32), (20#32, 20#32)), ()) = true ∧
    armNeonTarget.toIsa.vec.supportsVecOp (.shufd v4i32 0x39#8) (.var (), ()) = true ∧
    armNeonTarget.toIsa.vec.supportsVecOp (.shufd v4i32 0x4E#8) (.var (), ()) = true ∧
    armNeonTarget.toIsa.vec.supportsVecOp (.shufd v4i32 0x93#8) (.var (), ()) = true ∧
    armNeonTarget.toIsa.vec.supportsVecOp (.shufd v4i32 0xE4#8) (.var (), ()) = true ∧
    armNeonTarget.toIsa.vec.supportsVecOp (.shufd v4i32 0x00#8) (.var (), ()) = false ∧
    armNeonTarget.toIsa.vec.supportsVecOp (.blendw v4i32 0xAA#8) (.var (), .var (), ()) = true ∧
    armNeonTarget.toIsa.vec.supportsVecOp (.mkpair i32 i32) (.var (), .var (), ()) = true ∧
    armNeonTarget.toIsa.vec.supportsVecOp (.unpair i32 i32) (.var (), ()) = true ∧
    armNeonTarget.toIsa.vec.supportsVecOp (.mkpair (.pair i32 i32) (.pair i32 i32))
      (.var (), .var (), ()) = true ∧
    armNeonTarget.toIsa.vec.supportsVecOp (.unpair (.pair i32 i32) (.pair i32 i32))
      (.var (), ()) = true := by
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    rfl, rfl, rfl, rfl⟩

end LeanQbe.T.Arm64
