module

public import LeanQbe.T.Arm64.TargLegal
import LeanQbe.T.Arm64.IselLemmas4
import LeanQbe.T.Arm64.IselNarrowLemmas
import LeanQbe.T.Arm64.IselShiftLemmas
import LeanQbe.T.Arm64.IselFlagHooksLemmas
import LeanQbe.T.Arm64.FrameLemmas

/-!
# AAPCS64 Arm64 `Target` Assembly & Legalization Parity

Assembles `armTarget : Target` from `armIsa` and private verification theorems (`arm_gprSpec`,
`arm_gprSpecExt`, `arm_frameSpec`), preserving a strict module-system firewall against downstream
rebuilds when `*Lemmas*` proofs change.
-/

set_option autoImplicit false

@[expose] public section

namespace LeanQbe.T.Arm64

open LeanQbe.T Kraken.AArch64

private theorem armOpAddrScr_spec {fn} {h : Host} {k : Nat}
    {scr : List (Reg × BitVec 64)} {sa : Option (ScrAddr Reg)} {sig rs : List Ty}
    {code : OpCode sig rs} {pas : Tup (PArg Reg Empty ArmCond) sig}
    {dsts : Tup (PDst Reg Empty ArmCond) rs} {vh : VariantHint} {c : List Directive}
    {clob : FlagMask} {scrOut : List (Reg × BitVec 64)} {saOut : Option (ScrAddr Reg)}
    {vs : Tup Val sig} {P : Tup Val rs → Prop} {s : MachineData} {post : MachineState → Prop}
    (hf : armGpr.opAddrScr? = some fn)
    (hc : fn scr sa code pas dsts vh = some (c, clob, scrOut, saOut))
    (hargs : ∀ r ∈ tupArgGprs pas, r ∉ armScratch)
    (hdsts : ∀ r ∈ tupDstGprs dsts, r ∉ armScratch)
    (hscr : ScrOk armMach armScratch scr s)
    (hsa : ScrAddrOk armMach armScratch armGpr.scrAddrReg? sa s)
    (hrel : TRel (armMach.PArgHolds s) pas vs) (hwp : code.wp vs P) :
    armMach.FallsTo armCondReads h k c (tupDstGprs dsts ++ armScratch) [] clob s
      (fun s' => (∃ rvs, P rvs ∧ TRel (armMach.PDstHolds s') dsts rvs ∧
          (∀ {t0} {ht : rs = [t0]} {rd}, dsts = ht ▸ (.gpr rd, ()) →
            armGpr.zeroExtOp code pas dsts = true →
            AbiGprHolds (armMach.getGpr s' rd) t0 (ht ▸ rvs).1) ∧
          (∀ {co w pa pb pd lf} {h1 : sig = [.bits w, .bits w]} {h2 : rs = [.bool]}
              {_he : code = h1 ▸ h2 ▸ (.cmp co (.bits w) .bool rfl)},
            pas = h1 ▸ (pa, pb, ()) → dsts = h2 ▸ (pd, ()) →
            armGpr.cmpFlagsOut? co w pa pb pd = some lf →
            FlagCmpOk armMach armGpr s'
              (if lf then (h1 ▸ vs).1 else (h1 ▸ vs).2.1)
              (if lf then (h1 ▸ vs).2.1 else (h1 ▸ vs).1) false)) ∧
        armMach.mem s' = armMach.mem s ∧ ScrOk armMach armScratch scrOut s' ∧
        ScrAddrOk armMach armScratch armGpr.scrAddrReg?
          (killScrAddr (tupDstGprs dsts) saOut) s') post := by
  cases hf
  refine armOpAddrScr_spec_aux (fun {c' cl'} hop => ?_)
    (fun {t0 ht rd c' cl'} hdr hz hop => by
      subst ht; cases hdr
      exact armOp_zext hz hop hargs (hdsts rd (by simp [tupDstGprs])) hrel hwp)
    hc hargs hdsts hscr hsa hrel hwp
  by_cases hcmp : ∃ co w, ∃ h1 : sig = [.bits w, .bits w], ∃ h2 : rs = [.bool],
      code = h1 ▸ h2 ▸ (.cmp co (.bits w) .bool rfl)
  · rcases hcmp with ⟨co, w, h1, h2, he⟩
    subst h1; subst h2; subst he
    rcases pas with ⟨pa, pb, ⟨⟩⟩; rcases dsts with ⟨pd, ⟨⟩⟩; rcases vs with ⟨va, vb, ⟨⟩⟩
    have ⟨hpa, hpb⟩ := trel2_inv hrel
    have hga : ∀ r ∈ pa.gprs ++ pb.gprs, r ∉ armScratch := fun r hr =>
      hargs r (by simpa [tupArgGprs] using hr)
    have hgd : ∀ r ∈ pd.gprs, r ∉ armScratch := fun r hr =>
      hdsts r (by simpa [tupDstGprs] using hr)
    cases hlf : armGpr.cmpFlagsOut? co w pa pb pd with
    | none =>
      exact (armOp_spec hop hargs hdsts hrel hwp).conseq fun s' ⟨⟨rvs, hp, htr⟩, hm⟩ _ =>
        ⟨⟨rvs, hp, htr, fun {co' w' pa' pb' pd' lf'} {h1' h2' he'} hpa' hpb' hl' => by
          have hw' : w = w' := Ty.bits.inj (List.cons.inj h1').1
          subst hw'; cases he'; cases hpa'; cases hpb'; rw [hlf] at hl'; cases hl'⟩, hm⟩
    | some lf =>
      rw [tupDstGprs_cons, tupDstGprs_nil, List.append_nil]
      exact (armGprSpec.op_cmpFlags_spec hlf hop hga hgd hpa hpb).conseq
        fun s' ⟨hpd, hfc, hm⟩ _ =>
          ⟨⟨(co.evalBits va vb, ()), hwp, .cons hpd .nil,
            fun {co' w' pa' pb' pd' lf'} {h1' h2' he'} hpa' hpb' hl' => by
              have hw' : w = w' := Ty.bits.inj (List.cons.inj h1').1
              subst hw'; cases he'; cases hpa'; cases hpb'
              rw [hlf] at hl'; cases hl'; exact hfc⟩, hm⟩
  · exact (armOp_spec hop hargs hdsts hrel hwp).conseq fun s' ⟨⟨rvs, hp, htr⟩, hm⟩ _ =>
      ⟨⟨rvs, hp, htr, fun {co w pa pb pd lf} {h1 h2 he} _ _ _ =>
        absurd ⟨co, w, h1, h2, he⟩ hcmp⟩, hm⟩

private theorem armCmpMemZextIdx_flags_spec_noWidth
    {h : Host} {k : Nat} {co : CmpOp} {w : Nat} {rb ri : Reg} {sc : AddrScale} {disp : Int64}
    {pb : PArg Reg Empty ArmCond (.bits w)} {pd : PDst Reg Empty ArmCond .bool} {lhsFirst : Bool}
    {c : List Directive} {clob : FlagMask} {va : BitVec w} {vb : BitVec 64} {vi : BitVec 32}
    {vb_arg : BitVec w} {s : MachineData} {post : MachineState → Prop}
    (hfl : armGpr.cmpMemFlagsOut? co pd = some lhsFirst)
    (hc : armGpr.cmpMemZextIdx co w rb ri sc disp pb pd = some (c, clob))
    (hrb : rb ∉ armScratch) (hri : ri ∉ armScratch)
    (hargs : ∀ r ∈ pb.gprs, r ∉ armScratch) (hd : ∀ r ∈ pd.gprs, r ∉ armScratch)
    (hvb : GprHolds (armMach.getGpr s rb) (.bits 64) vb)
    (hvi : GprHolds (armMach.getGpr s ri) (.bits 32) vi)
    (hload : loadVal (armMach.mem s) (.bits w)
      (vb + (vi.setWidth 64 <<< sc.shift) + disp.toBitVec) = some va)
    (hpb : armMach.PArgHolds s (.bits w) pb vb_arg) :
    armMach.FallsTo armGpr.condReads h k c (pd.gprs ++ armScratch) [] clob s
      (fun s' => armMach.PDstHolds s' .bool pd (co.evalBits va vb_arg) ∧
        FlagCmpOk armMach armGpr s' (if lhsFirst then va else vb_arg)
          (if lhsFirst then vb_arg else va) false ∧
        armMach.mem s' = armMach.mem s) post := by
  have hfl' : armCmpMemFlagsOut co w pb pd = some lhsFirst := by
    have hw : [8, 16, 32, 64].contains w = true := by
      dsimp only [armGpr, armCmpMemZextIdx, emitCleanPair] at hc
      rcases Option.map_eq_some_iff.mp hc with ⟨⟨ci, cl'⟩, hci, _⟩
      dsimp only [armCmpMemZextIdxIns] at hci
      rcases Option.map_eq_some_iff.mp hci with ⟨⟨ci', cl'', _, _⟩, hci, _⟩
      dsimp only [armCmpMemZextIdxAddrScrIns] at hci
      split at hci
      · cases hci
      · exact not_not_eq_true ‹_›
    have hsp : pb ≠ .gpr .SP := by
      intro h; subst h
      dsimp only [armGpr, armCmpMemZextIdx, emitCleanPair] at hc
      rcases Option.map_eq_some_iff.mp hc with ⟨⟨ci, cl'⟩, hci, _⟩
      dsimp only [armCmpMemZextIdxIns] at hci
      rcases Option.map_eq_some_iff.mp hci with ⟨⟨ci', cl'', _, _⟩, hci, _⟩
      dsimp only [armCmpMemZextIdxAddrScrIns] at hci
      split at hci; · cases hci
      rcases Option.bind_eq_some_iff.mp hci with ⟨sc', _, hci'⟩
      rcases Option.bind_eq_some_iff.mp hci' with ⟨⟨setup, addr, _, _⟩, _, hci''⟩
      rcases Option.bind_eq_some_iff.mp hci'' with ⟨⟨ci0, cl0⟩, htail, _⟩
      dsimp only [armCmpMemTailIns] at htail
      split at htail <;>
        (rcases Option.bind_eq_some_iff.mp htail with ⟨ldDir, _, htail'⟩;
         split at htail' <;> simp [armCmpMemSwapSeq] at htail')
    dsimp only [armGpr, armCmpMemFlagsOut?] at hfl
    dsimp only [armCmpMemFlagsOut]
    split at hfl; · cases hfl
    rename_i hsgn
    have hsgnT : armIsSignedCmp co = true := not_not_eq_true hsgn
    simp only [hw, ↓reduceIte, Bool.false_eq_true, hsgnT, Bool.not_true, Bool.and_false]
    cases pd with
    | vec v => exact v.elim
    | gpr r => cases r with
      | SP => cases hfl
      | reg _ =>
        cases pb with
        | vec v => exact v.elim
        | imm _ => exact hfl
        | gpr r' => cases r' with | SP => exact absurd rfl hsp | reg _ => exact hfl
    | flag cf =>
      by_cases hcf : (cf == armCmpCond co) = true
      · simp only [hcf, ↓reduceIte] at hfl
        cases pb with
        | vec v => exact v.elim
        | imm _ => simp [hcf, hfl]
        | gpr r' => cases r' with | SP => exact absurd rfl hsp | reg _ => simp [hcf, hfl]
      · simp [hcf] at hfl
  exact armCmpMemZextIdx_flags_spec hfl' hc hrb hri hargs hd hvb hvi hload hpb

private theorem armGprSpecExt : GprTargetExt armMach armGpr armScratch where
  cmpMemZextIdx_spec := @armCmpMemZextIdx_spec
  cmpMemZextIdx_flags_spec := @armCmpMemZextIdx_flags_spec_noWidth
  cmpMemZextIdx_zext _ := @armCmpMemZextIdx_zext
  widenZextCmp_aluMem_none _ _ _ _ _ _ _ _ := rfl
  op_sub_zext32 := @armOp_sub_zext32
  opScr_sub_zext32 := @armOpScr_sub_zext32
  opAddrScr_sub_zext32 := @armOpAddrScr_sub_zext32
  storeAddrScr_spec := @armStoreAddrScr_spec
  storeZextIdxAddrScr_spec := @armStoreZextIdxAddrScr_spec
  loadAddrScr_spec := @armLoadAddrScr_spec
  loadZextIdxAddrScr_spec := @armLoadZextIdxAddrScr_spec
  opAddrScr_spec := @armOpAddrScr_spec
  opAddrScr_aluZero_spec := @armOpAddrScr_aluZero_spec
  cmpMemAddrScr_spec := @armCmpMemAddrScr_spec
  cmpMemZextIdxAddrScr_spec := @armCmpMemZextIdxAddrScr_spec
  loadSextAddrScr_spec := @armLoadSextAddrScr_spec
  loadSextZextIdxAddrScr_spec := @armLoadSextZextIdxAddrScr_spec
  leaArithScr_spec := @armLeaArithScr_spec
  leaArithZextScr_spec := @armLeaArithZextScr_spec
  shiftAlu_scrReg_spec := fun {sr h k w code ra rb sh n rd c clob va vb s post}
      hsr hc hra hrb hrd ha hb => by
    have hev : (armAluShift sh).eval vb n = sh.eval vb n := by cases sh <;> rfl
    simpa only [hev] using
      @armShiftedAlu_scrReg_spec sr h k w code ra rb (armAluShift sh) n rd c clob
        hsr hc hra hrb hrd s va vb ha hb post
  mulAdd_spec := fun {fn h k w isSub rn rm ra rd c clob vn vm va s post}
      hf hc _ _ _ _ hrn hrm hra => by
    cases hf
    exact @armMulAdd_spec h k w isSub rn rm ra rd c clob vn vm va s post hc hrn hrm hra

/-- Firewall theorem exposing `armGprSpecExt` without exporting `*Lemmas*` proof terms. -/
public theorem arm_gprSpecExt : GprTargetExt armMach armGpr armScratch :=
  armGprSpecExt

/-! ## 1. Target Assembly (`armTarget`) behind Module-System Proof Firewall -/

/-- Firewall theorem exposing `armGprSpec` without exporting `*Lemmas*` proof terms. -/
public theorem arm_gprSpec : GprTarget armMach armGpr armScratch :=
  armGprSpec

/-- Firewall theorem exposing `armFrameSpec.spec` without exporting `FrameLemmas`. -/
public theorem arm_frameSpec : FrameSpec armMach armFrame armCondReads armFramePreds :=
  armFrameSpec.spec

/-- AAPCS64 Arm64 `FrameTarget` built from public `armFramePreds` and `arm_frameSpec`. -/
def armFrameTarget : FrameTarget armMach armFrame armCondReads where
  toFramePreds := armFramePreds
  spec := arm_frameSpec

/-- Verified AAPCS64 Arm64 scalar `Target` (`VecIsa.empty` / `VecTarget.empty`, `raBytes = 0`). -/
@[reducible] def armTarget : Target where
  toIsa := armIsa
  mach := armMach
  gprSpec := arm_gprSpec
  frameSpec := armFrameTarget
  vecSpec := VecTarget.empty armMach armCondReads armFrame.sp armScratch armFramePreds.spOk
  gprSpecExt := arm_gprSpecExt

theorem armTarget_toIsa :
    armTarget.toIsa =
      { Reg := Reg, VReg := Empty, Cond := ArmCond, Directive := Directive,
        gpr := armGpr, vec := VecIsa.empty Reg ArmCond Directive, frame := armFrame,
        supportsAddrDisp := armSupportsAddrDisp,
        supportsAddrIdx := armSupportsAddrIdx,
        supportsTestFuse := true,
        supportsAddrZextIdx := armSupportsAddrIdx,
        supportsCmpMem := armSupportsCmpMem,
        supportsCmpMemZextIdx := armSupportsCmpMem,
        postPair? := some (fun ds => pairDirs (armLayoutDirs ds)) } :=
  rfl

/-- Extract per-table `IsInfixAt` witnesses from a contiguous `tables.flatMap armFrame.emitTable`
program suffix/slice. -/
theorem emitTables_infix_of_flatMap {tables : List CallTable} {prog : List Directive}
    {k₀ : Nat} (hinf : (tables.flatMap armFrame.emitTable).IsInfixAt prog k₀) :
    ∀ tbl ∈ tables, ∃ k : Nat, (armFrame.emitTable tbl).IsInfixAt prog k := by
  induction tables generalizing k₀ with
  | nil => intro _ hm; nomatch hm
  | cons t₀ ts ih =>
    intro tbl hm
    rcases hinf with ⟨rest, hrest⟩
    simp only [List.flatMap_cons, List.append_assoc] at hrest
    rcases List.mem_cons.mp hm with rfl | hts
    · exact ⟨k₀, _, hrest⟩
    · refine ih (k₀ := k₀ + (armFrame.emitTable t₀).length) ?_ tbl hts
      refine ⟨rest, ?_⟩
      rw [← List.drop_drop, ← hrest, List.drop_left]

/-- Discharge `armTarget.TablesOk h tables` on any `Host` with unique labels where each emitted
4-byte trampoline table `armFrame.emitTable tbl` appears in `h.prog` with 4-byte branch slots. -/
theorem armEmitTable_tablesOk (h : Host) (hu : armTarget.LabelsUnique h)
    {tables : List CallTable}
    (htbl : ∀ tbl ∈ tables, ∃ k : Nat, (armFrame.emitTable tbl).IsInfixAt h.prog k ∧
      ∀ j < tbl.targets.length, (@Host.layout h).instrSize (k + 1 + j) = 4) :
    armTarget.TablesOk h tables := by
  letI := h
  have hu' : Host.LabelsUnique := fun i j l hi hj => hu i j l hi hj
  dsimp only [Target.TablesOk]
  intro tbl hmem i f hget s
  obtain ⟨k, hinf, hsz⟩ := htbl tbl hmem
  have hi : i < tbl.targets.length := (List.getElem?_eq_some_iff.mp hget).1
  have hfi : tbl.targets[i]'hi = f :=
    Option.some.inj ((List.getElem?_eq_getElem hi).symm.trans hget)
  have hlenE : (armFrame.emitTable tbl).length = tbl.targets.length + 1 := by
    simp [armEmitTable, emitClean]
  have h0 : Host.prog[k]? = some (.label tbl.name) := by
    simpa [armEmitTable] using List.isInfixAt_iff_getElem?.mp hinf 0 (by rw [hlenE]; omega)
  have hjProg : ∀ (j : Nat) (hj : j < tbl.targets.length),
      Host.prog[k + 1 + j]? = some (.instr (armJmpI (tbl.targets[j]'hj))) := fun j hj => by
    have h1 := List.isInfixAt_iff_getElem?.mp hinf (j + 1) (by rw [hlenE]; omega)
    rw [show k + (j + 1) = k + 1 + j by omega] at h1
    simpa [armEmitTable, emitClean] using h1
  have hwalk : ∀ j ≤ tbl.targets.length,
      Host.addrOf (k + 1 + j) = Host.addrOf k + Int64.ofNat (4 * j) := by
    intro j hjle
    induction j with
    | zero =>
      simpa [Kraken.Layout.size, h0] using Host.addrOf_succ h0
    | succ j' ih =>
      have hj' : j' < tbl.targets.length := Nat.lt_of_succ_le hjle
      have hstep := Host.addrOf_succ (hjProg j' hj')
      rw [Kraken.Layout.size, hjProg j' hj', hsz j' hj'] at hstep
      rw [show k + 1 + (j' + 1) = (k + 1 + j') + 1 by omega, hstep, ih (Nat.le_of_lt hj')]
      apply Int64.toBitVec_inj.mp
      simp only [Int64.toBitVec_add]
      change (Host.addrOf k).toBitVec + BitVec.ofNat 64 (4 * j') + BitVec.ofNat 64 4 =
        (Host.addrOf k).toBitVec + BitVec.ofNat 64 (4 * (j' + 1))
      rw [BitVec.add_assoc, ← BitVec.ofNat_add, show 4 * j' + 4 = 4 * (j' + 1) by omega]
  have hslot : Int64.ofBitVec ((hostLabel h tbl.name).toBitVec + BitVec.ofNat 64 (4 * i)) =
      Host.addrOf (k + 1 + i) := by
    have hlbl : hostLabel h tbl.name = Host.addrOf k :=
      Host.label!_eq_addrOf_of_unique hu' h0
    rw [hlbl, hwalk i (Nat.le_of_lt hi)]
    change Int64.ofBitVec ((Host.addrOf k).toBitVec + (Int64.ofNat (4 * i)).toBitVec) = _
    rw [← Int64.toBitVec_add, Int64.ofBitVec_toBitVec]
  rw [hslot]
  have hiProg : (armFrame.exitJmp f).IsInfixAt Host.prog (k + 1 + i) := by
    rw [← hfi]; exact List.isInfixAt_singleton.mpr (hjProg i hi)
  exact arm_frameSpec.exitJmp_spec hiProg fun s' hfr hm =>
    Eventually.done _ ⟨rfl, hfr, hm⟩

/-! ## 2. Parity Theorems (`armLegalTarget` ↔ `armTarget.toIsa`) & Kernel Checks -/

private theorem arm_w3264_imp (n : Nat) :
    [32, 64].contains n = true → [8, 16, 32, 64].contains n = true := by
  intro h
  simp only [List.contains_eq_mem, decide_eq_true_eq, List.mem_cons,
    List.not_mem_nil, or_false] at h ⊢
  rcases h with rfl | rfl <;> simp

private theorem arm_w163264_imp (n : Nat) :
    [16, 32, 64].contains n = true → [8, 16, 32, 64].contains n = true := by
  intro h
  simp only [List.contains_eq_mem, decide_eq_true_eq, List.mem_cons,
    List.not_mem_nil, or_false] at h ⊢
  rcases h with rfl | rfl | rfl <;> simp

/-- Parity theorem aligning `armLegalTarget` and `armTarget.toIsa` across scalar-only vector/float
rejection, `popcnt := false`, `[32, 64]`-restricted ops, `bswap`, and `[8, 16, 32, 64]` ops. -/
theorem armSupportsOp_parity (t : Ty) (f : Fmt) (n : Nat)
    (u1n : Tup (Arg (fun _ => Unit)) [.bits n])
    (u2n : Tup (Arg (fun _ => Unit)) [.bits n, .bits n])
    (uc3 : Tup (Arg (fun _ => Unit)) [.bits n, .bits n, .bool])
    (uf3 : Tup (Arg (fun _ => Unit)) [.bits n, .bits n, .bits n])
    (u164 : Tup (Arg (fun _ => Unit)) [i64])
    (u264 : Tup (Arg (fun _ => Unit)) [i64, i64])
    (u216 : Tup (Arg (fun _ => Unit)) [i16, i16])
    {sig rs : List Ty} (vcode : OpCode sig rs) (vargs : Tup (Arg (fun _ => Unit)) sig) :
    (armLegalTarget.keepsPacked t = false ∧
      armLegalTarget.supportsTy (.float f) = false ∧
      armTarget.toIsa.hasBank (.float f) = false ∧
      armTarget.toIsa.vec.supportsVecOp vcode vargs = false) ∧
    (armTarget.toIsa.supportsOp (.popcnt n) u1n = false) ∧
    (armTarget.toIsa.supportsOp (.clz n) u1n = ([32, 64].contains n) ∧
      armTarget.toIsa.supportsOp (.cls n) u1n = ([32, 64].contains n) ∧
      armTarget.toIsa.supportsOp (.rbit n) u1n = ([32, 64].contains n) ∧
      armTarget.toIsa.supportsOp (.ctz n) u1n = ([32, 64].contains n)) ∧
    (armTarget.toIsa.supportsOp (.fshl n) uf3 = ([32, 64].contains n) ∧
      armTarget.toIsa.supportsOp (.fshr n) uf3 = ([32, 64].contains n) ∧
      armTarget.toIsa.supportsOp (.addc n) uc3 = ([32, 64].contains n) ∧
      armTarget.toIsa.supportsOp (.subb n) uc3 = ([32, 64].contains n) ∧
      armTarget.toIsa.supportsOp (.umulw n) u2n = ([32, 64].contains n) ∧
      armTarget.toIsa.supportsOp (.smulw n) u2n = ([32, 64].contains n)) ∧
    (armTarget.toIsa.supportsOp (.bswap (.bits n)) u1n = ([16, 32, 64].contains n)) ∧
    (armTarget.toIsa.supportsOp (.add (.bits n)) u2n = ([8, 16, 32, 64].contains n) ∧
      armTarget.toIsa.supportsOp (.udiv0 n) u2n = ([8, 16, 32, 64].contains n) ∧
      armTarget.toIsa.supportsOp (.sdiv0 n) u2n = ([8, 16, 32, 64].contains n)) ∧
    (armLegalTarget.isLegalOp (.clz 64) false = true ∧
      armTarget.toIsa.supportsOp (.clz 64) u164 = true ∧
      armLegalTarget.isLegalOp (.udiv0 64) false = true ∧
      armTarget.toIsa.supportsOp (.udiv0 64) u264 = true ∧
      armLegalTarget.isLegalOp (.add i16) false = true ∧
      armTarget.toIsa.supportsOp (.add i16) u216 = true) := by
  have hkeep : armLegalTarget.keepsPacked t = false := by
    simp [LegalTarget.keepsPacked, armLegalTarget, LegalTarget.aarch64]
  have hfl : armLegalTarget.supportsTy (.float f) = false := by
    simp [LegalTarget.supportsTy, armLegalTarget, LegalTarget.aarch64]
  have hbankBits : armTarget.toIsa.hasBank (.bits n) = [8, 16, 32, 64].contains n := rfl
  have hbankBool : armTarget.toIsa.hasBank .bool = true := rfl
  refine ⟨⟨hkeep, hfl, rfl, rfl⟩, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · change ([.bits n].all armTarget.toIsa.hasBank &&
        [.bits n].all armTarget.toIsa.hasBank && (false || false)) = false
    simp only [Bool.or_self, Bool.and_false]
  · refine ⟨?_, ?_, ?_, ?_⟩ <;>
      · change ([.bits n].all armTarget.toIsa.hasBank &&
            [.bits n].all armTarget.toIsa.hasBank &&
            ([32, 64].contains n || false)) = [32, 64].contains n
        simp only [List.all_cons, List.all_nil, Bool.and_true, hbankBits, Bool.or_false]
        cases h : [32, 64].contains n
        · simp only [Bool.and_false]
        · simp only [arm_w3264_imp n h, Bool.and_self]
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · change ([.bits n, .bits n, .bits n].all armTarget.toIsa.hasBank &&
          [.bits n].all armTarget.toIsa.hasBank &&
          ([32, 64].contains n || false)) = [32, 64].contains n
      simp only [List.all_cons, List.all_nil, Bool.and_true, hbankBits, Bool.or_false]
      cases h : [32, 64].contains n <;>
        simp only [Bool.and_false, arm_w3264_imp n, h, Bool.and_self]
    · change ([.bits n, .bits n, .bits n].all armTarget.toIsa.hasBank &&
          [.bits n].all armTarget.toIsa.hasBank &&
          ([32, 64].contains n || false)) = [32, 64].contains n
      simp only [List.all_cons, List.all_nil, Bool.and_true, hbankBits, Bool.or_false]
      cases h : [32, 64].contains n <;>
        simp only [Bool.and_false, arm_w3264_imp n, h, Bool.and_self]
    · change ([.bits n, .bits n, .bool].all armTarget.toIsa.hasBank &&
          [.bits n, .bool].all armTarget.toIsa.hasBank &&
          ([32, 64].contains n || false)) = [32, 64].contains n
      simp only [List.all_cons, List.all_nil, Bool.and_true, hbankBits, hbankBool, Bool.or_false]
      cases h : [32, 64].contains n <;>
        simp only [Bool.and_false, arm_w3264_imp n, h, Bool.and_self]
    · change ([.bits n, .bits n, .bool].all armTarget.toIsa.hasBank &&
          [.bits n, .bool].all armTarget.toIsa.hasBank &&
          ([32, 64].contains n || false)) = [32, 64].contains n
      simp only [List.all_cons, List.all_nil, Bool.and_true, hbankBits, hbankBool, Bool.or_false]
      cases h : [32, 64].contains n <;>
        simp only [Bool.and_false, arm_w3264_imp n, h, Bool.and_self]
    · change ([.bits n, .bits n].all armTarget.toIsa.hasBank &&
          [.bits n, .bits n].all armTarget.toIsa.hasBank &&
          ([32, 64].contains n || false)) = [32, 64].contains n
      simp only [List.all_cons, List.all_nil, Bool.and_true, hbankBits, Bool.or_false]
      cases h : [32, 64].contains n <;>
        simp only [Bool.and_false, arm_w3264_imp n, h, Bool.and_self]
    · change ([.bits n, .bits n].all armTarget.toIsa.hasBank &&
          [.bits n, .bits n].all armTarget.toIsa.hasBank &&
          ([32, 64].contains n || false)) = [32, 64].contains n
      simp only [List.all_cons, List.all_nil, Bool.and_true, hbankBits, Bool.or_false]
      cases h : [32, 64].contains n <;>
        simp only [Bool.and_false, arm_w3264_imp n, h, Bool.and_self]
  · change ([.bits n].all armTarget.toIsa.hasBank &&
        [.bits n].all armTarget.toIsa.hasBank &&
        ([16, 32, 64].contains n || false)) = [16, 32, 64].contains n
    simp only [List.all_cons, List.all_nil, Bool.and_true, hbankBits, Bool.or_false]
    cases h : [16, 32, 64].contains n <;>
      simp only [Bool.and_false, arm_w163264_imp n, h, Bool.and_self]
  · refine ⟨?_, ?_, ?_⟩ <;>
      · change ([.bits n, .bits n].all armTarget.toIsa.hasBank &&
            [.bits n].all armTarget.toIsa.hasBank &&
            ([8, 16, 32, 64].contains n || false)) = [8, 16, 32, 64].contains n
        simp only [List.all_cons, List.all_nil, Bool.and_true, hbankBits, Bool.or_false]
        cases h : [8, 16, 32, 64].contains n
        · simp only [Bool.and_false]
        · simp only [Bool.and_self]
  · exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Kernel `rfl` check suite aligning `armLegalTarget` and `armTarget.toIsa` (`popcnt = false`,
`[32, 64]` bit-counts/funnel/carry/wide-mul, `[16, 32, 64]` `bswap`, `[8, 16, 32, 64]` scalar). -/
theorem armSupportsOp_checks :
    armLegalTarget.valid = true ∧
    armLegalTarget.oracle.isPackedPair v4i32 = false ∧
    armLegalTarget.supportsTy (.float .s) = false ∧
    armLegalTarget.supportsTy (.float .d) = false ∧
    armTarget.toIsa.vec.supportsVecOp (.add v4i32) (.var (), .var (), ()) = false ∧
    armGpr.supportsScalarOp (.popcnt 8) (.var (), ()) = false ∧
    armGpr.supportsScalarOp (.popcnt 16) (.var (), ()) = false ∧
    armGpr.supportsScalarOp (.popcnt 32) (.var (), ()) = false ∧
    armGpr.supportsScalarOp (.popcnt 64) (.var (), ()) = false ∧
    armGpr.supportsScalarOp (.clz 8) (.var (), ()) = false ∧
    armGpr.supportsScalarOp (.clz 16) (.var (), ()) = false ∧
    armGpr.supportsScalarOp (.clz 32) (.var (), ()) = true ∧
    armGpr.supportsScalarOp (.clz 64) (.var (), ()) = true ∧
    armGpr.supportsScalarOp (.cls 16) (.var (), ()) = false ∧
    armGpr.supportsScalarOp (.cls 32) (.var (), ()) = true ∧
    armGpr.supportsScalarOp (.rbit 16) (.var (), ()) = false ∧
    armGpr.supportsScalarOp (.rbit 64) (.var (), ()) = true ∧
    armGpr.supportsScalarOp (.ctz 8) (.var (), ()) = false ∧
    armGpr.supportsScalarOp (.ctz 32) (.var (), ()) = true ∧
    armGpr.supportsScalarOp (.fshl 16) (.var (), .var (), .var (), ()) = false ∧
    armGpr.supportsScalarOp (.fshl 32) (.var (), .var (), .var (), ()) = true ∧
    armGpr.supportsScalarOp (.fshr 16) (.var (), .var (), .var (), ()) = false ∧
    armGpr.supportsScalarOp (.fshr 64) (.var (), .var (), .var (), ()) = true ∧
    armGpr.supportsScalarOp (.addc 16) (.var (), .var (), .var (), ()) = false ∧
    armGpr.supportsScalarOp (.addc 64) (.var (), .var (), .var (), ()) = true ∧
    armGpr.supportsScalarOp (.subb 8) (.var (), .var (), .var (), ()) = false ∧
    armGpr.supportsScalarOp (.subb 32) (.var (), .var (), .var (), ()) = true ∧
    armGpr.supportsScalarOp (.umulw 16) (.var (), .var (), ()) = false ∧
    armGpr.supportsScalarOp (.umulw 64) (.var (), .var (), ()) = true ∧
    armGpr.supportsScalarOp (.smulw 16) (.var (), .var (), ()) = false ∧
    armGpr.supportsScalarOp (.smulw 64) (.var (), .var (), ()) = true ∧
    armGpr.supportsScalarOp (.bswap i8) (.var (), ()) = false ∧
    armGpr.supportsScalarOp (.bswap i16) (.var (), ()) = true ∧
    armGpr.supportsScalarOp (.add i8) (.var (), .var (), ()) = true ∧
    armGpr.supportsScalarOp (.udiv0 8) (.var (), .var (), ()) = true ∧
    armGpr.supportsScalarOp (.sdiv0 64) (.var (), .var (), ()) = true ∧
    armGpr.supportsScalarOp (.fadd (.float .s)) (.var (), .var (), ()) = false := by
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    rfl, rfl, rfl⟩

end LeanQbe.T.Arm64
