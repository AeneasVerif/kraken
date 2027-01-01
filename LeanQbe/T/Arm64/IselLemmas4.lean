module

public import LeanQbe.T.Arm64.IselLemmas4Base
import LeanQbe.T.Arm64.IselFlagHooksLemmas
import LeanQbe.T.Arm64.IselBitfieldLemmas
import LeanQbe.T.Arm64.IselExtOpsLemmas

/-!
# AArch64 Scalar Instruction Selection Proofs — Part 4

`armMulwOp_wp`, `armFunnelOp_wp`, top-level `armOp_spec`,
`armGprSpec : GprTarget armMach armGpr armScratch`, and `armOp_noLab`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Arm64

open LeanQbe.T Kraken.AArch64

open IselLemmas4Base

/-! ## 2b. `armTestJcc_spec` (`CBZ`/`CBNZ`/`TBZ`/`TBNZ`) -/

private theorem find?_some_prop {α : Type} (p : α → Bool) :
    ∀ {l : List α} {a : α}, l.find? p = some a → p a = true
  | [], _, h => by simp at h
  | x :: xs, a, h => by
    simp only [List.find?] at h
    split at h
    · cases h; assumption
    · exact find?_some_prop p h
private theorem bv_and_singleBit_eq_zero {n k : Nat} (hk : k < n) (v : BitVec n) :
    ((v &&& (1#n <<< k)) == 0#n) = !v.getLsbD k := by
  cases hbit : v.getLsbD k
  · have hzero : v &&& (1#n <<< k) = 0#n := by
      apply BitVec.eq_of_getLsbD_eq; intro i hi
      simp only [BitVec.getLsbD_and, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_zero]
      by_cases hik : i = k
      · subst hik; simp [hbit]
      · rcases Nat.lt_or_gt_of_ne hik with h | h
        · simp [Nat.not_le.mpr h]
        · simp [BitVec.getLsbD_one, Nat.sub_ne_zero_of_lt h]
    simp [hzero]
  · have hne : v &&& (1#n <<< k) ≠ 0#n := by
      intro heq
      have hg := congrArg (fun z => z.getLsbD k) heq
      simp only [BitVec.getLsbD_and, BitVec.getLsbD_shiftLeft, hk, decide_true,
        Nat.lt_irrefl, Bool.true_and, Nat.sub_self, BitVec.getLsbD_one,
        Nat.lt_of_le_of_lt (Nat.zero_le k) hk, Bool.and_true, hbit, BitVec.getLsbD_zero] at hg
      cases hg
    simp [hne]
private theorem bv64_and_low32_eq_zero (v : BitVec 64) :
    (v &&& BitVec.ofNat 64 0xFFFFFFFF == 0#64) = (v.setWidth 32 == 0#32) := by
  rw [Bool.eq_iff_iff, beq_iff_eq, beq_iff_eq]
  have hmaskBit : ∀ i < 64, (BitVec.ofNat 64 0xFFFFFFFF).getLsbD i = decide (i < 32) := by
    intro i hi; rw [BitVec.getLsbD]
    simp only [BitVec.toNat_ofNat, show (0xFFFFFFFF : Nat) % 2 ^ 64 = 2 ^ 32 - 1 by decide,
      Nat.testBit_two_pow_sub_one]
  constructor
  · intro h0; apply BitVec.eq_of_getLsbD_eq; intro i hi
    have hb := congrArg (fun z => z.getLsbD i) h0
    simp only [BitVec.getLsbD_and, hmaskBit i (Nat.lt_trans hi (by decide)), hi, decide_true,
      Bool.and_true, BitVec.getLsbD_zero] at hb
    simp [hi, hb]
  · intro h0; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.getLsbD_and, hmaskBit i hi, BitVec.getLsbD_zero]
    by_cases h32 : i < 32
    · have hb := congrArg (fun z => z.getLsbD i) h0
      simp only [BitVec.getLsbD_setWidth, h32, decide_true, Bool.true_and,
        BitVec.getLsbD_zero] at hb
      simp [h32, hb]
    · simp [h32]
private theorem evalBits_eq_ne_zero {n : Nat} (neg : Bool) (v : BitVec n) :
    (if neg then CmpOp.ne else CmpOp.eq).evalBits v 0#n =
      (if neg then v != 0#n else v == 0#n) := by
  cases neg <;> (dsimp only [CmpOp.evalBits]; rw [Bool.eq_iff_iff]; simp)
public theorem armTestJcc_spec {h : Host} {k j : Nat} {neg : Bool} {n : Nat} {r : Reg}
    {mask : BitVec n} {l : Sym} {c : List Directive} {clob : FlagMask} {v : BitVec n}
    {s : MachineData} {post : MachineState → Prop}
    (hins : armGpr.testJcc neg n r mask l = some (c, clob))
    (hc : c.IsInfixAt (armMach.prog h) k) (hl : armMach.labelAddr h l = armMach.addrOf h j)
    (_ : r ∉ armScratch) (hv : GprHolds (armMach.getGpr s r) (.bits n) v)
    (hk : ∀ s', armMach.Frame armCondReads s s' armScratch [] clob → s'.dmem = s.dmem →
      ((if neg then CmpOp.ne else CmpOp.eq).evalBits (v &&& mask) 0#n = true →
        armMach.Run h j s' post) ∧
      ((if neg then CmpOp.ne else CmpOp.eq).evalBits (v &&& mask) 0#n = false →
        armMach.Run h (k + c.length) s' post)) :
    armMach.Run h k s post := by
  letI := h
  obtain ⟨⟨insns, cl'⟩, hcins, rfl, rfl⟩ := Option.map_eq_some_iff.mp hins
  dsimp only [armTestJccIns] at hcins
  by_cases hnBad : (![8, 16, 32, 64].contains n) = true
  · rw [ite_eq_left hnBad] at hcins; exact (none_ne_some hcins).elim
  · rw [ite_eq_right hnBad] at hcins
    have hn_mem' : n = 8 ∨ n = 16 ∨ n = 32 ∨ n = 64 := by
      simpa only [Bool.not_eq_true, Bool.not_eq_false', List.contains_eq_mem, decide_eq_true_eq,
        List.mem_cons, List.not_mem_nil, or_false] using hnBad
    have hle64 : n ≤ 64 := by rcases hn_mem' with rfl | rfl | rfl | rfl <;> decide
    have hnw : n ≤ (armWidthOf n).bits := by rcases hn_mem' with rfl | rfl | rfl | rfl <;> decide
    cases r with
    | SP => exact (none_ne_some hcins).elim
    | reg x =>
      have hvx : (s.regs.getXReg x).toBitVec.setWidth n = v := by
        simpa [GprHolds, armMach, get_reg, hle64] using hv
      cases hsb : armSingleBit? n mask with
      | none =>
        rw [hsb] at hcins; dsimp only at hcins
        by_cases hlow32 : (n == 64 && mask == BitVec.ofNat n 0xFFFFFFFF) = true
        · rw [ite_eq_left hlow32] at hcins
          rcases Prod.mk.inj (Option.some.inj hcins) with ⟨rfl, rfl⟩
          have ⟨hn64, hmk⟩ := Bool.and_eq_true _ _ |>.mp hlow32
          obtain rfl : n = 64 := beq_iff_eq.mp hn64; obtain rfl := beq_iff_eq.mp hmk
          simp only [emitClean_cons, emitClean_nil, List.length_singleton] at hc hk
          have hrun :=
            hk s (Machine.Frame.refl (M := armMach) armCondReads s armScratch [] maskNone) rfl
          have hev : (if neg then CmpOp.ne else CmpOp.eq).evalBits
              (v &&& BitVec.ofNat 64 0xFFFFFFFF) 0#64 =
              (if neg then (s.regs.getXReg x).toBitVec.setWidth 32 != 0#32
               else (s.regs.getXReg x).toBitVec.setWidth 32 == 0#32) := by
            rw [evalBits_eq_ne_zero, ← hvx, BitVec.setWidth_eq]
            cases neg <;> simp [bne, bv64_and_low32_eq_zero]
          exact eval_cbz_cbnz .W32 neg x l hc hl
            ⟨fun ht => hrun.1 (hev.trans ht), fun hf => hrun.2 (hev.trans hf)⟩
        · rw [ite_eq_right hlow32] at hcins
          by_cases hfull : ((n == 32 || n == 64) && mask == ~~~0#n) = true
          · rw [ite_eq_left hfull] at hcins
            rcases Prod.mk.inj (Option.some.inj hcins) with ⟨rfl, rfl⟩
            have ⟨hn3264, hmk⟩ := Bool.and_eq_true _ _ |>.mp hfull
            obtain rfl := beq_iff_eq.mp hmk
            have hn3264' : n = 32 ∨ n = 64 := by
              simpa only [Bool.or_eq_true, beq_iff_eq] using hn3264
            simp only [emitClean_cons, emitClean_nil, List.length_singleton] at hc hk
            have hrun :=
              hk s (Machine.Frame.refl (M := armMach) armCondReads s armScratch [] maskNone) rfl
            have handAll : v &&& ~~~0#n = v := by
              apply BitVec.eq_of_getLsbD_eq; intro i hi; simp [hi]
            have goFull : ∀ (rw : RegWidth) (hEq : n = rw.bits),
                [ins (if neg then .CBNZ (zr x rw) l else .CBZ (zr x rw) l)].IsInfixAt Host.prog k →
                armMach.Run h k s post := by
              rintro rw rfl hinf
              have hev : (if neg then CmpOp.ne else CmpOp.eq).evalBits (v &&& ~~~0#rw.bits)
                  0#rw.bits = (if neg then (s.regs.getXReg x).toBitVec.setWidth rw.bits != 0#rw.bits
                    else (s.regs.getXReg x).toBitVec.setWidth rw.bits == 0#rw.bits) := by
                rw [handAll, hvx, evalBits_eq_ne_zero]
              exact eval_cbz_cbnz rw neg x l hinf hl
                ⟨fun ht => hrun.1 (hev.trans ht), fun hf => hrun.2 (hev.trans hf)⟩
            rcases hn3264' with rfl | rfl
            · exact goFull .W32 rfl hc
            · exact goFull .W64 rfl hc
          · rw [ite_eq_right hfull] at hcins; exact (none_ne_some hcins).elim
      | some bit =>
        rw [hsb] at hcins
        rcases Prod.mk.inj (Option.some.inj hcins) with ⟨rfl, rfl⟩
        simp only [emitClean_cons, emitClean_nil, List.length_singleton] at hc hk
        have hfind : (List.range n).find? (fun k => mask == (1#n <<< k)) = some bit := hsb
        have hlt : bit < n := List.mem_range.mp (List.mem_of_find?_eq_some hfind)
        have hmask : mask = 1#n <<< bit :=
          beq_iff_eq.mp (find?_some_prop (fun k => mask == (1#n <<< k)) hfind)
        have hbw : bit < (armWidthOf n).bits := Nat.lt_of_lt_of_le hlt hnw
        have hbit : ((s.regs.getXReg x).toBitVec.setWidth (armWidthOf n).bits).getLsbD bit =
            v.getLsbD bit := by
          rw [← hvx, BitVec.getLsbD_setWidth, BitVec.getLsbD_setWidth]; simp [hlt, hbw]
        have hrun :=
          hk s (Machine.Frame.refl (M := armMach) armCondReads s armScratch [] maskNone) rfl
        have hev : (if neg then CmpOp.ne else CmpOp.eq).evalBits (v &&& mask) 0#n =
            (if neg then v.getLsbD bit else !v.getLsbD bit) := by
          rw [hmask, evalBits_eq_ne_zero, bne, bv_and_singleBit_eq_zero hlt v]
          cases neg <;> simp
        refine eval_tbz_tbnz (armWidthOf n) neg x bit l hbw hc hl
          ⟨fun ht => hrun.1 (hev.trans (hbit ▸ ht)), fun hf => hrun.2 (hev.trans (hbit ▸ hf))⟩
public theorem armOp_zext {h : Host} {k : Nat} {sig : List Ty} {t0 : Ty}
    {code : OpCode sig [t0]} {pas : Tup (PArg Reg Empty ArmCond) sig} {rd : Reg}
    {vh : VariantHint} {c : List Directive} {clob : FlagMask} {vs : Tup Val sig}
    {P : Tup Val [t0] → Prop} {s : MachineData} {post : MachineState → Prop}
    (hz : armGpr.zeroExtOp code pas (.gpr rd, ()) = true)
    (hc : armGpr.op code pas (.gpr rd, ()) vh = some (c, clob))
    (hargs : ∀ r ∈ tupArgGprs pas, r ∉ armScratch) (hrd : rd ∉ armScratch)
    (hrel : TRel (armMach.PArgHolds s) pas vs) (hwp : code.wp vs P) :
    armMach.FallsTo armGpr.condReads h k c (rd :: armScratch) [] clob s
      (fun s' => (∃ rv : Val t0, P (rv, ()) ∧ AbiGprHolds (armMach.getGpr s' rd) t0 rv) ∧
        armMach.mem s' = armMach.mem s) post := by
  by_cases ht : t0 = .bits 32
  · subst ht; cases rd with
    | SP => cases hz
    | reg d =>
      exact (armOp_zero32 (by rfl) hc rfl hargs hrd hrel hwp).conseq
        fun _ hx _ => ⟨⟨hx.1.choose, hx.1.choose_spec.1, ⟨by decide, hx.1.choose_spec.2⟩⟩, hx.2⟩
  · exact armOp_zext_non32_fallsTo ht hz hc hargs hrd hrel hwp
private theorem opCode_cmp_inj {co co' : CmpOp} {w : Nat}
    (h : OpCode.cmp co (.bits w) .bool rfl = OpCode.cmp co' (.bits w) .bool rfl) : co = co' := by
  cases h; rfl
private theorem armOpScr_spec {fn} {h : Host} {k : Nat} {scr : List (Reg × BitVec 64)}
    {sig rs : List Ty} {code : OpCode sig rs} {pas : Tup (PArg Reg Empty ArmCond) sig}
    {dsts : Tup (PDst Reg Empty ArmCond) rs} {vh : VariantHint} {c : List Directive}
    {clob : FlagMask} {scrOut : List (Reg × BitVec 64)} {vs : Tup Val sig} {P : Tup Val rs → Prop}
    {s : MachineData} {post : MachineState → Prop}
    (hf : armGpr.opScr? = some fn) (hc : fn scr code pas dsts vh = some (c, clob, scrOut))
    (hargs : ∀ r ∈ tupArgGprs pas, r ∉ armScratch) (hdsts : ∀ r ∈ tupDstGprs dsts, r ∉ armScratch)
    (hscr : ScrOk armMach armScratch scr s) (hrel : TRel (armMach.PArgHolds s) pas vs)
    (hwp : code.wp vs P) :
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
        armMach.mem s' = armMach.mem s ∧ ScrOk armMach armScratch scrOut s') post := by
  cases hf
  refine armOpScr_spec_aux (fun {c' cl'} hop => ?_)
    (fun {t0 ht rd c' cl'} hdr hz hop => by
      subst ht; cases hdr; exact armOp_zext hz hop hargs (hdsts rd List.mem_cons_self) hrel hwp)
    hc hargs hdsts hscr hrel hwp
  by_cases hcmp : ∃ co w, ∃ h1 : sig = [.bits w, .bits w], ∃ h2 : rs = [.bool],
      code = h1 ▸ h2 ▸ (.cmp co (.bits w) .bool rfl)
  · rcases hcmp with ⟨co, w, h1, h2, he⟩; subst h1 h2 he
    rcases pas with ⟨pa, pb, ⟨⟩⟩; rcases dsts with ⟨pd, ⟨⟩⟩; rcases vs with ⟨va, vb, ⟨⟩⟩
    have ⟨hpa, hpb⟩ := trel2_inv hrel; have ⟨hga0, hgb0⟩ := arg2_gprs hargs
    have hga : ∀ r ∈ pa.gprs ++ pb.gprs, r ∉ armScratch :=
      fun r hr => (List.mem_append.mp hr).elim (hga0 r) (hgb0 r)
    have hgd : ∀ r ∈ pd.gprs, r ∉ armScratch := fun r hr => hdsts r (List.mem_append_left _ hr)
    cases hlf : armGpr.cmpFlagsOut? co w pa pb pd with
    | none =>
      exact (armOp_spec hop hargs hdsts hrel hwp).conseq fun _ hx _ =>
        ⟨⟨hx.1.choose, hx.1.choose_spec.1, hx.1.choose_spec.2,
          fun {co' w' pa' pb' pd' lf'} {h1' _ he'} hpa' hpb' hl' => by
            obtain rfl : w = w' := Ty.bits.inj (List.cons.inj h1').1
            obtain rfl : co = co' := opCode_cmp_inj he'
            cases hpa'; cases hpb'; rw [hlf] at hl'; exact (none_ne_some hl').elim⟩, hx.2⟩
    | some lf =>
      rw [tupDstGprs_cons, tupDstGprs_nil, List.append_nil]
      exact (@armCmpFlagsOut_spec h k co w pa pb pd lf vh c' cl' va vb s post hlf hop
        hga hgd hpa hpb).conseq fun _ hx _ =>
          ⟨⟨(co.evalBits va vb, ()), hwp, .cons hx.1 .nil,
            fun {co' w' pa' pb' pd' lf'} {h1' _ he'} hpa' hpb' hl' => by
              obtain rfl : w = w' := Ty.bits.inj (List.cons.inj h1').1
              obtain rfl : co = co' := opCode_cmp_inj he'
              cases hpa'; cases hpb'; rw [hlf] at hl'; cases Option.some.inj hl'; exact hx.2.1⟩,
            hx.2.2⟩
  · exact (armOp_spec hop hargs hdsts hrel hwp).conseq fun _ hx _ =>
      ⟨⟨hx.1.choose, hx.1.choose_spec.1, hx.1.choose_spec.2,
        fun {co w pa pb pd lf} {h1 h2 he} _ _ _ => absurd ⟨co, w, h1, h2, he⟩ hcmp⟩, hx.2⟩
private theorem armCmpMemTailIns_sp_none {co : CmpOp} {w : Nat} {pd : PDst Reg Empty ArmCond .bool}
    {setup : List Instr} {addr : AddrExpr} {ci : List Instr} {cl : FlagMask}
    (ht : armCmpMemTailIns co w setup addr (.gpr .SP) pd = some (ci, cl)) : False := by
  dsimp only [armCmpMemTailIns] at ht
  have hbad : ∀ {ld : Option Instr},
      (ld.bind fun ldDir =>
        if armCmpMemSwapped co pd = true then
          (armCmpMemSwapSeq (armIsSignedCmp co) w (.gpr .SP)).bind fun sq =>
            armCmpSeqFinish (setup ++ [ldDir] ++ sq) (armCmpCond co.swap) pd
        else
          (none : Option (List Instr)).bind fun cmpSeq =>
            armCmpSeqFinish (setup ++ [ldDir] ++ cmpSeq) (armCmpCond co) pd) =
      some (ci, cl) → False := fun h => by
    rcases Option.bind_eq_some_iff.mp h with ⟨_, _, h'⟩
    by_cases hsw : armCmpMemSwapped co pd = true
    · rw [ite_eq_left hsw] at h'; rcases Option.bind_eq_some_iff.mp h' with ⟨_, hsq, _⟩
      exact none_ne_some hsq
    · rw [ite_eq_right hsw] at h'; exact none_ne_some h'
  by_cases hnar : ((w == 8 || w == 16) && armIsSignedCmp co) = true
  · rw [ite_eq_left hnar] at ht; exact hbad ht
  · rw [ite_eq_right hnar] at ht; exact hbad ht
private theorem armCmpMem_flags_spec_noWidth {h : Host} {k : Nat} {co : CmpOp} {w : Nat}
    {a : AddrArg Reg} {pb : PArg Reg Empty ArmCond (.bits w)}
    {pd : PDst Reg Empty ArmCond .bool} {lhsFirst : Bool} {c : List Directive}
    {clob : FlagMask} {va vb : BitVec w} {s : MachineData} {post : MachineState → Prop}
    (hfl : armGpr.cmpMemFlagsOut? co pd = some lhsFirst)
    (hc : armGpr.cmpMem co w a pb pd = some (c, clob))
    (hargs : ∀ r ∈ a.regs ++ pb.gprs, r ∉ armScratch) (hd : ∀ r ∈ pd.gprs, r ∉ armScratch)
    (hload : loadVal (armMach.mem s) (.bits w) (a.eval (armMach.getGpr s)) = some va)
    (hpb : armMach.PArgHolds s (.bits w) pb vb) :
    armMach.FallsTo armGpr.condReads h k c (pd.gprs ++ armScratch) [] clob s
      (fun s' => armMach.PDstHolds s' .bool pd (co.evalBits va vb) ∧
        FlagCmpOk armMach armGpr s' (if lhsFirst then va else vb)
          (if lhsFirst then vb else va) false ∧
        armMach.mem s' = armMach.mem s) post := by
  have hfl' : armCmpMemFlagsOut co w pb pd = some lhsFirst := by
    rcases Option.map_eq_some_iff.mp hc with ⟨⟨ci, cl'⟩, hci, _⟩
    dsimp only [armCmpMemIns] at hci
    rcases Option.map_eq_some_iff.mp hci with ⟨⟨ci', cl'', _, _⟩, hci, _⟩
    dsimp only [armCmpMemAddrScrIns] at hci
    have hw : [8, 16, 32, 64].contains w = true := by
      by_cases hbad : (![8, 16, 32, 64].contains w) = true
      · rw [ite_eq_left hbad] at hci; exact (none_ne_some hci).elim
      · exact not_not_eq_true hbad
    rw [ite_eq_right (by rw [hw]; decide)] at hci
    have hsp : pb ≠ .gpr .SP := fun h => by
      subst h
      rcases Option.bind_eq_some_iff.mp hci with ⟨sc', _, hci'⟩
      by_cases hnv : (!armAddrValid sc' a) = true
      · rw [ite_eq_left hnv] at hci'; exact none_ne_some hci'
      · rw [ite_eq_right hnv] at hci'
        rcases Option.bind_eq_some_iff.mp hci' with ⟨⟨_, _⟩, htail, _⟩
        exact armCmpMemTailIns_sp_none htail
    change armCmpMemFlagsOut? co pd = some lhsFirst at hfl
    dsimp only [armCmpMemFlagsOut?] at hfl
    dsimp only [armCmpMemFlagsOut]
    have hsgnT : armIsSignedCmp co = true := by
      cases hs : armIsSignedCmp co
      · rw [hs] at hfl; exact (none_ne_some hfl).elim
      · rfl
    rw [ite_eq_right (by rw [hsgnT]; decide)] at hfl
    rw [ite_eq_right (by rw [hw]; decide), ite_eq_right (by rw [hsgnT]; simp)]
    cases pd with
    | vec v => exact v.elim
    | gpr r => cases r with
      | SP => exact (none_ne_some hfl).elim
      | reg _ =>
        cases pb with
        | vec v => exact v.elim
        | imm _ => exact hfl
        | gpr r' => cases r' with | SP => exact absurd rfl hsp | reg _ => exact hfl
    | flag cf =>
      dsimp only at hfl ⊢
      by_cases hcf : (cf == armCmpCond co) = true
      · rw [ite_eq_left hcf] at hfl
        cases pb with
        | vec v => exact v.elim
        | imm _ => dsimp only; rw [Bool.true_and, ite_eq_left hcf]; exact hfl
        | gpr r' => cases r' with
          | SP => exact absurd rfl hsp
          | reg _ => dsimp only; rw [Bool.true_and, ite_eq_left hcf]; exact hfl
      · rw [ite_eq_right hcf] at hfl; exact (none_ne_some hfl).elim
  exact armCmpMem_flags_spec hfl' hc hargs hd hload hpb
private theorem armMulAdd_wp [Host] (rw : RegWidth) (isSub : Bool) (n m a d : XReg)
    (vn vm va : BitVec rw.bits) {s : MachineData}
    (hgn : (s.regs.getXReg n).toBitVec.setWidth rw.bits = vn)
    (hgm : (s.regs.getXReg m).toBitVec.setWidth rw.bits = vm)
    (hga : (s.regs.getXReg a).toBitVec.setWidth rw.bits = va) :
    _root_.Program.wp (emitClean [if isSub then
        armIselInsI (.MSUB (zr d rw) (zr n rw) (zr m rw) (zr a rw))
      else armIselInsI (.MADD (zr d rw) (zr n rw) (zr m rw) (zr a rw))])
      (fun s' =>
        (let res : BitVec rw.bits := if isSub then va - vn * vm else va + vn * vm
         GprHolds (armMach.getGpr s' (.reg d)) (.bits rw.bits) res ∧
         (rw.bits = 32 → armGpr.zeroUpper32MulAdd = true →
           armMach.getGpr s' (.reg d) = res.setWidth 64) ∧
         armMach.mem s' = armMach.mem s) ∧
        armMach.Frame armCondReads s s' (.reg d :: armScratch) [] maskNone)
      (fun _ _ => False) s := by
  have hw64 : rw.bits ≤ 64 := by cases rw <;> decide
  have finish : ∀ (res : BitVec rw.bits) s', s' = wr s d (res.setWidth 64) →
      (GprHolds (get s' (.reg d)) (.bits rw.bits) res ∧
        (rw.bits = 32 → True → get s' (.reg d) = res.setWidth 64) ∧ s'.dmem = s.dmem) ∧
      armMach.Frame armCondReads s s' (.reg d :: armScratch) [] maskNone := by
    rintro res _ rfl
    refine ⟨⟨⟨hw64, by cases rw <;> simp [get_wr_same, RegWidth.bits, MemWidth.bits]⟩,
      fun h32 _ => by cases rw <;> (try cases h32); simp [get_wr_same], rfl⟩,
      frame_wr d _ List.mem_cons_self maskNone⟩
  cases isSub
  · simp only [Bool.false_eq_true, ↓reduceIte, emitClean_cons, emitClean_nil]
    exact armWp_mono (armDirFallsTo_wp (Q := fun s' => s' = wr s d ((va + vn * vm).setWidth 64))
      fun {_} p next jmp Q hk => by
        cases rw <;> (
          simp only [t_step_simp, RegWidth.bits, MemWidth.bits, BitVec.setWidth_eq] at hgn hgm hga ⊢
          rw [hgn, hgm, hga, BitVec.add_comm]; exact hk _ rfl)) (finish (va + vn * vm))
  · simp only [↓reduceIte, emitClean_cons, emitClean_nil]
    exact armWp_mono (armDirFallsTo_wp (Q := fun s' => s' = wr s d ((va - vn * vm).setWidth 64))
      fun {_} p next jmp Q hk => by
        cases rw <;> (
          simp only [t_step_simp, RegWidth.bits, MemWidth.bits, BitVec.setWidth_eq] at hgn hgm hga ⊢
          rw [hgn, hgm, hga]; exact hk _ rfl)) (finish (va - vn * vm))

/-- Verified `armMulAdd` (`MADD`/`MSUB` at `32`/`64` bits) specification. -/
public theorem armMulAdd_spec {h : Host} {k w : Nat} {isSub : Bool} {rn rm ra rd : Reg}
    {c : List Directive} {clob : FlagMask} {vn vm va : BitVec w} {s : MachineData}
    {post : MachineState → Prop}
    (hc : armMulAdd w isSub rn rm ra rd = some (c, clob))
    (hrn : GprHolds (armMach.getGpr s rn) (.bits w) vn)
    (hrm : GprHolds (armMach.getGpr s rm) (.bits w) vm)
    (hra : GprHolds (armMach.getGpr s ra) (.bits w) va) :
    armMach.FallsTo armCondReads h k c (rd :: armScratch) [] clob s
      (fun s' =>
        let res : BitVec w := if isSub then va - vn * vm else va + vn * vm
        GprHolds (armMach.getGpr s' rd) (.bits w) res ∧
        (w = 32 → armGpr.zeroUpper32MulAdd = true → armMach.getGpr s' rd = res.setWidth 64) ∧
        armMach.mem s' = armMach.mem s) post := by
  obtain ⟨ci, hci, rfl⟩ := emitCleanPair_eq_some.mp hc
  dsimp only [armMulAddIns] at hci
  by_cases hwBad : (!(w == 32 || w == 64)) = true
  · rw [ite_eq_left hwBad] at hci; exact (none_ne_some hci).elim
  · rw [ite_eq_right hwBad] at hci
    have hw : w = 32 ∨ w = 64 := by
      simpa only [Bool.not_eq_true, Bool.not_eq_false', Bool.or_eq_true, beq_iff_eq] using hwBad
    cases rn with | SP => exact (none_ne_some hci).elim | reg n =>
    cases rm with | SP => exact (none_ne_some hci).elim | reg m =>
    cases ra with | SP => exact (none_ne_some hci).elim | reg a =>
    cases rd with | SP => exact (none_ne_some hci).elim | reg d =>
    rcases Prod.mk.inj (Option.some.inj hci) with ⟨rfl, rfl⟩
    letI := h
    rcases hw with rfl | rfl
    · exact armFallsTo_of_wp (armMulAdd_wp .W32 isSub n m a d vn vm va hrn.2 hrm.2 hra.2)
    · exact armFallsTo_of_wp (armMulAdd_wp .W64 isSub n m a d vn vm va hrn.2 hrm.2 hra.2)
private theorem armOfBitfieldOp_eval (op : BitfieldOp) {w : Nat} (x : BitVec w) (lsb width : Nat) :
    (armOfBitfieldOp op).eval x lsb width = op.eval x lsb width := by
  cases op <;> try rfl
  all_goals
    dsimp only [armOfBitfieldOp, ArmBitfieldOp.eval, BitfieldOp.eval]
    rw [← take_zeroExtend_eq_and_armLowMask, bitvec_take_eq_setWidth, BitVec.zeroExtend_eq_setWidth]
private theorem armAluShift_eval (sh : AluShift) {w : Nat} (v : BitVec w) (k : Nat) :
    (armAluShift sh).eval v k = sh.eval v k := by cases sh <;> rfl
private theorem armShiftInvAluHook_eq_some {w} {code : OpCode [.bits w, .bits w] [.bits w]}
    {ra rb sh n rd c clob} (hc : armShiftInvAluHook w code ra rb sh n rd = some (c, clob)) :
    armShiftedInvBitwise? w code ra rb (armAluShift sh) n rd = some (c, clob) := by
  dsimp only [armShiftInvAluHook] at hc
  cases hop : armInvBitwiseOfOpCode? code with
  | none => rw [hop] at hc; exact (none_ne_some hc).elim
  | some op =>
    rw [hop] at hc
    cases op with | bic | eon => exact (none_ne_some hc).elim | orn => exact hc
private theorem armShiftInvAluHook_spec {fn h k w} {code : OpCode [.bits w, .bits w] [.bits w]}
    {ra rb sh n rd c clob va vb s post} (hf : armGpr.shiftInvAlu? = some fn)
    (hc : fn w code ra rb sh n rd = some (c, clob))
    (_hra : ra ∉ armScratch) (_hrb : rb ∉ armScratch) (_hrd : rd ∉ armScratch)
    (hga : GprHolds (armMach.getGpr s ra) (.bits w) va)
    (hgb : GprHolds (armMach.getGpr s rb) (.bits w) vb) :
    armMach.FallsTo armCondReads h k c (rd :: armScratch) [] clob s
      (fun s' => code.wp (va, ~~~(sh.eval vb n), ()) (fun (res, ()) =>
        GprHolds (armMach.getGpr s' rd) (.bits w) res ∧
        (w = 32 → armGpr.zeroUpper32ShiftInvAlu = true →
          armMach.getGpr s' rd = res.setWidth 64)) ∧ armMach.mem s' = armMach.mem s) post := by
  cases hf; have hc' := armShiftInvAluHook_eq_some hc; rw [← armAluShift_eval sh vb n]
  by_cases hw32 : w = 32
  · subst hw32
    exact fun hinf hpost =>
      armShiftedInvBitwise_zero32 h code ra rb (armAluShift sh) n rd c clob hc' s va vb hga hgb
        post hinf fun s' hx hfr => hpost s' ⟨OpCode.wp_mono code _ (fun _ hres =>
          ⟨AbiGprHolds.toGprHolds ⟨by decide, hres⟩, fun _ _ => hres⟩) hx.1, hx.2.1⟩ hfr
  · exact fun hinf hpost =>
      armShiftedInvBitwise_spec h code ra rb (armAluShift sh) n rd c clob hc' s va vb hga hgb
        post hinf fun s' hx hfr => hpost s' ⟨OpCode.wp_mono code _ (fun _ hres =>
          ⟨hres, fun hw => absurd hw hw32⟩) hx.1, hx.2.1⟩ hfr
private theorem armShiftTestHook_spec {fn h k neg w ra rb sh n lhsShift pd c clob va vb s post}
    (hf : armGpr.shiftTest? = some fn) (hc : fn neg w ra rb sh n lhsShift pd = some (c, clob))
    (_hra : ra ∉ armScratch) (_hrb : rb ∉ armScratch) (_hpd : ∀ r ∈ pd.gprs, r ∉ armScratch)
    (hga : GprHolds (armMach.getGpr s ra) (.bits w) va)
    (hgb : GprHolds (armMach.getGpr s rb) (.bits w) vb) :
    let lhs := if lhsShift then sh.eval va n else va
    let rhs := if lhsShift then vb else sh.eval vb n
    let res := (if neg then CmpOp.ne else CmpOp.eq).evalBits (lhs &&& rhs) 0#w
    armMach.FallsTo armCondReads h k c (pd.gprs ++ armScratch) [] clob s
      (fun s' => armMach.PDstHolds s' .bool pd res ∧
        (armGpr.zeroExtBoolCmp = true →
          ∀ rd, pd = .gpr rd → AbiGprHolds (armMach.getGpr s' rd) .bool res) ∧
        FlagCmpOk armMach armGpr s' (lhs &&& rhs) 0#w true ∧
        armMach.mem s' = armMach.mem s) post := by
  cases hf; dsimp only; rw [← armAluShift_eval sh va n, ← armAluShift_eval sh vb n]
  exact fun hinf hpost =>
    armShiftedTest_spec h ra rb (armAluShift sh) n lhsShift pd c clob hc s va vb hga hgb post
      hinf fun s' hx hfr => hpost s' ⟨hx.1, fun _ => hx.2.1, hx.2.2.2.1, hx.2.2.2.2⟩ hfr
private theorem armShiftCmnZeroHook_spec {fn h k o w ra rb sh n lhsShift pd c clob va vb s post}
    (hf : armGpr.shiftCmnZero? = some fn) (hc : fn o w ra rb sh n lhsShift pd = some (c, clob))
    (_hra : ra ∉ armScratch) (_hrb : rb ∉ armScratch) (_hpd : ∀ r ∈ pd.gprs, r ∉ armScratch)
    (hga : GprHolds (armMach.getGpr s ra) (.bits w) va)
    (hgb : GprHolds (armMach.getGpr s rb) (.bits w) vb) :
    let lhs := if lhsShift then sh.eval va n else va
    let rhs := if lhsShift then vb else sh.eval vb n
    let res := o.evalBits (lhs + rhs) 0#w
    armMach.FallsTo armCondReads h k c (pd.gprs ++ armScratch) [] clob s
      (fun s' => armMach.PDstHolds s' .bool pd res ∧
        (armGpr.zeroExtBoolCmp = true →
          ∀ rd, pd = .gpr rd → AbiGprHolds (armMach.getGpr s' rd) .bool res) ∧
        FlagCmpOk armMach armGpr s' (lhs + rhs) 0#w true ∧
        armMach.mem s' = armMach.mem s) post := by
  cases hf; dsimp only; rw [← armAluShift_eval sh va n, ← armAluShift_eval sh vb n]
  exact fun hinf hpost =>
    armShiftedCmnZero_spec h ra rb (armAluShift sh) n lhsShift pd c clob hc s va vb hga hgb post
      hinf fun s' hx hfr => hpost s' ⟨hx.1, fun _ => hx.2.1, hx.2.2.1, hx.2.2.2⟩ hfr
private theorem armCmnImmZeroHook_spec {fn h k o w ra imm pd c clob va s post}
    (hf : armGpr.cmnImmZero? = some fn) (hc : fn o w ra imm pd = some (c, clob))
    (_hra : ra ∉ armScratch) (_hpd : ∀ r ∈ pd.gprs, r ∉ armScratch)
    (hga : GprHolds (armMach.getGpr s ra) (.bits w) va) :
    let res := o.evalBits (va + imm) 0#w
    armMach.FallsTo armCondReads h k c (pd.gprs ++ armScratch) [] clob s
      (fun s' => armMach.PDstHolds s' .bool pd res ∧
        (armGpr.zeroExtBoolCmp = true →
          ∀ rd, pd = .gpr rd → AbiGprHolds (armMach.getGpr s' rd) .bool res) ∧
        FlagCmpOk armMach armGpr s' (va + imm) 0#w true ∧ armMach.mem s' = armMach.mem s) post := by
  cases hf
  exact fun hinf hpost =>
    armCmnImmZero_spec h ra imm pd c clob hc s va hga post hinf fun s' hx hfr =>
      hpost s' ⟨hx.1, fun _ => hx.2.1, hx.2.2.1, hx.2.2.2⟩ hfr
private theorem armShiftCmnNegEqNeHook_spec
    {fn h k o w ra rb sh n lhsShiftNeg pd c clob va vb s post}
    (ho : o = .eq ∨ o = .ne) (hf : armGpr.shiftCmnNegEqNe? = some fn)
    (hc : fn o w ra rb sh n lhsShiftNeg pd = some (c, clob))
    (_hra : ra ∉ armScratch) (_hrb : rb ∉ armScratch) (_hpd : ∀ r ∈ pd.gprs, r ∉ armScratch)
    (hga : GprHolds (armMach.getGpr s ra) (.bits w) va)
    (hgb : GprHolds (armMach.getGpr s rb) (.bits w) vb) :
    let lhs := if lhsShiftNeg then -(sh.eval va n) else va
    let rhs := if lhsShiftNeg then vb else -(sh.eval vb n)
    let res := o.evalBits lhs rhs
    armMach.FallsTo armCondReads h k c (pd.gprs ++ armScratch) [] clob s
      (fun s' => armMach.PDstHolds s' .bool pd res ∧
        (armGpr.zeroExtBoolCmp = true →
          ∀ rd, pd = .gpr rd → AbiGprHolds (armMach.getGpr s' rd) .bool res) ∧
        armMach.mem s' = armMach.mem s) post := by
  cases hf; dsimp only [armShiftCmnNegEqNeHook] at hc
  rw [ite_eq_left (by rcases ho with rfl | rfl <;> rfl)] at hc; dsimp only
  rw [← armAluShift_eval sh va n, ← armAluShift_eval sh vb n]
  exact fun hinf hpost =>
    armShiftedCmnNeg_eqNe_spec h ho ra rb (armAluShift sh) n lhsShiftNeg pd c clob hc s va vb
      hga hgb post hinf fun s' hx hfr => hpost s' ⟨hx.1, fun _ => hx.2.1, hx.2.2⟩ hfr

/-- Verified AArch64 scalar `GprTarget` specification. -/
public theorem armGprSpec : GprTarget armMach armGpr armScratch where
  negCond_reads := armNegCond_reads; negCond_eval s c := armNegCond_interp c s.status
  clearFlags_spec := @armClearFlags_spec; mov_spec := @armMov_spec; movi_spec := @armMovi_spec
  setcc_spec := @armSetcc_spec; jmp_spec := @armJmp_spec; jcc_spec := @armJcc_spec
  jnzGpr_spec := @armJnzGpr_spec; op_spec := @armOp_spec; load_spec := @armLoad_spec
  store_spec := @armStore_spec
  load_zero32 _ {h k rd a c clob s post v} := @armLoad_zero32 h k rd a c clob v s post
  load_zext _ {h k t rd a c clob v s post} := @armLoad_zext rfl h k t rd a c clob v s post
  op_zero32 := @armOp_zero32
  testOp_spec := fun hc hga hgd hpa hpb =>
    armFallsTo_of_wp (armWp_mono (armTestOp_wp _ _ _ _ hc hga hgd hpa hpb)
      fun _ hx => ⟨⟨hx.1.1, hx.2.1⟩, hx.2.2⟩)
  loadSext_spec := @armLoadSext_spec
  cmpZeroJcc_spec hcz hc hl _ hv hk := armCmpZeroJcc_spec hcz hc hl hv hk
  testJcc_spec := @armTestJcc_spec; leaArith_spec := @armLeaArith_spec
  leaArith_zero32 := @armLeaArith_zero32; loadZextIdx_spec := @armLoadZextIdx_spec
  loadZextIdx_zero32 _ := @armLoadZextIdx_zero32; loadZextIdx_zext _ := @armLoadZextIdx_zext
  loadSextZextIdx_spec := @armLoadSextZextIdx_spec; storeZextIdx_spec := @armStoreZextIdx_spec
  leaArithZext_spec := @armLeaArithZext_spec; cmpMem_spec := @armCmpMem_spec
  jnzGprInv_spec := @armJnzGprInv_spec; op_boolFlag_spec := @armBoolFlagOut_spec
  op_cmpFlags_spec := @armCmpFlagsOut_spec; op_aluZero_spec := @armAluZeroOut_spec
  testOp_boolFlag_spec := @armTestOp_boolFlag_spec
  testMem_boolFlag_spec := @armTestMem_boolFlag_spec
  cmpMem_flags_spec := @armCmpMem_flags_spec_noWidth
  shiftAlu_spec := @armShiftAlu_spec
  shiftAlu_zero32 _ := @armShiftAlu_zero32; shiftCmp_spec := @armShiftCmp_spec
  shiftCmp_flags_spec := @armShiftCmp_flags_spec; setcc_zext := @armSetcc_zext
  op_zext := @armOp_zext; testOp_zext := @armTestOp_zext; cmpMem_zext := @armCmpMem_zext
  testMem_zext := fun _ {h k w neg a pb rd c} => by simp
  shiftCmp_zext := @armShiftCmp_zext
  mulHi_spec := fun hf hc => by cases hf; exact armMulHi_spec hc
  storeScr_spec := fun hf hc => by cases hf; exact armStoreScr_spec hc
  storeZextIdxScr_spec := fun hf hc => by cases hf; exact armStoreZextIdxScr_spec hc
  loadScr_spec := fun hf hc => by cases hf; exact armLoadScr_spec hc
  loadZextIdxScr_spec := fun hf hc => by cases hf; exact armLoadZextIdxScr_spec hc
  opScr_spec := @armOpScr_spec
  ccmp_spec := fun hf hc _ hpa hpb => by cases hf; exact armCcmp_spec hc hpa hpb
  selectNeg_spec := fun hf hc _ _ _ hpc hrx => by cases hf; exact armSelectNeg_spec hc hpc hrx
  cmpZeroMemJcc_spec hf hc := by cases hf; exact armCmpZeroMemJcc_spec hc
  cmpZeroMemZextIdxJcc_spec hf hc := by cases hf; exact armCmpZeroMemZextIdxJcc_spec hc
  opZ_spec hf hc := by cases hf; exact armOpZ_spec hc
  opZ_zext _ hf hc := by cases hf; exact armOpZ_zext hc
  bitfield_spec := fun {fn h k op w rn lsb width rd c clob vx s post} hf hc _ _ hrn => by
    cases hf; dsimp only; rw [← armOfBitfieldOp_eval op vx lsb width]
    exact @armBitfield_spec h k w (armOfBitfieldOp op) rn lsb width rd c clob vx s post hc hrn
  selectExt_spec := fun {fn h k isInv n pc ra rb opFirst rd c clob vc va vb s post}
      hf hc _ _ _ _ hpc hra hrb => by
    cases hf; cases isInv
    · exact @armSelectInc_spec h k n pc ra rb opFirst rd c clob vc va vb s post hc hpc hra hrb
    · exact @armSelectInv_spec h k n pc ra rb opFirst rd c clob vc va vb s post hc hpc hra hrb
  shiftInvAlu_spec := @armShiftInvAluHook_spec; shiftTest_spec := @armShiftTestHook_spec
  shiftCmnZero_spec := @armShiftCmnZeroHook_spec; cmnImmZero_spec := @armCmnImmZeroHook_spec
  shiftCmnNegEqNe_spec := @armShiftCmnNegEqNeHook_spec

/-! ## 3. `armOp_noLab` for downstream `Rega.LabelClean` -/

public theorem armOp_noLab {sig rs : List Ty} {code : OpCode sig rs}
    {pas : Tup (PArg Reg Empty ArmCond) sig} {dsts : Tup (PDst Reg Empty ArmCond) rs}
    {vh : VariantHint} {c : List Directive} {clob : FlagMask}
    (hc : armGpr.op code pas dsts vh = some (c, clob)) (l : Sym) :
    Kraken.Directive.label l ∉ c := emitCleanPair_noLab hc l
public theorem armCmpZeroJcc_noLab {co : CmpOp} {n : Nat} {r : Reg} {l : Sym}
    {c : List Directive} {clob : FlagMask}
    (hc : armGpr.cmpZeroJcc co n r l = some (c, clob)) (lab : Sym) :
    Kraken.Directive.label lab ∉ c := emitCleanPair_noLab hc lab
public theorem armTestJcc_noLab {neg : Bool} {n : Nat} {r : Reg} {mask : BitVec n} {l : Sym}
    {c : List Directive} {clob : FlagMask}
    (hc : armGpr.testJcc neg n r mask l = some (c, clob)) (lab : Sym) :
    Kraken.Directive.label lab ∉ c := emitCleanPair_noLab hc lab
public theorem armMulAdd_noLab {w : Nat} {isSub : Bool} {rn rm ra rd : Reg}
    {c : List Directive} {clob : FlagMask}
    (hc : armMulAdd w isSub rn rm ra rd = some (c, clob)) (lab : Sym) :
    Kraken.Directive.label lab ∉ c := emitCleanPair_noLab hc lab
private theorem pairMem_tbnz (w : RegWidth) (neg : Bool) (rx : XReg) (k : Nat) (l : Sym) :
    isPairMemDir (.instr (armIselInsI (if neg then .TBNZ (zr rx w) k l else .TBZ (zr rx w) k l))) =
      false ∧
    isPairMidDir (.instr (armIselInsI (if neg then .TBNZ (zr rx w) k l else .TBZ (zr rx w) k l))) =
      false := by cases neg <;> cases w <;> exact ⟨rfl, rfl⟩
private theorem nonPair_single {i : Instr} (hm : isPairMemDir (.instr i) = false)
    (hd : isPairMidDir (.instr i) = false) : NonPair (emitClean [i]) :=
  NonPair.of_emitClean (List.cons_ne_nil _ _) (fun _ hi => (List.mem_singleton.mp hi) ▸ hm) hd
public theorem armTestJcc_nonpair {neg : Bool} {n : Nat} {ra : Reg} {imm : BitVec n}
    {l : Sym} {out : List Directive} {cl : FlagMask}
    (h : armTestJcc neg n ra imm l = some (out, cl)) : NonPair out := by
  obtain ⟨ci, h1, rfl⟩ := emitCleanPair_eq_some.mp h
  dsimp only [armTestJccIns] at h1
  by_cases hn : (![8, 16, 32, 64].contains n) = true
  · rw [ite_eq_left hn] at h1; exact (none_ne_some h1).elim
  · rw [ite_eq_right hn] at h1
    cases ra with
    | SP => exact (none_ne_some h1).elim
    | reg rx =>
      cases hs : armSingleBit? n imm with
      | some k =>
        rw [hs] at h1; rcases Prod.mk.inj (Option.some.inj h1) with ⟨rfl, _⟩
        exact nonPair_single (pairMem_tbnz (armWidthOf n) neg rx k l).1
          (pairMem_tbnz (armWidthOf n) neg rx k l).2
      | none =>
        rw [hs] at h1; dsimp only at h1
        by_cases hlow : (n == 64 && imm == BitVec.ofNat n 0xFFFFFFFF) = true
        · rw [ite_eq_left hlow] at h1; rcases Prod.mk.inj (Option.some.inj h1) with ⟨rfl, _⟩
          cases neg <;> exact nonPair_single rfl rfl
        · rw [ite_eq_right hlow] at h1
          by_cases hfull : ((n == 32 || n == 64) && imm == ~~~0#n) = true
          · rw [ite_eq_left hfull] at h1; rcases Prod.mk.inj (Option.some.inj h1) with ⟨rfl, _⟩
            generalize armWidthOf n = rw; cases rw <;> cases neg <;> exact nonPair_single rfl rfl
          · rw [ite_eq_right hfull] at h1; exact (none_ne_some h1).elim
public theorem armCmpZeroJcc_nonpair {co n r l c cl}
    (h : armCmpZeroJcc co n r l = some (c, cl)) : NonPair c := by
  obtain ⟨ci, h', rfl⟩ := emitCleanPair_eq_some.mp h; dsimp only [armCmpZeroJccIns] at h'
  by_cases hn : (![8, 16, 32, 64].contains n) = true
  · rw [ite_eq_left hn] at h'; exact (none_ne_some h').elim
  · rw [ite_eq_right hn] at h'
    cases r with
    | SP => exact (none_ne_some h').elim
    | reg x =>
      cases co with
      | slt | sge =>
        rcases Prod.mk.inj (Option.some.inj h') with ⟨rfl, _⟩
        generalize armWidthOf n = rw; cases rw <;> exact nonPair_single rfl rfl
      | eq | ule | ne | ugt =>
        rcases Prod.mk.inj (Option.some.inj h') with ⟨rfl, _⟩; dsimp only [armCmpZeroCbIns]
        by_cases h32 : (n == 32 || n == 64) = true
        · rw [ite_eq_left h32]
          generalize armWidthOf n = rw; cases rw <;> exact nonPair_single rfl rfl
        · rw [ite_eq_right h32]
          refine NonPair.of_emitClean (List.cons_ne_nil _ _) (fun i hi => ?_)
            (by dsimp only [List.getLast]; first | rfl | (split <;> rfl))
          rcases List.mem_cons.mp hi with rfl | hi
          · dsimp only [armExt32I]; first | rfl | (split <;> first | rfl | (split <;> rfl))
          · rcases List.mem_cons.mp hi with rfl | h0
            · first | rfl | (split <;> rfl)
            · exact (List.not_mem_nil h0).elim
      | _ => exact (none_ne_some h').elim
private theorem armCmpZeroZextJcc_nonpair {co n r l c cl}
    (h : armCmpZeroZextJcc true co n r l = some (c, cl)) : NonPair c := by
  obtain ⟨ci, hci, rfl⟩ := emitCleanPair_eq_some.mp h
  have fb : armCmpZeroJccIns co n r l = some (ci, cl) → NonPair (emitClean ci) := fun hf =>
    armCmpZeroJcc_nonpair (emitCleanPair_eq_some.mpr ⟨ci, hf, rfl⟩)
  dsimp only [armCmpZeroZextJccIns] at hci
  split at hci
  · cases r with
    | SP => exact fb hci
    | reg x =>
      cases co <;> dsimp only at hci <;> first
        | exact fb hci
        | (simp only [Option.some.injEq, Prod.mk.injEq] at hci; obtain ⟨rfl, rfl⟩ := hci
           exact NonPair.of_emitClean (by simp) (fun i hi => by simp at hi; subst hi; rfl) rfl)
  · exact fb hci
private theorem armLoadTailIns_single_notMem {n : Nat} {setup : List Instr} {addr : AddrExpr}
    {li : Instr} {cl : FlagMask} (hn : (n == 8 || n == 16) = true)
    (h : armLoadTailIns (.bits n) (.reg .X17) setup addr = some ([li], cl)) :
    isPairMemDir (.instr li) = false := by
  simp only [armLoadTailIns, bind, Option.bind_eq_some_iff, Option.some.injEq,
    Prod.mk.injEq] at h
  obtain ⟨dir, hdir, hl, -⟩ := h
  cases setup with
  | cons _ _ => simp at hl
  | nil =>
    simp only [List.nil_append, List.cons.injEq, and_true] at hl; subst hl
    simp only [Bool.or_eq_true, beq_iff_eq] at hn
    rcases hn with rfl | rfl <;> simp only [armLoadDirI] at hdir <;> split at hdir <;>
      (simp only [Option.some.injEq] at hdir; subst hdir; rfl)

/-- `NonPair` bound for `armCmpZeroMemJccTail` (a single `ldrb`/`ldrh` is never pairable). -/
private theorem armCmpZeroMemJccTail_nonpair {co n ld l c cl}
    (hld : (n == 8 || n == 16) = true → ∀ li cl0, ld = some ([li], cl0) →
      isPairMemDir (.instr li) = false)
    (h : emitCleanPair (armCmpZeroMemJccTail co n ld l) = some (c, cl)) : NonPair c := by
  obtain ⟨ci, hci, rfl⟩ := emitCleanPair_eq_some.mp h
  delta armCmpZeroMemJccTail at hci; dsimp +zetaHave only at hci
  split at hci
  · cases hci
  · rename_i hn
    obtain ⟨⟨lc, cl0⟩, hldEq, hci⟩ := Option.bind_eq_some_iff.mp hci
    rcases lc with _ | ⟨li, _ | _⟩ <;> dsimp only at hci <;> try (cases hci; done)
    obtain ⟨⟨bc, cl'⟩, hbc, hci⟩ := Option.bind_eq_some_iff.mp hci
    simp only [Option.some.injEq, Prod.mk.injEq] at hci; obtain ⟨rfl, rfl⟩ := hci
    have hnp := armCmpZeroZextJcc_nonpair (emitCleanPair_eq_some.mpr ⟨bc, hbc, rfl⟩)
    rw [emitClean_cons]
    refine ⟨List.cons_ne_nil _ _, fun d hd => ?_, fun _ => ?_⟩
    · rcases List.mem_cons.mp hd with rfl | hd
      · exact hld (by revert hn; cases (n == 8 || n == 16) <;> decide) _ _ hldEq
      · exact hnp.2.1 d hd
    · rw [List.getLast_cons hnp.1]; exact hnp.2.2 hnp.1
public theorem armCmpZeroMemJcc_nonpair {co n a l c cl}
    (h : armCmpZeroMemJcc co n a l = some (c, cl)) : NonPair c := by
  refine armCmpZeroMemJccTail_nonpair (fun hn li cl0 hld => ?_) h
  obtain ⟨⟨lc, cl', _, _⟩, h', hEq⟩ := Option.map_eq_some_iff.mp hld
  simp only [Prod.mk.injEq] at hEq; obtain ⟨rfl, rfl⟩ := hEq
  dsimp only [armLoadAddrScrIns] at h'
  simp only [bind, Option.bind_eq_some_iff] at h'
  obtain ⟨scale, -, h'⟩ := h'
  split at h'; · cases h'
  generalize armSetupAddrScr2 [] none scale a = res at h'
  rcases res with ⟨setup, addr, scr1, sa1⟩
  simp only [Option.bind_eq_some_iff, Option.some.injEq, Prod.mk.injEq] at h'
  obtain ⟨⟨_, _⟩, htail, rfl, rfl, -⟩ := h'
  exact armLoadTailIns_single_notMem hn htail
public theorem armCmpZeroMemZextIdxJcc_nonpair {co n rb ri sc disp l c cl}
    (h : armCmpZeroMemZextIdxJcc co n rb ri sc disp l = some (c, cl)) : NonPair c := by
  refine armCmpZeroMemJccTail_nonpair (fun hn li cl0 hld => ?_) h
  obtain ⟨⟨lc, cl', _, _⟩, h', hEq⟩ := Option.map_eq_some_iff.mp hld
  simp only [Prod.mk.injEq] at hEq; obtain ⟨rfl, rfl⟩ := hEq
  dsimp only [armLoadZextIdxAddrScrIns] at h'
  simp only [bind, Option.bind_eq_some_iff] at h'
  obtain ⟨scale, -, ⟨setup, addr, scr1, sa1⟩, -, h'⟩ := h'
  simp only [Option.some.injEq, Prod.mk.injEq] at h'
  obtain ⟨⟨_, _⟩, htail, rfl, rfl, -⟩ := h'
  exact armLoadTailIns_single_notMem hn htail
private theorem pure16 {n : Nat} {ci : List Instr} (h : PureIns n ci) (hn : n ≤ 16) :
    PureIns 16 ci := PureIns.mono hn h
private theorem pure2_of_1 {ci : List Instr} (h : PureIns 1 ci) : PureIns 2 ci :=
  PureIns.mono (by decide) h
private theorem armMulwOpIns_pure {isSigned n pa pb dlo dhi ci cl}
    (h : armMulwOpIns isSigned n pa pb dlo dhi = some (ci, cl)) : PureIns 11 ci := by
  dsimp only [armMulwOpIns] at h
  by_cases hbad : (!(n == 32 || n == 64) || dlo == dhi) = true
  · rw [ite_eq_left hbad] at h; exact (none_ne_some h).elim
  · rw [ite_eq_right hbad] at h
    rcases Option.bind_eq_some_iff.mp h with ⟨⟨ca, ra⟩, ha, h1⟩
    rcases Option.bind_eq_some_iff.mp h1 with ⟨⟨cb, rb⟩, hb, ht⟩
    have hca := armArgInIns_pure ha; have hcb := armArgInIns_pure hb
    have hmulH : ∀ dst, isPureInstr (if isSigned then
        armIselInsI (.SMULH (zr dst .W64) (zr ra .W64) (zr rb .W64))
        else armIselInsI (.UMULH (zr dst .W64) (zr ra .W64) (zr rb .W64))) = true := by
      intro _; cases isSigned <;> rfl
    have hmul64 : isPureInstr (if isSigned then
        armIselInsI (.SMADDL (zr dlo .W64) (zr ra .W32) (zr rb .W32) (xzr .W64))
        else armIselInsI (.UMADDL (zr dlo .W64) (zr ra .W32) (zr rb .W32) (xzr .W64))) = true := by
      cases isSigned <;> rfl
    have mk2 : ∀ {t}, PureIns 2 t → PureIns 11 (ca ++ cb ++ t) := fun hp =>
      PureIns.mono (by decide) (PureIns.append (PureIns.append hca hcb) hp)
    by_cases h32 : (n == 32) = true
    · rw [ite_eq_left h32] at ht; rcases Option.some.inj ht with ⟨rfl, rfl⟩
      exact mk2 (PureIns.cons hmul64 (PureIns.single rfl))
    · rw [ite_eq_right h32] at ht
      by_cases hH : (dhi != ra && dhi != rb) = true
      · rw [ite_eq_left hH] at ht; rcases Option.some.inj ht with ⟨rfl, rfl⟩
        exact mk2 (PureIns.cons (hmulH dhi) (PureIns.single rfl))
      · rw [ite_eq_right hH] at ht
        by_cases hL : (dlo != ra && dlo != rb) = true
        · rw [ite_eq_left hL] at ht; rcases Option.some.inj ht with ⟨rfl, rfl⟩
          exact mk2 (PureIns.cons rfl (PureIns.single (hmulH dhi)))
        · rw [ite_eq_right hL] at ht; rcases Option.some.inj ht with ⟨rfl, rfl⟩
          exact PureIns.mono (by decide) (PureIns.append (PureIns.append hca hcb)
            (PureIns.cons (hmulH .X16) (PureIns.cons rfl (PureIns.single rfl))))
private theorem pure_list6 {a b c d e f : Instr} (h1 : isPureInstr a = true)
    (h2 : isPureInstr b = true) (h3 : isPureInstr c = true)
    (h4 : isPureInstr d = true) (h5 : isPureInstr e = true)
    (h6 : isPureInstr f = true) : PureIns 6 [a, b, c, d, e, f] :=
  PureIns.cons h1 (PureIns.cons h2 (PureIns.cons h3 (PureIns.cons h4 (PureIns.cons h5
    (PureIns.single h6)))))
private theorem armFunnelOpIns_pure {isLeft n pa pb pc d ci cl}
    (h : armFunnelOpIns isLeft n pa pb pc d = some (ci, cl)) : PureIns 16 ci := by
  have hn' := armFunnelOpIns_width h
  have hnotBad : (!(n == 32 || n == 64)) ≠ true := by rcases hn' with rfl | rfl <;> decide
  cases pc with
  | vec vr => exact vr.elim
  | imm cc =>
    dsimp only [armFunnelOpIns] at h; rw [ite_eq_right hnotBad] at h
    rcases Option.bind_eq_some_iff.mp h with ⟨⟨ca, ra⟩, ha, h1⟩
    rcases Option.bind_eq_some_iff.mp h1 with ⟨⟨cb, rb⟩, hb, ht⟩
    have hca := armArgInIns_pure ha; have hcb := armArgInIns_pure hb
    cases isLeft
    · rcases Prod.mk.inj (Option.some.inj ht) with ⟨rfl, rfl⟩
      exact pure16 (PureIns.append (PureIns.append hca hcb) (PureIns.single rfl)) (by decide)
    · dsimp only at ht
      by_cases hk0 : (cc.toNat % n == 0) = true
      · rw [ite_eq_left hk0] at ht; rcases Prod.mk.inj (Option.some.inj ht) with ⟨rfl, rfl⟩
        exact pure16 (PureIns.append hca (PureIns.single rfl)) (by decide)
      · rw [ite_eq_right hk0] at ht; rcases Prod.mk.inj (Option.some.inj ht) with ⟨rfl, rfl⟩
        exact pure16 (PureIns.append (PureIns.append hca hcb) (PureIns.single rfl)) (by decide)
  | gpr r => cases r with
    | SP =>
      dsimp only [armFunnelOpIns] at h; rw [ite_eq_right hnotBad] at h
      rcases Option.bind_eq_some_iff.mp h with ⟨⟨_, _⟩, _, h1⟩
      rcases Option.bind_eq_some_iff.mp h1 with ⟨⟨_, _⟩, _, ht⟩; exact (none_ne_some ht).elim
    | reg rc =>
      cases pb with
      | vec vr => exact vr.elim
      | gpr rb' => cases rb' with
        | SP =>
          dsimp only [armFunnelOpIns] at h; rw [ite_eq_right hnotBad] at h
          rcases Option.bind_eq_some_iff.mp h with ⟨⟨_, _⟩, _, h1⟩; exact (none_ne_some h1).elim
        | reg xb => cases pa with
          | vec vr => exact vr.elim
          | gpr ra' => cases ra' with
            | SP =>
              dsimp only [armFunnelOpIns] at h; rw [ite_eq_right hnotBad] at h
              exact (none_ne_some h).elim
            | reg xa =>
              dsimp only [armFunnelOpIns] at h; rw [ite_eq_right hnotBad] at h
              rcases Prod.mk.inj (Option.some.inj h) with ⟨rfl, rfl⟩
              cases isLeft <;> exact pure16 (pure_list6 rfl rfl rfl rfl rfl rfl) (by decide)
          | imm ca =>
            dsimp only [armFunnelOpIns] at h; rw [ite_eq_right hnotBad] at h
            rcases Prod.mk.inj (Option.some.inj h) with ⟨rfl, rfl⟩
            rw [List.append_nil]
            cases isLeft <;> exact pure16
              (PureIns.append (armMovImmI_pure .X16 _) (pure_list6 rfl rfl rfl rfl rfl rfl))
              (by decide)
      | imm cb => cases pa with
        | vec vr => exact vr.elim
        | imm ca =>
          dsimp only [armFunnelOpIns] at h; rw [ite_eq_right hnotBad] at h
          rcases Prod.mk.inj (Option.some.inj h) with ⟨rfl, rfl⟩
          cases isLeft <;> exact pure16 (PureIns.append
            (PureIns.append (armMovImmI_pure .X16 _) (armMovImmI_pure .X17 _))
            (pure_list6 rfl rfl rfl rfl rfl rfl)) (by decide)
        | gpr ra' => cases ra' with
          | SP =>
            dsimp only [armFunnelOpIns] at h; rw [ite_eq_right hnotBad] at h
            exact (none_ne_some h).elim
          | reg xa =>
            dsimp only [armFunnelOpIns] at h; rw [ite_eq_right hnotBad] at h
            rcases Prod.mk.inj (Option.some.inj h) with ⟨rfl, rfl⟩
            rw [List.nil_append]
            cases isLeft <;> exact pure16
              (PureIns.append (armMovImmI_pure .X17 _) (pure_list6 rfl rfl rfl rfl rfl rfl))
              (by decide)
private theorem armNotNeg_pure {n : Nat} {pa : PArg Reg Empty ArmCond (.bits n)} {d : XReg}
    {ci : List Instr} {cl : FlagMask} {isNeg : Bool}
    (h : (if ![8, 16, 32, 64].contains n then none else match pa with
      | .imm v => some (armMovImmI d ((if isNeg then -v else ~~~v).setWidth 64), maskNone)
      | .gpr (.reg rx) =>
        some ([armIselInsI (if isNeg then .SUB_s (zr d (armWidthOf n)) (xzr (armWidthOf n)) (sh rx)
          else .ORN_s (zr d (armWidthOf n)) (xzr (armWidthOf n)) (sh rx))], maskNone)
      | .gpr .SP => none) = some (ci, cl)) : PureIns 16 ci := by
  by_cases hbad : (![8, 16, 32, 64].contains n) = true
  · rw [ite_eq_left hbad] at h; exact (none_ne_some h).elim
  · rw [ite_eq_right hbad] at h
    cases pa with
    | vec vr => exact vr.elim
    | imm _ =>
      rcases Option.some.inj h with ⟨rfl, rfl⟩; exact pure16 (armMovImmI_pure d _) (by decide)
    | gpr r => cases r with
      | SP => exact (none_ne_some h).elim
      | reg _ =>
        rcases Option.some.inj h with ⟨rfl, rfl⟩
        exact pure16 (PureIns.single (by cases isNeg <;> rfl)) (by decide)
private theorem armBswap_pure {n : Nat} {pa : PArg Reg Empty ArmCond (.bits n)} {d : XReg}
    {ci : List Instr} {cl : FlagMask}
    (h : (if ![16, 32, 64].contains n then none else (armArgInIns .X16 pa).bind fun x =>
      some (x.1 ++ [if n == 16 then armIselInsI (.REV16 (zr d .W32) (zr x.2 .W32))
        else if n == 32 then armIselInsI (.REV (zr d .W32) (zr x.2 .W32))
        else armIselInsI (.REV (zr d .W64) (zr x.2 .W64))], maskNone)) = some (ci, cl)) :
    PureIns 16 ci := by
  by_cases hbad : (![16, 32, 64].contains n) = true
  · rw [ite_eq_left hbad] at h; exact (none_ne_some h).elim
  · rw [ite_eq_right hbad] at h
    rcases Option.bind_eq_some_iff.mp h with ⟨⟨ca, ra⟩, ha, hs⟩
    rcases Option.some.inj hs with ⟨rfl, rfl⟩
    have hdir : isPureInstr (if n == 16 then armIselInsI (.REV16 (zr d .W32) (zr ra .W32))
        else if n == 32 then armIselInsI (.REV (zr d .W32) (zr ra .W32))
        else armIselInsI (.REV (zr d .W64) (zr ra .W64))) = true := by
      cases (n == 16)
      · cases (n == 32) <;> rfl
      · rfl
    exact pure16 (PureIns.append (armArgInIns_pure ha) (PureIns.single hdir)) (by decide)
private theorem gprD_pure {t : Ty} {α : Type} {pd : PDst Reg Empty ArmCond t}
    {f : XReg → Option α} {x : α} {P : Prop}
    (hc : PDst.casesOn (motive := fun _ _ => Option α) pd
      (fun r => XRegOrSp.casesOn r f none) (fun _ => none) (fun _ => none) = some x)
    (hreg : ∀ d, f d = some x → P) : P := by
  cases pd with
  | vec v => exact v.elim
  | flag _ => exact (none_ne_some hc).elim
  | gpr r => cases r with | SP => exact (none_ne_some hc).elim | reg d => exact hreg d hc
private theorem armBitcnt_pure {n : Nat} {pa : PArg Reg Empty ArmCond (.bits n)}
    {mk : List Instr × XReg → List Instr} {ci : List Instr} {cl : FlagMask}
    (h : (if !(n == 32 || n == 64) then none else
      armArgInIns .X16 pa >>= fun p => some (p.1 ++ mk p, maskNone)) = some (ci, cl))
    (hmk : ∀ p, PureIns 2 (mk p)) : PureIns 16 ci := by
  by_cases hbad : (!(n == 32 || n == 64)) = true
  · rw [ite_eq_left hbad] at h; exact (none_ne_some h).elim
  · rw [ite_eq_right hbad] at h
    rcases Option.bind_eq_some_iff.mp h with ⟨p, ha, hs⟩
    rcases Option.some.inj hs with ⟨rfl, rfl⟩
    exact pure16 (PureIns.append (armArgInIns_pure ha) (hmk p)) (by decide)
private theorem armOpIns_pure {sig rs} {code : OpCode sig rs} {pas dsts vh ci cl}
    (h : armOpIns code pas dsts vh = some (ci, cl)) : PureIns 16 ci := by
  let M (s r : List Ty) (co : OpCode s r) :=
    ∀ (pas : Tup (PArg Reg Empty ArmCond) s) (dsts : Tup (PDst Reg Empty ArmCond) r),
      armOpIns co pas dsts vh = some (ci, cl) → PureIns 16 ci
  let n0 {γ δ : Type} (_ : γ) (_ : δ) (h : none = some (ci, cl)) : PureIns 16 ci :=
    (none_ne_some h).elim
  let n1 {α : Type} {γ δ : α → Type} (a : α) := @n0 (γ a) (δ a)
  let n2 {α β : Type} {γ δ : α → β → Type} (a : α) (b : β) := @n0 (γ a b) (δ a b)
  let n3 {α β ε : Type} {γ δ : α → β → ε → Type} (a : α) (b : β) (c : ε) :=
    @n0 (γ a b c) (δ a b c)
  let onCopy (t : Ty) : M [t] [t] (.copy t) :=
    Ty.casesOn (motive := fun t => M [t] [t] (.copy t)) t
      (fun _ _ h => gprD_pure h fun _ hd => pure16 (armBoolOpIns_pure hd) (by decide))
      (fun n _ _ h => gprD_pure h fun _ hd => by
        by_cases hn : [8, 16, 32, 64].contains n = true
        · rw [ite_eq_left hn] at hd; exact pure16 (armCopyBitsIns_pure hd) (by decide)
        · rw [ite_eq_right hn] at hd; exact (none_ne_some hd).elim)
      (fun _ _ _ h => (none_ne_some h).elim) (fun _ _ _ _ h => (none_ne_some h).elim)
  let onBin (f : (n : Nat) → PArg Reg Empty ArmCond (.bits n) → PArg Reg Empty ArmCond (.bits n) →
        XReg → Option (List Instr × FlagMask))
      (fb? : Option (Tup (PArg Reg Empty ArmCond) [.bool, .bool] → XReg →
        Option (List Instr × FlagMask)))
      (hf : ∀ {n pa pb d}, f n pa pb d = some (ci, cl) → PureIns 16 ci)
      (hfb : ∀ (pas : Tup (PArg Reg Empty ArmCond) [.bool, .bool])
          (dsts : Tup (PDst Reg Empty ArmCond) [.bool]),
        (Option.casesOn fb? none fun fb =>
          PDst.casesOn (motive := fun _ _ => Option (List Instr × FlagMask)) dsts.1
            (fun r => XRegOrSp.casesOn r (fb pas) none) (fun _ => none) (fun _ => none)) =
          some (ci, cl) → PureIns 16 ci) (t : Ty) :=
    Ty.casesOn (motive := fun t => ∀ pas dsts,
      (Ty.casesOn (motive := fun t => Tup (PArg Reg Empty ArmCond) [t, t] →
          Tup (PDst Reg Empty ArmCond) [t] → Option (List Instr × FlagMask)) t
        (fun pas dsts => Option.casesOn fb? none fun fb =>
          PDst.casesOn (motive := fun _ _ => Option (List Instr × FlagMask)) dsts.1
            (fun r => XRegOrSp.casesOn r (fb pas) none) (fun _ => none) (fun _ => none))
        (fun n pas dsts => PDst.casesOn (motive := fun _ _ => Option (List Instr × FlagMask)) dsts.1
          (fun r => XRegOrSp.casesOn r (f n pas.1 pas.2.1) none) (fun _ => none) (fun _ => none))
        (fun _ _ _ => none) (fun _ _ _ _ => none) pas dsts = some (ci, cl)) → PureIns 16 ci) t
      hfb (fun _ _ _ h => gprD_pure h fun _ hd => hf hd)
      (fun _ _ _ h => (none_ne_some h).elim) (fun _ _ _ _ h => (none_ne_some h).elim)
  let onBinBits f hf := onBin f none hf fun _ _ h => (none_ne_some h).elim
  let onBinBB f (fb : Tup (PArg Reg Empty ArmCond) [.bool, .bool] → XReg →
      Option (List Instr × FlagMask)) hf
      (hfb : ∀ {pas d}, fb pas d = some (ci, cl) → PureIns 16 ci) :=
    onBin f (some fb) hf fun _ _ h => gprD_pure h fun _ hd => hfb hd
  exact @OpCode.casesOn M sig rs code onCopy
    (onBinBits (fun n pa pb d => armBinOpFlagsIns .add n pa pb d vh)
      fun hd => pure16 (armBinOpFlagsIns_pure hd) (by decide))
    (onBinBits (fun n pa pb d => armBinOpFlagsIns .sub n pa pb d vh)
      fun hd => pure16 (armBinOpFlagsIns_pure hd) (by decide))
    (onBinBits (armBinOpIns .mul) fun hd => pure16 (armBinOpIns_pure hd) (by decide))
    (fun t => Ty.casesOn (motive := fun t => M [t] [t] (.neg t)) t
      (fun _ _ h => (none_ne_some h).elim)
      (fun _ _ _ h => gprD_pure h fun _ hd => armNotNeg_pure (isNeg := true) hd)
      (fun _ _ _ h => (none_ne_some h).elim) (fun _ _ _ _ h => (none_ne_some h).elim))
    (onBinBB (fun n pa pb d => armBinOpFlagsIns .and n pa pb d vh) (armBoolOpIns (.and .bool))
      (fun hd => pure16 (armBinOpFlagsIns_pure hd) (by decide))
      fun hd => pure16 (armBoolOpIns_pure hd) (by decide))
    (onBinBB (armBinOpIns .or) (armBoolOpIns (.or .bool))
      (fun hd => pure16 (armBinOpIns_pure hd) (by decide))
      fun hd => pure16 (armBoolOpIns_pure hd) (by decide))
    (onBinBB (armBinOpIns .xor) (armBoolOpIns (.xor .bool))
      (fun hd => pure16 (armBinOpIns_pure hd) (by decide))
      fun hd => pure16 (armBoolOpIns_pure hd) (by decide))
    (fun t => Ty.casesOn (motive := fun t => M [t] [t] (.not t)) t
      (fun _ _ h => gprD_pure h fun _ hd => pure16 (armBoolOpIns_pure hd) (by decide))
      (fun _ _ _ h => gprD_pure h fun _ hd => armNotNeg_pure (isNeg := false) hd)
      (fun _ _ _ h => (none_ne_some h).elim) (fun _ _ _ _ h => (none_ne_some h).elim)) n2
    (onBinBits (armShiftOpIns .shl) fun hd => pure16 (armShiftOpIns_pure hd) (by decide))
    (onBinBits (armShiftOpIns .lshr) fun hd => pure16 (armShiftOpIns_pure hd) (by decide))
    (onBinBits (armShiftOpIns .ashr) fun hd => pure16 (armShiftOpIns_pure hd) (by decide))
    (onBinBits (armRotOpIns true) fun hd => pure16 (armRotOpIns_pure hd) (by decide))
    (onBinBits (armRotOpIns false) fun hd => pure16 (armRotOpIns_pure hd) (by decide))
    (fun _ _ _ h => gprD_pure h fun _ hd => armFunnelOpIns_pure hd)
    (fun _ _ _ h => gprD_pure h fun _ hd => armFunnelOpIns_pure hd)
    (fun t => Ty.casesOn (motive := fun t => M [t] [t] (.bswap t)) t
      (fun _ _ h => (none_ne_some h).elim)
      (fun _ _ _ h => gprD_pure h fun _ hd => armBswap_pure hd)
      (fun _ _ _ h => (none_ne_some h).elim) (fun _ _ _ _ h => (none_ne_some h).elim))
    (fun _ _ _ h => gprD_pure h fun _ hd => armBitcnt_pure hd fun _ => pure2_of_1 (.single rfl))
    (fun _ _ _ h => gprD_pure h fun _ hd => armBitcnt_pure hd fun _ => pure2_of_1 (.single rfl))
    (fun _ _ _ h => gprD_pure h fun _ hd => armBitcnt_pure hd fun _ => pure2_of_1 (.single rfl))
    (fun _ _ _ h => gprD_pure h fun _ hd => armBitcnt_pure hd fun _ => .cons rfl (.single rfl)) n1
    (fun o t m hm => by
      subst hm; exact Ty.casesOn (motive := fun t => M [t, t] [t.mask] (.cmp o t t.mask rfl)) t
        (fun _ _ h => (none_ne_some h).elim)
        (fun _ _ _ h => pure16 (armCmpOpIns_pure h) (by decide))
        (fun _ _ _ h => (none_ne_some h).elim) (fun _ _ _ _ h => (none_ne_some h).elim))
    (fun t => Ty.casesOn (motive := fun t => M [.bool, t, t] [t] (.select t)) t
      (fun _ _ h => (none_ne_some h).elim)
      (fun _ _ _ h => gprD_pure h fun _ hd => pure16 (armSelectOpIns_pure hd) (by decide))
      (fun _ _ _ h => (none_ne_some h).elim) (fun _ _ _ _ h => (none_ne_some h).elim))
    (fun _ _ _ => n0)
    (fun _ _ _ _ h => gprD_pure h fun _ hd => pure16 (armZextOpIns_pure hd) (by decide))
    (fun _ _ _ _ h => gprD_pure h fun _ hd => pure16 (armSextOpIns_pure hd) (by decide))
    (fun _ _ _ _ h => gprD_pure h fun _ hd => pure16 (armTruncOpIns_pure hd) (by decide))
    (fun _ _ _ h => gprD_pure h fun _ hd => pure16 (armOfBoolOpIns_pure hd) (by decide))
    (fun _ _ _ h => gprD_pure h fun _ hd => pure16 (armAddcOpIns_pure hd) (by decide))
    (fun _ _ _ h => gprD_pure h fun _ hd => pure16 (armSubbOpIns_pure hd) (by decide))
    (fun _ _ _ h => gprD_pure h fun _ hd => gprD_pure hd fun _ h2 =>
      pure16 (armMulwOpIns_pure h2) (by decide))
    (fun _ _ _ h => gprD_pure h fun _ hd => gprD_pure hd fun _ h2 =>
      pure16 (armMulwOpIns_pure h2) (by decide))
    (fun _ _ _ h => gprD_pure h fun _ hd => pure16 (armDivRemOpIns_pure hd) (by decide))
    (fun _ _ _ h => gprD_pure h fun _ hd => pure16 (armDivRemOpIns_pure hd) (by decide))
    (fun _ _ _ h => gprD_pure h fun _ hd => pure16 (armDivRemOpIns_pure hd) (by decide))
    (fun _ _ _ h => gprD_pure h fun _ hd => pure16 (armDivRemOpIns_pure hd) (by decide))
    (fun _ _ _ h => gprD_pure h fun _ hd => pure16 (armDivRemOpIns_pure hd) (by decide))
    (fun _ _ _ h => gprD_pure h fun _ hd => pure16 (armDivRemOpIns_pure hd) (by decide))
    (fun _ _ _ h => gprD_pure h fun _ hd => pure16 (armDivRemOpIns_pure hd) (by decide))
    (fun _ _ _ h => gprD_pure h fun _ hd => pure16 (armDivRemOpIns_pure hd) (by decide)) n2 n2
    (fun t u _ => by
      cases t with
      | bits m => cases u with
        | bits n => exact fun _ _ h => gprD_pure h (fun _ hd => by
            by_cases hok : ([8, 16, 32, 64].contains m && [8, 16, 32, 64].contains n) = true
            · rw [ite_eq_left hok] at hd; exact pure16 (armCopyBitsIns_pure hd) (by decide)
            · rw [ite_eq_right hok] at hd; exact (none_ne_some hd).elim)
        | _ => exact fun _ _ h => (none_ne_some h).elim
      | _ => exact fun _ _ h => (none_ne_some h).elim)
    n2 n1 n2 n2 n0 n0 n0 n2 n1 n2 n3 n3 n2 n2 n1 n1 n1 n1 n1 n1 n1 n1 (fun _ _ _ _ => n0)
    n2 n2 n2 n2 n2 n2
    (fun _ _ _ h => by
      rcases Option.bind_eq_some_iff.mp h with ⟨⟨ca, ra⟩, ha, hs⟩
      rcases Option.some.inj hs with ⟨rfl, rfl⟩
      exact pure16 (PureIns.append (armArgInIns_pure ha) (PureIns.single rfl)) (by decide))
    onCopy pas dsts h
private theorem pureB_of_scrMap {n : Nat} {ci : List Directive} {cl : FlagMask}
    {scr' : List (Reg × BitVec 64)} {sa' sa0 : Option (ScrAddr Reg)}
    {o : Option (List Instr × FlagMask × List (Reg × BitVec 64))}
    (h : some (o.map fun x => (emitClean x.1, x.2.1, x.2.2, sa0)) =
      some (some (ci, cl, scr', sa')))
    (hp : ∀ ins cl0 scr0, o = some (ins, cl0, scr0) → PureIns n ins)
    (hn : n < 2 ^ 64) : PureB ci := by
  rcases Option.map_eq_some_iff.mp (Option.some.inj h) with ⟨⟨ins, cl0, scr0⟩, ho, heq⟩
  rcases Prod.mk.inj heq with ⟨rfl, _⟩; exact (hp ins cl0 scr0 ho).emitClean hn
private theorem armOpAddrScrFast?_pure {scr sa sig rs} {code : OpCode sig rs}
    {pas dsts vh res ci cl scr' sa'}
    (h1 : armOpAddrScrFast? scr sa code pas dsts vh = some res)
    (h2 : res = some (ci, cl, scr', sa')) : PureB ci := by
  subst h2
  let M (s r : List Ty) (co : OpCode s r) :=
    ∀ (pas : Tup (PArg Reg Empty ArmCond) s) (dsts : Tup (PDst Reg Empty ArmCond) r),
      armOpAddrScrFast? scr sa co pas dsts vh = some (some (ci, cl, scr', sa')) → PureB ci
  let n0 {γ δ : Type} (_ : γ) (_ : δ) (h : none = some (some (ci, cl, scr', sa'))) : PureB ci :=
    (none_ne_some h).elim
  let n1 {α : Type} {γ δ : α → Type} (a : α) := @n0 (γ a) (δ a)
  let n2 {α β : Type} {γ δ : α → β → Type} (a : α) (b : β) := @n0 (γ a b) (δ a b)
  let n3 {α β ε : Type} {γ δ : α → β → ε → Type} (a : α) (b : β) (c : ε) :=
    @n0 (γ a b c) (δ a b c)
  let onBinF := fun {n : Nat} {dsts : Tup (PDst Reg Empty ArmCond) [.bits n]}
      {f : XReg → Option (List Instr × FlagMask × List (Reg × BitVec 64))} {sa0} {nB : Nat}
      (hn : nB < 2 ^ 64) (hp : ∀ d ins cl0 scr0, f d = some (ins, cl0, scr0) → PureIns nB ins)
      (h : PDst.casesOn (motive := fun _ _ => _) dsts.1
        (fun r => XRegOrSp.casesOn r (fun d => some ((f d).map fun x =>
          (emitClean x.1, x.2.1, x.2.2, sa0))) none) (fun _ => none) (fun _ => none) =
        some (some (ci, cl, scr', sa'))) =>
    gprD_pure h fun d hd => pureB_of_scrMap hd (hp d) hn
  exact @OpCode.casesOn M sig rs code n1
    (fun t => Ty.casesOn (motive := fun t => M [t, t] [t] (.add t)) t n0
      (fun _ _ _ h => onBinF (by decide) (fun _ _ _ _ => armBinOpFlagsScrIns_pure) h) n1 n2)
    (fun t => Ty.casesOn (motive := fun t => M [t, t] [t] (.sub t)) t n0
      (fun _ _ _ h => onBinF (by decide) (fun _ _ _ _ => armBinOpFlagsScrIns_pure) h) n1 n2)
    (fun t => Ty.casesOn (motive := fun t => M [t, t] [t] (.mul t)) t n0
      (fun _ _ _ h => onBinF (by decide) (fun _ _ _ _ => armBinOpScrIns_pure) h) n1 n2) n1
    (fun t => Ty.casesOn (motive := fun t => M [t, t] [t] (.and t)) t n0
      (fun _ _ _ h => onBinF (by decide) (fun _ _ _ _ => armBinOpFlagsScrIns_pure) h) n1 n2)
    (fun t => Ty.casesOn (motive := fun t => M [t, t] [t] (.or t)) t n0
      (fun _ _ _ h => onBinF (by decide) (fun _ _ _ _ => armBinOpScrIns_pure) h) n1 n2)
    (fun t => Ty.casesOn (motive := fun t => M [t, t] [t] (.xor t)) t n0
      (fun _ _ _ h => onBinF (by decide) (fun _ _ _ _ => armBinOpScrIns_pure) h) n1 n2)
    n1 n2 n1 n1 n1 n1 n1 n1 n1 n1 n1 n1 n1 n1 n1
    (fun o t m hm => by
      subst hm; exact Ty.casesOn (motive := fun t => M [t, t] [t.mask] (.cmp o t t.mask rfl)) t
        (fun _ _ h => (none_ne_some h).elim)
        (fun _ _ _ h => pureB_of_scrMap h (fun _ _ _ => armCmpOpScrIns_pure) (by decide))
        (fun _ _ _ h => (none_ne_some h).elim) (fun _ _ _ _ h => (none_ne_some h).elim))
    (fun t => Ty.casesOn (motive := fun t => M [.bool, t, t] [t] (.select t)) t
      (fun _ _ h => (none_ne_some h).elim)
      (fun _ _ _ h => gprD_pure h fun _ hd =>
        pureB_of_scrMap hd (fun _ _ _ => armSelectOpScrIns_pure) (by decide))
      (fun _ _ _ h => (none_ne_some h).elim) (fun _ _ _ _ h => (none_ne_some h).elim))
    (fun _ _ _ => n0) n2 n2 n2 n1 n1 n1 n1 n1 n1 n1 n1 n1 n1 n1 n1 n1 n2 n2 (fun _ _ _ => n0)
    n2 n1 n2 n2 n0 n0 n0 n2 n1 n2 n3 n3 n2 n2 n1 n1 n1 n1 n1 n1 n1 n1 (fun _ _ _ _ => n0)
    n2 n2 n2 n2 n2 n2 n1 n1 pas dsts h1
public theorem armOpAddrScr_pureB {scr sa sig rs} {code : OpCode sig rs}
    {pas dsts vh ci cl scr' sa'}
    (h : armOpAddrScr scr sa code pas dsts vh = some (ci, cl, scr', sa')) : PureB ci := by
  delta armOpAddrScr at h; cases hf : armOpAddrScrFast? scr sa code pas dsts vh with
  | some res => rw [hf] at h; exact armOpAddrScrFast?_pure hf h
  | none =>
    rw [hf] at h; rcases Option.map_eq_some_iff.mp h with ⟨⟨_, _⟩, h1, h2⟩
    rcases Prod.mk.inj h2 with ⟨rfl, _⟩; exact PureB.of_emitCleanPair h1 (fun _ _ => armOpIns_pure)
public theorem armOpScr_pureB {scr sig rs} {code : OpCode sig rs} {pas dsts vh ci cl scr'}
    (h : armOpScr scr code pas dsts vh = some (ci, cl, scr')) : PureB ci := by
  rcases Option.map_eq_some_iff.mp h with ⟨⟨_, _, _, _⟩, h1, h2⟩
  rcases Prod.mk.inj h2 with ⟨rfl, _⟩; exact armOpAddrScr_pureB h1
public theorem armOp_pureB {sig rs} {code : OpCode sig rs} {pas dsts vh ci cl}
    (h : armOp code pas dsts vh = some (ci, cl)) : PureB ci :=
  PureB.of_emitCleanPair h (fun _ _ => armOpIns_pure)
public theorem armMulAdd_pureB {w isSub rn rm ra rd c cl}
    (h : armMulAdd w isSub rn rm ra rd = some (c, cl)) : PureB c := by
  obtain ⟨ci, hci, rfl⟩ := emitCleanPair_eq_some.mp h; dsimp only [armMulAddIns] at hci
  by_cases hwBad : (!(w == 32 || w == 64)) = true
  · rw [ite_eq_left hwBad] at hci; exact (none_ne_some hci).elim
  · rw [ite_eq_right hwBad] at hci
    cases rn with | SP => exact (none_ne_some hci).elim | reg _ =>
    cases rm with | SP => exact (none_ne_some hci).elim | reg _ =>
    cases ra with | SP => exact (none_ne_some hci).elim | reg _ =>
    cases rd with | SP => exact (none_ne_some hci).elim | reg _ =>
    rcases Prod.mk.inj (Option.some.inj hci) with ⟨rfl, rfl⟩
    cases isSub <;> exact (PureIns.single rfl).emitClean (by decide)
public theorem armBitfieldHook_pureB {op w rn lsb width rd c cl}
    (h : armBitfieldHook op w rn lsb width rd = some (c, cl)) : PureB c :=
  BitfieldPureB_imp_PureB (armBitfield?_pureB h)
public theorem armSelectExtHook_pureB {isInv n pc ra rb opFirst rd c cl}
    (h : armSelectExtHook isInv n pc ra rb opFirst rd = some (c, cl)) : PureB c :=
  armSelectExt_pure h
public theorem armShiftInvAluHook_pureB {w} {code : OpCode [.bits w, .bits w] [.bits w]}
    {ra rb sh n rd c cl} (h : armShiftInvAluHook w code ra rb sh n rd = some (c, cl)) : PureB c :=
  armShiftedInvBitwise_pure (armShiftInvAluHook_eq_some h)
public theorem armShiftTest_pureB {neg w ra rb sh n lhsShift pd c cl}
    (h : armShiftTest neg w ra rb sh n lhsShift pd = some (c, cl)) : PureB c :=
  armShiftedTest_pure h
public theorem armShiftCmnZero_pureB {o w ra rb sh n lhsShift pd c cl}
    (h : armShiftCmnZero o w ra rb sh n lhsShift pd = some (c, cl)) : PureB c :=
  armShiftedCmnZero_pure h
public theorem armCmnImmZero_pureB {o w ra imm pd c cl}
    (h : armCmnImmZero? o w ra imm pd = some (c, cl)) : PureB c :=
  armCmnImmZero_pure h
public theorem armShiftCmnNegEqNeHook_pureB {o w ra rb sh n lhsShiftNeg pd c cl}
    (h : armShiftCmnNegEqNeHook o w ra rb sh n lhsShiftNeg pd = some (c, cl)) : PureB c := by
  dsimp only [armShiftCmnNegEqNeHook] at h
  by_cases ho : (o == .eq || o == .ne) = true
  · rw [ite_eq_left ho] at h; exact armShiftedCmnNeg_pure h
  · rw [ite_eq_right ho] at h; exact (none_ne_some h).elim

end LeanQbe.T.Arm64
