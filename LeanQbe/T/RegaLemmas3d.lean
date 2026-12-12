module

public import LeanQbe.T.RegaLemmas3a
import LeanQbe.T.RegaProofKit

/-!
# `RegaLemmas` Part 3d: `tryFuseCmp_ok`, `tryLoadSext_ok`, and `normCmpOp_ok`
-/

set_option autoImplicit false

namespace LeanQbe.T
namespace Rega

section Lemmas
variable {T : Target} {host : T.mach.Host} {post : T.mach.State → Prop} {hints : T.toIsa.Hints}
  {s₀ : T.mach.MData} {ra : T.mach.Addr} {n : Nat} {Rf : Mem 64 → Prop}

private theorem shiftTestRun_ok {G : VCtx} {nv k w : Nat}
    {st : SymState T.toIsa} {s : T.mach.MData} {σ : List (BitVec 64)}
    {effCo : CmpOp} {u v : Nat} {vu vv : BitVec w} {lhsShift : Bool}
    {pd : PDst T.Reg T.VReg T.Cond .bool} {c : List T.Directive} {clob : FlagMask} {isZ : Bool}
    (hA : Agree T G nv st s σ) (heqNe : (effCo == .eq || effCo == .ne) = true)
    (hmu : ⟨.bits w, vu, u⟩ ∈ G) (hmv : ⟨.bits w, vv, v⟩ ∈ G)
    (hdg1 : ∀ r ∈ pd.gprs, r ∉ T.frame.scratch)
    (h : shiftTestRun T.toIsa st (effCo == .ne) w pd lhsShift u v = some (c, clob, isZ)) :
    T.mach.FallsTo T.gpr.condReads host k c (pd.gprs ++ T.frame.scratch) [] clob s
      (fun s' => T.mach.PDstHolds s' .bool pd (effCo.evalBits (vu &&& vv) 0#w) ∧
        (isZ = true → ∀ rd, pd = .gpr rd →
          AbiGprHolds (T.mach.getGpr s' rd) .bool (effCo.evalBits (vu &&& vv) 0#w)) ∧
        T.mach.mem s' = T.mach.mem s) post := by
  have hcoEq : (if effCo == .ne then CmpOp.ne else CmpOp.eq) = effCo := by
    cases effCo <;> simp at heqNe ⊢
  delta shiftTestRun at h
  obtain ⟨fn, hfn, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨⟨src, sh, kn⟩, hsh, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨ru, hru, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨rs, hrs, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨⟨c0, cl0⟩, hcall, heq⟩ := Option.map_eq_some_iff.mp h
  rcases heq with ⟨rfl, rfl, rfl⟩
  obtain ⟨vs, hms, rfl⟩ := asShiftOf?_ok hA.defs hsh hmv
  obtain ⟨hru_s, hru_g⟩ := findGprFor_ok hA hru
  obtain ⟨hrs_s, hrs_g⟩ := findGprFor_ok hA hrs
  have hvu := hru_g (.bits w) vu hmu
  have hvs := hrs_g (.bits w) vs hms
  cases lhsShift
  · simp only [Bool.false_eq_true, ↓reduceIte] at hcall
    refine (T.gprSpec.shiftTest_spec hfn hcall hru_s hrs_s hdg1 hvu hvs).conseq
      fun s' ⟨hpd, habi, _, hm⟩ _ => ?_
    simp only [Bool.false_eq_true, ↓reduceIte, hcoEq] at hpd habi
    exact ⟨hpd, habi, hm⟩
  · simp only [↓reduceIte] at hcall
    refine (T.gprSpec.shiftTest_spec hfn hcall hrs_s hru_s hdg1 hvs hvu).conseq
      fun s' ⟨hpd, habi, _, hm⟩ _ => ?_
    simp only [↓reduceIte, hcoEq, BitVec.and_comm] at hpd habi
    exact ⟨hpd, habi, hm⟩

private theorem tryShiftTestCmp_ok {G : VCtx} {nv k w : Nat}
    {st : SymState T.toIsa} {s : T.mach.MData} {σ : List (BitVec 64)}
    {effCo : CmpOp} {t : Nat} {vt : BitVec w}
    {pd : PDst T.Reg T.VReg T.Cond .bool} {c : List T.Directive} {clob : FlagMask} {isZ : Bool}
    (hA : Agree T G nv st s σ) (hmt : ⟨.bits w, vt, t⟩ ∈ G)
    (hdg1 : ∀ r ∈ pd.gprs, r ∉ T.frame.scratch)
    (h : tryShiftTestCmp T.toIsa st effCo w t pd = some (c, clob, isZ)) :
    T.mach.FallsTo T.gpr.condReads host k c (pd.gprs ++ T.frame.scratch) [] clob s
      (fun s' => T.mach.PDstHolds s' .bool pd (effCo.evalBits vt 0#w) ∧
        (isZ = true → ∀ rd, pd = .gpr rd →
          AbiGprHolds (T.mach.getGpr s' rd) .bool (effCo.evalBits vt 0#w)) ∧
        T.mach.mem s' = T.mach.mem s) post := by
  delta tryShiftTestCmp at h
  rega_peelF heqNe at h
  cases hdt : st.defs.find? t with
  | none => rw [hdt] at h; cases h
  | some df =>
    rw [hdt] at h
    cases df <;> try (cases h; done)
    rename_i w' x y
    dsimp only at h
    rega_peelF hw_n at h
    obtain rfl : w' = w := Nat.beq_eq.mp hw_n
    obtain ⟨vx, vy, hmx, hmy, rfl⟩ := (hA.defs t _ hdt).2 vt hmt
    rcases orElse_eq_some h with h1 | h2
    · exact shiftTestRun_ok hA heqNe hmx hmy hdg1 h1
    · refine (shiftTestRun_ok hA heqNe hmy hmx hdg1 h2).conseq fun s' ⟨hpd, habi, hm⟩ _ => ?_
      rw [BitVec.and_comm] at hpd habi
      exact ⟨hpd, habi, hm⟩

private theorem cmnSumShRun_ok {G : VCtx} {nv k w : Nat}
    {st : SymState T.toIsa} {s : T.mach.MData} {σ : List (BitVec 64)}
    {effCo : CmpOp} {u v : Nat} {vu vv : BitVec w} {lhsShift : Bool}
    {pd : PDst T.Reg T.VReg T.Cond .bool} {c : List T.Directive} {clob : FlagMask} {isZ : Bool}
    (hA : Agree T G nv st s σ) (hmu : ⟨.bits w, vu, u⟩ ∈ G) (hmv : ⟨.bits w, vv, v⟩ ∈ G)
    (hdg1 : ∀ r ∈ pd.gprs, r ∉ T.frame.scratch)
    (h : cmnSumShRun T.toIsa st effCo w pd lhsShift u v = some (c, clob, isZ)) :
    T.mach.FallsTo T.gpr.condReads host k c (pd.gprs ++ T.frame.scratch) [] clob s
      (fun s' => T.mach.PDstHolds s' .bool pd (effCo.evalBits (vu + vv) 0#w) ∧
        (isZ = true → ∀ rd, pd = .gpr rd →
          AbiGprHolds (T.mach.getGpr s' rd) .bool (effCo.evalBits (vu + vv) 0#w)) ∧
        T.mach.mem s' = T.mach.mem s) post := by
  delta cmnSumShRun at h
  obtain ⟨fn, hfn, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨⟨src, sh, kn⟩, hsh, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨ru, hru, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨rs, hrs, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨⟨c0, cl0⟩, hcall, heq⟩ := Option.map_eq_some_iff.mp h
  rcases heq with ⟨rfl, rfl, rfl⟩
  obtain ⟨vs, hms, rfl⟩ := asShiftOf?_ok hA.defs hsh hmv
  obtain ⟨hru_s, hru_g⟩ := findGprFor_ok hA hru
  obtain ⟨hrs_s, hrs_g⟩ := findGprFor_ok hA hrs
  have hvu := hru_g (.bits w) vu hmu
  have hvs := hrs_g (.bits w) vs hms
  cases lhsShift
  · simp only [Bool.false_eq_true, ↓reduceIte] at hcall
    refine (T.gprSpec.shiftCmnZero_spec hfn hcall hru_s hrs_s hdg1 hvu hvs).conseq
      fun s' ⟨hpd, habi, _, hm⟩ _ => ?_
    simp only [Bool.false_eq_true, ↓reduceIte] at hpd habi
    exact ⟨hpd, habi, hm⟩
  · simp only [↓reduceIte] at hcall
    refine (T.gprSpec.shiftCmnZero_spec hfn hcall hrs_s hru_s hdg1 hvs hvu).conseq
      fun s' ⟨hpd, habi, _, hm⟩ _ => ?_
    simp only [↓reduceIte, BitVec.add_comm] at hpd habi
    exact ⟨hpd, habi, hm⟩

private theorem cmnSumVarGo_ok {G : VCtx} {nv k w : Nat}
    {st : SymState T.toIsa} {s : T.mach.MData} {σ : List (BitVec 64)}
    {effCo : CmpOp} {x y sh0 : Nat} {vx vy : BitVec w}
    {pd : PDst T.Reg T.VReg T.Cond .bool} {c : List T.Directive} {clob : FlagMask} {isZ : Bool}
    (hA : Agree T G nv st s σ) (hmx : ⟨.bits w, vx, x⟩ ∈ G) (hmy : ⟨.bits w, vy, y⟩ ∈ G)
    (hdg1 : ∀ r ∈ pd.gprs, r ∉ T.frame.scratch)
    (h : cmnSumVarGo T.toIsa st effCo w x y sh0 pd = some (c, clob, isZ)) :
    T.mach.FallsTo T.gpr.condReads host k c (pd.gprs ++ T.frame.scratch) [] clob s
      (fun s' => T.mach.PDstHolds s' .bool pd (effCo.evalBits (vx + (vy <<< sh0)) 0#w) ∧
        (isZ = true → ∀ rd, pd = .gpr rd →
          AbiGprHolds (T.mach.getGpr s' rd) .bool (effCo.evalBits (vx + (vy <<< sh0)) 0#w)) ∧
        T.mach.mem s' = T.mach.mem s) post := by
  delta cmnSumVarGo at h
  cases hsh0_b : Nat.beq sh0 0 <;> rw [hsh0_b] at h <;> dsimp only [Bool.not_false,
      Bool.not_true, Bool.false_eq_true, ite_true, ite_false] at h
  · rega_peelF _ at h
    obtain ⟨fn, hfn, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨rx, hrx, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨ry, hry, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨⟨c0, cl0⟩, hcall, heq⟩ := Option.map_eq_some_iff.mp h
    rcases heq with ⟨rfl, rfl, rfl⟩
    obtain ⟨hrx_s, hrx_g⟩ := findGprFor_ok hA hrx
    obtain ⟨hry_s, hry_g⟩ := findGprFor_ok hA hry
    refine (T.gprSpec.shiftCmnZero_spec hfn hcall hrx_s hry_s hdg1
      (hrx_g (.bits w) vx hmx) (hry_g (.bits w) vy hmy)).conseq
      fun s' ⟨hpd, habi, _, hm⟩ _ => ?_
    simp only [AluShift.eval, Bool.false_eq_true, ↓reduceIte] at hpd habi
    exact ⟨hpd, habi, hm⟩
  · have hsh0 : sh0 = 0 := Nat.beq_eq.mp hsh0_b
    rw [hsh0, BitVec.shiftLeft_zero]
    rcases orElse_eq_some h with h1 | h
    · exact cmnSumShRun_ok hA hmx hmy hdg1 h1
    rcases orElse_eq_some h with h2 | h3
    · refine (cmnSumShRun_ok hA hmy hmx hdg1 h2).conseq fun s' ⟨hpd, habi, hm⟩ _ => ?_
      rw [BitVec.add_comm] at hpd habi
      exact ⟨hpd, habi, hm⟩
    · obtain ⟨fn, hfn, h3⟩ := Option.bind_eq_some_iff.mp h3
      obtain ⟨rx, hrx, h3⟩ := Option.bind_eq_some_iff.mp h3
      obtain ⟨ry, hry, h3⟩ := Option.bind_eq_some_iff.mp h3
      obtain ⟨⟨c0, cl0⟩, hcall, heq⟩ := Option.map_eq_some_iff.mp h3
      rcases heq with ⟨rfl, rfl, rfl⟩
      obtain ⟨hrx_s, hrx_g⟩ := findGprFor_ok hA hrx
      obtain ⟨hry_s, hry_g⟩ := findGprFor_ok hA hry
      refine (T.gprSpec.shiftCmnZero_spec hfn hcall hrx_s hry_s hdg1
        (hrx_g (.bits w) vx hmx) (hry_g (.bits w) vy hmy)).conseq
        fun s' ⟨hpd, habi, _, hm⟩ _ => ?_
      simp only [AluShift.eval, Bool.false_eq_true, ↓reduceIte, BitVec.shiftLeft_zero] at hpd habi
      exact ⟨hpd, habi, hm⟩

private theorem cmnImmGo_ok {G : VCtx} {nv k w : Nat}
    {st : SymState T.toIsa} {s : T.mach.MData} {σ : List (BitVec 64)}
    {effCo : CmpOp} {x : Nat} {vx cImm : BitVec w}
    {pd : PDst T.Reg T.VReg T.Cond .bool} {c : List T.Directive} {clob : FlagMask} {isZ : Bool}
    (hA : Agree T G nv st s σ) (hmx : ⟨.bits w, vx, x⟩ ∈ G)
    (hdg1 : ∀ r ∈ pd.gprs, r ∉ T.frame.scratch)
    (h : cmnImmGo T.toIsa st effCo w x cImm pd = some (c, clob, isZ)) :
    T.mach.FallsTo T.gpr.condReads host k c (pd.gprs ++ T.frame.scratch) [] clob s
      (fun s' => T.mach.PDstHolds s' .bool pd (effCo.evalBits (vx + cImm) 0#w) ∧
        (isZ = true → ∀ rd, pd = .gpr rd →
          AbiGprHolds (T.mach.getGpr s' rd) .bool (effCo.evalBits (vx + cImm) 0#w)) ∧
        T.mach.mem s' = T.mach.mem s) post := by
  delta cmnImmGo at h
  obtain ⟨fn, hfn, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨rx, hrx, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨⟨c0, cl0⟩, hcall, heq⟩ := Option.map_eq_some_iff.mp h
  rcases heq with ⟨rfl, rfl, rfl⟩
  obtain ⟨hrx_s, hrx_g⟩ := findGprFor_ok hA hrx
  exact (T.gprSpec.cmnImmZero_spec hfn hcall hrx_s hdg1 (hrx_g (.bits w) vx hmx)).conseq
    fun s' ⟨hpd, habi, _, hm⟩ _ => ⟨hpd, habi, hm⟩

private theorem tryCmnZeroCmp_ok {G : VCtx} {nv k w : Nat}
    {st : SymState T.toIsa} {s : T.mach.MData} {σ : List (BitVec 64)}
    {effCo : CmpOp} {t : Nat} {vt : BitVec w}
    {pd : PDst T.Reg T.VReg T.Cond .bool} {c : List T.Directive} {clob : FlagMask} {isZ : Bool}
    (hA : Agree T G nv st s σ) (hmt : ⟨.bits w, vt, t⟩ ∈ G)
    (hdg1 : ∀ r ∈ pd.gprs, r ∉ T.frame.scratch)
    (h : tryCmnZeroCmp T.toIsa st effCo w t pd = some (c, clob, isZ)) :
    T.mach.FallsTo T.gpr.condReads host k c (pd.gprs ++ T.frame.scratch) [] clob s
      (fun s' => T.mach.PDstHolds s' .bool pd (effCo.evalBits vt 0#w) ∧
        (isZ = true → ∀ rd, pd = .gpr rd →
          AbiGprHolds (T.mach.getGpr s' rd) .bool (effCo.evalBits vt 0#w)) ∧
        T.mach.mem s' = T.mach.mem s) post := by
  delta tryCmnZeroCmp at h
  cases hdt : st.defs.find? t with
  | none => rw [hdt] at h; cases h
  | some df =>
    rw [hdt] at h
    cases df <;> try (cases h; done)
    · rename_i x c64
      dsimp only at h; rega_peelF hw_b at h
      obtain rfl : w = 64 := Nat.beq_eq.mp hw_b
      obtain ⟨vx, hmx, rfl⟩ := (hA.defs t _ hdt).2.1 vt hmt
      simpa using cmnImmGo_ok hA hmx hdg1 h
    · rename_i x y sh d
      dsimp only at h; rega_peelF hc at h
      have ⟨hw64, hd0⟩ : w = 64 ∧ d = 0#64 := by
        simpa [Bool.and_eq_true, Nat.beq_eq, beq_iff_eq] using hc
      cases hw64; subst hd0
      obtain ⟨vx, vy, hmx, hmy, rfl⟩ := (hA.defs t _ hdt).1 vt hmt
      simpa using cmnSumVarGo_ok hA hmx hmy hdg1 h
    · rename_i w' op x y
      cases op <;> try (cases h; done)
      dsimp only at h; rega_peelF hw_b at h
      obtain rfl : w' = w := Nat.beq_eq.mp hw_b
      obtain ⟨vx, vy, hmx, hmy, rfl⟩ := (hA.defs t _ hdt).2 vt hmt
      simpa [RmwOp.eval] using cmnSumVarGo_ok hA hmx hmy hdg1 h
    · rename_i w' op x c64
      cases op <;> try (cases h; done)
      dsimp only at h; rega_peelF hw_b at h
      obtain rfl : w' = w := Nat.beq_eq.mp hw_b
      obtain ⟨vx, hmx, rfl⟩ := (hA.defs t _ hdt).2 vt hmt
      simpa [RmwOp.eval] using cmnImmGo_ok hA hmx hdg1 h

private theorem cmnNegRun_ok {G : VCtx} {nv k w : Nat}
    {st : SymState T.toIsa} {s : T.mach.MData} {σ : List (BitVec 64)}
    {co : CmpOp} {other negV : Nat} {vo vneg : BitVec w} {lhsNeg : Bool}
    {pd : PDst T.Reg T.VReg T.Cond .bool} {c : List T.Directive} {clob : FlagMask} {isZ : Bool}
    (hA : Agree T G nv st s σ) (hmo : ⟨.bits w, vo, other⟩ ∈ G) (hmn : ⟨.bits w, vneg, negV⟩ ∈ G)
    (hdg1 : ∀ r ∈ pd.gprs, r ∉ T.frame.scratch)
    (h : cmnNegRun T.toIsa st co w pd lhsNeg other negV = some (c, clob, isZ)) :
    let res := co.evalBits (if lhsNeg then vneg else vo) (if lhsNeg then vo else vneg)
    T.mach.FallsTo T.gpr.condReads host k c (pd.gprs ++ T.frame.scratch) [] clob s
      (fun s' => T.mach.PDstHolds s' .bool pd res ∧
        (isZ = true → ∀ rd, pd = .gpr rd → AbiGprHolds (T.mach.getGpr s' rd) .bool res) ∧
        T.mach.mem s' = T.mach.mem s) post := by
  delta cmnNegRun at h
  rega_peelF hco_n at h
  have ho : co = .eq ∨ co = .ne := by cases co <;> simp at hco_n ⊢
  obtain ⟨fn, hfn, h⟩ := Option.bind_eq_some_iff.mp h
  dsimp only at h
  cases hdn : st.defs.find? negV with
  | none => rw [hdn] at h; cases h
  | some df =>
    rw [hdn] at h
    cases df <;> try (cases h; done)
    rename_i w' u
    dsimp only at h
    rega_peelF hw_n at h
    have hwEq : w' = w := Nat.beq_eq.mp hw_n; subst w'
    obtain ⟨vu, hmu, rfl⟩ := (hA.defs negV _ hdn).2 vneg hmn
    have hshOk : ∃ src sh kn,
        (asShiftOf? st.defs w u).getD (u, .lsl, 0) = (src, sh, kn) ∧
        ∃ vs : BitVec w, ⟨.bits w, vs, src⟩ ∈ G ∧ vu = sh.eval vs kn := by
      cases hsh : asShiftOf? st.defs w u with
      | none => exact ⟨u, .lsl, 0, rfl, vu, hmu, (BitVec.shiftLeft_zero vu).symm⟩
      | some p =>
        rcases p with ⟨src, sh, kn⟩
        obtain ⟨vs, hms, heq⟩ := asShiftOf?_ok hA.defs hsh hmu
        exact ⟨src, sh, kn, rfl, vs, hms, heq⟩
    obtain ⟨src, sh, kn, hgetD, vs, hms, rfl⟩ := hshOk
    rw [hgetD] at h; dsimp only at h
    cases hkn : Nat.blt kn w <;>
      simp only [hkn, Bool.not_true, Bool.not_false, Bool.false_eq_true, ↓reduceIte] at h
    case false => rega_absurd h
    case true =>
    obtain ⟨ro, hro, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨rs, hrs, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨⟨c0, cl0⟩, hcall, heq⟩ := Option.map_eq_some_iff.mp h
    rcases heq with ⟨rfl, rfl, rfl⟩
    obtain ⟨hro_s, hro_g⟩ := findGprFor_ok hA hro
    obtain ⟨hrs_s, hrs_g⟩ := findGprFor_ok hA hrs
    have hvo := hro_g (.bits w) vo hmo
    have hvs := hrs_g (.bits w) vs hms
    cases lhsNeg
    · simp only [Bool.false_eq_true, ↓reduceIte] at hcall ⊢
      refine (T.gprSpec.shiftCmnNegEqNe_spec ho hfn hcall hro_s hrs_s hdg1 hvo hvs).conseq
        fun s' ⟨hpd, habi, hm⟩ _ => ?_
      simp only [Bool.false_eq_true, ↓reduceIte] at hpd habi
      exact ⟨hpd, habi, hm⟩
    · simp only [↓reduceIte] at hcall ⊢
      refine (T.gprSpec.shiftCmnNegEqNe_spec ho hfn hcall hrs_s hro_s hdg1 hvs hvo).conseq
        fun s' ⟨hpd, habi, hm⟩ _ => ?_
      simp only [↓reduceIte] at hpd habi
      exact ⟨hpd, habi, hm⟩

private theorem tryExtFuseCmp_ok {G : VCtx} {nv k w : Nat}
    {st : SymState T.toIsa} {s : T.mach.MData} {σ : List (BitVec 64)}
    {co : CmpOp} {a₁ b₁ : Arg Val (.bits w)} {a b : Arg VNat (.bits w)}
    {pd : PDst T.Reg T.VReg T.Cond .bool} {c : List T.Directive} {clob : FlagMask} {isZ : Bool}
    (hA : Agree T G nv st s σ) (ha : ArgRel G (.bits w) a₁ a) (hb : ArgRel G (.bits w) b₁ b)
    (hdg1 : ∀ r ∈ pd.gprs, r ∉ T.frame.scratch)
    (h : tryExtFuseCmp T.toIsa st co w a b pd = some (c, clob, isZ)) :
    T.mach.FallsTo T.gpr.condReads host k c (pd.gprs ++ T.frame.scratch) [] clob s
      (fun s' => T.mach.PDstHolds s' .bool pd (co.evalBits a₁.val b₁.val) ∧
        (isZ = true → ∀ rd, pd = .gpr rd →
          AbiGprHolds (T.mach.getGpr s' rd) .bool (co.evalBits a₁.val b₁.val)) ∧
        T.mach.mem s' = T.mach.mem s) post := by
  delta tryExtFuseCmp at h
  rega_peelF _ at h
  cases a with
  | var t =>
    cases b with
    | imm c0 =>
      dsimp only at h
      rega_peelF hc0_b at h
      have hc0 := beq_iff_eq.mp hc0_b; subst hc0
      cases ha with | var hmt => cases hb with | imm =>
      dsimp only [Arg.val]
      rcases orElse_eq_some h with h1 | h2
      · exact tryShiftTestCmp_ok hA hmt hdg1 h1
      · exact tryCmnZeroCmp_ok hA hmt hdg1 h2
    | var y =>
      dsimp only at h
      cases ha with | var hmx => cases hb with | var hmy =>
      dsimp only [Arg.val]
      rcases orElse_eq_some h with h1 | h2
      · simpa using cmnNegRun_ok hA hmx hmy hdg1 h1
      · simpa using cmnNegRun_ok hA hmy hmx hdg1 h2
  | imm c0 =>
    cases b with
    | imm _ => cases h
    | var t =>
      dsimp only at h
      rega_peelF hc0_b at h
      have hc0 := beq_iff_eq.mp hc0_b; subst hc0
      cases ha with | imm => cases hb with | var hmt =>
      dsimp only [Arg.val]
      rw [← CmpOp.swap_evalBits]
      rcases orElse_eq_some h with h1 | h2
      · exact tryShiftTestCmp_ok hA hmt hdg1 h1
      · exact tryCmnZeroCmp_ok hA hmt hdg1 h2

private theorem tryFuseCmp_tag {I : Isa} {st : SymState I} {vh : VariantHint}
    {sig ts : List Ty} {code : OpCode sig ts} {args : Tup (Arg VNat) sig}
    {dsts : Tup (PDst I.Reg I.VReg I.Cond) ts}
    {res : List I.Directive × FlagMask × Option FlagFact × Option I.Cond × Bool ×
      List (I.Reg × BitVec 64) × Option (ScrAddr I.Reg)}
    (h : tryFuseCmp I st vh code args dsts = some res) : opTag code = 12 := by
  revert h; cases code <;> intro h <;> first | rfl | rega_absurd h

private theorem tryFuseCmp_wrap {G : VCtx} {nv k w : Nat} {co : CmpOp}
    {a₁ b₁ : Arg Val (.bits w)} {pd : PDst T.Reg T.VReg T.Cond .bool}
    {P : Tup Val [.bool] → Prop} {c : List T.Directive} {clob : FlagMask}
    {flPost : Option FlagFact} {ex : Option T.Cond} {isZ : Bool}
    {scrOut : List (T.Reg × BitVec 64)} {saOut : Option (ScrAddr T.Reg)} {s : T.mach.MData}
    (hP : P (co.evalBits a₁.val b₁.val, ())) {bval : Bool}
    (heq : bval = co.evalBits a₁.val b₁.val)
    (hft : T.mach.FallsTo T.gpr.condReads host k c (pd.gprs ++ T.frame.scratch) [] clob s
      (fun s' => T.mach.PDstHolds s' .bool pd bval ∧
        (isZ = true → ∀ rd, pd = .gpr rd → AbiGprHolds (T.mach.getGpr s' rd) .bool bval) ∧
        FlagFactOk T G s' flPost ∧ FlagFactScope nv flPost ∧
        (∀ cc, ex = some cc → T.mach.evalCond s' cc = bval) ∧
        T.mach.mem s' = T.mach.mem s ∧ ScrOk T.mach T.frame.scratch scrOut s' ∧
        ScrAddrOk T.mach T.frame.scratch T.gpr.scrAddrReg? (killScrAddr pd.gprs saOut) s') post) :
    T.mach.FallsTo T.gpr.condReads host k c
      (tupDstGprs (ts := [.bool]) (pd, ()) ++ T.frame.scratch) [] clob s
      (fun s' => (∃ rvs, P rvs ∧ TRel (T.mach.PDstHolds s') (as := [.bool]) (pd, ()) rvs ∧
          (isZ = true → ∀ {t0} {ht : [Ty.bool] = [t0]} {rd},
            @Eq (Tup (PDst T.Reg T.VReg T.Cond) [Ty.bool]) (pd, ()) (ht ▸ (.gpr rd, ())) →
            AbiGprHolds (T.mach.getGpr s' rd) t0 (ht ▸ rvs).1) ∧
          (∀ cc, ex = some cc → ∃ (ht : [Ty.bool] = [.bool]) (b : Bool),
            rvs = ht ▸ (b, ()) ∧ T.mach.evalCond s' cc = b)) ∧
        FlagFactOk T G s' flPost ∧ FlagFactScope nv flPost ∧
        T.mach.mem s' = T.mach.mem s ∧ ScrOk T.mach T.frame.scratch scrOut s' ∧
        ScrAddrOk T.mach T.frame.scratch T.gpr.scrAddrReg?
          (killScrAddr (tupDstGprs (ts := [.bool]) (pd, ())) saOut) s') post := by
  intro hc hkont
  refine hft hc fun s' ⟨hd, hzb, hfo, hfl, hex, hms, hscr, hsa⟩ hfr =>
    hkont s' ⟨⟨(co.evalBits a₁.val b₁.val, ()), hP, .cons (heq ▸ hd) .nil,
      (fun hiz {t0} ht {rd} hrd => by
        obtain rfl : Ty.bool = t0 := (List.cons.inj ht).1
        have hpd : pd = .gpr rd := (Prod.mk.inj hrd).1
        exact heq ▸ hzb hiz rd hpd),
      fun cc hcc => ⟨rfl, _, rfl, heq ▸ hex cc hcc⟩⟩, hfo, hfl, hms, hscr, by
        simpa [tupDstGprs] using hsa⟩
      (by simpa [tupDstGprs] using hfr)

public theorem tryFuseCmp_ok {zl : Bool} {G : VCtx} {nv k : Nat} {vh : VariantHint}
    {st : SymState T.toIsa} {s : T.mach.MData} {σ : List (BitVec 64)} {m : Mem 64}
    {sig ts : List Ty} {code : OpCode sig ts} {args₁ : Tup (Arg Val) sig}
    {args : Tup (Arg VNat) sig} {dsts : Tup (PDst T.Reg T.VReg T.Cond) ts}
    {P : Tup Val ts → Prop} {c : List T.Directive} {clob : FlagMask}
    {flPost : Option FlagFact} {ex : Option T.Cond} {isZ : Bool}
    {scrOut : List (T.Reg × BitVec 64)} {saOut : Option (ScrAddr T.Reg)}
    (hA : Agree T G nv st s σ) (hI : Inv T hints s₀ ra n Rf m s σ zl)
    (hM : MemDefsOk G m nv st.memDefs) (hargs : TRel (ArgRel G) args₁ args)
    (hdg : ∀ r ∈ tupDstGprs dsts, r ∉ T.frame.scratch) (hwp : code.wp (vals args₁) P)
    (h : tryFuseCmp T.toIsa st vh code args dsts =
      some (c, clob, flPost, ex, isZ, scrOut, saOut)) :
    T.mach.FallsTo T.gpr.condReads host k c (tupDstGprs dsts ++ T.frame.scratch) [] clob s
      (fun s' => (∃ rvs, P rvs ∧ TRel (T.mach.PDstHolds s') dsts rvs ∧
          (isZ = true → ∀ {t0} {ht : ts = [t0]} {rd}, dsts = ht ▸ (.gpr rd, ()) →
            AbiGprHolds (T.mach.getGpr s' rd) t0 (ht ▸ rvs).1) ∧
          (∀ cc, ex = some cc → ∃ (ht : ts = [.bool]) (b : Bool),
            rvs = ht ▸ (b, ()) ∧ T.mach.evalCond s' cc = b)) ∧
        FlagFactOk T G s' flPost ∧ FlagFactScope nv flPost ∧
        T.mach.mem s' = T.mach.mem s ∧ ScrOk T.mach T.frame.scratch scrOut s' ∧
        ScrAddrOk T.mach T.frame.scratch T.gpr.scrAddrReg?
          (killScrAddr (tupDstGprs dsts) saOut) s') post := by
  cases code using OpCode.cases_cmp with
  | other _ hne => rw [tryFuseCmp_tag h] at hne; cases hne
  | cmp co ty mty hm =>
  cases ty with
  | bits w =>
    cases mty with
    | bool =>
      rcases args with ⟨a, b, ⟨⟩⟩
      rcases args₁ with ⟨a₁, b₁, ⟨⟩⟩
      rcases dsts with ⟨pd, ⟨⟩⟩
      cases hargs with | cons ha hb => cases hb with | cons hb _ =>
      have hdg1 : ∀ r ∈ pd.gprs, r ∉ T.frame.scratch := fun r hr =>
        hdg r (by simpa [tupDstGprs] using hr)
      have hP : P (co.evalBits a₁.val b₁.val, ()) := by
        simpa [OpCode.wp_cmp, vals, liftCmp] using hwp
      delta tryFuseCmp at h
      dsimp only at h
      rega_peelF hwn at h
      have hw : w ≤ 64 := Nat.ble_eq.mp hwn
      rcases orElse_eq_some h with ht | h
      · rega_peelF hco at ht
        have hcoEq : (if co == .ne then CmpOp.ne else CmpOp.eq) = co := by
          cases co <;> simp at hco ⊢
        obtain ⟨⟨c0, cl0, scr0⟩, ht', he⟩ := Option.map_eq_some_iff.mp ht
        simp only [Prod.mk.injEq] at he
        rcases he with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
        cases a with
        | var t =>
          cases b with
          | imm c0 =>
            dsimp only at ht'; rega_peelF hc0 at ht'
            have hc0' : c0 = 0#w := beq_iff_eq.mp hc0
            cases ha with | var hmt => cases hb with | imm =>
            refine tryFuseCmp_wrap hP ?_
              ((tryTestFuse_ok hA hI hM hmt hdg1 ht').conseq
                fun s' ⟨h1, hzb, h2, h3, hsc⟩ hfr =>
                  ⟨h1, hzb, hA.flags_ok.kill hfr, hA.flags_lt.kill, h2, h3,
                    hsc, by simp [killScrAddr, ScrAddrOk]⟩)
            rw [hcoEq, hc0']; rfl
          | var _ => cases ht'
        | imm c0 =>
          cases b with
          | var t =>
            dsimp only at ht'; rega_peelF hc0 at ht'
            have hc0' : c0 = 0#w := beq_iff_eq.mp hc0
            cases ha with | imm => cases hb with | var hmt =>
            refine tryFuseCmp_wrap hP ?_
              ((tryTestFuse_ok hA hI hM hmt hdg1 ht').conseq
                fun s' ⟨h1, hzb, h2, h3, hsc⟩ hfr =>
                  ⟨h1, hzb, hA.flags_ok.kill hfr, hA.flags_lt.kill, h2, h3,
                    hsc, by simp [killScrAddr, ScrAddrOk]⟩)
            rw [hcoEq, ← CmpOp.swap_evalBits]
            cases co <;> (dsimp only [CmpOp.swap]; simp [hc0'] at hco ⊢)
          | imm _ => cases ht'
      rcases orElse_eq_some h with he | hm'
      · cases a with
        | var t =>
          cases b with
          | imm ci =>
            cases ha with | var hmt => cases hb with | imm =>
            exact tryFuseCmp_wrap hP rfl (tryExtCmp_ok hw hA hI hM hmt hdg1 he)
          | var t2 =>
            cases ha with | var hmt1 => cases hb with | var hmt2 =>
            exact tryFuseCmp_wrap hP rfl (tryExtCmp2_ok hw hA hI hM hmt1 hmt2 hdg1 he)
        | imm ci =>
          cases b with
          | var t =>
            cases ha with | imm => cases hb with | var hmt =>
            exact tryFuseCmp_wrap hP (CmpOp.swap_evalBits co _ _)
              (tryExtCmp_ok hw hA hI hM hmt hdg1 he)
          | imm _ => cases he
      · rcases orElse_eq_some hm' with hm | hsw
        · rcases orElse_eq_some hm with hm1 | hm2
          · cases a with
            | var x =>
              cases ha with | var hmx =>
              obtain ⟨⟨c0, cl0, scr0, sa0⟩, hcmv, hmap⟩ := Option.map_eq_some_iff.mp hm1
              simp only [Prod.mk.injEq] at hmap
              rcases hmap with ⟨hcEq, hclEq, hflEq, hexEq, rfl, hscrEq, hsaEq⟩
              exact tryFuseCmp_wrap hP rfl (tryCmpMemVarAddrScr_with_flags hw hA hI hM hmx hb hdg1
                (Option.map_eq_some_iff.mpr ⟨(c0, cl0, scr0, sa0), hcmv,
                  Prod.ext hcEq (Prod.ext hclEq (Prod.ext hflEq
                    (Prod.ext hexEq (Prod.ext hscrEq hsaEq))))⟩))
            | imm _ => cases hm1
          · cases b with
            | var y =>
              cases hb with | var hmy =>
              obtain ⟨⟨c0, cl0, scr0, sa0⟩, hcmv, hmap⟩ := Option.map_eq_some_iff.mp hm2
              simp only [Prod.mk.injEq] at hmap
              rcases hmap with ⟨hcEq, hclEq, hflEq, hexEq, rfl, hscrEq, hsaEq⟩
              exact tryFuseCmp_wrap hP (CmpOp.swap_evalBits co _ _)
                (tryCmpMemVarAddrScr_with_flags hw hA hI hM hmy ha hdg1
                  (Option.map_eq_some_iff.mpr ⟨(c0, cl0, scr0, sa0), hcmv,
                    Prod.ext hcEq (Prod.ext hclEq (Prod.ext hflEq
                      (Prod.ext hexEq (Prod.ext hscrEq hsaEq))))⟩))
            | imm _ => cases hm2
        · rcases orElse_eq_some hsw with hs | hwz
          · cases a with
            | var x =>
              cases b with
              | var y =>
                cases ha with | var hmx => cases hb with | var hmy =>
                obtain ⟨⟨c0, cl0, lhsShift⟩, hgo, hmap⟩ := Option.map_eq_some_iff.mp hs
                simp only [Prod.mk.injEq] at hmap
                rcases hmap with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
                refine tryFuseCmp_wrap hP rfl ?_
                dsimp only [Arg.val]
                cases pd <;> exact (shiftCmpGo_ok hw hA hmx hmy hdg1 hgo).conseq
                  fun s' ⟨h1, h2, h3, h4, h5, h6⟩ _ =>
                    ⟨h1, h2, h3, h4, h5, h6, scrOk_nil _ _ _, by simp [killScrAddr, ScrAddrOk]⟩
              | imm _ => cases hs
            | imm _ => cases hs
          · rcases orElse_eq_some hwz with hwz | hxf
            · obtain ⟨⟨c', cl', fl', ex', iz', scr'⟩, hwz', heq⟩ := Option.map_eq_some_iff.mp hwz
              simp only [Prod.mk.injEq] at heq
              rcases heq with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
              exact tryFuseCmp_wrap hP rfl ((tryWidenZextCmp_ok hA ha hb hdg1 hwz').conseq
                fun s' ⟨h1, h2, h3, h4, h5, h6, h7⟩ _ =>
                  ⟨h1, h2, h3, h4, h5, h6, h7, by simp [killScrAddr, ScrAddrOk]⟩)
            · obtain ⟨⟨c', cl', iz'⟩, hxf', heq⟩ := Option.map_eq_some_iff.mp hxf
              simp only [Prod.mk.injEq] at heq
              rcases heq with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
              exact tryFuseCmp_wrap hP rfl ((tryExtFuseCmp_ok hA ha hb hdg1 hxf').conseq
                fun s' ⟨h1, h2, h3⟩ hfr =>
                  ⟨h1, h2, hA.flags_ok.kill hfr, hA.flags_lt.kill, (fun _ h => nomatch h),
                    h3, scrOk_nil _ _ _, by simp [killScrAddr, ScrAddrOk]⟩)
    | _ => dsimp only [tryFuseCmp] at h; cases h
  | _ => dsimp only [tryFuseCmp] at h; cases h

private theorem signExtend_setWidth_le {w n : Nat} (x : BitVec w) (hn : n ≤ 64) :
    (x.signExtend 64).setWidth n = x.signExtend n := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_setWidth, BitVec.getLsbD_signExtend]
  simp [hi, show i < 64 by omega]

private theorem tryLoadSext_tag {I : Isa} {st : SymState I} {vh : VariantHint}
    {sig ts : List Ty} {code : OpCode sig ts} {args : Tup (Arg VNat) sig}
    {dsts : Tup (PDst I.Reg I.VReg I.Cond) ts}
    {res : List I.Directive × FlagMask × List (I.Reg × BitVec 64) × Option (ScrAddr I.Reg)}
    (h : tryLoadSext I st vh code args dsts = some res) : opTag code = 15 := by
  revert h; cases code <;> intro h <;> first | rfl | rega_absurd h

public theorem tryLoadSext_ok {zl : Bool} {G : VCtx} {nv k : Nat} {vh : VariantHint}
    {st : SymState T.toIsa} {s : T.mach.MData} {σ : List (BitVec 64)} {m : Mem 64}
    {sig ts : List Ty} {code : OpCode sig ts} {args₁ : Tup (Arg Val) sig}
    {args : Tup (Arg VNat) sig} {dsts : Tup (PDst T.Reg T.VReg T.Cond) ts}
    {P : Tup Val ts → Prop} {c : List T.Directive} {clob : FlagMask}
    {scrOut : List (T.Reg × BitVec 64)} {saOut : Option (ScrAddr T.Reg)}
    (hA : Agree T G nv st s σ) (hI : Inv T hints s₀ ra n Rf m s σ zl)
    (hM : MemDefsOk G m nv st.memDefs) (hargs : TRel (ArgRel G) args₁ args)
    (hdg : ∀ r ∈ tupDstGprs dsts, r ∉ T.frame.scratch) (hwp : code.wp (vals args₁) P)
    (h : tryLoadSext T.toIsa st vh code args dsts = some (c, clob, scrOut, saOut)) :
    T.mach.FallsTo T.gpr.condReads host k c (tupDstGprs dsts ++ T.frame.scratch) [] clob s
      (fun s' => (∃ rvs, P rvs ∧ TRel (T.mach.PDstHolds s') dsts rvs) ∧
        T.mach.mem s' = T.mach.mem s ∧ ScrOk T.mach T.frame.scratch scrOut s' ∧
        ScrAddrOk T.mach T.frame.scratch T.gpr.scrAddrReg?
          (killScrAddr (tupDstGprs dsts) saOut) s') post := by
  cases code using OpCode.cases_sext with
  | other _ hne => rw [tryLoadSext_tag h] at hne; cases hne
  | sext m0 n0 =>
  rcases args with ⟨a, ⟨⟩⟩; rcases dsts with ⟨d0, ⟨⟩⟩
  cases a with
  | imm _ => dsimp only [tryLoadSext] at h; cases h
  | var x =>
    cases d0 with
    | vec _ => dsimp only [tryLoadSext] at h; cases h
    | gpr rd =>
      dsimp only [tryLoadSext] at h
      cases hmd : st.memDefs.find? x with
      | none => rw [hmd] at h; cases h
      | some p =>
        rw [hmd] at h
        rcases p with ⟨tm, addr⟩
        cases tm with
        | bits m' =>
          dsimp only at h
          rega_peelF hcond at h
          simp only [Bool.and_eq_true, Nat.beq_eq, Nat.ble_eq] at hcond
          obtain ⟨⟨rfl, _⟩, hn⟩ := hcond
          rcases args₁ with ⟨a₁, ⟨⟩⟩
          cases hargs with
          | cons ha₁ _ =>
            cases ha₁ with
            | var hmx =>
              rename_i vx
              obtain ⟨-, hlv0⟩ := hM x (.bits m') addr hmd
              obtain ⟨b₁, hb₁, hlv⟩ := hlv0 vx hmx
              have hrd : rd ∉ T.frame.scratch := hdg rd (by simp [tupDstGprs])
              dsimp only [OpCode.wp, vals, Arg.val] at hwp
              rcases orElse_eq_some h with hta | h
              · obtain ⟨fn, hfn, hta⟩ := Option.bind_eq_some_iff.mp hta
                obtain ⟨aa, hk1, hreg, hev⟩ := tryAddr_ok hA hb₁ hta
                have hlm : loadVal (T.mach.mem s) (.bits m') (aa.eval (T.mach.getGpr s)) =
                    some vx := by rw [hev]; exact loadVal_frame hI.2.2.2.1 hlv
                refine fun hinf kont => T.gprSpecExt.loadSextAddrScr_spec hfn hk1 hrd hreg
                  hA.scrConsts_ok hA.scrAddr_ok hlm hinf fun s' ⟨hg, hm, hscr, hsa⟩ hfr =>
                  kont s' ⟨⟨(vx.signExtend n0, ()), hwp,
                    TRel.cons ⟨hn, by rw [hg]; exact signExtend_setWidth_le vx hn⟩ .nil⟩,
                    hm, hscr, by simpa [tupDstGprs] using hsa⟩ ?_
                simpa [tupDstGprs] using hfr
              rcases orElse_eq_some h with htz | hfb
              · obtain ⟨fn, hfn, htz⟩ := Option.bind_eq_some_iff.mp htz
                obtain ⟨rb, ri, sc, disp, vb, vi, hk1, hrb, hri, hvb, hvi, hev⟩ :=
                  tryAddrZext_ok hA hb₁ htz
                have hlm : loadVal (T.mach.mem s) (.bits m')
                    (vb + (vi.setWidth 64 <<< sc.shift) + disp.toBitVec) = some vx := by
                  rw [hev]; exact loadVal_frame hI.2.2.2.1 hlv
                refine fun hinf kont => T.gprSpecExt.loadSextZextIdxAddrScr_spec hfn hk1 hrd
                  hrb hri hA.scrConsts_ok hA.scrAddr_ok hvb hvi hlm hinf
                  fun s' ⟨hg, hm, hscr, hsa⟩ hfr =>
                  kont s' ⟨⟨(vx.signExtend n0, ()), hwp,
                    TRel.cons ⟨hn, by rw [hg]; exact signExtend_setWidth_le vx hn⟩ .nil⟩,
                    hm, hscr, by simpa [tupDstGprs] using hsa⟩ ?_
                simpa [tupDstGprs] using hfr
              · obtain ⟨⟨c', cl'⟩, hfb', rfl, rfl, rfl, rfl⟩ := Option.map_eq_some_iff.mp hfb
                rcases orElse_eq_some hfb' with hta | htz
                · obtain ⟨aa, hk1, hreg, hev⟩ := tryAddr_ok hA hb₁ hta
                  have hlm : loadVal (T.mach.mem s) (.bits m') (aa.eval (T.mach.getGpr s)) =
                      some vx := by rw [hev]; exact loadVal_frame hI.2.2.2.1 hlv
                  refine fun hinf kont => T.gprSpec.loadSext_spec hk1 hrd hreg hlm hinf
                    fun s' ⟨hg, hm⟩ hfr => kont s' ⟨⟨(vx.signExtend n0, ()), hwp,
                      TRel.cons ⟨hn, by rw [hg]; exact signExtend_setWidth_le vx hn⟩ .nil⟩,
                      hm, scrOk_nil _ _ _, by simp [killScrAddr, ScrAddrOk]⟩ ?_
                  simpa [tupDstGprs] using hfr
                · obtain ⟨rb, ri, sc, disp, vb, vi, hk1, hrb, hri, hvb, hvi, hev⟩ :=
                    tryAddrZext_ok hA hb₁ htz
                  have hlm : loadVal (T.mach.mem s) (.bits m')
                      (vb + (vi.setWidth 64 <<< sc.shift) + disp.toBitVec) = some vx := by
                    rw [hev]; exact loadVal_frame hI.2.2.2.1 hlv
                  refine fun hinf kont => T.gprSpec.loadSextZextIdx_spec hk1 hrd hrb hri hvb hvi
                    hlm hinf fun s' ⟨hg, hm⟩ hfr => kont s' ⟨⟨(vx.signExtend n0, ()), hwp,
                      TRel.cons ⟨hn, by rw [hg]; exact signExtend_setWidth_le vx hn⟩ .nil⟩,
                      hm, scrOk_nil _ _ _, by simp [killScrAddr, ScrAddrOk]⟩ ?_
                  simpa [tupDstGprs] using hfr
        | _ => cases h

private theorem normCmpOp_cmp (I : Isa) (co : CmpOp) (n : Nat) (hpf : Ty.bool = (Ty.bits n).mask)
    (a b : Arg VNat (Ty.bits n)) (pd : PDst I.Reg I.VReg I.Cond Ty.bool) :
    normCmpOp (I := I) { code := .cmp co (.bits n) .bool hpf, args := (a, b, ()) } (pd, ()) =
    let (co', a', b') := normCmpExpr co n a b
    let ok := match pd with
      | .gpr _ => true
      | .flag cd => I.gpr.condOfCmp? co' == some cd
      | .vec _ => false
    if ok then { code := .cmp co' (.bits n) .bool hpf, args := (a', b', ()) }
    else { code := .cmp co (.bits n) .bool hpf, args := (a, b, ()) } := rfl

private theorem normCmpOp_non_cmp {I : Isa} {sig ts : List Ty} {code : OpCode sig ts}
    (args : Tup (Arg VNat) sig) (dsts : Tup (PDst I.Reg I.VReg I.Cond) ts)
    (htag : Nat.beq (opTag code) 12 = false) :
    normCmpOp (I := I) { code := code, args := args } dsts = { code := code, args := args } := by
  cases ts with
  | nil => rfl
  | cons t0 ts0 =>
    cases ts0 with
    | cons _ _ => cases t0 <;> rfl
    | nil =>
      cases t0 with
      | bits _ | float _ | pair _ _ => rfl
      | bool => cases code <;> first | rfl | cases htag

public theorem normCmpOp_ok {G : VCtx} {ts sig : List Ty} {code : OpCode sig ts}
    {args₁ : Tup (Arg Val) sig} {args : Tup (Arg VNat) sig}
    (hargs : TRel (ArgRel G) args₁ args) (dsts : Tup (PDst T.Reg T.VReg T.Cond) ts) :
    ∃ op₁N : Op Val ts,
      OpRel G op₁N (normCmpOp (I := T.toIsa) { code := code, args := args } dsts) ∧
      ∀ Q : Tup Val ts → Prop, code.wp (vals args₁) Q → op₁N.wp Q := by
  cases code using OpCode.cases_cmp with
  | other _ htag =>
    rw [normCmpOp_non_cmp args dsts htag]
    exact ⟨{ code := _, args := args₁ }, OpRel.mk _ hargs, fun _ h => h⟩
  | cmp co ty mty hpf =>
    cases mty with
    | bits _ | float _ | pair _ _ =>
      exact ⟨{ code := .cmp co ty _ hpf, args := args₁ }, OpRel.mk _ hargs, fun _ h => h⟩
    | bool =>
      cases ty with
      | float _ | bool | pair _ _ =>
        exact ⟨{ code := .cmp co _ .bool hpf, args := args₁ }, OpRel.mk _ hargs, fun _ h => h⟩
      | bits n =>
        rcases args with ⟨a, b, ⟨⟩⟩; rcases args₁ with ⟨a₁, b₁, ⟨⟩⟩
        rcases dsts with ⟨pd, ⟨⟩⟩
        cases hargs with | cons ha hb => cases hb with | cons hb _ =>
        have keepCmp : ∃ op₁N : Op Val [.bool],
            OpRel G op₁N { code := .cmp co (.bits n) .bool hpf, args := (a, b, ()) } ∧
            ∀ Q : Tup Val [.bool] → Prop,
              (OpCode.cmp co (.bits n) .bool hpf).wp (vals (a₁, b₁, ())) Q → op₁N.wp Q :=
          ⟨{ code := .cmp co (.bits n) .bool hpf, args := (a₁, b₁, ()) },
            .mk (.cmp co (.bits n) .bool hpf) (.cons ha (.cons hb .nil)), fun _ h => h⟩
        cases a with
        | var t =>
          cases b with
          | var y =>
            cases pd with
            | gpr _ | vec _ => rw [normCmpOp_cmp]; exact keepCmp
            | flag cd =>
              rw [normCmpOp_cmp]
              dsimp only [normCmpExpr]
              by_cases hcd : (T.gpr.condOfCmp? co == some cd) = true
              · simp [hcd]; exact keepCmp
              · simp [hcd]; exact keepCmp
          | imm c =>
            cases ha with | var hm => cases hb with | imm =>
            rename_i vt
            let mkNorm : ∃ op₁N : Op Val [.bool],
                OpRel G op₁N { code := .cmp (normCmpZero1 co c).1 (.bits n) .bool hpf,
                               args := (.var t, .imm (normCmpZero1 co c).2, ()) } ∧
                ∀ Q : Tup Val [.bool] → Prop,
                  (OpCode.cmp co (.bits n) .bool hpf).wp
                    (vals ((.var vt, .imm c, ()) : Tup (Arg Val) [.bits n, .bits n])) Q →
                  op₁N.wp Q :=
              ⟨{ code := .cmp (normCmpZero1 co c).1 (.bits n) .bool hpf,
                 args := (.var vt, .imm (normCmpZero1 co c).2, ()) },
                .mk (.cmp _ (.bits n) .bool hpf) (.cons (.var hm) (.cons (.imm _) .nil)),
                fun Q hQ => by
                  simpa [Op.wp, OpCode.wp_cmp, vals, liftCmp, Arg.val,
                    normCmpZero1_evalBits co vt c] using hQ⟩
            cases pd with
            | gpr _ => rw [normCmpOp_cmp]; exact mkNorm
            | vec _ => rw [normCmpOp_cmp]; exact keepCmp
            | flag cd =>
              rw [normCmpOp_cmp]
              dsimp only [normCmpExpr]
              by_cases hcd : (T.gpr.condOfCmp? (normCmpZero1 co c).1 == some cd) = true
              · simp [hcd]; exact mkNorm
              · simp [hcd]; exact keepCmp
        | imm c =>
          cases b with
          | imm d =>
            cases pd with
            | gpr _ | vec _ => rw [normCmpOp_cmp]; exact keepCmp
            | flag cd =>
              rw [normCmpOp_cmp]
              dsimp only [normCmpExpr]
              by_cases hcd : (T.gpr.condOfCmp? co == some cd) = true
              · simp [hcd]; exact keepCmp
              · simp [hcd]; exact keepCmp
          | var t =>
            cases ha with | imm => cases hb with | var hm =>
            rename_i vt
            by_cases hc0 : ((normCmpZero1 co.swap c).2 == 0#n) = true
            · have hc0eq : (normCmpZero1 co.swap c).2 = 0#n := beq_iff_eq.mp hc0
              let mkNorm : ∃ op₁N : Op Val [.bool],
                  OpRel G op₁N { code := .cmp (normCmpZero1 co.swap c).1 (.bits n) .bool hpf,
                                 args := (.var t, .imm 0#n, ()) } ∧
                  ∀ Q : Tup Val [.bool] → Prop,
                    (OpCode.cmp co (.bits n) .bool hpf).wp
                      (vals ((.imm c, .var vt, ()) : Tup (Arg Val) [.bits n, .bits n])) Q →
                    op₁N.wp Q :=
                ⟨{ code := .cmp (normCmpZero1 co.swap c).1 (.bits n) .bool hpf,
                   args := (.var vt, .imm 0#n, ()) },
                  .mk (.cmp _ (.bits n) .bool hpf) (.cons (.var hm) (.cons (.imm _) .nil)),
                  fun Q hQ => by
                    simp only [Op.wp, OpCode.wp_cmp, vals, liftCmp, Arg.val] at hQ ⊢
                    rwa [← CmpOp.swap_evalBits, ← normCmpZero1_evalBits co.swap vt c,
                      hc0eq] at hQ⟩
              cases pd with
              | gpr _ => rw [normCmpOp_cmp]; dsimp only [normCmpExpr]; simp [hc0]; exact mkNorm
              | vec _ => rw [normCmpOp_cmp]; dsimp only; exact keepCmp
              | flag cd =>
                rw [normCmpOp_cmp]; dsimp only [normCmpExpr]; simp [hc0]
                by_cases hcd : T.gpr.condOfCmp? (normCmpZero1 co.swap c).1 = some cd
                · simp [hcd]; exact mkNorm
                · simp [hcd]; exact keepCmp
            · cases pd with
              | gpr _ | flag _ =>
                rw [normCmpOp_cmp]; dsimp only [normCmpExpr]; simp [hc0]; exact keepCmp
              | vec _ => rw [normCmpOp_cmp]; dsimp only; exact keepCmp



end Lemmas

end Rega
end LeanQbe.T
