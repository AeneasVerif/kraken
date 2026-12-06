module

public import LeanQbe.T.FastInterp.Compile
public import LeanQbe.T.FastInterp.Descr
public import LeanQbe.T.FastInterp.AVMFrameLemmas
public import LeanQbe.T.FastInterp.CodeLemmas
public import LeanQbe.T.FastInterp.WordDescrLemmas
public import LeanQbe.T.FlatInterp
import LeanQbe.T.Logic.FrameCalc.FcFields
meta import LeanQbe.T.Logic.FrameCalc.FcFields

/-!
# Frame, Environment, and Step-Composition Lemmas (`LeanQbe.T.FastInterp.EnvRelLemmas`)

Provides foundational relations and lemmas shared by `OpBridgeLemmas` and `RelLemmas`:
* `ReachIn`: deterministic multi-step execution composition for `AVM.run`.
* `EnvRel`: agreement between `FlatInterp` value environments (`vs`) and `AVM` frame slots.
* `writeSlice`, `readSlice`, `initFrame`, `frameSet`, `materializeArg`, and `emitArgsTo`
  preservation and execution lemmas.
* `wfRange` extraction (`codeSliceAt_wf`) giving `Instr.wf` for every emitted slice.
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.FastInterp

open LeanQbe.T

/-! ## Multi-Step Execution Relation (`ReachIn`) -/

/-- `s1` reaches `s2` in exactly `k` `AVM.step` transitions. -/
def ReachIn (P : Prog) (k : Nat) (s1 s2 : AVM.State) : Prop :=
  ∀ n, AVM.run P (k + n) s1 = AVM.run P n s2

theorem reachIn_zero (P : Prog) (s : AVM.State) : ReachIn P 0 s s := by
  intro n; simp

theorem reachIn_step {P : Prog} {s1 s2 : AVM.State} (h : AVM.step P s1 = .next s2) :
    ReachIn P 1 s1 s2 := by
  intro n
  rw [Nat.add_comm, AVM.run, h]

theorem reachIn_dstep {P : Prog} {s1 s2 : AVM.State} {ins : Instr}
    (hcode : P.code[s1.pc]? = some ins) (hstep : AVM.dstep P ins.sem s1 = .next s2) :
    ReachIn P 1 s1 s2 := by
  apply reachIn_step
  dsimp only [AVM.step]
  rw [hcode]
  exact hstep

theorem reachIn_trans {P : Prog} {k1 k2 : Nat} {s1 s2 s3 : AVM.State}
    (h1 : ReachIn P k1 s1 s2) (h2 : ReachIn P k2 s2 s3) :
    ReachIn P (k1 + k2) s1 s3 := by
  intro n
  rw [Nat.add_assoc, h1 (k2 + n), h2 n]

theorem run_of_reachIn {P : Prog} {k n : Nat} {s1 s2 : AVM.State} {r : AVM.RunResult}
    (hr : ReachIn P k s1 s2) (hrun : AVM.run P n s2 = r) : AVM.run P (k + n) s1 = r :=
  (hr n).trans hrun

theorem reachIn_of_eq {P : Prog} {k : Nat} {s1 s2 s3 : AVM.State}
    (h1 : ReachIn P k s1 s2) (h2 : s2 = s3) : ReachIn P k s1 s3 := by
  subst h2; exact h1

/-! ## Tuple Encoding Length (`encTup_length`) -/

theorem encTup_length : {ts : List Ty} → (xs : Tup Val ts) → (encTup xs).length = ts.length
  | [], () => rfl
  | _ :: _, (_, xs) => by
    simp only [encTup, List.length_cons]
    rw [encTup_length xs]

/-! ## Slot Arithmetic & Environment Relation (`EnvRel`) -/

theorem slotOf_toNat {depth i : Nat} (hi : i < depth) (hd : depth < 65536) :
    (slotOf depth i).toNat = depth - 1 - i ∧ (slotOf depth i).toNat < depth := by
  dsimp only [slotOf]
  rw [UInt16.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
  exact ⟨rfl, by omega⟩

theorem u16_toNat_ofNat_lt {n : Nat} (hn : n < 65536) : (UInt16.ofNat n).toNat = n := by
  rw [UInt16.toNat_ofNat', Nat.mod_eq_of_lt hn]

/-- Value-environment relation: `vs` (`0`-indexed newest first) matches slots `[0, vs.length)`
in `frame` in reverse order (`vs[i]` lives at slot `vs.length - 1 - i`). -/
def EnvRel (vs : List ((t : Ty) × Val t)) (frame : List UInt64) : Prop :=
  vs.length ≤ frame.length ∧
    ∀ i, i < vs.length → ∀ t v, vs[i]? = some ⟨t, v⟩ →
      frame[vs.length - 1 - i]? = some (encVal v)

fc_fields EnvRel => len_le, slot_eq

theorem envRel_length {vs : List ((t : Ty) × Val t)} {frame : List UInt64}
    (h : EnvRel vs frame) : vs.length ≤ frame.length := h.len_le

theorem envRel_of_agree {vs : List ((t : Ty) × Val t)} {f1 f2 : List UInt64}
    (hrel : EnvRel vs f1) (hle : f1.length ≤ f2.length)
    (hagree : ∀ k, k < vs.length → f2[k]? = f1[k]?) :
    EnvRel vs f2 := by
  refine ⟨Nat.le_trans hrel.1 hle, fun i hi t v hg => ?_⟩
  rw [hagree _ (by omega)]
  exact hrel.2 i hi t v hg

theorem envRel_frameSet_ge {vs : List ((t : Ty) × Val t)} {frame : List UInt64}
    (hrel : EnvRel vs frame) {s : Slot} (hs : vs.length ≤ s.toNat) (v : UInt64) :
    EnvRel vs (AVM.frameSet frame s v) := by
  refine ⟨by rw [frameSet_length]; exact hrel.1, ?_⟩
  intro i hi t x hget
  dsimp only [AVM.frameSet]
  rw [List.getElem?_set_ne (by omega)]
  exact hrel.2 i hi t x hget

theorem envRel_writeSlice_ge {vs : List ((t : Ty) × Val t)} {frame : List UInt64}
    (hrel : EnvRel vs frame) {base : Nat} (hb : vs.length ≤ base) (xs : List UInt64) :
    EnvRel vs (AVM.writeSlice frame base xs) := by
  refine ⟨by rw [writeSlice_length]; exact hrel.1, ?_⟩
  intro i hi t x hget
  rw [writeSlice_getElem?_lt frame base xs (by omega)]
  exact hrel.2 i hi t x hget

theorem envRel_cons {vs : List ((t : Ty) × Val t)} {frame : List UInt64}
    (hrel : EnvRel vs frame) (hbd : vs.length < frame.length) (h65 : vs.length < 65536)
    (t : Ty) (v : Val t) :
    EnvRel (⟨t, v⟩ :: vs) (AVM.frameSet frame (UInt16.ofNat vs.length) (encVal v)) := by
  refine ⟨by rw [frameSet_length]; simp only [List.length_cons]; omega, ?_⟩
  intro i hi t' v' hget
  simp only [List.length_cons] at hi ⊢
  dsimp only [AVM.frameSet]
  cases i with
  | zero =>
    simp only [List.getElem?_cons_zero, Option.some.injEq, Sigma.mk.injEq] at hget
    rcases hget with ⟨rfl, heq⟩
    have hveq : v' = v := (eq_of_heq (by simpa using heq)).symm
    subst hveq
    rw [show vs.length + 1 - 1 - 0 = vs.length by omega, u16_toNat_ofNat_lt h65,
      List.getElem?_set_self hbd]
  | succ i' =>
    simp only [List.getElem?_cons_succ] at hget
    have hi' : i' < vs.length := by omega
    rw [show vs.length + 1 - 1 - (i' + 1) = vs.length - 1 - i' by omega,
      List.getElem?_set_ne (by rw [u16_toNat_ofNat_lt h65]; omega)]
    exact hrel.2 i' hi' t' v' hget

theorem pushTup_length {α : Type} {f : α → Type} :
    {ts : List α} → (xs : Tup f ts) → (acc : List ((a : α) × f a)) →
    (pushTup xs acc).length = acc.length + ts.length
  | [], (), acc => by simp [pushTup]
  | _ :: _, (_, xs), acc => by
    dsimp only [pushTup]
    rw [pushTup_length xs _]
    simp only [List.length_cons]; omega

theorem pushTup_map_fst :
    {ts : List Ty} → (xs : Tup Val ts) → (acc : List ((t : Ty) × Val t)) →
    (pushTup xs acc).map Sigma.fst = pushTypes ts (acc.map Sigma.fst)
  | [], (), _ => rfl
  | _ :: _, (_, xs), acc => by
    dsimp only [pushTup, pushTypes]
    exact pushTup_map_fst xs _

theorem envRel_pushTup_writeSlice :
    {ts : List Ty} → (xs : Tup Val ts) → {vs : List ((t : Ty) × Val t)} →
    {frame : List UInt64} →
    EnvRel vs frame → vs.length + ts.length ≤ frame.length → vs.length + ts.length ≤ 65536 →
    EnvRel (pushTup xs vs) (AVM.writeSlice frame vs.length (encTup xs))
  | [], (), vs, frame, hrel, _, _ => hrel
  | t :: ts, (x, xs), vs, frame, hrel, hbd, h65 => by
    dsimp only [pushTup, encTup, AVM.writeSlice]
    have hcons : EnvRel (⟨t, x⟩ :: vs) (frame.set vs.length (encVal x)) := by
      have h1 := envRel_cons hrel (by simp only [List.length_cons] at hbd; omega)
        (by simp only [List.length_cons] at h65; omega) t x
      dsimp only [AVM.frameSet] at h1
      rwa [u16_toNat_ofNat_lt (by simp only [List.length_cons] at h65; omega)] at h1
    have hih := envRel_pushTup_writeSlice xs hcons
      (by rw [List.length_set]; simp only [List.length_cons] at hbd ⊢; omega)
      (by simp only [List.length_cons] at h65 ⊢; omega)
    simpa only [List.length_cons] using hih

theorem envRel_of_range {vs_tgt : List ((t : Ty) × Val t)}
    {frame finFrame : List UInt64} {ts : List Ty} (vargs : Tup Val ts)
    (hrel : EnvRel vs_tgt frame)
    (hlen : finFrame.length = frame.length)
    (hbd : vs_tgt.length + ts.length ≤ frame.length)
    (h65 : vs_tgt.length + ts.length ≤ 65536)
    (hlo : ∀ k, k < vs_tgt.length → finFrame[k]? = frame[k]?)
    (htgt : ∀ k, k < ts.length → finFrame[vs_tgt.length + k]? = (encTup vargs)[k]?) :
    EnvRel (pushTup vargs vs_tgt) finFrame := by
  have hws := envRel_pushTup_writeSlice vargs hrel hbd h65
  refine ⟨by rw [hlen, pushTup_length]; exact hbd, ?_⟩
  intro i hi t v hget
  rw [pushTup_length] at hi ⊢
  have hgetWs := hws.2 i (by rw [pushTup_length]; exact hi) t v hget
  rw [pushTup_length] at hgetWs
  by_cases hlt : vs_tgt.length + ts.length - 1 - i < vs_tgt.length
  · rw [hlo _ hlt, ← writeSlice_getElem?_lt frame vs_tgt.length (encTup vargs) hlt]
    exact hgetWs
  · let k := (vs_tgt.length + ts.length - 1 - i) - vs_tgt.length
    have hk : k < ts.length := by omega
    have hidx : vs_tgt.length + ts.length - 1 - i = vs_tgt.length + k := by omega
    rw [hidx, htgt k hk, ← writeSlice_getElem?_in frame vs_tgt.length (encTup vargs)
      (by rw [encTup_length]; exact hbd) (by rw [encTup_length]; exact hk)]
    rw [hidx] at hgetWs
    exact hgetWs

theorem envRel_initFrame {ts : List Ty} (args : Tup Val ts) {numSlots : Nat}
    (hle : ts.length ≤ numSlots) (h65 : numSlots < 65536) :
    EnvRel (pushTup args []) (AVM.initFrame numSlots (encTup args)) := by
  have hempty : EnvRel [] (AVM.initFrame numSlots []) :=
    ⟨by rw [initFrame_length]; exact Nat.zero_le _, fun _ hi => by cases hi⟩
  have hpush := envRel_pushTup_writeSlice args hempty
    (by rw [initFrame_length]; simp only [List.length_nil, Nat.zero_add]; exact hle)
    (by simp only [List.length_nil, Nat.zero_add]; omega)
  simp only [List.length_nil] at hpush
  rwa [← initFrame_eq_writeSlice_zero numSlots (encTup args)
    (by rw [encTup_length]; exact hle)] at hpush

/-! ## Environment Evaluation & Operand Materialization -/

private theorem castTy_eq_some {f : Ty → Type} : ∀ {a b : Ty} {x : f a} {y : f b},
    castTy a b x = some y → ∃ (h : a = b), h ▸ x = y
  | .bool, .bool, x, y, h => by simp [castTy] at h; exact ⟨rfl, h⟩
  | .bits m, .bits n, x, y, h => by
    dsimp only [castTy] at h; split at h
    · subst_vars; injection h with h'; exact ⟨rfl, h'⟩
    · cases h
  | .float f, .float g, x, y, h => by
    dsimp only [castTy] at h; split at h
    · subst_vars; injection h with h'; exact ⟨rfl, h'⟩
    · cases h
  | .pair a1 b1, .pair a2 b2, x, y, h => by
    dsimp only [castTy] at h
    cases h1 : tyDecEq a1 a2 <;> cases h2 : tyDecEq b1 b2 <;> rw [h1, h2] at h
    · cases h
    · cases h
    · cases h
    · subst_vars; injection h with h'; exact ⟨rfl, h'⟩
  | .bool, .bits _, _, _, h | .bool, .float _, _, _, h | .bool, .pair _ _, _, _, h
  | .bits _, .bool, _, _, h | .bits _, .float _, _, _, h | .bits _, .pair _ _, _, _, h
  | .float _, .bool, _, _, h | .float _, .bits _, _, _, h | .float _, .pair _ _, _, _, h
  | .pair _ _, .bool, _, _, h | .pair _ _, .bits _, _, _, h | .pair _ _, .float _, _, _, h => by
    cases h

theorem envRel_lookupV {vs : List ((t : Ty) × Val t)} {frame : List UInt64}
    (hrel : EnvRel vs frame) (h65 : vs.length < 65536) {t : Ty} {i : Nat} {v : Val t}
    (hl : lookupV vs t i = some v) :
    AVM.frameGet frame (slotOf vs.length i) = encVal v := by
  dsimp only [lookupV] at hl
  rw [listGet?_eq_getElem?] at hl
  cases hg : vs[i]? with
  | none => rw [hg] at hl; cases hl
  | some p =>
    rcases p with ⟨t', v'⟩
    rw [hg] at hl
    dsimp only at hl
    have hi : i < vs.length :=
      Nat.lt_of_not_ge (fun hge => by rw [List.getElem?_eq_none hge] at hg; cases hg)
    rcases castTy_eq_some hl with ⟨rfl, rfl⟩
    have hs := slotOf_toNat hi h65
    apply frameGet_of_getElem?
    rw [hs.1]
    exact hrel.2 i hi _ _ hg

theorem envRel_evalArg {vs : List ((t : Ty) × Val t)} {frame : List UInt64}
    (hrel : EnvRel vs frame) (h65 : vs.length < 65536) {t : Ty} {a : Arg K t} {v : Val t}
    (ha : evalArg vs a = some v) :
    match jumpSrcOfArg vs.length a with
    | .slot s => AVM.frameGet frame s = encVal v ∧ s.toNat < vs.length
    | .imm w => w = encVal v := by
  cases a with
  | var i =>
    dsimp only [evalArg] at ha
    dsimp only [jumpSrcOfArg]
    have hhi : i < vs.length := by
      dsimp only [lookupV] at ha
      rw [listGet?_eq_getElem?] at ha
      cases hg : vs[i]? with
      | none => rw [hg] at ha; cases ha
      | some _ => exact Nat.lt_of_not_ge (fun hge => by
          rw [List.getElem?_eq_none hge] at hg; cases hg)
    exact ⟨envRel_lookupV hrel h65 ha, (slotOf_toNat hhi h65).2⟩
  | imm c =>
    dsimp only [evalArg] at ha
    injection ha with ha; subst ha
    rfl

/-! ## `wfRange` Extraction for `CodeSliceAt` -/

theorem wfRange_getElem? {code : Array Instr} {fns : Array FnInfo} {caller : FnInfo}
    {start count : Nat} (hwf : wfRange code fns caller start count = true)
    {pc : Nat} (hlo : start ≤ pc) (hhi : pc < start + count) :
    ∃ ins, code[pc]? = some ins ∧ ins.wf fns caller = true := by
  induction count generalizing start with
  | zero => omega
  | succ count' ih =>
    dsimp only [wfRange] at hwf
    cases hget : code[start]? with
    | none => rw [hget] at hwf; cases hwf
    | some ins =>
      rw [hget] at hwf
      simp only [Bool.and_eq_true] at hwf
      by_cases heq : pc = start
      · subst heq; exact ⟨ins, hget, hwf.1⟩
      · exact ih hwf.2 (by omega) (by omega)

theorem codeSliceAt_wf {P : Prog} {info : FnInfo}
    (hwf : wfRange P.code P.fns info info.entry.toNat info.codeLen.toNat = true)
    {pc : Nat} {xs : List Instr} (hcode : CodeSliceAt P.code pc xs)
    (hlo : info.entry.toNat ≤ pc) (hhi : pc + xs.length ≤ info.entry.toNat + info.codeLen.toNat)
    {ins : Instr} (hmem : ins ∈ xs) :
    ins.wf P.fns info = true := by
  dsimp only [CodeSliceAt] at hcode
  rcases List.getElem_of_mem hmem with ⟨i, hi, rfl⟩
  have h1 := hcode.2 i hi
  rcases wfRange_getElem? hwf (pc := pc + i) (by omega) (by omega) with ⟨ins', hget, hwf'⟩
  rw [hget, List.getElem?_eq_getElem hi] at h1
  injection h1 with heq
  subst heq
  exact hwf'

theorem codeSliceAt_idx_wf {P : Prog} {info : FnInfo}
    (hwf : wfRange P.code P.fns info info.entry.toNat info.codeLen.toNat = true)
    {pc : Nat} {xs : List Instr} (hcode : CodeSliceAt P.code pc xs)
    (hlo : info.entry.toNat ≤ pc) (hhi : pc + xs.length ≤ info.entry.toNat + info.codeLen.toNat)
    {i : Nat} (hi : i < xs.length) :
    xs[i].wf P.fns info = true :=
  codeSliceAt_wf hwf hcode hlo hhi (List.getElem_mem hi)

/-! ## Materialization and Argument Tuple Execution -/

theorem reachIn_materializeArg {P : Prog} {s : AVM.State} {vs : List ((t : Ty) × Val t)}
    {scratch numSlots : Nat} {t : Ty} {a : Arg K t} {v : Val t}
    (hcode : CodeSliceAt P.code s.pc (materializeArg vs.length scratch a).1)
    (hrel : EnvRel vs s.frame)
    (ha : evalArg vs a = some v)
    (hsc_ge : vs.length ≤ scratch)
    (hsc_lt : scratch + argImmCost a ≤ numSlots)
    (h65 : numSlots < 65536)
    (hlen : s.frame.length = numSlots) :
    let res := materializeArg vs.length scratch a
    let frame' := match a with
      | .var _ => s.frame
      | .imm _ => AVM.frameSet s.frame (UInt16.ofNat scratch) (encVal v)
    let s' : AVM.State := { s with pc := s.pc + res.1.length, frame := frame' }
    ReachIn P res.1.length s s' ∧
      s'.stk = s.stk ∧
      s'.mem = s.mem ∧
      s'.retCount = s.retCount ∧
      s'.frame.length = numSlots ∧
      EnvRel vs s'.frame ∧
      (∀ k, k < scratch → s'.frame[k]? = s.frame[k]?) ∧
      AVM.frameGet s'.frame res.2.1 = encVal v ∧
      res.2.2 = scratch + argImmCost a := by
  cases a with
  | var i =>
    dsimp only [materializeArg, argImmCost]
    refine ⟨reachIn_zero P s, rfl, rfl, rfl, hlen, hrel, fun _ _ => rfl, ?_, rfl⟩
    exact envRel_lookupV hrel (by omega) ha
  | imm c =>
    dsimp only [materializeArg, argImmCost, evalArg] at ha ⊢
    injection ha with ha; subst ha
    have hget := codeSliceAt_singleton_get hcode
    let s1 : AVM.State :=
      { s with pc := s.pc + 1, frame := AVM.frameSet s.frame (UInt16.ofNat scratch) (encVal c) }
    have hdstep : AVM.dstep P (Instr.movI (UInt16.ofNat scratch) (encVal c)).sem s =
        AVM.StepResult.next s1 := rfl
    refine ⟨reachIn_dstep hget hdstep, rfl, rfl, rfl,
      by rw [frameSet_length]; exact hlen,
      envRel_frameSet_ge hrel (by rw [u16_toNat_ofNat_lt (by omega)]; exact hsc_ge) (encVal c),
      fun k hk => by
        dsimp only [s1, AVM.frameSet]
        exact List.getElem?_set_ne (by rw [u16_toNat_ofNat_lt (by omega)]; omega),
      ?_, rfl⟩
    dsimp only [argImmCost] at hsc_lt
    exact frameGet_frameSet_self (encVal c) (by rw [u16_toNat_ofNat_lt (by omega), hlen]; omega)

theorem reachIn_emitArgsTo {P : Prog} {vs : List ((t : Ty) × Val t)} {numSlots : Nat}
    (h65 : numSlots < 65536) :
    {ts : List Ty} → (dstBase : Nat) → (args : Tup (Arg K) ts) → (vargs : Tup Val ts) →
    (s : AVM.State) →
    CodeSliceAt P.code s.pc (emitArgsTo vs.length dstBase args) →
    EnvRel vs s.frame →
    evalArgs vs args = some vargs →
    vs.length ≤ dstBase →
    dstBase + ts.length ≤ numSlots →
    s.frame.length = numSlots →
    ReachIn P ts.length s
      { s with pc := s.pc + ts.length, frame := AVM.writeSlice s.frame dstBase (encTup vargs) }
  | [], dstBase, (), (), s, _, _, _, _, _, _ => by
    simpa [encTup, AVM.writeSlice] using reachIn_zero P s
  | _ :: ts, dstBase, (a, as), (v, vs'), s, hcode, hrel, hev, hle, hbd, hlen => by
    dsimp only [evalArgs, Option.bind_eq_bind] at hev
    cases ha : evalArg vs a with
    | none => rw [ha] at hev; cases hev
    | some va =>
      cases has : evalArgs vs as with
      | none => rw [ha, has] at hev; cases hev
      | some vas =>
        rw [ha, has] at hev
        simp only [Option.bind_some, Option.some.injEq, Prod.mk.injEq] at hev
        rcases hev with ⟨rfl, rfl⟩
        dsimp only [emitArgsTo] at hcode
        have h1 := codeSliceAt_append_left (xs := [emitSrcMove (UInt16.ofNat dstBase)
          (jumpSrcOfArg vs.length a)]) (ys := emitArgsTo vs.length (dstBase + 1) as) hcode
        have h2 := codeSliceAt_append_right (xs := [emitSrcMove (UInt16.ofNat dstBase)
          (jumpSrcOfArg vs.length a)]) (ys := emitArgsTo vs.length (dstBase + 1) as) hcode
        simp only [List.length_singleton] at h2
        have hget := codeSliceAt_singleton_get h1
        have harg := envRel_evalArg hrel (by omega) ha
        let frame1 := AVM.frameSet s.frame (UInt16.ofNat dstBase) (encVal va)
        let s1 : AVM.State := { s with pc := s.pc + 1, frame := frame1 }
        have hstep1 : ReachIn P 1 s s1 := by
          cases ha' : a with
          | var i =>
            rw [ha'] at harg
            dsimp only [jumpSrcOfArg] at harg
            have hmov : emitSrcMove (UInt16.ofNat dstBase) (.slot (slotOf vs.length i)) =
                .mov (UInt16.ofNat dstBase) (slotOf vs.length i) := rfl
            rw [ha', show jumpSrcOfArg vs.length (.var i) = .slot (slotOf vs.length i) from rfl,
              hmov] at hget
            have hd : AVM.dstep P (Instr.mov (UInt16.ofNat dstBase) (slotOf vs.length i)).sem s =
                .next s1 := by
              dsimp only [Instr.sem, AVM.dstep]
              rw [harg.1]
              rfl
            exact reachIn_dstep hget hd
          | imm c =>
            rw [ha'] at harg
            have hmov : emitSrcMove (UInt16.ofNat dstBase) (.imm (encVal c)) =
                .movI (UInt16.ofNat dstBase) (encVal c) := rfl
            rw [ha', show jumpSrcOfArg vs.length (.imm c) = .imm (encVal c) from rfl, hmov] at hget
            have hd : AVM.dstep P (Instr.movI (UInt16.ofNat dstBase) (encVal c)).sem s =
                .next s1 := by
              dsimp only [Instr.sem, AVM.dstep]
              rw [harg]
            exact reachIn_dstep hget hd
        have hrel1 : EnvRel vs s1.frame :=
          envRel_frameSet_ge hrel (s := UInt16.ofNat dstBase)
            (by rw [u16_toNat_ofNat_lt (by omega)]; exact hle) (encVal va)
        have hih := reachIn_emitArgsTo h65 (dstBase + 1) as vas s1 h2 hrel1 has
          (by omega) (by simp only [List.length_cons] at hbd; omega)
          (by simp [s1, frame1, frameSet_length, hlen])
        have hcomb := reachIn_trans hstep1 hih
        simp only [List.length_cons, Nat.add_comm ts.length 1] at hcomb ⊢
        simpa [s1, frame1, AVM.frameSet, UInt16.toNat_ofNat',
          Nat.mod_eq_of_lt (by omega : dstBase < 65536), encTup, AVM.writeSlice,
          Nat.add_assoc] using hcomb

end LeanQbe.T.FastInterp
