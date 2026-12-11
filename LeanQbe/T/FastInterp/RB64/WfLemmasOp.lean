/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.FastInterp.RB64.Compile
public import LeanQbe.T.FastInterp.RB64.Isa
public import LeanQbe.T.Flat
import LeanQbe.T.FastInterp.RB64.CompileLemmasCode
import LeanQbe.T.FastInterp.CompileSoundCommon
import LeanQbe.T.FastInterp.EnvRelLemmas

/-!
# Instruction-Level Well-Formedness (`WfLemmasOp`)

Proves that every instruction list emitted by `QbeToRB64.{emitOp, emitLoad, emitStore, emitRet,
emitJumpMoves, emitArgsTo}` satisfies `RB64.Instr.wf` (slot bounds `< numSlots`, shift bounds
`< 64` / `< 32`, `disp = 0` on `lhu`/`sh`, target/call bounds).

Uses `dsimp only [RB64.Instr.wf]` (never `simp only [RB64.Instr.wf]`) to avoid realizing the
75-arm `RB64.Instr.wf.match_1.congr_eq_*` table in the public `.olean`.
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.FastInterp.RB64

open LeanQbe.T
open LeanQbe.T.FastInterp
open LeanQbe.T.FastInterp.QbeToRB64

/-! ## 1. Core Predicates (`ArgInScope`, `ArgsInScope`, `AllWf`) -/

/-- Every instruction in `xs` is well-formed (`Instr.wf`) inside `caller`. -/
@[expose] def AllWf (fns : Array RB64.FnInfo) (caller : RB64.FnInfo)
    (xs : List RB64.Instr) : Prop :=
  ∀ ins ∈ xs, ins.wf fns caller = true

/-- An `Arg K t` has its variable index strictly below `depth`. -/
@[expose] def ArgInScope (depth : Nat) {t : Ty} : Arg K t → Prop
  | .var i => i < depth
  | .imm _ => True

/-- Every `Arg K` in a tuple has its variable index strictly below `depth`. -/
@[expose] def ArgsInScope (depth : Nat) : {ts : List Ty} → Tup (Arg K) ts → Prop
  | [], () => True
  | _ :: _, (a, as) => ArgInScope depth a ∧ ArgsInScope depth as

theorem argInScope_of_checkArg {Γ : List Ty} {t : Ty} {a : Arg K t}
    (h : checkArg Γ t a = true) : ArgInScope Γ.length a := by
  cases a with
  | imm _ => trivial
  | var i =>
    dsimp only [checkArg] at h
    rw [listGet?_eq_getElem?] at h
    cases hg : Γ[i]? with
    | none => rw [hg] at h; cases h
    | some _ =>
      exact Nat.lt_of_not_ge (fun hge => by rw [List.getElem?_eq_none hge] at hg; cases hg)

theorem argsInScope_of_checkArgs {Γ : List Ty} :
    {ts : List Ty} → {args : Tup (Arg K) ts} → checkArgs Γ args = true → ArgsInScope Γ.length args
  | [], (), _ => trivial
  | _ :: _, (_, _), h => by
    simp only [checkArgs, Bool.and_eq_true] at h
    exact ⟨argInScope_of_checkArg h.1, argsInScope_of_checkArgs h.2⟩

theorem allWf_nil {fns : Array RB64.FnInfo} {caller : RB64.FnInfo} :
    AllWf fns caller [] := fun _ h => by cases h

theorem allWf_append {fns : Array RB64.FnInfo} {caller : RB64.FnInfo}
    {xs ys : List RB64.Instr} (hx : AllWf fns caller xs) (hy : AllWf fns caller ys) :
    AllWf fns caller (xs ++ ys) := fun ins hmem =>
  (List.mem_append.mp hmem).elim (hx ins) (hy ins)

theorem allWf_singleton {fns : Array RB64.FnInfo} {caller : RB64.FnInfo} {ins : RB64.Instr}
    (hw : ins.wf fns caller = true) : AllWf fns caller [ins] :=
  fun _ h => by simp only [List.mem_singleton] at h; subst h; exact hw

theorem allWf_cons {fns : Array RB64.FnInfo} {caller : RB64.FnInfo}
    {ins : RB64.Instr} {xs : List RB64.Instr}
    (hw : ins.wf fns caller = true) (hxs : AllWf fns caller xs) :
    AllWf fns caller (ins :: xs) :=
  fun _ h => (List.mem_cons.mp h).elim (fun e => e ▸ hw) (hxs _)

/-! ## 2. Slot-Bound Arithmetic & Single-Instruction Helpers -/

local macro "rb64_wf_close" : tactic =>
  `(tactic| (dsimp only [RB64.Instr.wf, RB64.CoreOp.wf, RB64.OptOp.wf, RB64.AmodeOp.wf,
    RB64.FbrOp.wf]; simp only [Bool.and_eq_true, decide_eq_true_eq,
    beq_self_eq_true, Bool.and_true, beq_iff_eq]; try omega; try decide))

private theorem mkAddI64_wf {fns : Array RB64.FnInfo} {caller : RB64.FnInfo}
    {d a : Slot} (imm : UInt64)
    (hd : d.toNat < caller.numSlots.toNat) (ha : a.toNat < caller.numSlots.toNat) :
    (QbeToRB64.mkAddI64 d a imm).wf fns caller = true := by
  dsimp only [QbeToRB64.mkAddI64]
  split
  · rb64_wf_close
  · split <;> rb64_wf_close

private theorem mkXorI_wf {fns : Array RB64.FnInfo} {caller : RB64.FnInfo}
    {d a : Slot} (imm : UInt64)
    (hd : d.toNat < caller.numSlots.toNat) (ha : a.toNat < caller.numSlots.toNat) :
    (QbeToRB64.mkXorI d a imm).wf fns caller = true := by
  dsimp only [QbeToRB64.mkXorI]
  split <;> rb64_wf_close

private theorem slotOf_lt_ns {depth i ns : Nat} (hi : i < depth) (hdp : depth ≤ ns)
    (h65 : ns < 65536) : (slotOf depth i).toNat < ns := by
  have := (slotOf_toNat hi (by omega)).2
  omega

private theorem u16_lt {k bound : Nat} (hk : k < bound) (h65 : bound < 65536) :
    (UInt16.ofNat k).toNat < bound := by
  rw [u16_toNat_ofNat_lt (by omega)]; exact hk

private theorem u8_lt_64 {n : Nat} (hn : n < 64) : (UInt8.ofNat n).toNat < 64 := by
  rw [UInt8.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]; exact hn

private theorem u8_lt_32 {n : Nat} (hn : n < 32) : (UInt8.ofNat n).toNat < 32 := by
  rw [UInt8.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]; exact hn

private theorem materializeArg_wf {fns : Array RB64.FnInfo} {caller : RB64.FnInfo}
    (h65 : caller.numSlots.toNat < 65536)
    (depth scratch : Nat) {t : Ty} (a : Arg K t)
    (hin : ArgInScope depth a) (hd : depth ≤ caller.numSlots.toNat)
    (hsc : scratch < caller.numSlots.toNat) :
    let (pre, s, sc) := QbeToRB64.materializeArg depth scratch a
    AllWf fns caller pre ∧
    s.toNat < caller.numSlots.toNat ∧
    sc = scratch + argImmCost a ∧
    sc ≤ scratch + 1 := by
  cases a with
  | var i =>
    dsimp only [QbeToRB64.materializeArg, argImmCost]
    exact ⟨allWf_nil, slotOf_lt_ns hin hd h65, rfl, by omega⟩
  | imm c =>
    dsimp only [QbeToRB64.materializeArg, argImmCost]
    have hsl := u16_lt hsc h65
    exact ⟨allWf_singleton (by rb64_wf_close), hsl, rfl, Nat.le_refl _⟩

theorem materializeArg_wf_exact {fns : Array RB64.FnInfo} {caller : RB64.FnInfo}
    (h65 : caller.numSlots.toNat < 65536)
    (depth scratch : Nat) {t : Ty} (a : Arg K t)
    (hin : ArgInScope depth a) (hd : depth ≤ caller.numSlots.toNat)
    (hsc : scratch + argImmCost a ≤ caller.numSlots.toNat) :
    let (pre, s, sc) := QbeToRB64.materializeArg depth scratch a
    AllWf fns caller pre ∧
    s.toNat < caller.numSlots.toNat ∧
    sc = scratch + argImmCost a := by
  cases a with
  | var i =>
    dsimp only [QbeToRB64.materializeArg, argImmCost]
    exact ⟨allWf_nil, slotOf_lt_ns hin hd h65, rfl⟩
  | imm c =>
    dsimp only [QbeToRB64.materializeArg, argImmCost] at hsc ⊢
    have hsl := u16_lt (by omega : scratch < caller.numSlots.toNat) h65
    exact ⟨allWf_singleton (by rb64_wf_close), hsl, rfl⟩

private theorem emitSrcMove_wf {fns : Array RB64.FnInfo} {caller : RB64.FnInfo}
    {d : Slot} {src : JumpSrc}
    (hd : d.toNat < caller.numSlots.toNat)
    (hsrc : ∀ s, src = .slot s → s.toNat < caller.numSlots.toNat) :
    (QbeToRB64.emitSrcMove d src).wf fns caller = true := by
  cases src with
  | slot s =>
    have hs := hsrc s rfl
    dsimp only [QbeToRB64.emitSrcMove]; rb64_wf_close
  | imm _ =>
    dsimp only [QbeToRB64.emitSrcMove]; rb64_wf_close

private theorem emitMoveArg_wf {fns : Array RB64.FnInfo} {caller : RB64.FnInfo}
    (h65 : caller.numSlots.toNat < 65536)
    (depth : Nat) {t : Ty} (a : Arg K t)
    (hin : ArgInScope depth a) (hd : depth + 1 ≤ caller.numSlots.toNat) :
    AllWf fns caller (QbeToRB64.emitMoveArg depth a) := by
  exact allWf_singleton (emitSrcMove_wf (fns := fns) (d := UInt16.ofNat depth)
    (src := jumpSrcOfArg depth a) (u16_lt (by omega) h65) (by
      intro s hs
      cases a with
      | var i =>
        dsimp only [jumpSrcOfArg] at hs; injection hs with h; subst h
        exact slotOf_lt_ns hin (by omega) h65
      | imm _ => cases hs))

private theorem emitUnary_wf {fns : Array RB64.FnInfo} {caller : RB64.FnInfo}
    (h65 : caller.numSlots.toNat < 65536)
    (depth : Nat) {t : Ty} (a : Arg K t) (mk : Slot → Slot → RB64.Instr)
    (hin : ArgInScope depth a) (hd : depth + 1 ≤ caller.numSlots.toNat)
    (hmk : ∀ d sa, d.toNat < caller.numSlots.toNat → sa.toNat < caller.numSlots.toNat →
      (mk d sa).wf fns caller = true) :
    AllWf fns caller (QbeToRB64.emitUnary depth a mk) := by
  have hmat := materializeArg_wf (fns := fns) h65 depth depth a hin (by omega) (by omega)
  exact allWf_append hmat.1
    (allWf_singleton (hmk (UInt16.ofNat depth) _ (u16_lt (by omega) h65) hmat.2.1))

private theorem emitBinComm_wf {fns : Array RB64.FnInfo} {caller : RB64.FnInfo}
    (h65 : caller.numSlots.toNat < 65536)
    (depth : Nat) {t : Ty} (a b : Arg K t)
    (mkRR : Slot → Slot → Slot → RB64.Instr) (mkRI : Slot → Slot → UInt64 → RB64.Instr)
    (ha : ArgInScope depth a) (hb : ArgInScope depth b) (hd : depth + 1 ≤ caller.numSlots.toNat)
    (hRR : ∀ d x y, d.toNat < caller.numSlots.toNat → x.toNat < caller.numSlots.toNat →
      y.toNat < caller.numSlots.toNat → (mkRR d x y).wf fns caller = true)
    (hRI : ∀ d x imm, d.toNat < caller.numSlots.toNat → x.toNat < caller.numSlots.toNat →
      (mkRI d x imm).wf fns caller = true) :
    AllWf fns caller (QbeToRB64.emitBinComm depth a b mkRR mkRI) := by
  have hdl := u16_lt (by omega : depth < caller.numSlots.toNat) h65
  cases a with
  | var i =>
    have hi := slotOf_lt_ns ha (by omega : depth ≤ caller.numSlots.toNat) h65
    cases b with
    | var j =>
      exact allWf_singleton (hRR _ _ _ hdl hi (slotOf_lt_ns hb (by omega) h65))
    | imm c =>
      exact allWf_singleton (hRI _ _ (encVal c) hdl hi)
  | imm c1 =>
    cases b with
    | var j =>
      exact allWf_singleton (hRI _ _ (encVal c1) hdl (slotOf_lt_ns hb (by omega) h65))
    | imm c2 =>
      exact allWf_cons (by rb64_wf_close) (allWf_singleton (hRI _ _ (encVal c2) hdl hdl))

private theorem emitSubW_wf {fns : Array RB64.FnInfo} {caller : RB64.FnInfo}
    (h65 : caller.numSlots.toNat < 65536)
    (depth : Nat) {t : Ty} (a b : Arg K t) (is32 : Bool)
    (ha : ArgInScope depth a) (hb : ArgInScope depth b) (hd : depth + 1 ≤ caller.numSlots.toNat) :
    AllWf fns caller (QbeToRB64.emitSubW depth a b is32) := by
  have hdl := u16_lt (by omega : depth < caller.numSlots.toNat) h65
  cases a with
  | var i =>
    have hi := slotOf_lt_ns ha (by omega : depth ≤ caller.numSlots.toNat) h65
    cases b with
    | var j =>
      have hj := slotOf_lt_ns hb (by omega : depth ≤ caller.numSlots.toNat) h65
      cases is32 <;> dsimp only [QbeToRB64.emitSubW] <;>
        exact allWf_singleton (by simp only [Bool.false_eq_true, ↓reduceIte]; rb64_wf_close)
    | imm c =>
      cases is32
      · dsimp only [QbeToRB64.emitSubW]
        exact allWf_singleton (mkAddI64_wf _ hdl hi)
      · dsimp only [QbeToRB64.emitSubW]
        exact allWf_singleton (by simp only [↓reduceIte]; rb64_wf_close)
  | imm c1 =>
    cases b with
    | var j =>
      have hj := slotOf_lt_ns hb (by omega : depth ≤ caller.numSlots.toNat) h65
      dsimp only [QbeToRB64.emitSubW]
      split
      · exact allWf_singleton (by rb64_wf_close)
      · cases is32 <;> exact allWf_cons (by rb64_wf_close)
          (allWf_singleton (by simp only [Bool.false_eq_true, ↓reduceIte]; rb64_wf_close))
    | imm c2 =>
      cases is32
      · dsimp only [QbeToRB64.emitSubW]
        exact allWf_cons (by rb64_wf_close) (allWf_singleton (mkAddI64_wf _ hdl hdl))
      · dsimp only [QbeToRB64.emitSubW]
        exact allWf_cons (by rb64_wf_close)
          (allWf_singleton (by simp only [↓reduceIte]; rb64_wf_close))

private theorem emitShiftFixed_wf {fns : Array RB64.FnInfo} {caller : RB64.FnInfo}
    (h65 : caller.numSlots.toNat < 65536)
    (depth n : Nat) (hn0 : 0 < n) (a b : Arg K (.bits n))
    (mkRR : Slot → Slot → Slot → RB64.Instr) (mkRI : Slot → Slot → UInt8 → RB64.Instr)
    (ha : ArgInScope depth a) (hb : ArgInScope depth b) (hd : depth + 1 ≤ caller.numSlots.toNat)
    (hRR : ∀ d x y, d.toNat < caller.numSlots.toNat → x.toNat < caller.numSlots.toNat →
      y.toNat < caller.numSlots.toNat → (mkRR d x y).wf fns caller = true)
    (hRI : ∀ d x (amt : Nat), d.toNat < caller.numSlots.toNat → x.toNat < caller.numSlots.toNat →
      amt < n → (mkRI d x (UInt8.ofNat amt)).wf fns caller = true) :
    AllWf fns caller (QbeToRB64.emitShiftFixed depth n a b mkRR mkRI) := by
  have hdl := u16_lt (by omega : depth < caller.numSlots.toNat) h65
  cases a with
  | var i =>
    have hi := slotOf_lt_ns ha (by omega : depth ≤ caller.numSlots.toNat) h65
    cases b with
    | var j => exact allWf_singleton (hRR _ _ _ hdl hi (slotOf_lt_ns hb (by omega) h65))
    | imm c => exact allWf_singleton (hRI _ _ (c.toNat % n) hdl hi (Nat.mod_lt _ hn0))
  | imm c1 =>
    cases b with
    | var j =>
      exact allWf_cons (by rb64_wf_close)
        (allWf_singleton (hRR _ _ _ hdl hdl (slotOf_lt_ns hb (by omega) h65)))
    | imm c2 =>
      exact allWf_cons (by rb64_wf_close)
        (allWf_singleton (hRI _ _ (c2.toNat % n) hdl hdl (Nat.mod_lt _ hn0)))

private theorem emitBinNoImm_wf {fns : Array RB64.FnInfo} {caller : RB64.FnInfo}
    (h65 : caller.numSlots.toNat < 65536)
    (depth : Nat) {t1 t2 : Ty} (a : Arg K t1) (b : Arg K t2)
    (mkRR : Slot → Slot → Slot → RB64.Instr)
    (ha : ArgInScope depth a) (hb : ArgInScope depth b) (hd : depth + 2 ≤ caller.numSlots.toNat)
    (hRR : ∀ d x y, d.toNat < caller.numSlots.toNat → x.toNat < caller.numSlots.toNat →
      y.toNat < caller.numSlots.toNat → (mkRR d x y).wf fns caller = true) :
    AllWf fns caller (QbeToRB64.emitBinNoImm depth a b mkRR) := by
  have hdl := u16_lt (by omega : depth < caller.numSlots.toNat) h65
  have hm1 := materializeArg_wf (fns := fns) h65 depth depth a ha (by omega) (by omega)
  rcases h1 : QbeToRB64.materializeArg depth depth a with ⟨pre1, sa, sc1⟩
  rw [h1] at hm1
  have hm2 := materializeArg_wf (fns := fns) h65 depth sc1 b hb (by omega) (by omega)
  rcases h2 : QbeToRB64.materializeArg depth sc1 b with ⟨pre2, sb, sc2⟩
  rw [h2] at hm2
  dsimp only [QbeToRB64.emitBinNoImm]; rw [h1, h2]
  exact allWf_append (allWf_append hm1.1 hm2.1)
    (allWf_singleton (hRR _ _ _ hdl hm1.2.1 hm2.2.1))

private theorem emitBin2_wf {fns : Array RB64.FnInfo} {caller : RB64.FnInfo}
    (h65 : caller.numSlots.toNat < 65536)
    (depth : Nat) {t : Ty} (a b : Arg K t)
    (mk : Slot → Slot → Slot → Slot → RB64.Instr)
    (ha : ArgInScope depth a) (hb : ArgInScope depth b) (hd : depth + 2 ≤ caller.numSlots.toNat)
    (hmk : ∀ d0 d1 x y, d0.toNat < caller.numSlots.toNat → d1.toNat < caller.numSlots.toNat →
      x.toNat < caller.numSlots.toNat → y.toNat < caller.numSlots.toNat →
      (mk d0 d1 x y).wf fns caller = true) :
    AllWf fns caller (QbeToRB64.emitBin2 depth a b mk) := by
  have hd0 := u16_lt (by omega : depth < caller.numSlots.toNat) h65
  have hd1 := u16_lt (by omega : depth + 1 < caller.numSlots.toNat) h65
  have hm1 := materializeArg_wf (fns := fns) h65 depth depth a ha (by omega) (by omega)
  rcases h1 : QbeToRB64.materializeArg depth depth a with ⟨pre1, sa, sc1⟩
  rw [h1] at hm1
  have hm2 := materializeArg_wf (fns := fns) h65 depth sc1 b hb (by omega) (by omega)
  rcases h2 : QbeToRB64.materializeArg depth sc1 b with ⟨pre2, sb, sc2⟩
  rw [h2] at hm2
  dsimp only [QbeToRB64.emitBin2]; rw [h1, h2]
  exact allWf_append (allWf_append hm1.1 hm2.1)
    (allWf_singleton (hmk _ _ _ _ hd0 hd1 hm1.2.1 hm2.2.1))

private theorem emitTern_wf {fns : Array RB64.FnInfo} {caller : RB64.FnInfo}
    (h65 : caller.numSlots.toNat < 65536)
    (depth : Nat) {t0 t1 t2 : Ty} (a0 : Arg K t0) (a1 : Arg K t1) (a2 : Arg K t2)
    (mk : Slot → Slot → Slot → Slot → RB64.Instr)
    (h0 : ArgInScope depth a0) (h1 : ArgInScope depth a1) (h2 : ArgInScope depth a2)
    (hd : depth + 3 ≤ caller.numSlots.toNat)
    (hmk : ∀ d x y z, d.toNat < caller.numSlots.toNat → x.toNat < caller.numSlots.toNat →
      y.toNat < caller.numSlots.toNat → z.toNat < caller.numSlots.toNat →
      (mk d x y z).wf fns caller = true) :
    AllWf fns caller (QbeToRB64.emitTern depth a0 a1 a2 mk) := by
  have hdl := u16_lt (by omega : depth < caller.numSlots.toNat) h65
  have hm0 := materializeArg_wf (fns := fns) h65 depth depth a0 h0 (by omega) (by omega)
  rcases e0 : QbeToRB64.materializeArg depth depth a0 with ⟨p0, s0, sc1⟩
  rw [e0] at hm0
  have hm1 := materializeArg_wf (fns := fns) h65 depth sc1 a1 h1 (by omega) (by omega)
  rcases e1 : QbeToRB64.materializeArg depth sc1 a1 with ⟨p1, s1, sc2⟩
  rw [e1] at hm1
  have hm2 := materializeArg_wf (fns := fns) h65 depth sc2 a2 h2 (by omega) (by omega)
  rcases e2 : QbeToRB64.materializeArg depth sc2 a2 with ⟨p2, s2, sc3⟩
  rw [e2] at hm2
  dsimp only [QbeToRB64.emitTern]; rw [e0, e1, e2]
  exact allWf_append (allWf_append (allWf_append hm0.1 hm1.1) hm2.1)
    (allWf_singleton (hmk _ _ _ _ hdl hm0.2.1 hm1.2.1 hm2.2.1))

private theorem emitTern2_wf {fns : Array RB64.FnInfo} {caller : RB64.FnInfo}
    (h65 : caller.numSlots.toNat < 65536)
    (depth : Nat) {t0 t1 t2 : Ty} (a0 : Arg K t0) (a1 : Arg K t1) (a2 : Arg K t2)
    (mk : Slot → Slot → Slot → Slot → Slot → RB64.Instr)
    (h0 : ArgInScope depth a0) (h1 : ArgInScope depth a1) (h2 : ArgInScope depth a2)
    (hd : depth + 3 ≤ caller.numSlots.toNat)
    (hmk : ∀ d0 d1 x y z, d0.toNat < caller.numSlots.toNat → d1.toNat < caller.numSlots.toNat →
      x.toNat < caller.numSlots.toNat → y.toNat < caller.numSlots.toNat →
      z.toNat < caller.numSlots.toNat → (mk d0 d1 x y z).wf fns caller = true) :
    AllWf fns caller (QbeToRB64.emitTern2 depth a0 a1 a2 mk) := by
  have hd0 := u16_lt (by omega : depth < caller.numSlots.toNat) h65
  have hd1 := u16_lt (by omega : depth + 1 < caller.numSlots.toNat) h65
  have hm0 := materializeArg_wf (fns := fns) h65 depth depth a0 h0 (by omega) (by omega)
  rcases e0 : QbeToRB64.materializeArg depth depth a0 with ⟨p0, s0, sc1⟩
  rw [e0] at hm0
  have hm1 := materializeArg_wf (fns := fns) h65 depth sc1 a1 h1 (by omega) (by omega)
  rcases e1 : QbeToRB64.materializeArg depth sc1 a1 with ⟨p1, s1, sc2⟩
  rw [e1] at hm1
  have hm2 := materializeArg_wf (fns := fns) h65 depth sc2 a2 h2 (by omega) (by omega)
  rcases e2 : QbeToRB64.materializeArg depth sc2 a2 with ⟨p2, s2, sc3⟩
  rw [e2] at hm2
  dsimp only [QbeToRB64.emitTern2]; rw [e0, e1, e2]
  exact allWf_append (allWf_append (allWf_append hm0.1 hm1.1) hm2.1)
    (allWf_singleton (hmk _ _ _ _ _ hd0 hd1 hm0.2.1 hm1.2.1 hm2.2.1))

private theorem emitSextFixed_wf {fns : Array RB64.FnInfo} {caller : RB64.FnInfo}
    (tmp src : Slot) (w : Nat) (hw0 : 0 < w) (hw64 : w ≤ 64)
    (ht : tmp.toNat < caller.numSlots.toNat) (hs : src.toNat < caller.numSlots.toNat) :
    let (pre, out) := QbeToRB64.emitSextFixed tmp src w
    AllWf fns caller pre ∧ out.toNat < caller.numSlots.toNat := by
  dsimp only [QbeToRB64.emitSextFixed]
  split; · exact ⟨allWf_nil, hs⟩
  split; · exact ⟨allWf_singleton (by rb64_wf_close), ht⟩
  split; · exact ⟨allWf_singleton (by rb64_wf_close), ht⟩
  split; · exact ⟨allWf_singleton (by rb64_wf_close), ht⟩
  have hsh : (UInt8.ofNat (64 - w)).toNat < 64 := u8_lt_64 (by omega)
  exact ⟨allWf_cons (by rb64_wf_close) (allWf_singleton (by rb64_wf_close)), ht⟩

private theorem emitMaskTo_wf {fns : Array RB64.FnInfo} {caller : RB64.FnInfo}
    (d : Slot) (n : Nat) (hd : d.toNat < caller.numSlots.toNat) :
    AllWf fns caller (QbeToRB64.emitMaskTo d n) := by
  dsimp only [QbeToRB64.emitMaskTo]
  split; · exact allWf_nil
  split; · exact allWf_singleton (by rb64_wf_close)
  exact allWf_singleton (by rb64_wf_close)

private theorem emitSignedDiv_wf {fns : Array RB64.FnInfo} {caller : RB64.FnInfo}
    (h65 : caller.numSlots.toNat < 65536)
    (depth n : Nat) (hn0 : 0 < n) (hn64 : n ≤ 64) (a b : Arg K (.bits n))
    (mk : Slot → Slot → Slot → RB64.Width → RB64.Instr)
    (ha : ArgInScope depth a) (hb : ArgInScope depth b)
    (hreq : (if (QbeToRB64.widthOfNat? n).isSome then depth + 2 else depth + 5) ≤
      caller.numSlots.toNat)
    (hmk : ∀ d x y w, d.toNat < caller.numSlots.toNat → x.toNat < caller.numSlots.toNat →
      y.toNat < caller.numSlots.toNat → (mk d x y w).wf fns caller = true) :
    AllWf fns caller (QbeToRB64.emitSignedDiv depth n a b mk) := by
  dsimp only [QbeToRB64.emitSignedDiv]
  cases hw : QbeToRB64.widthOfNat? n with
  | some w =>
    simp only [hw, Option.isSome_some, ↓reduceIte] at hreq
    exact emitBinNoImm_wf h65 depth a b (fun d sa sb => mk d sa sb w) ha hb hreq
      (fun d x y hd hx hy => hmk d x y w hd hx hy)
  | none =>
    simp only [hw, Option.isSome_none, Bool.false_eq_true, ↓reduceIte] at hreq
    have hdl := u16_lt (by omega : depth < caller.numSlots.toNat) h65
    have hm1 := materializeArg_wf (fns := fns) h65 depth (depth + 1) a ha (by omega) (by omega)
    rcases h1 : QbeToRB64.materializeArg depth (depth + 1) a with ⟨pre1, sa0, sc1⟩
    rw [h1] at hm1
    have hm2 := materializeArg_wf (fns := fns) h65 depth sc1 b hb (by omega) (by omega)
    rcases h2 : QbeToRB64.materializeArg depth sc1 b with ⟨pre2, sb0, sc2⟩
    rw [h2] at hm2
    have htsa := u16_lt (by omega : sc2 < caller.numSlots.toNat) h65
    have htsb := u16_lt (by omega : sc2 + 1 < caller.numSlots.toNat) h65
    have hsh : (UInt8.ofNat (64 - n)).toNat < 64 := u8_lt_64 (by omega)
    have hsa0 := hm1.2.1; have hsb0 := hm2.2.1
    exact allWf_append (allWf_append hm1.1 hm2.1)
      (allWf_cons (by rb64_wf_close) (allWf_cons (by rb64_wf_close)
        (allWf_cons (by rb64_wf_close) (allWf_cons (by rb64_wf_close)
          (allWf_cons (hmk _ _ _ .w64 hdl htsa htsb) (allWf_singleton (by rb64_wf_close)))))))

/-! ## 3. Comparisons (`emitCmpRI`, `emitCmpRR`, `emitCmp`) -/

private theorem emitCmpRI_wf {fns : Array RB64.FnInfo} {caller : RB64.FnInfo}
    (h65 : caller.numSlots.toNat < 65536)
    (depth : Nat) (o : CmpOp) (w : Nat) (hw64 : w ≤ 64) (sa : Slot) (rawImm : UInt64)
    (hsa : sa.toNat < caller.numSlots.toNat) (hd : depth + 1 ≤ caller.numSlots.toNat) :
    AllWf fns caller (QbeToRB64.emitCmpRI depth o w sa rawImm) := by
  have hdl := u16_lt (by omega : depth < caller.numSlots.toNat) h65
  have h0 : (0 : UInt8).toNat < 10 := by decide
  have h1 : (1 : UInt8).toNat < 10 := by decide
  have h2 : (2 : UInt8).toNat < 10 := by decide
  have h5 : (5 : UInt8).toNat < 10 := by decide
  have h6 : (6 : UInt8).toNat < 10 := by decide
  have h9 : (9 : UInt8).toNat < 10 := by decide
  dsimp only [QbeToRB64.emitCmpRI]
  split
  · cases o with
    | eq => exact allWf_singleton (by rb64_wf_close)
    | ne =>
      dsimp only; split
      · exact allWf_singleton (by rb64_wf_close)
      · exact allWf_cons (by rb64_wf_close) (allWf_singleton (by rb64_wf_close))
    | ult =>
      dsimp only; split <;> exact allWf_singleton (by rb64_wf_close)
    | ule | ugt | uge =>
      dsimp only; split
      · exact allWf_singleton (by rb64_wf_close)
      · split <;> exact allWf_singleton (by rb64_wf_close)
    | _ => exact allWf_singleton rfl
  · by_cases hw0 : w = 0
    · subst hw0; simp only [beq_self_eq_true, ↓reduceIte]
      exact allWf_singleton (by rb64_wf_close)
    · have hne0 : (w == 0) = false := beq_false_of_ne hw0
      simp only [hne0, Bool.false_eq_true, ↓reduceIte]
      cases QbeToRB64.widthOfNat? w with
      | some bw =>
        cases o with
        | slt => exact allWf_singleton (by rb64_wf_close)
        | sge | sle | sgt =>
          dsimp only; split <;> exact allWf_singleton (by rb64_wf_close)
        | _ => exact allWf_singleton rfl
      | none =>
        have hsext := emitSextFixed_wf (fns := fns) (caller := caller) (UInt16.ofNat depth) sa w
          (Nat.pos_of_ne_zero hw0) hw64 hdl hsa
        rcases hs : QbeToRB64.emitSextFixed (UInt16.ofNat depth) sa w with ⟨pre, ta⟩
        rw [hs] at hsext
        have hta := hsext.2
        cases o with
        | slt | sge => exact allWf_append hsext.1 (allWf_singleton (by rb64_wf_close))
        | sle | sgt =>
          dsimp only; split
          · exact allWf_singleton (by rb64_wf_close)
          · exact allWf_append hsext.1 (allWf_singleton (by rb64_wf_close))
        | _ => exact allWf_singleton rfl

private theorem emitCmpRR_wf {fns : Array RB64.FnInfo} {caller : RB64.FnInfo}
    (h65 : caller.numSlots.toNat < 65536)
    (depth : Nat) (o : CmpOp) (w : Nat) (hw64 : w ≤ 64) (sa sb : Slot)
    (hsa : sa.toNat < caller.numSlots.toNat) (hsb : sb.toNat < caller.numSlots.toNat)
    (hd : depth + 2 ≤ caller.numSlots.toNat) :
    AllWf fns caller (QbeToRB64.emitCmpRR depth o w sa sb) := by
  have hdl := u16_lt (by omega : depth < caller.numSlots.toNat) h65
  have h0 : (0 : UInt8).toNat < 10 := by decide
  have h1 : (1 : UInt8).toNat < 10 := by decide
  have h2 : (2 : UInt8).toNat < 10 := by decide
  have h5 : (5 : UInt8).toNat < 10 := by decide
  have h6 : (6 : UInt8).toNat < 10 := by decide
  have h9 : (9 : UInt8).toNat < 10 := by decide
  dsimp only [QbeToRB64.emitCmpRR]
  split
  · cases o with
    | eq | ne | ult | ugt | uge | ule => exact allWf_singleton (by rb64_wf_close)
    | _ => exact allWf_singleton rfl
  · by_cases hw0 : w = 0
    · subst hw0; simp only [beq_self_eq_true, ↓reduceIte]
      exact allWf_singleton (by rb64_wf_close)
    · have hne0 : (w == 0) = false := beq_false_of_ne hw0
      simp only [hne0, Bool.false_eq_true, ↓reduceIte]
      have ht1 := u16_lt (by omega : depth + 1 < caller.numSlots.toNat) h65
      have hs1 := emitSextFixed_wf (fns := fns) (caller := caller) (UInt16.ofNat depth) sa w
        (Nat.pos_of_ne_zero hw0) hw64 hdl hsa
      have hs2 := emitSextFixed_wf (fns := fns) (caller := caller) (UInt16.ofNat (depth + 1)) sb w
        (Nat.pos_of_ne_zero hw0) hw64 ht1 hsb
      rcases e1 : QbeToRB64.emitSextFixed (UInt16.ofNat depth) sa w with ⟨p1, ta⟩
      rcases e2 : QbeToRB64.emitSextFixed (UInt16.ofNat (depth + 1)) sb w with ⟨p2, tb⟩
      rw [e1] at hs1; rw [e2] at hs2
      have hta := hs1.2; have htb := hs2.2
      refine allWf_append (allWf_append hs1.1 hs2.1) ?_
      cases o with
      | slt | sgt | sge | sle => exact allWf_singleton (by rb64_wf_close)
      | _ => exact allWf_singleton rfl

private theorem emitCmp_wf {fns : Array RB64.FnInfo} {caller : RB64.FnInfo}
    (h65 : caller.numSlots.toNat < 65536)
    (depth w : Nat) (hw64 : w ≤ 64) (o : CmpOp) {t : Ty} (a b : Arg K t)
    (ha : ArgInScope depth a) (hb : ArgInScope depth b)
    (hd : depth + 2 ≤ caller.numSlots.toNat) :
    AllWf fns caller (QbeToRB64.emitCmp depth o w a b) := by
  have hdl := u16_lt (by omega : depth < caller.numSlots.toNat) h65
  cases a with
  | var i =>
    have hi := slotOf_lt_ns ha (by omega : depth ≤ caller.numSlots.toNat) h65
    cases b with
    | var j =>
      exact emitCmpRR_wf h65 depth o w hw64 _ _ hi (slotOf_lt_ns hb (by omega) h65) hd
    | imm c =>
      exact emitCmpRI_wf h65 depth o w hw64 _ (encVal c) hi (by omega)
  | imm c1 =>
    cases b with
    | var j =>
      exact emitCmpRI_wf h65 depth o.swap w hw64 _ (encVal c1)
        (slotOf_lt_ns hb (by omega) h65) (by omega)
    | imm c2 =>
      exact allWf_singleton (by rb64_wf_close)

/-! ## 4. `emitOp` Well-Formedness (Split by Category) -/

private theorem emitOp_wf_shift (fns : Array RB64.FnInfo) (caller : RB64.FnInfo)
    (h65 : caller.numSlots.toNat < 65536) (depth n : Nat) (hn64 : n ≤ 64)
    (a b : Arg K (.bits n)) (ha : ArgInScope depth a) (hb : ArgInScope depth b)
    (hreq : (if n == 0 || n == 32 || n == 64 then depth + 1 else depth + 3) ≤
      caller.numSlots.toNat) :
    AllWf fns caller (QbeToRB64.emitOp depth ⟨.shl (.bits n), (a, b, ())⟩) ∧
    AllWf fns caller (QbeToRB64.emitOp depth ⟨.lshr (.bits n), (a, b, ())⟩) ∧
    AllWf fns caller (QbeToRB64.emitOp depth ⟨.ashr (.bits n), (a, b, ())⟩) := by
  by_cases hn0 : n = 0
  · subst hn0; simp only [beq_self_eq_true, Bool.true_or, ↓reduceIte] at hreq
    have hdl := u16_lt (by omega : depth < caller.numSlots.toNat) h65
    exact ⟨allWf_singleton (by rb64_wf_close), allWf_singleton (by rb64_wf_close),
      allWf_singleton (by rb64_wf_close)⟩
  · have hpos : 0 < n := Nat.pos_of_ne_zero hn0
    have hne0 : (n == 0) = false := beq_false_of_ne hn0
    by_cases hn64e : n = 64
    · subst hn64e; simp only [beq_self_eq_true, Bool.or_true, ↓reduceIte] at hreq
      refine ⟨?_, ?_, ?_⟩
      · exact emitShiftFixed_wf h65 depth 64 (by decide) a b .sll .slli ha hb hreq
          (fun _ _ _ _ _ _ => by rb64_wf_close)
          (fun _ _ _ _ _ hlt => by have := u8_lt_64 hlt; rb64_wf_close)
      · exact emitShiftFixed_wf h65 depth 64 (by decide) a b .srl .srli ha hb hreq
          (fun _ _ _ _ _ _ => by rb64_wf_close)
          (fun _ _ _ _ _ hlt => by have := u8_lt_64 hlt; rb64_wf_close)
      · exact emitShiftFixed_wf h65 depth 64 (by decide) a b .sra .srai ha hb hreq
          (fun _ _ _ _ _ _ => by rb64_wf_close)
          (fun _ _ _ _ _ hlt => by have := u8_lt_64 hlt; rb64_wf_close)
    · have hne64 : (n == 64) = false := beq_false_of_ne hn64e
      by_cases hn32 : n = 32
      · subst hn32; simp only [beq_self_eq_true, Bool.true_or, Bool.or_true, ↓reduceIte] at hreq
        have hdl := u16_lt (by omega : depth < caller.numSlots.toNat) h65
        refine ⟨?_, ?_, ?_⟩
        · exact emitShiftFixed_wf h65 depth 32 (by decide) a b .sllzw .sllizw ha hb hreq
            (fun _ _ _ _ _ _ => by rb64_wf_close)
            (fun _ _ _ _ _ hlt => by have := u8_lt_32 hlt; rb64_wf_close)
        · exact emitShiftFixed_wf h65 depth 32 (by decide) a b .srlzw .srli ha hb hreq
            (fun _ _ _ _ _ _ => by rb64_wf_close)
            (fun _ _ _ _ _ hlt => by have := u8_lt_64 (Nat.lt_trans hlt (by decide)); rb64_wf_close)
        · cases a with
          | var i =>
            have hi := slotOf_lt_ns ha (by omega : depth ≤ caller.numSlots.toNat) h65
            cases b with
            | imm c =>
              have hamt := u8_lt_32 (Nat.mod_lt c.toNat (by decide))
              exact allWf_cons (by rb64_wf_close) (allWf_singleton (by rb64_wf_close))
            | var j =>
              have hj := slotOf_lt_ns hb (by omega : depth ≤ caller.numSlots.toNat) h65
              exact allWf_singleton (by rb64_wf_close)
          | imm c1 =>
            cases b with
            | imm c2 =>
              have hamt := u8_lt_32 (Nat.mod_lt c2.toNat (by decide))
              exact allWf_cons (by rb64_wf_close)
                (allWf_cons (by rb64_wf_close) (allWf_singleton (by rb64_wf_close)))
            | var j =>
              have hj := slotOf_lt_ns hb (by omega : depth ≤ caller.numSlots.toNat) h65
              exact allWf_cons (by rb64_wf_close) (allWf_singleton (by rb64_wf_close))
      · have hne32 : (n == 32) = false := beq_false_of_ne hn32
        simp only [hne0, hne32, hne64, Bool.or_self, Bool.false_eq_true, ↓reduceIte] at hreq
        have hdl := u16_lt (by omega : depth < caller.numSlots.toNat) h65
        have hsh : (UInt8.ofNat (64 - n)).toNat < 64 := u8_lt_64 (by omega)
        refine ⟨?_, ?_, ?_⟩
        · change AllWf fns caller
            (if n == 0 then _ else if n == 64 then _ else if n == 32 then _ else _)
          simp only [hne0, hne64, hne32, Bool.false_eq_true, ↓reduceIte]
          cases b with
          | imm c =>
            have hm := materializeArg_wf (fns := fns) h65 depth depth a ha (by omega) (by omega)
            rcases h1 : QbeToRB64.materializeArg depth depth a with ⟨pre, sa, sc⟩
            rw [h1] at hm
            have hsa := hm.2.1
            have hamt := u8_lt_64 (Nat.lt_trans (Nat.mod_lt c.toNat hpos) (by omega))
            exact allWf_append hm.1
              (allWf_cons (by rb64_wf_close) (allWf_singleton (by rb64_wf_close)))
          | var j =>
            have hm1 := materializeArg_wf (fns := fns) h65 depth (depth + 1) a ha
              (by omega) (by omega)
            rcases h1 : QbeToRB64.materializeArg depth (depth + 1) a with ⟨pre1, sa, sc1⟩
            rw [h1] at hm1
            have hm2 := materializeArg_wf (fns := fns) h65 depth sc1 (.var j : Arg K (.bits n)) hb
              (by omega) (by omega)
            rcases h2 : QbeToRB64.materializeArg depth sc1 (.var j : Arg K (.bits n)) with
              ⟨pre2, sb, sc2⟩
            rw [h2] at hm2
            have hsc2 : sc2 = depth + 1 + argImmCost a := by
              have hcb : argImmCost (.var j : Arg K (.bits n)) = 0 := rfl; omega
            have htn := u16_lt (by omega : sc2 < caller.numSlots.toNat) h65
            have hsa := hm1.2.1; have hsb := hm2.2.1
            exact allWf_append (allWf_append hm1.1 hm2.1)
              (allWf_cons (by rb64_wf_close) (allWf_cons (by rb64_wf_close)
                (allWf_cons (by rb64_wf_close) (allWf_singleton (by rb64_wf_close)))))
        · change AllWf fns caller
            (if n == 0 then _ else if n == 64 then _ else if n == 32 then _ else _)
          simp only [hne0, hne64, hne32, Bool.false_eq_true, ↓reduceIte]
          cases b with
          | imm c =>
            have hm := materializeArg_wf (fns := fns) h65 depth depth a ha (by omega) (by omega)
            rcases h1 : QbeToRB64.materializeArg depth depth a with ⟨pre, sa, sc⟩
            rw [h1] at hm
            have hsa := hm.2.1
            have hamt := u8_lt_64 (Nat.lt_trans (Nat.mod_lt c.toNat hpos) (by omega))
            exact allWf_append hm.1 (allWf_singleton (by rb64_wf_close))
          | var j =>
            have hm1 := materializeArg_wf (fns := fns) h65 depth (depth + 1) a ha
              (by omega) (by omega)
            rcases h1 : QbeToRB64.materializeArg depth (depth + 1) a with ⟨pre1, sa, sc1⟩
            rw [h1] at hm1
            have hm2 := materializeArg_wf (fns := fns) h65 depth sc1 (.var j : Arg K (.bits n)) hb
              (by omega) (by omega)
            rcases h2 : QbeToRB64.materializeArg depth sc1 (.var j : Arg K (.bits n)) with
              ⟨pre2, sb, sc2⟩
            rw [h2] at hm2
            have hsc2 : sc2 = depth + 1 + argImmCost a := by
              have hcb : argImmCost (.var j : Arg K (.bits n)) = 0 := rfl; omega
            have htn := u16_lt (by omega : sc2 < caller.numSlots.toNat) h65
            have hsa := hm1.2.1; have hsb := hm2.2.1
            exact allWf_append (allWf_append hm1.1 hm2.1)
              (allWf_cons (by rb64_wf_close) (allWf_cons (by rb64_wf_close)
                (allWf_singleton (by rb64_wf_close))))
        · change AllWf fns caller
            (if n == 0 then _ else if n == 64 then _ else if n == 32 then _ else _)
          simp only [hne0, hne64, hne32, Bool.false_eq_true, ↓reduceIte]
          cases b with
          | imm c =>
            have hm := materializeArg_wf (fns := fns) h65 depth depth a ha (by omega) (by omega)
            rcases h1 : QbeToRB64.materializeArg depth depth a with ⟨pre, sa, sc⟩
            rw [h1] at hm
            have hsa := hm.2.1
            have hsum : (UInt8.ofNat (64 - n) + UInt8.ofNat (c.toNat % n)).toNat < 64 := by
              have hlt := Nat.mod_lt c.toNat hpos
              rw [UInt8.toNat_add, UInt8.toNat_ofNat', UInt8.toNat_ofNat',
                Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega),
                Nat.mod_eq_of_lt (by omega)]
              omega
            exact allWf_append hm.1
              (allWf_cons (by rb64_wf_close) (allWf_cons (by rb64_wf_close)
                (allWf_singleton (by rb64_wf_close))))
          | var j =>
            have hm1 := materializeArg_wf (fns := fns) h65 depth (depth + 1) a ha
              (by omega) (by omega)
            rcases h1 : QbeToRB64.materializeArg depth (depth + 1) a with ⟨pre1, sa, sc1⟩
            rw [h1] at hm1
            have hm2 := materializeArg_wf (fns := fns) h65 depth sc1 (.var j : Arg K (.bits n)) hb
              (by omega) (by omega)
            rcases h2 : QbeToRB64.materializeArg depth sc1 (.var j : Arg K (.bits n)) with
              ⟨pre2, sb, sc2⟩
            rw [h2] at hm2
            have hsc2 : sc2 = depth + 1 + argImmCost a := by
              have hcb : argImmCost (.var j : Arg K (.bits n)) = 0 := rfl; omega
            have htn := u16_lt (by omega : sc2 < caller.numSlots.toNat) h65
            have hsa := hm1.2.1; have hsb := hm2.2.1
            exact allWf_append (allWf_append hm1.1 hm2.1)
              (allWf_cons (by rb64_wf_close) (allWf_cons (by rb64_wf_close)
                (allWf_cons (by rb64_wf_close) (allWf_cons (by rb64_wf_close)
                  (allWf_cons (by rb64_wf_close) (allWf_singleton (by rb64_wf_close)))))))

private theorem emitOp_wf_rot (fns : Array RB64.FnInfo) (caller : RB64.FnInfo)
    (h65 : caller.numSlots.toNat < 65536) (depth n : Nat) (hn64 : n ≤ 64)
    (a b : Arg K (.bits n)) (ha : ArgInScope depth a) (hb : ArgInScope depth b)
    (hreq : (if n == 0 then depth + 1 else if n == 64 then depth + 2 else depth + 6) ≤
      caller.numSlots.toNat) :
    AllWf fns caller (QbeToRB64.emitOp depth ⟨.rotl (.bits n), (a, b, ())⟩) ∧
    AllWf fns caller (QbeToRB64.emitOp depth ⟨.rotr (.bits n), (a, b, ())⟩) := by
  by_cases hn0 : n = 0
  · subst hn0; simp only [beq_self_eq_true, ↓reduceIte] at hreq
    have hdl := u16_lt (by omega : depth < caller.numSlots.toNat) h65
    exact ⟨allWf_singleton (by rb64_wf_close), allWf_singleton (by rb64_wf_close)⟩
  · have hpos : 0 < n := Nat.pos_of_ne_zero hn0
    have hne0 : (n == 0) = false := beq_false_of_ne hn0
    by_cases hn64e : n = 64
    · subst hn64e
      have hne0' : (64 == 0) = false := by decide
      simp only [hne0', beq_self_eq_true, Bool.false_eq_true, ↓reduceIte] at hreq
      have hdl := u16_lt (by omega : depth < caller.numSlots.toNat) h65
      refine ⟨?_, ?_⟩
      · cases a with
        | imm c1 =>
          cases b with
          | imm c2 => exact allWf_singleton (by rb64_wf_close)
          | var j =>
            exact emitBinNoImm_wf h65 depth (.imm c1) (.var j) .rol ha hb hreq
              (fun _ _ _ _ _ _ => by rb64_wf_close)
        | var i =>
          cases b with
          | imm c =>
            have hi := slotOf_lt_ns ha (by omega : depth ≤ caller.numSlots.toNat) h65
            change AllWf fns caller (if c.toNat % 64 == 0 then _ else _)
            by_cases hamt : c.toNat % 64 = 0
            · simp only [hamt, beq_self_eq_true, ↓reduceIte]
              exact allWf_singleton (by rb64_wf_close)
            · have hne : (c.toNat % 64 == 0) = false := beq_false_of_ne hamt
              simp only [hne, Bool.false_eq_true, ↓reduceIte]
              have hr := u8_lt_64 (n := 64 - c.toNat % 64)
                (by have := Nat.mod_lt c.toNat (by decide : 0 < 64); omega)
              exact allWf_singleton (by rb64_wf_close)
          | var j =>
            exact emitBinNoImm_wf h65 depth (.var i) (.var j) .rol ha hb hreq
              (fun _ _ _ _ _ _ => by rb64_wf_close)
      · cases a with
        | imm c1 =>
          cases b with
          | imm c2 => exact allWf_singleton (by rb64_wf_close)
          | var j =>
            exact emitBinNoImm_wf h65 depth (.imm c1) (.var j) .ror ha hb hreq
              (fun _ _ _ _ _ _ => by rb64_wf_close)
        | var i =>
          cases b with
          | imm c =>
            have hi := slotOf_lt_ns ha (by omega : depth ≤ caller.numSlots.toNat) h65
            change AllWf fns caller (if c.toNat % 64 == 0 then _ else _)
            by_cases hamt : c.toNat % 64 = 0
            · simp only [hamt, beq_self_eq_true, ↓reduceIte]
              exact allWf_singleton (by rb64_wf_close)
            · have hne : (c.toNat % 64 == 0) = false := beq_false_of_ne hamt
              simp only [hne, Bool.false_eq_true, ↓reduceIte]
              have hr := u8_lt_64 (Nat.mod_lt c.toNat (by decide : 0 < 64))
              exact allWf_singleton (by rb64_wf_close)
          | var j =>
            exact emitBinNoImm_wf h65 depth (.var i) (.var j) .ror ha hb hreq
              (fun _ _ _ _ _ _ => by rb64_wf_close)
    · have hne64 : (n == 64) = false := beq_false_of_ne hn64e
      simp only [hne0, hne64, Bool.false_eq_true, ↓reduceIte] at hreq
      have hdl := u16_lt (by omega : depth < caller.numSlots.toNat) h65
      refine ⟨?_, ?_⟩
      · change AllWf fns caller (if n == 0 then _ else if n == 64 then _ else _)
        simp only [hne0, hne64, Bool.false_eq_true, ↓reduceIte]
        cases b with
        | imm c =>
          by_cases hamt : c.toNat % n = 0
          · simp only [hamt, beq_self_eq_true, ↓reduceIte]
            exact emitMoveArg_wf h65 depth a ha (by omega)
          · have hne : (c.toNat % n == 0) = false := beq_false_of_ne hamt
            simp only [hne, Bool.false_eq_true, ↓reduceIte]
            have hm := materializeArg_wf (fns := fns) h65 depth (depth + 1) a ha
              (by omega) (by omega)
            rcases h1 : QbeToRB64.materializeArg depth (depth + 1) a with ⟨pre, sa, sc1⟩
            rw [h1] at hm
            have hsa := hm.2.1; have htlo := u16_lt (by omega : sc1 < caller.numSlots.toNat) h65
            have h1lt := u8_lt_64 (Nat.lt_trans (Nat.mod_lt c.toNat hpos) (by omega))
            have h2lt := u8_lt_64 (by omega : n - c.toNat % n < 64)
            exact allWf_append hm.1
              (allWf_cons (by rb64_wf_close) (allWf_cons (by rb64_wf_close)
                (allWf_cons (by rb64_wf_close) (allWf_singleton (by rb64_wf_close)))))
        | var j =>
          have hm1 := materializeArg_wf (fns := fns) h65 depth (depth + 1) a ha
            (by omega) (by omega)
          rcases h1 : QbeToRB64.materializeArg depth (depth + 1) a with ⟨pre1, sa, sc1⟩
          rw [h1] at hm1
          have hm2 := materializeArg_wf (fns := fns) h65 depth sc1 (.var j : Arg K (.bits n)) hb
            (by omega) (by omega)
          rcases h2 : QbeToRB64.materializeArg depth sc1 (.var j : Arg K (.bits n)) with
            ⟨pre2, sb, sc2⟩
          rw [h2] at hm2
          have hsc2 : sc2 = depth + 1 + argImmCost a := by
            have hcb : argImmCost (.var j : Arg K (.bits n)) = 0 := rfl; omega
          have htn := u16_lt (by omega : sc2 < caller.numSlots.toNat) h65
          have hta := u16_lt (by omega : sc2 + 1 < caller.numSlots.toNat) h65
          have htr := u16_lt (by omega : sc2 + 2 < caller.numSlots.toNat) h65
          have htl := u16_lt (by omega : sc2 + 3 < caller.numSlots.toNat) h65
          have hsa := hm1.2.1; have hsb := hm2.2.1
          exact allWf_append (allWf_append hm1.1 hm2.1)
            (allWf_cons (by rb64_wf_close) (allWf_cons (by rb64_wf_close)
              (allWf_cons (by rb64_wf_close) (allWf_cons (by rb64_wf_close)
                (allWf_cons (by rb64_wf_close) (allWf_cons (by rb64_wf_close)
                  (allWf_singleton (by rb64_wf_close))))))))
      · change AllWf fns caller (if n == 0 then _ else if n == 64 then _ else _)
        simp only [hne0, hne64, Bool.false_eq_true, ↓reduceIte]
        cases b with
        | imm c =>
          by_cases hamt : c.toNat % n = 0
          · simp only [hamt, beq_self_eq_true, ↓reduceIte]
            exact emitMoveArg_wf h65 depth a ha (by omega)
          · have hne : (c.toNat % n == 0) = false := beq_false_of_ne hamt
            simp only [hne, Bool.false_eq_true, ↓reduceIte]
            have hm := materializeArg_wf (fns := fns) h65 depth (depth + 1) a ha
              (by omega) (by omega)
            rcases h1 : QbeToRB64.materializeArg depth (depth + 1) a with ⟨pre, sa, sc1⟩
            rw [h1] at hm
            have hsa := hm.2.1; have htlo := u16_lt (by omega : sc1 < caller.numSlots.toNat) h65
            have h1lt := u8_lt_64 (Nat.lt_trans (Nat.mod_lt c.toNat hpos) (by omega))
            have h2lt := u8_lt_64 (by omega : n - c.toNat % n < 64)
            exact allWf_append hm.1
              (allWf_cons (by rb64_wf_close) (allWf_cons (by rb64_wf_close)
                (allWf_cons (by rb64_wf_close) (allWf_singleton (by rb64_wf_close)))))
        | var j =>
          have hm1 := materializeArg_wf (fns := fns) h65 depth (depth + 1) a ha
            (by omega) (by omega)
          rcases h1 : QbeToRB64.materializeArg depth (depth + 1) a with ⟨pre1, sa, sc1⟩
          rw [h1] at hm1
          have hm2 := materializeArg_wf (fns := fns) h65 depth sc1 (.var j : Arg K (.bits n)) hb
            (by omega) (by omega)
          rcases h2 : QbeToRB64.materializeArg depth sc1 (.var j : Arg K (.bits n)) with
            ⟨pre2, sb, sc2⟩
          rw [h2] at hm2
          have hsc2 : sc2 = depth + 1 + argImmCost a := by
            have hcb : argImmCost (.var j : Arg K (.bits n)) = 0 := rfl; omega
          have htn := u16_lt (by omega : sc2 < caller.numSlots.toNat) h65
          have hta := u16_lt (by omega : sc2 + 1 < caller.numSlots.toNat) h65
          have htr := u16_lt (by omega : sc2 + 2 < caller.numSlots.toNat) h65
          have htl := u16_lt (by omega : sc2 + 3 < caller.numSlots.toNat) h65
          have hsa := hm1.2.1; have hsb := hm2.2.1
          exact allWf_append (allWf_append hm1.1 hm2.1)
            (allWf_cons (by rb64_wf_close) (allWf_cons (by rb64_wf_close)
              (allWf_cons (by rb64_wf_close) (allWf_cons (by rb64_wf_close)
                (allWf_cons (by rb64_wf_close) (allWf_cons (by rb64_wf_close)
                  (allWf_singleton (by rb64_wf_close))))))))

private theorem emitOp_wf_wide (fns : Array RB64.FnInfo) (caller : RB64.FnInfo)
    (h65 : caller.numSlots.toNat < 65536) (depth : Nat)
    {as rs : List Ty} (c : OpCode as rs) (args : Tup (Arg K) as)
    (hsup : opCodeFiSupported c = true) (hin : ArgsInScope depth args)
    (hreq : opReqSlotsNorm depth c ≤ caller.numSlots.toNat)
    (hkind : match as, rs, c with
      | _, _, .addc _ | _, _, .subb _ | _, _, .umulw _ | _, _, .smulw _ => True
      | _, _, _ => False) :
    AllWf fns caller (QbeToRB64.emitOp depth ⟨c, args⟩) := by
  cases c with
  | addc n =>
    rcases args with ⟨a, b, c0, ⟨⟩⟩; rcases hin with ⟨ha, hb, hc0, _⟩
    dsimp only [opCodeFiSupported] at hsup; simp only [decide_eq_true_eq] at hsup
    dsimp only [opReqSlotsNorm] at hreq
    by_cases hn64 : n = 64
    · subst hn64; simp only [beq_self_eq_true, ↓reduceIte] at hreq
      exact emitTern2_wf h65 depth a b c0 .addc ha hb hc0 hreq
        (fun _ _ _ _ _ _ _ _ _ _ => by rb64_wf_close)
    · have hne64 : (n == 64) = false := beq_false_of_ne hn64
      simp only [hne64, Bool.false_eq_true, ↓reduceIte] at hreq
      have hd0 := u16_lt (by omega : depth < caller.numSlots.toNat) h65
      have hd1 := u16_lt (by omega : depth + 1 < caller.numSlots.toNat) h65
      change AllWf fns caller (if n == 64 then _ else if n == 0 then _ else _)
      simp only [hne64, Bool.false_eq_true, ↓reduceIte]
      by_cases hn0 : n = 0
      · subst hn0; simp only [beq_self_eq_true, ↓reduceIte]
        have hm := materializeArg_wf (fns := fns) h65 depth (depth + 2) c0 hc0 (by omega) (by omega)
        rcases h1 : QbeToRB64.materializeArg depth (depth + 2) c0 with ⟨pre, sc, _⟩
        rw [h1] at hm; have hsc := hm.2.1
        have h1lt : (1 : UInt8).toNat < 10 := by decide
        exact allWf_append hm.1 (allWf_cons (by rb64_wf_close) (allWf_singleton (by rb64_wf_close)))
      · have hne0 : (n == 0) = false := beq_false_of_ne hn0
        simp only [hne0, Bool.false_eq_true, ↓reduceIte]
        have hm0 := materializeArg_wf (fns := fns) h65 depth (depth + 2) a ha (by omega) (by omega)
        rcases e0 : QbeToRB64.materializeArg depth (depth + 2) a with ⟨p0, sa, sc1⟩
        rw [e0] at hm0
        have hm1 := materializeArg_wf (fns := fns) h65 depth sc1 b hb (by omega) (by omega)
        rcases e1 : QbeToRB64.materializeArg depth sc1 b with ⟨p1, sb, sc2⟩
        rw [e1] at hm1
        have hm2 := materializeArg_wf (fns := fns) h65 depth sc2 c0 hc0 (by omega) (by omega)
        rcases e2 : QbeToRB64.materializeArg depth sc2 c0 with ⟨p2, sc, _⟩
        rw [e2] at hm2
        have hsa := hm0.2.1; have hsb := hm1.2.1; have hsc := hm2.2.1
        have hnlt := u8_lt_64 (by omega : n < 64)
        have h1lt : (1 : UInt8).toNat < 10 := by decide
        exact allWf_append (allWf_append (allWf_append hm0.1 hm1.1) hm2.1)
          (allWf_cons (by rb64_wf_close) (allWf_cons (by rb64_wf_close)
            (allWf_cons (by rb64_wf_close) (allWf_cons (by rb64_wf_close)
              (allWf_singleton (by rb64_wf_close))))))
  | subb n =>
    rcases args with ⟨a, b, c0, ⟨⟩⟩; rcases hin with ⟨ha, hb, hc0, _⟩
    dsimp only [opReqSlotsNorm] at hreq
    have hd0 := u16_lt (by omega : depth < caller.numSlots.toNat) h65
    have hd1 := u16_lt (by omega : depth + 1 < caller.numSlots.toNat) h65
    by_cases hn64 : n = 64
    · subst hn64
      exact emitTern2_wf h65 depth a b c0 .subb ha hb hc0 hreq
        (fun _ _ _ _ _ _ _ _ _ _ => by rb64_wf_close)
    · have hne64 : (n == 64) = false := beq_false_of_ne hn64
      change AllWf fns caller (if n == 64 then _ else if n == 0 then _ else _)
      simp only [hne64, Bool.false_eq_true, ↓reduceIte]
      by_cases hn0 : n = 0
      · subst hn0; simp only [beq_self_eq_true, ↓reduceIte]
        have hm := materializeArg_wf (fns := fns) h65 depth (depth + 2) c0 hc0 (by omega) (by omega)
        rcases h1 : QbeToRB64.materializeArg depth (depth + 2) c0 with ⟨pre, sc, _⟩
        rw [h1] at hm; have hsc := hm.2.1
        have h1lt : (1 : UInt8).toNat < 10 := by decide
        exact allWf_append hm.1 (allWf_cons (by rb64_wf_close) (allWf_singleton (by rb64_wf_close)))
      · have hne0 : (n == 0) = false := beq_false_of_ne hn0
        simp only [hne0, Bool.false_eq_true, ↓reduceIte]
        exact allWf_append (emitTern2_wf h65 depth a b c0 .subb ha hb hc0 hreq
          (fun _ _ _ _ _ _ _ _ _ _ => by rb64_wf_close))
          (allWf_singleton (by rb64_wf_close))
  | umulw n =>
    rcases args with ⟨a, b, ⟨⟩⟩; rcases hin with ⟨ha, hb, _⟩
    dsimp only [opCodeFiSupported] at hsup; simp only [decide_eq_true_eq] at hsup
    dsimp only [opReqSlotsNorm] at hreq
    by_cases hn0 : n = 0
    · subst hn0; simp only [beq_self_eq_true, Bool.true_or, ↓reduceIte] at hreq
      have hd0 := u16_lt (by omega : depth < caller.numSlots.toNat) h65
      have hd1 := u16_lt (by omega : depth + 1 < caller.numSlots.toNat) h65
      exact allWf_cons (by rb64_wf_close) (allWf_singleton (by rb64_wf_close))
    · have hne0 : (n == 0) = false := beq_false_of_ne hn0
      by_cases hn64 : n = 64
      · subst hn64; simp only [beq_self_eq_true, Bool.or_true, ↓reduceIte] at hreq
        exact emitBin2_wf h65 depth a b .umulw ha hb hreq (fun _ _ _ _ _ _ _ _ => by rb64_wf_close)
      · have hne64 : (n == 64) = false := beq_false_of_ne hn64
        simp only [hne0, hne64, Bool.or_self, Bool.false_eq_true, ↓reduceIte] at hreq
        have hd0 := u16_lt (by omega : depth < caller.numSlots.toNat) h65
        have hd1 := u16_lt (by omega : depth + 1 < caller.numSlots.toNat) h65
        change AllWf fns caller (if n == 0 then _ else if n == 64 then _ else if n == 32 then _ else
          if n < 32 then _ else _)
        simp only [hne0, hne64, Bool.false_eq_true, ↓reduceIte]
        have hm1 := materializeArg_wf (fns := fns) h65 depth (depth + 2) a ha (by omega) (by omega)
        rcases h1 : QbeToRB64.materializeArg depth (depth + 2) a with ⟨pre1, sa, sc1⟩
        rw [h1] at hm1
        have hm2 := materializeArg_wf (fns := fns) h65 depth sc1 b hb (by omega) (by omega)
        rcases h2 : QbeToRB64.materializeArg depth sc1 b with ⟨pre2, sb, sc2⟩
        rw [h2] at hm2
        have hsa := hm1.2.1; have hsb := hm2.2.1
        by_cases hn32 : n = 32
        · subst hn32; simp only [beq_self_eq_true, ↓reduceIte]
          have h32 : (32 : UInt8).toNat < 64 := by decide
          exact allWf_append (allWf_append hm1.1 hm2.1)
            (allWf_cons (by rb64_wf_close) (allWf_cons (by rb64_wf_close)
              (allWf_singleton (by rb64_wf_close))))
        · have hne32 : (n == 32) = false := beq_false_of_ne hn32
          simp only [hne32, Bool.false_eq_true, ↓reduceIte]
          have hnlt := u8_lt_64 (by omega : n < 64)
          by_cases hlt32 : n < 32
          · simp only [hlt32, ↓reduceIte]
            exact allWf_append (allWf_append hm1.1 hm2.1)
              (allWf_cons (by rb64_wf_close) (allWf_cons (by rb64_wf_close)
                (allWf_singleton (by rb64_wf_close))))
          · simp only [hlt32, ↓reduceIte]
            have ht := u16_lt (by omega : sc2 < caller.numSlots.toNat) h65
            have h64m := u8_lt_64 (by omega : 64 - n < 64)
            exact allWf_append (allWf_append hm1.1 hm2.1)
              (allWf_cons (by rb64_wf_close) (allWf_cons (by rb64_wf_close)
                (allWf_cons (by rb64_wf_close) (allWf_cons (by rb64_wf_close)
                  (allWf_cons (by rb64_wf_close) (allWf_singleton (by rb64_wf_close)))))))
  | smulw n =>
    rcases args with ⟨a, b, ⟨⟩⟩; rcases hin with ⟨ha, hb, _⟩
    dsimp only [opCodeFiSupported] at hsup; simp only [decide_eq_true_eq] at hsup
    dsimp only [opReqSlotsNorm] at hreq
    by_cases hn0 : n = 0
    · subst hn0; simp only [beq_self_eq_true, ↓reduceIte] at hreq
      have hd0 := u16_lt (by omega : depth < caller.numSlots.toNat) h65
      have hd1 := u16_lt (by omega : depth + 1 < caller.numSlots.toNat) h65
      exact allWf_cons (by rb64_wf_close) (allWf_singleton (by rb64_wf_close))
    · have hne0 : (n == 0) = false := beq_false_of_ne hn0
      simp only [hne0, Bool.false_eq_true, ↓reduceIte] at hreq
      have hd0 := u16_lt (by omega : depth < caller.numSlots.toNat) h65
      have hd1 := u16_lt (by omega : depth + 1 < caller.numSlots.toNat) h65
      change AllWf fns caller (if n == 0 then _ else _)
      simp only [hne0, Bool.false_eq_true, ↓reduceIte]
      have hm1 := materializeArg_wf (fns := fns) h65 depth (depth + 2) a ha (by omega) (by omega)
      rcases h1 : QbeToRB64.materializeArg depth (depth + 2) a with ⟨pre1, sa0, sc1⟩
      rw [h1] at hm1
      have hm2 := materializeArg_wf (fns := fns) h65 depth sc1 b hb (by omega) (by omega)
      rcases h2 : QbeToRB64.materializeArg depth sc1 b with ⟨pre2, sb0, sc2⟩
      rw [h2] at hm2
      have htsa := u16_lt (by omega : sc2 < caller.numSlots.toNat) h65
      have htsb := u16_lt (by omega : sc2 + 1 < caller.numSlots.toNat) h65
      have htm := u16_lt (by omega : sc2 + 2 < caller.numSlots.toNat) h65
      have hsA := emitSextFixed_wf (fns := fns) (caller := caller) (UInt16.ofNat sc2) sa0 n
        (Nat.pos_of_ne_zero hn0) hsup htsa hm1.2.1
      rcases eA : QbeToRB64.emitSextFixed (UInt16.ofNat sc2) sa0 n with ⟨pA, sa⟩
      rw [eA] at hsA
      have hsB := emitSextFixed_wf (fns := fns) (caller := caller) (UInt16.ofNat (sc2 + 1)) sb0 n
        (Nat.pos_of_ne_zero hn0) hsup htsb hm2.2.1
      rcases eB : QbeToRB64.emitSextFixed (UInt16.ofNat (sc2 + 1)) sb0 n with ⟨pB, sb⟩
      rw [eB] at hsB
      have hsa := hsA.2; have hsb := hsB.2
      have h63 : (63 : UInt8).toNat < 64 := by decide
      have hcore : AllWf fns caller [.umulw (UInt16.ofNat depth) (UInt16.ofNat (depth + 1)) sa sb,
          .srai (UInt16.ofNat (sc2 + 2)) sa 63,
          .and (UInt16.ofNat (sc2 + 2)) sb (UInt16.ofNat (sc2 + 2)),
          .sub (UInt16.ofNat (depth + 1)) (UInt16.ofNat (depth + 1)) (UInt16.ofNat (sc2 + 2)),
          .srai (UInt16.ofNat (sc2 + 2)) sb 63,
          .and (UInt16.ofNat (sc2 + 2)) sa (UInt16.ofNat (sc2 + 2)),
          .sub (UInt16.ofNat (depth + 1)) (UInt16.ofNat (depth + 1)) (UInt16.ofNat (sc2 + 2))] :=
        allWf_cons (by rb64_wf_close) (allWf_cons (by rb64_wf_close) (allWf_cons (by rb64_wf_close)
          (allWf_cons (by rb64_wf_close) (allWf_cons (by rb64_wf_close)
            (allWf_cons (by rb64_wf_close) (allWf_singleton (by rb64_wf_close)))))))
      refine allWf_append
        (allWf_append (allWf_append (allWf_append (allWf_append hm1.1 hm2.1) hsA.1) hsB.1) hcore) ?_
      by_cases hn64 : n = 64
      · subst hn64; simp only [beq_self_eq_true, ↓reduceIte]; exact allWf_nil
      · have hne64 : (n == 64) = false := beq_false_of_ne hn64
        simp only [hne64, Bool.false_eq_true, ↓reduceIte]
        have h64m := u8_lt_64 (by omega : 64 - n < 64)
        have hnlt := u8_lt_64 (by omega : n < 64)
        exact allWf_cons (by rb64_wf_close) (allWf_cons (by rb64_wf_close)
          (allWf_cons (by rb64_wf_close) (allWf_cons (by rb64_wf_close)
            (allWf_singleton (by rb64_wf_close)))))
  | _ => exact False.elim hkind

private theorem emitOp_wf_arith (fns : Array RB64.FnInfo) (caller : RB64.FnInfo)
    (h65 : caller.numSlots.toNat < 65536) (depth : Nat)
    {as rs : List Ty} (c : OpCode as rs) (args : Tup (Arg K) as)
    (hsup : opCodeFiSupported c = true) (hin : ArgsInScope depth args)
    (hreq : opReqSlotsNorm depth c ≤ caller.numSlots.toNat)
    (hkind : match as, rs, c with
      | _, _, .add _ | _, _, .sub _ | _, _, .mul _ | _, _, .neg _
      | _, _, .and _ | _, _, .or _ | _, _, .xor _ | _, _, .not _ => True
      | _, _, _ => False) :
    AllWf fns caller (QbeToRB64.emitOp depth ⟨c, args⟩) := by
  cases c with
  | add t =>
    dsimp only [opReqSlotsNorm] at hreq
    rcases args with ⟨a, b, ⟨⟩⟩; rcases hin with ⟨ha, hb, _⟩
    cases t with
    | bool =>
      exact emitBinComm_wf h65 depth a b .xor .xori ha hb hreq
        (fun _ _ _ _ _ _ => by rb64_wf_close) (fun _ _ _ _ _ => by rb64_wf_close)
    | bits n =>
      have hdl := u16_lt (by omega : depth < caller.numSlots.toNat) h65
      change AllWf fns caller
        (if n == 0 then _ else if n == 64 then _ else if n == 32 then _ else _)
      split; · exact allWf_singleton (by rb64_wf_close)
      split
      · exact emitBinComm_wf h65 depth a b .add mkAddI64 ha hb hreq
          (fun _ _ _ _ _ _ => by rb64_wf_close) (fun _ _ imm hd hx => mkAddI64_wf imm hd hx)
      split
      · exact emitBinComm_wf h65 depth a b .addzw .addizw ha hb hreq
          (fun _ _ _ _ _ _ => by rb64_wf_close) (fun _ _ _ _ _ => by rb64_wf_close)
      exact allWf_append (emitBinComm_wf h65 depth a b .add mkAddI64 ha hb hreq
        (fun _ _ _ _ _ _ => by rb64_wf_close) (fun _ _ imm hd hx => mkAddI64_wf imm hd hx))
        (allWf_singleton (by rb64_wf_close))
    | float _ | pair _ _ => dsimp only [opCodeFiSupported, tyFiSupported] at hsup; cases hsup
  | sub t =>
    dsimp only [opReqSlotsNorm] at hreq
    rcases args with ⟨a, b, ⟨⟩⟩; rcases hin with ⟨ha, hb, _⟩
    cases t with
    | bool =>
      exact emitBinComm_wf h65 depth a b .xor .xori ha hb hreq
        (fun _ _ _ _ _ _ => by rb64_wf_close) (fun _ _ _ _ _ => by rb64_wf_close)
    | bits n =>
      have hdl := u16_lt (by omega : depth < caller.numSlots.toNat) h65
      change AllWf fns caller
        (if n == 0 then _ else if n == 64 then _ else if n == 32 then _ else _)
      split; · exact allWf_singleton (by rb64_wf_close)
      split; · exact emitSubW_wf h65 depth a b false ha hb hreq
      split; · exact emitSubW_wf h65 depth a b true ha hb hreq
      exact allWf_append (emitSubW_wf h65 depth a b false ha hb hreq)
        (allWf_singleton (by rb64_wf_close))
    | float _ | pair _ _ => dsimp only [opCodeFiSupported, tyFiSupported] at hsup; cases hsup
  | mul t =>
    dsimp only [opReqSlotsNorm] at hreq
    rcases args with ⟨a, b, ⟨⟩⟩; rcases hin with ⟨ha, hb, _⟩
    cases t with
    | bool =>
      exact emitBinComm_wf h65 depth a b .and .andi ha hb (by omega)
        (fun _ _ _ _ _ _ => by rb64_wf_close) (fun _ _ _ _ _ => by rb64_wf_close)
    | bits n =>
      have hdl := u16_lt (by omega : depth < caller.numSlots.toNat) h65
      change AllWf fns caller
        (if n == 0 then _ else if n == 64 then _ else if n == 32 then _ else _)
      split; · exact allWf_singleton (by rb64_wf_close)
      split
      · exact emitBinNoImm_wf h65 depth a b .mul ha hb hreq (fun _ _ _ _ _ _ => by rb64_wf_close)
      split
      · exact emitBinNoImm_wf h65 depth a b .mulzw ha hb hreq (fun _ _ _ _ _ _ => by rb64_wf_close)
      exact allWf_append
        (emitBinNoImm_wf h65 depth a b .mul ha hb hreq (fun _ _ _ _ _ _ => by rb64_wf_close))
        (allWf_singleton (by rb64_wf_close))
    | float _ | pair _ _ => dsimp only [opCodeFiSupported, tyFiSupported] at hsup; cases hsup
  | neg t =>
    dsimp only [opReqSlotsNorm] at hreq
    rcases args with ⟨a, ⟨⟩⟩; rcases hin with ⟨ha, _⟩
    cases t with
    | bool => exact emitMoveArg_wf h65 depth a ha hreq
    | bits n =>
      have hdl := u16_lt (by omega : depth < caller.numSlots.toNat) h65
      change AllWf fns caller (if n == 0 then _ else _)
      split; · exact allWf_singleton (by rb64_wf_close)
      exact allWf_append (emitUnary_wf h65 depth a .neg ha hreq (fun _ _ _ _ => by rb64_wf_close))
        (emitMaskTo_wf _ n hdl)
    | float _ | pair _ _ => dsimp only [opCodeFiSupported, tyFiSupported] at hsup; cases hsup
  | and t =>
    dsimp only [opReqSlotsNorm] at hreq
    rcases args with ⟨a, b, ⟨⟩⟩; rcases hin with ⟨ha, hb, _⟩
    cases t with
    | bool | bits _ =>
      exact emitBinComm_wf h65 depth a b .and .andi ha hb hreq
        (fun _ _ _ _ _ _ => by rb64_wf_close) (fun _ _ _ _ _ => by rb64_wf_close)
    | float _ | pair _ _ => dsimp only [opCodeFiSupported, tyFiSupported] at hsup; cases hsup
  | or t =>
    dsimp only [opReqSlotsNorm] at hreq
    rcases args with ⟨a, b, ⟨⟩⟩; rcases hin with ⟨ha, hb, _⟩
    cases t with
    | bool | bits _ =>
      exact emitBinComm_wf h65 depth a b .or .ori ha hb hreq
        (fun _ _ _ _ _ _ => by rb64_wf_close) (fun _ _ _ _ _ => by rb64_wf_close)
    | float _ | pair _ _ => dsimp only [opCodeFiSupported, tyFiSupported] at hsup; cases hsup
  | xor t =>
    dsimp only [opReqSlotsNorm] at hreq
    rcases args with ⟨a, b, ⟨⟩⟩; rcases hin with ⟨ha, hb, _⟩
    cases t with
    | bool | bits _ =>
      exact emitBinComm_wf h65 depth a b .xor mkXorI ha hb hreq
        (fun _ _ _ _ _ _ => by rb64_wf_close) (fun _ _ imm hd hx => mkXorI_wf imm hd hx)
    | float _ | pair _ _ => dsimp only [opCodeFiSupported, tyFiSupported] at hsup; cases hsup
  | not t =>
    dsimp only [opReqSlotsNorm] at hreq
    rcases args with ⟨a, ⟨⟩⟩; rcases hin with ⟨ha, _⟩
    cases t with
    | bool =>
      exact emitUnary_wf h65 depth a (fun d sa => .xori d sa 1) ha hreq
        (fun _ _ _ _ => by rb64_wf_close)
    | bits n =>
      have hdl := u16_lt (by omega : depth < caller.numSlots.toNat) h65
      change AllWf fns caller (if n == 0 then _ else if n == 64 then _ else _)
      split; · exact allWf_singleton (by rb64_wf_close)
      split; · exact emitUnary_wf h65 depth a .not ha hreq (fun _ _ _ _ => by rb64_wf_close)
      exact emitUnary_wf h65 depth a (fun d sa => .xori d sa (widthMask n)) ha hreq
        (fun _ _ _ _ => by rb64_wf_close)
    | float _ | pair _ _ => dsimp only [opCodeFiSupported, tyFiSupported] at hsup; cases hsup
  | _ => exact False.elim hkind

private theorem emitOp_wf_bitCastDiv (fns : Array RB64.FnInfo) (caller : RB64.FnInfo)
    (h65 : caller.numSlots.toNat < 65536) (depth : Nat)
    {as rs : List Ty} (c : OpCode as rs) (args : Tup (Arg K) as)
    (hsup : opCodeFiSupported c = true) (hin : ArgsInScope depth args)
    (hreq : opReqSlotsNorm depth c ≤ caller.numSlots.toNat)
    (hkind : match as, rs, c with
      | _, _, .bswap _ | _, _, .clz _ | _, _, .ctz _ | _, _, .popcnt _
      | _, _, .zext _ _ | _, _, .sext _ _ | _, _, .trunc _ _ | _, _, .ofBool _
      | _, _, .udiv _ | _, _, .urem _ | _, _, .sdiv _ | _, _, .srem _
      | _, _, .udiv0 _ | _, _, .sdiv0 _ => True
      | _, _, _ => False) :
    AllWf fns caller (QbeToRB64.emitOp depth ⟨c, args⟩) := by
  cases c with
  | bswap t =>
    dsimp only [opReqSlotsNorm] at hreq
    rcases args with ⟨a, ⟨⟩⟩; rcases hin with ⟨ha, _⟩
    cases t with
    | bits n =>
      dsimp only [opCodeFiSupported, tyFiSupported] at hsup; simp only [decide_eq_true_eq] at hsup
      have hdl := u16_lt (by omega : depth < caller.numSlots.toNat) h65
      let nb := 8 * (n / 8)
      change AllWf fns caller (if nb == 0 then _ else if nb == 64 then _ else _)
      by_cases hnb0 : nb = 0
      · simp only [hnb0, beq_self_eq_true, ↓reduceIte]
        exact allWf_singleton (by rb64_wf_close)
      · have hne0 : (nb == 0) = false := beq_false_of_ne hnb0
        simp only [hne0, Bool.false_eq_true, ↓reduceIte]
        split; · exact emitUnary_wf h65 depth a .rev8 ha hreq (fun _ _ _ _ => by rb64_wf_close)
        have hsh := u8_lt_64 (by omega : 64 - nb < 64)
        exact emitUnary_wf h65 depth a (fun dst sa => .opt (.bswapw dst sa (UInt8.ofNat (64 - nb))))
          ha hreq (fun _ _ _ _ => by rb64_wf_close)
    | bool => exact emitMoveArg_wf h65 depth a ha hreq
    | float _ | pair _ _ => exact allWf_singleton rfl
  | clz n =>
    dsimp only [opReqSlotsNorm] at hreq
    dsimp only [opCodeFiSupported] at hsup; simp only [decide_eq_true_eq] at hsup
    rcases args with ⟨a, ⟨⟩⟩; rcases hin with ⟨ha, _⟩
    have hdl := u16_lt (by omega : depth < caller.numSlots.toNat) h65
    change AllWf fns caller (if n == 0 then _ else if n == 64 then _ else _)
    by_cases hn0 : n = 0
    · subst hn0; simp only [beq_self_eq_true, ↓reduceIte]
      exact allWf_singleton (by rb64_wf_close)
    · have hne0 : (n == 0) = false := beq_false_of_ne hn0
      simp only [hne0, Bool.false_eq_true, ↓reduceIte]
      split; · exact emitUnary_wf h65 depth a .clz ha hreq (fun _ _ _ _ => by rb64_wf_close)
      have hsh := u8_lt_64 (by omega : 64 - n < 64)
      exact emitUnary_wf h65 depth a (fun dst sa => .opt (.clzw dst sa (UInt8.ofNat (64 - n))))
        ha hreq (fun _ _ _ _ => by rb64_wf_close)
  | ctz n =>
    dsimp only [opReqSlotsNorm] at hreq
    dsimp only [opCodeFiSupported] at hsup; simp only [decide_eq_true_eq] at hsup
    rcases args with ⟨a, ⟨⟩⟩; rcases hin with ⟨ha, _⟩
    have hdl := u16_lt (by omega : depth < caller.numSlots.toNat) h65
    change AllWf fns caller (if n == 0 then _ else if n == 64 then _ else _)
    by_cases hn0 : n = 0
    · subst hn0; simp only [beq_self_eq_true, ↓reduceIte]
      exact allWf_singleton (by rb64_wf_close)
    · have hne0 : (n == 0) = false := beq_false_of_ne hn0
      simp only [hne0, Bool.false_eq_true, ↓reduceIte]
      split; · exact emitUnary_wf h65 depth a .ctz ha hreq (fun _ _ _ _ => by rb64_wf_close)
      have hnb : (UInt8.ofNat n).toNat = n := by
        rw [UInt8.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
      exact emitUnary_wf h65 depth a (fun dst sa => .opt (.ctzw dst sa (UInt8.ofNat n)))
        ha hreq (fun _ _ _ _ => by rb64_wf_close)
  | popcnt n =>
    dsimp only [opReqSlotsNorm] at hreq
    rcases args with ⟨a, ⟨⟩⟩; rcases hin with ⟨ha, _⟩
    have hdl := u16_lt (by omega : depth < caller.numSlots.toNat) h65
    change AllWf fns caller (if n == 0 then _ else _)
    split; · exact allWf_singleton (by rb64_wf_close)
    exact emitUnary_wf h65 depth a .cpop ha hreq (fun _ _ _ _ => by rb64_wf_close)
  | zext m n =>
    dsimp only [opReqSlotsNorm] at hreq
    rcases args with ⟨a, ⟨⟩⟩; rcases hin with ⟨ha, _⟩
    have hdl := u16_lt (by omega : depth < caller.numSlots.toNat) h65
    change AllWf fns caller (if m ≤ n then _ else if n == 0 then _ else if n == 32 then _ else _)
    split; · exact emitMoveArg_wf h65 depth a ha hreq
    split; · exact allWf_singleton (by rb64_wf_close)
    split; · exact emitUnary_wf h65 depth a .zextw ha hreq (fun _ _ _ _ => by rb64_wf_close)
    exact emitUnary_wf h65 depth a (fun dst sa => .andi dst sa (widthMask n)) ha hreq
      (fun _ _ _ _ => by rb64_wf_close)
  | sext m n =>
    dsimp only [opReqSlotsNorm] at hreq
    rcases args with ⟨a, ⟨⟩⟩; rcases hin with ⟨ha, _⟩
    dsimp only [opCodeFiSupported] at hsup; simp only [Bool.and_eq_true, decide_eq_true_eq] at hsup
    have hdl := u16_lt (by omega : depth < caller.numSlots.toNat) h65
    change AllWf fns caller
      (if !(m ≤ n) then (if n == 0 then _ else if n == 32 then _ else _)
      else if m == 0 then _ else if m == n then _ else _)
    split
    · split; · exact allWf_singleton (by rb64_wf_close)
      split; · exact emitUnary_wf h65 depth a .zextw ha hreq (fun _ _ _ _ => by rb64_wf_close)
      exact emitUnary_wf h65 depth a (fun dst sa => .andi dst sa (widthMask n)) ha hreq
        (fun _ _ _ _ => by rb64_wf_close)
    by_cases hm0 : m = 0
    · subst hm0; simp only [beq_self_eq_true, ↓reduceIte]
      exact allWf_singleton (by rb64_wf_close)
    · have hne0 : (m == 0) = false := beq_false_of_ne hm0
      simp only [hne0, Bool.false_eq_true, ↓reduceIte]
      split; · exact emitMoveArg_wf h65 depth a ha hreq
      have hm := materializeArg_wf (fns := fns) h65 depth depth a ha (by omega) (by omega)
      rcases h1 : QbeToRB64.materializeArg depth depth a with ⟨pre, sa, _⟩
      rw [h1] at hm
      have hs := emitSextFixed_wf (fns := fns) (caller := caller) (UInt16.ofNat depth) sa m
        (Nat.pos_of_ne_zero hm0) hsup.1 hdl hm.2.1
      rcases e1 : QbeToRB64.emitSextFixed (UInt16.ofNat depth) sa m with ⟨ext, _⟩
      rw [e1] at hs
      exact allWf_append (allWf_append hm.1 hs.1) (emitMaskTo_wf _ n hdl)
  | trunc m n =>
    dsimp only [opReqSlotsNorm] at hreq
    rcases args with ⟨a, ⟨⟩⟩; rcases hin with ⟨ha, _⟩
    have hdl := u16_lt (by omega : depth < caller.numSlots.toNat) h65
    change AllWf fns caller
      (if !(n ≤ m) then _ else if n == 0 then _ else if n == m || n == 64 then _
      else if n == 32 then _ else _)
    split; · exact emitMoveArg_wf h65 depth a ha hreq
    split; · exact allWf_singleton (by rb64_wf_close)
    split; · exact emitMoveArg_wf h65 depth a ha hreq
    split; · exact emitUnary_wf h65 depth a .zextw ha hreq (fun _ _ _ _ => by rb64_wf_close)
    exact emitUnary_wf h65 depth a (fun dst sa => .andi dst sa (widthMask n)) ha hreq
      (fun _ _ _ _ => by rb64_wf_close)
  | ofBool n =>
    dsimp only [opReqSlotsNorm] at hreq
    rcases args with ⟨c0, ⟨⟩⟩; rcases hin with ⟨hc0, _⟩
    have hdl := u16_lt (by omega : depth < caller.numSlots.toNat) h65
    change AllWf fns caller (if n == 0 then _ else _)
    split; · exact allWf_singleton (by rb64_wf_close)
    exact emitMoveArg_wf h65 depth c0 hc0 hreq
  | udiv n =>
    dsimp only [opReqSlotsNorm] at hreq
    rcases args with ⟨a, b, ⟨⟩⟩; rcases hin with ⟨ha, hb, _⟩
    change AllWf fns caller (if n == 0 then _ else _)
    cases hn0 : (n == 0)
    · simp only [Bool.false_eq_true, ↓reduceIte]
      exact emitBinNoImm_wf h65 depth a b .udivt ha hb hreq (fun _ _ _ _ _ _ => by rb64_wf_close)
    · simp only [↓reduceIte]; exact allWf_singleton rfl
  | urem n =>
    dsimp only [opReqSlotsNorm] at hreq
    rcases args with ⟨a, b, ⟨⟩⟩; rcases hin with ⟨ha, hb, _⟩
    change AllWf fns caller (if n == 0 then _ else _)
    cases hn0 : (n == 0)
    · simp only [Bool.false_eq_true, ↓reduceIte]
      exact emitBinNoImm_wf h65 depth a b .uremt ha hb hreq (fun _ _ _ _ _ _ => by rb64_wf_close)
    · simp only [↓reduceIte]; exact allWf_singleton rfl
  | sdiv n =>
    rcases args with ⟨a, b, ⟨⟩⟩; rcases hin with ⟨ha, hb, _⟩
    dsimp only [opCodeFiSupported] at hsup; simp only [decide_eq_true_eq] at hsup
    dsimp only [opReqSlotsNorm] at hreq
    change AllWf fns caller (if n == 0 then _ else _)
    by_cases hn0 : n = 0
    · subst hn0; simp only [beq_self_eq_true, ↓reduceIte]; exact allWf_singleton rfl
    · have hne0 : (n == 0) = false := beq_false_of_ne hn0
      simp only [hne0, Bool.false_or, Bool.false_eq_true, ↓reduceIte] at hreq ⊢
      exact emitSignedDiv_wf h65 depth n (Nat.pos_of_ne_zero hn0) hsup a b .sdivt ha hb hreq
        (fun _ _ _ _ _ _ _ => by rb64_wf_close)
  | srem n =>
    rcases args with ⟨a, b, ⟨⟩⟩; rcases hin with ⟨ha, hb, _⟩
    dsimp only [opCodeFiSupported] at hsup; simp only [decide_eq_true_eq] at hsup
    dsimp only [opReqSlotsNorm] at hreq
    change AllWf fns caller (if n == 0 then _ else _)
    by_cases hn0 : n = 0
    · subst hn0; simp only [beq_self_eq_true, ↓reduceIte]; exact allWf_singleton rfl
    · have hne0 : (n == 0) = false := beq_false_of_ne hn0
      simp only [hne0, Bool.false_or, Bool.false_eq_true, ↓reduceIte] at hreq ⊢
      exact emitSignedDiv_wf h65 depth n (Nat.pos_of_ne_zero hn0) hsup a b .sremt ha hb hreq
        (fun _ _ _ _ _ _ _ => by rb64_wf_close)
  | udiv0 n =>
    dsimp only [opReqSlotsNorm] at hreq
    rcases args with ⟨a, b, ⟨⟩⟩; rcases hin with ⟨ha, hb, _⟩
    have hdl := u16_lt (by omega : depth < caller.numSlots.toNat) h65
    change AllWf fns caller (if n == 0 then _ else _)
    split; · exact allWf_singleton (by rb64_wf_close)
    exact emitBinNoImm_wf h65 depth a b .udivz ha hb hreq (fun _ _ _ _ _ _ => by rb64_wf_close)
  | sdiv0 n =>
    rcases args with ⟨a, b, ⟨⟩⟩; rcases hin with ⟨ha, hb, _⟩
    dsimp only [opCodeFiSupported] at hsup; simp only [decide_eq_true_eq] at hsup
    dsimp only [opReqSlotsNorm] at hreq
    change AllWf fns caller (if n == 0 then _ else _)
    by_cases hn0 : n = 0
    · subst hn0; simp only [beq_self_eq_true, Bool.true_or, ↓reduceIte] at hreq ⊢
      have hdl := u16_lt (by omega : depth < caller.numSlots.toNat) h65
      exact allWf_singleton (by rb64_wf_close)
    · have hne0 : (n == 0) = false := beq_false_of_ne hn0
      simp only [hne0, Bool.false_or, Bool.false_eq_true, ↓reduceIte] at hreq ⊢
      exact emitSignedDiv_wf h65 depth n (Nat.pos_of_ne_zero hn0) hsup a b .sdivz ha hb hreq
        (fun _ _ _ _ _ _ _ => by rb64_wf_close)
  | _ => exact False.elim hkind

theorem emitOp_wf (fns : Array RB64.FnInfo) (caller : RB64.FnInfo)
    (h65 : caller.numSlots.toNat < 65536)
    (depth : Nat) {ts : List Ty} (op : Op K ts)
    (hsup : opCodeFiSupported op.code = true)
    (hin : ArgsInScope depth op.args)
    (hreq : QbeToRB64.opReqSlots depth op ≤ caller.numSlots.toNat) :
    AllWf fns caller (QbeToRB64.emitOp depth op) := by
  rw [opReqSlots_eq_norm] at hreq
  rcases op with ⟨c, args⟩
  cases c with
  | copy _ | declassify _ =>
    rcases args with ⟨a, ⟨⟩⟩
    exact emitMoveArg_wf h65 depth a hin.1 hreq
  | add _ | sub _ | mul _ | neg _ | and _ | or _ | xor _ | not _ =>
    exact emitOp_wf_arith fns caller h65 depth _ args hsup hin hreq trivial
  | shl t =>
    rcases args with ⟨a, b, ⟨⟩⟩; rcases hin with ⟨ha, hb, _⟩
    cases t with
    | bool => exact emitMoveArg_wf h65 depth a ha hreq
    | bits n =>
      dsimp only [opCodeFiSupported, tyFiSupported] at hsup; simp only [decide_eq_true_eq] at hsup
      exact (emitOp_wf_shift fns caller h65 depth n hsup a b ha hb hreq).1
    | float _ | pair _ _ => dsimp only [opCodeFiSupported, tyFiSupported] at hsup; cases hsup
  | lshr t =>
    rcases args with ⟨a, b, ⟨⟩⟩; rcases hin with ⟨ha, hb, _⟩
    cases t with
    | bool => exact emitMoveArg_wf h65 depth a ha hreq
    | bits n =>
      dsimp only [opCodeFiSupported, tyFiSupported] at hsup; simp only [decide_eq_true_eq] at hsup
      exact (emitOp_wf_shift fns caller h65 depth n hsup a b ha hb hreq).2.1
    | float _ | pair _ _ => dsimp only [opCodeFiSupported, tyFiSupported] at hsup; cases hsup
  | ashr t =>
    rcases args with ⟨a, b, ⟨⟩⟩; rcases hin with ⟨ha, hb, _⟩
    cases t with
    | bool => exact emitMoveArg_wf h65 depth a ha hreq
    | bits n =>
      dsimp only [opCodeFiSupported, tyFiSupported] at hsup; simp only [decide_eq_true_eq] at hsup
      exact (emitOp_wf_shift fns caller h65 depth n hsup a b ha hb hreq).2.2
    | float _ | pair _ _ => dsimp only [opCodeFiSupported, tyFiSupported] at hsup; cases hsup
  | rotl t =>
    rcases args with ⟨a, b, ⟨⟩⟩; rcases hin with ⟨ha, hb, _⟩
    cases t with
    | bool => exact emitMoveArg_wf h65 depth a ha hreq
    | bits n =>
      dsimp only [opCodeFiSupported, tyFiSupported] at hsup; simp only [decide_eq_true_eq] at hsup
      exact (emitOp_wf_rot fns caller h65 depth n hsup a b ha hb hreq).1
    | float _ | pair _ _ => dsimp only [opCodeFiSupported, tyFiSupported] at hsup; cases hsup
  | rotr t =>
    rcases args with ⟨a, b, ⟨⟩⟩; rcases hin with ⟨ha, hb, _⟩
    cases t with
    | bool => exact emitMoveArg_wf h65 depth a ha hreq
    | bits n =>
      dsimp only [opCodeFiSupported, tyFiSupported] at hsup; simp only [decide_eq_true_eq] at hsup
      exact (emitOp_wf_rot fns caller h65 depth n hsup a b ha hb hreq).2
    | float _ | pair _ _ => dsimp only [opCodeFiSupported, tyFiSupported] at hsup; cases hsup
  | bswap _ | clz _ | ctz _ | popcnt _ | zext _ _ | sext _ _ | trunc _ _ | ofBool _
  | udiv _ | urem _ | sdiv _ | srem _ | udiv0 _ | sdiv0 _ =>
    exact emitOp_wf_bitCastDiv fns caller h65 depth _ args hsup hin hreq trivial
  | cmp o t _ hc =>
    cases hc; rcases args with ⟨a, b, ⟨⟩⟩; rcases hin with ⟨ha, hb, _⟩
    cases t with
    | bool => exact emitCmp_wf h65 depth 1 (by decide) o a b ha hb hreq
    | bits n =>
      dsimp only [opCodeFiSupported, tyFiSupported] at hsup; simp only [decide_eq_true_eq] at hsup
      exact emitCmp_wf h65 depth n hsup o a b ha hb hreq
    | float _ | pair _ _ => dsimp only [opCodeFiSupported, tyFiSupported] at hsup; cases hsup
  | select t =>
    rcases args with ⟨c0, a, b, ⟨⟩⟩; rcases hin with ⟨hc0, ha, hb, _⟩
    dsimp only [opReqSlotsNorm] at hreq
    cases t <;>
      exact emitTern_wf h65 depth c0 a b .select hc0 ha hb hreq
        (fun _ _ _ _ _ _ _ _ => by rb64_wf_close)
  | addc _ | subb _ | umulw _ | smulw _ =>
    exact emitOp_wf_wide fns caller h65 depth _ args hsup hin hreq trivial
  | bitcast _ _ _ =>
    rcases args with ⟨a, ⟨⟩⟩
    exact emitMoveArg_wf h65 depth a hin.1 hreq
  | prefetch _ =>
    exact allWf_nil
  | _ =>
    dsimp only [opCodeFiSupported] at hsup
    cases hsup

/-! ## 5. `emitLoad`, `emitStore`, `emitArgsTo`, `emitRet`, `emitJumpMoves` -/

theorem emitLoad_wf (fns : Array RB64.FnInfo) (caller : RB64.FnInfo)
    (h65 : caller.numSlots.toNat < 65536)
    (depth : Nat) (t : Ty) (a : Arg K i64)
    (ha : ArgInScope depth a) (hd : depth + 1 ≤ caller.numSlots.toNat) :
    AllWf fns caller (QbeToRB64.emitLoad depth t a) := by
  have hdl := u16_lt (by omega : depth < caller.numSlots.toNat) h65
  have hmat := materializeArg_wf (fns := fns) h65 depth depth a ha (by omega) (by omega)
  have hsa := hmat.2.1
  dsimp only [QbeToRB64.emitLoad]
  refine allWf_append hmat.1 ?_
  cases t with
  | bool => exact allWf_singleton (by rb64_wf_close)
  | float _ | pair _ _ => exact allWf_singleton rfl
  | bits n =>
    dsimp only
    match (n + 7) / 8 with
    | 1 | 2 | 4 | 8 =>
      refine allWf_cons (by rb64_wf_close) ?_
      split; · exact allWf_nil
      exact allWf_singleton (by rb64_wf_close)
    | 0 | 3 | 5 | 6 | 7 | _ + 9 => exact allWf_singleton rfl

theorem emitStore_wf (fns : Array RB64.FnInfo) (caller : RB64.FnInfo)
    (h65 : caller.numSlots.toNat < 65536)
    (depth : Nat) {t : Ty} (v : Arg K t) (a : Arg K i64)
    (hv : ArgInScope depth v) (ha : ArgInScope depth a)
    (hd : depth + 2 ≤ caller.numSlots.toNat) :
    AllWf fns caller (QbeToRB64.emitStore depth v a) := by
  have hm1 := materializeArg_wf (fns := fns) h65 depth depth v hv (by omega) (by omega)
  rcases h1 : QbeToRB64.materializeArg depth depth v with ⟨pre1, sv, sc1⟩
  rw [h1] at hm1
  have hm2 := materializeArg_wf (fns := fns) h65 depth sc1 a ha (by omega) (by omega)
  rcases h2 : QbeToRB64.materializeArg depth sc1 a with ⟨pre2, sa, sc2⟩
  rw [h2] at hm2
  have hsv := hm1.2.1; have hsa := hm2.2.1
  dsimp only [QbeToRB64.emitStore]; rw [h1, h2]
  refine allWf_append (allWf_append hm1.1 hm2.1) ?_
  cases t with
  | bool => exact allWf_singleton (by rb64_wf_close)
  | float _ | pair _ _ => exact allWf_singleton rfl
  | bits n =>
    dsimp only
    match (n + 7) / 8 with
    | 1 | 2 | 4 | 8 => exact allWf_singleton (by rb64_wf_close)
    | 0 | 3 | 5 | 6 | 7 | _ + 9 => exact allWf_singleton rfl

theorem emitArgsTo_wf (fns : Array RB64.FnInfo) (caller : RB64.FnInfo)
    (h65 : caller.numSlots.toNat < 65536) (depth : Nat) :
    {ts : List Ty} → (dstBase : Nat) → (args : Tup (Arg K) ts) →
    ArgsInScope depth args → depth ≤ caller.numSlots.toNat →
    dstBase + ts.length ≤ caller.numSlots.toNat →
    AllWf fns caller (QbeToRB64.emitArgsTo depth dstBase args)
  | [], _, (), _, _, _ => allWf_nil
  | _ :: _, dstBase, (a, as), ⟨ha, has⟩, hd, hdst => by
    have h1 := emitSrcMove_wf (fns := fns) (d := UInt16.ofNat dstBase)
      (src := jumpSrcOfArg depth a) (u16_lt (by simp at hdst; omega) h65) (by
        intro s hs
        cases a with
        | var i =>
          dsimp only [jumpSrcOfArg] at hs; injection hs with h; subst h
          exact slotOf_lt_ns ha hd h65
        | imm _ => cases hs)
    exact allWf_cons h1 (emitArgsTo_wf fns caller h65 depth (dstBase + 1) as has hd
      (by simp at hdst; omega))

theorem emitRet_wf (fns : Array RB64.FnInfo) (caller : RB64.FnInfo)
    (h65 : caller.numSlots.toNat < 65536)
    (depth : Nat) {rs : List Ty} (hrc : caller.retCount.toNat = rs.length)
    (vs : Tup (Arg K) rs) (hvs : ArgsInScope depth vs)
    (hd : depth + rs.length ≤ caller.numSlots.toNat) :
    AllWf fns caller (QbeToRB64.emitRet depth vs) := by
  cases rs with
  | nil =>
    rcases vs with ⟨⟩
    exact allWf_singleton (by
      dsimp only [RB64.Instr.wf, RB64.CoreOp.wf]; simp only [hrc, List.length_nil,
        UInt16.toNat_zero, decide_eq_true_eq]; omega)
  | cons r0 rs0 =>
    rcases vs with ⟨a0, as0⟩
    cases rs0 with
    | nil =>
      rcases as0 with ⟨⟩
      cases a0 with
      | var i =>
        have hi := slotOf_lt_ns hvs.1 (by omega : depth ≤ caller.numSlots.toNat) h65
        exact allWf_singleton (by
          dsimp only [RB64.Instr.wf, RB64.CoreOp.wf]; simp only [hrc, List.length_singleton,
            decide_eq_true_eq]; omega)
      | imm c =>
        have hpre := emitArgsTo_wf fns caller h65 depth depth (ts := [r0]) (.imm c, ())
          hvs (by omega) hd
        have hdl := u16_toNat_ofNat_lt (by omega : depth < 65536)
        exact allWf_append hpre (allWf_singleton (by
          dsimp only [RB64.Instr.wf, RB64.CoreOp.wf]
          simp only [hrc, hdl, decide_eq_true_eq]; omega))
    | cons r1 rs1 =>
      have hpre := emitArgsTo_wf fns caller h65 depth depth (ts := r0 :: r1 :: rs1)
        (a0, as0) hvs (by omega) hd
      have hdl := u16_toNat_ofNat_lt (by omega : depth < 65536)
      exact allWf_append hpre (allWf_singleton (by
        dsimp only [RB64.Instr.wf, RB64.CoreOp.wf]
        simp only [hrc, hdl, decide_eq_true_eq]; omega))

private theorem collectJumpMoves_bounds {depth : Nat} (hd65 : depth < 65536) :
    {ts : List Ty} → (dstBase : Nat) → (args : Tup (Arg K) ts) →
    ArgsInScope depth args → dstBase + ts.length < 65536 →
    (collectJumpMoves depth dstBase args).length ≤ ts.length ∧
    ∀ m ∈ collectJumpMoves depth dstBase args,
      m.1.toNat < dstBase + ts.length ∧ ∀ s, m.2 = .slot s → s.toNat < depth
  | [], _, (), _, _ => ⟨Nat.le_refl _, fun _ h => by cases h⟩
  | _ :: ts, dstBase, (a, as), ⟨ha, has⟩, hbd => by
    have ih := collectJumpMoves_bounds hd65 (dstBase + 1) as has (by simp at hbd; omega)
    have hdst : (UInt16.ofNat dstBase).toNat = dstBase :=
      u16_toNat_ofNat_lt (by simp at hbd; omega)
    dsimp only [collectJumpMoves]
    cases hjs : jumpSrcOfArg depth a with
    | imm _ =>
      refine ⟨by simp only [List.length_cons]; omega, fun m hm => ?_⟩
      simp only [List.mem_cons] at hm
      rcases hm with rfl | hm
      · exact ⟨by dsimp only; rw [hdst]; simp only [List.length_cons]; omega,
          fun _ hs => by cases hs⟩
      · have := ih.2 m hm; exact ⟨by simp only [List.length_cons]; omega, this.2⟩
    | slot sv =>
      have hsv : sv.toNat < depth := by
        cases a with
        | var i =>
          dsimp only [jumpSrcOfArg] at hjs; injection hjs with h; subst h
          exact (slotOf_toNat ha hd65).2
        | imm _ => cases hjs
      by_cases heq : UInt16.ofNat dstBase == sv
      · simp only [heq, ↓reduceIte]
        exact ⟨by simp only [List.length_cons]; omega,
          fun m hm => by have := ih.2 m hm; exact ⟨by simp only [List.length_cons]; omega, this.2⟩⟩
      · simp only [heq, Bool.false_eq_true, ↓reduceIte]
        refine ⟨by simp only [List.length_cons]; omega, fun m hm => ?_⟩
        simp only [List.mem_cons] at hm
        rcases hm with rfl | hm
        · exact ⟨by dsimp only; rw [hdst]; simp only [List.length_cons]; omega, fun s hs => by
            injection hs with h; subst h; exact hsv⟩
        · have := ih.2 m hm; exact ⟨by simp only [List.length_cons]; omega, this.2⟩

theorem emitJumpMoves_wf (fns : Array RB64.FnInfo) (caller : RB64.FnInfo)
    (h65 : caller.numSlots.toNat < 65536)
    (depth dstBase tgtPc : Nat) {ts : List Ty} (args : Tup (Arg K) ts)
    (hargs : ArgsInScope depth args)
    (hreq : max depth (dstBase + ts.length) + ts.length ≤ caller.numSlots.toNat)
    (htgt : RB64.tgtInRange caller (UInt32.ofNat tgtPc) = true) :
    AllWf fns caller (QbeToRB64.emitJumpMoves depth dstBase tgtPc args) := by
  have hcb := collectJumpMoves_bounds (by omega : depth < 65536) dstBase args hargs (by omega)
  dsimp only [QbeToRB64.emitJumpMoves]
  split
  · intro ins h
    simp only [List.mem_append, List.mem_map, List.mem_singleton] at h
    rcases h with ⟨⟨d, src⟩, hm, rfl⟩ | rfl
    · have hm' := hcb.2 (d, src) hm
      dsimp only at hm'
      exact emitSrcMove_wf (fns := fns) (d := d) (src := src) (by omega)
        (fun s hs => by have := hm'.2 s hs; omega)
    · dsimp only [RB64.Instr.wf]; exact htgt
  · let scratchBase := max depth (dstBase + ts.length)
    intro ins h
    simp only [List.mem_append, List.mem_mapIdx, List.mem_singleton] at h
    rcases h with (⟨k, hk, rfl⟩ | ⟨k, hk, rfl⟩) | rfl
    · have hm' := hcb.2 _ (List.getElem_mem hk)
      have hdsc := u16_lt (by omega : scratchBase + k < caller.numSlots.toNat) h65
      exact emitSrcMove_wf (fns := fns) (d := UInt16.ofNat (scratchBase + k))
        (src := (collectJumpMoves depth dstBase args)[k].2) hdsc
        (fun s hs => by have := hm'.2 s hs; omega)
    · have hm' := hcb.2 _ (List.getElem_mem hk)
      have hdsc := u16_lt
        (by omega : max depth (dstBase + ts.length) + k < caller.numSlots.toNat) h65
      rcases hmk : (collectJumpMoves depth dstBase args)[k] with ⟨dk, srck⟩
      rw [hmk] at hm'
      have hmd : dk.toNat < dstBase + ts.length := hm'.1
      dsimp only; rb64_wf_close
    · dsimp only [RB64.Instr.wf]; exact htgt

end LeanQbe.T.FastInterp.RB64
