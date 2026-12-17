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

private theorem wf1 {a b : Nat} (h : a < b) : decide (a < b) = true := decide_eq_true h

private theorem wf_and {x y : Bool} (hx : x = true) (hy : y = true) : (x && y) = true := by
  rw [hx, hy]; rfl

private theorem wf2 {a b c d : Nat} (h1 : a < b) (h2 : c < d) :
    (decide (a < b) && decide (c < d)) = true := wf_and (wf1 h1) (wf1 h2)

private theorem wf3 {a b c d e f : Nat} (h1 : a < b) (h2 : c < d) (h3 : e < f) :
    (decide (a < b) && decide (c < d) && decide (e < f)) = true := wf_and (wf2 h1 h2) (wf1 h3)

private theorem wf4 {a b c d e f g h : Nat}
    (h1 : a < b) (h2 : c < d) (h3 : e < f) (h4 : g < h) :
    (decide (a < b) && decide (c < d) && decide (e < f) && decide (g < h)) = true :=
  wf_and (wf3 h1 h2 h3) (wf1 h4)

private theorem wf5 {a b c d e f g h i j : Nat}
    (h1 : a < b) (h2 : c < d) (h3 : e < f) (h4 : g < h) (h5 : i < j) :
    (decide (a < b) && decide (c < d) && decide (e < f) && decide (g < h) &&
      decide (i < j)) = true :=
  wf_and (wf4 h1 h2 h3 h4) (wf1 h5)

private theorem wf2t {a b c d : Nat} {x : Bool} (h1 : a < b) (h2 : c < d)
    (hx : x = true := by rfl) : (decide (a < b) && decide (c < d) && x) = true :=
  wf_and (wf2 h1 h2) hx

private theorem wf3t {a b c d e f : Nat} {x : Bool}
    (h1 : a < b) (h2 : c < d) (h3 : e < f) (hx : x = true := by rfl) :
    (decide (a < b) && decide (c < d) && decide (e < f) && x) = true :=
  wf_and (wf3 h1 h2 h3) hx

private theorem ite_wf {fns : Array RB64.FnInfo} {caller : RB64.FnInfo}
    {p : Prop} [d : Decidable p] {xs ys : List RB64.Instr}
    (ht : AllWf fns caller xs) (hf : AllWf fns caller ys) :
    AllWf fns caller (if p then xs else ys) :=
  match d with
  | isTrue _ => ht
  | isFalse _ => hf

private theorem le_of_add {a k b : Nat} (h : a + k ≤ b) : a ≤ b :=
  Nat.le_trans (Nat.le_add_right a k) h

private theorem lt_of_add {a k b : Nat} (h : a + k ≤ b) (hk : 1 ≤ k := by decide) : a < b :=
  Nat.le_trans (Nat.add_le_add_left hk a) h

private theorem add_lt_of_add {a k m b : Nat} (h : a + m ≤ b) (hkm : k < m := by decide) :
    a + k < b :=
  Nat.lt_of_lt_of_le (Nat.add_lt_add_left hkm a) h

private theorem add_le_of_add {a k m b : Nat} (h : a + m ≤ b) (hkm : k ≤ m := by decide) :
    a + k ≤ b :=
  Nat.le_trans (Nat.add_le_add_left hkm a) h

private theorem step1_lt_of_add {x a k m b : Nat} (hx : x ≤ a + k + 1) (h : a + m ≤ b)
    (hkm : k + 1 < m := by decide) : x < b :=
  Nat.lt_of_le_of_lt hx
    (Nat.lt_of_lt_of_le (by rw [Nat.add_assoc]; exact Nat.add_lt_add_left hkm a) h)

private theorem step_add_lt {x a c j m b : Nat} (hx : x ≤ a + c) (h : a + m ≤ b)
    (hcm : c + j < m := by decide) : x + j < b :=
  Nat.lt_of_le_of_lt (Nat.add_le_add_right hx j)
    (Nat.lt_of_lt_of_le (by rw [Nat.add_assoc]; exact Nat.add_lt_add_left hcm a) h)

private theorem le_add1_of_le {x y a : Nat} (h1 : x ≤ y + 1) (h2 : y ≤ a) : x ≤ a + 1 :=
  Nat.le_trans h1 (Nat.add_le_add_right h2 1)

private theorem mkAddI64_wf {fns : Array RB64.FnInfo} {caller : RB64.FnInfo}
    {d a : Slot} (imm : UInt64)
    (hd : d.toNat < caller.numSlots.toNat) (ha : a.toNat < caller.numSlots.toNat) :
    (QbeToRB64.mkAddI64 d a imm).wf fns caller = true := by
  dsimp only [QbeToRB64.mkAddI64]
  split
  · exact wf2 hd ha
  · split <;> exact wf2 hd ha

private theorem mkXorI_wf {fns : Array RB64.FnInfo} {caller : RB64.FnInfo}
    {d a : Slot} (imm : UInt64)
    (hd : d.toNat < caller.numSlots.toNat) (ha : a.toNat < caller.numSlots.toNat) :
    (QbeToRB64.mkXorI d a imm).wf fns caller = true := by
  dsimp only [QbeToRB64.mkXorI]
  split <;> exact wf2 hd ha

private theorem slotOf_lt_ns {depth i ns : Nat} (hi : i < depth) (hdp : depth ≤ ns)
    (h65 : ns < 65536) : (slotOf depth i).toNat < ns :=
  Nat.lt_of_lt_of_le (slotOf_toNat hi (Nat.lt_of_le_of_lt hdp h65)).2 hdp

private theorem u16_lt {k bound : Nat} (hk : k < bound) (h65 : bound < 65536) :
    (UInt16.ofNat k).toNat < bound := by
  rw [u16_toNat_ofNat_lt (Nat.lt_trans hk h65)]; exact hk

private theorem u8_lt_64 {n : Nat} (hn : n < 64) : (UInt8.ofNat n).toNat < 64 := by
  rw [UInt8.toNat_ofNat', Nat.mod_eq_of_lt (Nat.lt_trans hn (by decide))]; exact hn

private theorem u8_lt_32 {n : Nat} (hn : n < 32) : (UInt8.ofNat n).toNat < 32 := by
  rw [UInt8.toNat_ofNat', Nat.mod_eq_of_lt (Nat.lt_trans hn (by decide))]; exact hn

private theorem u8_add_64_sub_mod {n c : Nat} (hpos : 0 < n) (hn64 : n ≤ 64) :
    (UInt8.ofNat (64 - n) + UInt8.ofNat (c % n)).toNat < 64 := by
  have h1 : 64 - n < 64 := Nat.sub_lt (by decide) hpos
  have hlt : c % n < n := Nat.mod_lt c hpos
  have h2 : c % n < 64 := Nat.lt_of_lt_of_le hlt hn64
  have hsum : 64 - n + c % n < 64 := by
    have := Nat.add_lt_add_left hlt (64 - n)
    rwa [Nat.sub_add_cancel hn64] at this
  rw [UInt8.toNat_add, UInt8.toNat_ofNat', UInt8.toNat_ofNat',
    Nat.mod_eq_of_lt (Nat.lt_trans h1 (by decide)),
    Nat.mod_eq_of_lt (Nat.lt_trans h2 (by decide)),
    Nat.mod_eq_of_lt (Nat.lt_trans hsum (by decide))]
  exact hsum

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
    exact ⟨allWf_nil, slotOf_lt_ns hin hd h65, rfl, Nat.le_succ _⟩
  | imm c =>
    dsimp only [QbeToRB64.materializeArg, argImmCost]
    have hsl := u16_lt hsc h65
    exact ⟨allWf_singleton (wf1 hsl), hsl, rfl, Nat.le_refl _⟩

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
    have hsl := u16_lt hsc h65
    exact ⟨allWf_singleton (wf1 hsl), hsl, rfl⟩

private theorem emitSrcMove_wf {fns : Array RB64.FnInfo} {caller : RB64.FnInfo}
    {d : Slot} {src : JumpSrc}
    (hd : d.toNat < caller.numSlots.toNat)
    (hsrc : ∀ s, src = .slot s → s.toNat < caller.numSlots.toNat) :
    (QbeToRB64.emitSrcMove d src).wf fns caller = true := by
  cases src with
  | slot s => exact wf2 hd (hsrc s rfl)
  | imm _ => exact wf1 hd

private theorem emitMoveArg_wf {fns : Array RB64.FnInfo} {caller : RB64.FnInfo}
    (h65 : caller.numSlots.toNat < 65536)
    (depth : Nat) {t : Ty} (a : Arg K t)
    (hin : ArgInScope depth a) (hd : depth + 1 ≤ caller.numSlots.toNat) :
    AllWf fns caller (QbeToRB64.emitMoveArg depth a) := by
  exact allWf_singleton (emitSrcMove_wf (fns := fns) (d := UInt16.ofNat depth)
    (src := jumpSrcOfArg depth a) (u16_lt hd h65) (by
      intro s hs
      cases a with
      | var i =>
        dsimp only [jumpSrcOfArg] at hs; injection hs with h; subst h
        exact slotOf_lt_ns hin (Nat.le_of_lt hd) h65
      | imm _ => cases hs))

private theorem emitUnary_wf {fns : Array RB64.FnInfo} {caller : RB64.FnInfo}
    (h65 : caller.numSlots.toNat < 65536)
    (depth : Nat) {t : Ty} (a : Arg K t) (mk : Slot → Slot → RB64.Instr)
    (hin : ArgInScope depth a) (hd : depth + 1 ≤ caller.numSlots.toNat)
    (hmk : ∀ d sa, d.toNat < caller.numSlots.toNat → sa.toNat < caller.numSlots.toNat →
      (mk d sa).wf fns caller = true) :
    AllWf fns caller (QbeToRB64.emitUnary depth a mk) := by
  have hmat := materializeArg_wf (fns := fns) h65 depth depth a hin (Nat.le_of_lt hd) hd
  exact allWf_append hmat.1
    (allWf_singleton (hmk (UInt16.ofNat depth) _ (u16_lt hd h65) hmat.2.1))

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
  have hle : depth ≤ caller.numSlots.toNat := Nat.le_of_lt hd
  have hdl := u16_lt hd h65
  cases a with
  | var i =>
    have hi := slotOf_lt_ns ha hle h65
    cases b with
    | var j =>
      exact allWf_singleton (hRR _ _ _ hdl hi (slotOf_lt_ns hb hle h65))
    | imm c =>
      exact allWf_singleton (hRI _ _ (encVal c) hdl hi)
  | imm c1 =>
    cases b with
    | var j =>
      exact allWf_singleton (hRI _ _ (encVal c1) hdl (slotOf_lt_ns hb hle h65))
    | imm c2 =>
      exact allWf_cons (wf1 hdl) (allWf_singleton (hRI _ _ (encVal c2) hdl hdl))

private theorem emitSubW_wf {fns : Array RB64.FnInfo} {caller : RB64.FnInfo}
    (h65 : caller.numSlots.toNat < 65536)
    (depth : Nat) {t : Ty} (a b : Arg K t) (is32 : Bool)
    (ha : ArgInScope depth a) (hb : ArgInScope depth b) (hd : depth + 1 ≤ caller.numSlots.toNat) :
    AllWf fns caller (QbeToRB64.emitSubW depth a b is32) := by
  have hle : depth ≤ caller.numSlots.toNat := Nat.le_of_lt hd
  have hdl := u16_lt hd h65
  cases a with
  | var i =>
    have hi := slotOf_lt_ns ha hle h65
    cases b with
    | var j =>
      have hj := slotOf_lt_ns hb hle h65
      cases is32 <;> exact allWf_singleton (wf3 hdl hi hj)
    | imm c =>
      cases is32
      · exact allWf_singleton (mkAddI64_wf _ hdl hi)
      · exact allWf_singleton (wf2 hdl hi)
  | imm c1 =>
    cases b with
    | var j =>
      have hj := slotOf_lt_ns hb hle h65
      dsimp only [QbeToRB64.emitSubW]
      split
      · exact allWf_singleton (wf2 hdl hj)
      · cases is32 <;> exact allWf_cons (wf1 hdl) (allWf_singleton (wf3 hdl hdl hj))
    | imm c2 =>
      cases is32
      · exact allWf_cons (wf1 hdl) (allWf_singleton (mkAddI64_wf _ hdl hdl))
      · exact allWf_cons (wf1 hdl) (allWf_singleton (wf2 hdl hdl))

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
  have hle : depth ≤ caller.numSlots.toNat := Nat.le_of_lt hd
  have hdl := u16_lt hd h65
  cases a with
  | var i =>
    have hi := slotOf_lt_ns ha hle h65
    cases b with
    | var j => exact allWf_singleton (hRR _ _ _ hdl hi (slotOf_lt_ns hb hle h65))
    | imm c => exact allWf_singleton (hRI _ _ (c.toNat % n) hdl hi (Nat.mod_lt _ hn0))
  | imm c1 =>
    cases b with
    | var j =>
      exact allWf_cons (wf1 hdl)
        (allWf_singleton (hRR _ _ _ hdl hdl (slotOf_lt_ns hb hle h65)))
    | imm c2 =>
      exact allWf_cons (wf1 hdl)
        (allWf_singleton (hRI _ _ (c2.toNat % n) hdl hdl (Nat.mod_lt _ hn0)))

private theorem emitBinNoImm_wf {fns : Array RB64.FnInfo} {caller : RB64.FnInfo}
    (h65 : caller.numSlots.toNat < 65536)
    (depth : Nat) {t1 t2 : Ty} (a : Arg K t1) (b : Arg K t2)
    (mkRR : Slot → Slot → Slot → RB64.Instr)
    (ha : ArgInScope depth a) (hb : ArgInScope depth b) (hd : depth + 2 ≤ caller.numSlots.toNat)
    (hRR : ∀ d x y, d.toNat < caller.numSlots.toNat → x.toNat < caller.numSlots.toNat →
      y.toNat < caller.numSlots.toNat → (mkRR d x y).wf fns caller = true) :
    AllWf fns caller (QbeToRB64.emitBinNoImm depth a b mkRR) := by
  have hle := le_of_add hd
  have hdl := u16_lt (lt_of_add hd) h65
  have hm1 := materializeArg_wf (fns := fns) h65 depth depth a ha hle (lt_of_add hd)
  rcases h1 : QbeToRB64.materializeArg depth depth a with ⟨pre1, sa, sc1⟩
  rw [h1] at hm1
  have hm2 := materializeArg_wf (fns := fns) h65 depth sc1 b hb hle
    (Nat.lt_of_le_of_lt hm1.2.2.2 hd)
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
  have hle := le_of_add hd
  have hd0 := u16_lt (lt_of_add hd) h65
  have hd1 := u16_lt hd h65
  have hm1 := materializeArg_wf (fns := fns) h65 depth depth a ha hle (lt_of_add hd)
  rcases h1 : QbeToRB64.materializeArg depth depth a with ⟨pre1, sa, sc1⟩
  rw [h1] at hm1
  have hm2 := materializeArg_wf (fns := fns) h65 depth sc1 b hb hle
    (Nat.lt_of_le_of_lt hm1.2.2.2 hd)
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
  have hle := le_of_add hd
  have hdl := u16_lt (lt_of_add hd) h65
  have hm0 := materializeArg_wf (fns := fns) h65 depth depth a0 h0 hle (lt_of_add hd)
  rcases e0 : QbeToRB64.materializeArg depth depth a0 with ⟨p0, s0, sc1⟩
  rw [e0] at hm0
  have hm1 := materializeArg_wf (fns := fns) h65 depth sc1 a1 h1 hle
    (Nat.lt_of_le_of_lt hm0.2.2.2 (add_lt_of_add hd (by decide)))
  rcases e1 : QbeToRB64.materializeArg depth sc1 a1 with ⟨p1, s1, sc2⟩
  rw [e1] at hm1
  have hm2 := materializeArg_wf (fns := fns) h65 depth sc2 a2 h2 hle
    (Nat.lt_of_le_of_lt (le_add1_of_le hm1.2.2.2 hm0.2.2.2) hd)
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
  have hle := le_of_add hd
  have hd0 := u16_lt (lt_of_add hd) h65
  have hd1 := u16_lt (add_lt_of_add (k := 1) hd (by decide)) h65
  have hm0 := materializeArg_wf (fns := fns) h65 depth depth a0 h0 hle (lt_of_add hd)
  rcases e0 : QbeToRB64.materializeArg depth depth a0 with ⟨p0, s0, sc1⟩
  rw [e0] at hm0
  have hm1 := materializeArg_wf (fns := fns) h65 depth sc1 a1 h1 hle
    (Nat.lt_of_le_of_lt hm0.2.2.2 (add_lt_of_add hd (by decide)))
  rcases e1 : QbeToRB64.materializeArg depth sc1 a1 with ⟨p1, s1, sc2⟩
  rw [e1] at hm1
  have hm2 := materializeArg_wf (fns := fns) h65 depth sc2 a2 h2 hle
    (Nat.lt_of_le_of_lt (le_add1_of_le hm1.2.2.2 hm0.2.2.2) hd)
  rcases e2 : QbeToRB64.materializeArg depth sc2 a2 with ⟨p2, s2, sc3⟩
  rw [e2] at hm2
  dsimp only [QbeToRB64.emitTern2]; rw [e0, e1, e2]
  exact allWf_append (allWf_append (allWf_append hm0.1 hm1.1) hm2.1)
    (allWf_singleton (hmk _ _ _ _ _ hd0 hd1 hm0.2.1 hm1.2.1 hm2.2.1))

private theorem emitSextFixed_wf {fns : Array RB64.FnInfo} {caller : RB64.FnInfo}
    (tmp src : Slot) (w : Nat) (hw0 : 0 < w) (_hw64 : w ≤ 64)
    (ht : tmp.toNat < caller.numSlots.toNat) (hs : src.toNat < caller.numSlots.toNat) :
    let (pre, out) := QbeToRB64.emitSextFixed tmp src w
    AllWf fns caller pre ∧ out.toNat < caller.numSlots.toNat := by
  dsimp only [QbeToRB64.emitSextFixed]
  split; · exact ⟨allWf_nil, hs⟩
  split; · exact ⟨allWf_singleton (wf2 ht hs), ht⟩
  split; · exact ⟨allWf_singleton (wf2 ht hs), ht⟩
  split; · exact ⟨allWf_singleton (wf2 ht hs), ht⟩
  have hsh : (UInt8.ofNat (64 - w)).toNat < 64 := u8_lt_64 (Nat.sub_lt (by decide) hw0)
  exact ⟨allWf_cons (wf3 ht hs hsh) (allWf_singleton (wf3 ht ht hsh)), ht⟩

private theorem emitMaskTo_wf {fns : Array RB64.FnInfo} {caller : RB64.FnInfo}
    (d : Slot) (n : Nat) (hd : d.toNat < caller.numSlots.toNat) :
    AllWf fns caller (QbeToRB64.emitMaskTo d n) := by
  dsimp only [QbeToRB64.emitMaskTo]
  split; · exact allWf_nil
  split; · exact allWf_singleton (wf2 hd hd)
  exact allWf_singleton (wf2 hd hd)

private theorem emitSignedDiv_wf {fns : Array RB64.FnInfo} {caller : RB64.FnInfo}
    (h65 : caller.numSlots.toNat < 65536)
    (depth n : Nat) (hn0 : 0 < n) (_hn64 : n ≤ 64) (a b : Arg K (.bits n))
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
    have hle := le_of_add hreq
    have hdl := u16_lt (lt_of_add hreq) h65
    have hm1 := materializeArg_wf (fns := fns) h65 depth (depth + 1) a ha hle
      (add_lt_of_add hreq (by decide))
    rcases h1 : QbeToRB64.materializeArg depth (depth + 1) a with ⟨pre1, sa0, sc1⟩
    rw [h1] at hm1
    have hm2 := materializeArg_wf (fns := fns) h65 depth sc1 b hb hle
      (step1_lt_of_add hm1.2.2.2 hreq (by decide))
    rcases h2 : QbeToRB64.materializeArg depth sc1 b with ⟨pre2, sb0, sc2⟩
    rw [h2] at hm2
    have hsc2 : sc2 ≤ depth + 3 := le_add1_of_le hm2.2.2.2 hm1.2.2.2
    have htsa := u16_lt (Nat.lt_of_le_of_lt hsc2 (add_lt_of_add hreq (by decide))) h65
    have htsb := u16_lt (step_add_lt hsc2 hreq (j := 1) (by decide)) h65
    have hsh : (UInt8.ofNat (64 - n)).toNat < 64 := u8_lt_64 (Nat.sub_lt (by decide) hn0)
    have hsa0 := hm1.2.1; have hsb0 := hm2.2.1
    exact allWf_append (allWf_append hm1.1 hm2.1)
      (allWf_cons (wf3 htsa hsa0 hsh) (allWf_cons (wf3 htsa htsa hsh)
        (allWf_cons (wf3 htsb hsb0 hsh) (allWf_cons (wf3 htsb htsb hsh)
          (allWf_cons (hmk _ _ _ .w64 hdl htsa htsb) (allWf_singleton (wf2 hdl hdl)))))))

/-! ## 3. Comparisons (`emitCmpRI`, `emitCmpRR`, `emitCmp`) -/

private theorem emitCmpRI_wf {fns : Array RB64.FnInfo} {caller : RB64.FnInfo}
    (h65 : caller.numSlots.toNat < 65536)
    (depth : Nat) (o : CmpOp) (w : Nat) (hw64 : w ≤ 64) (sa : Slot) (rawImm : UInt64)
    (hsa : sa.toNat < caller.numSlots.toNat) (hd : depth + 1 ≤ caller.numSlots.toNat) :
    AllWf fns caller (QbeToRB64.emitCmpRI depth o w sa rawImm) := by
  have hdl := u16_lt hd h65
  dsimp only [QbeToRB64.emitCmpRI]
  split
  · cases o with
    | eq => exact allWf_singleton (wf2t hdl hsa)
    | ne =>
      dsimp only; split
      · exact allWf_singleton (wf2t hdl hsa)
      · exact allWf_cons (wf1 hdl) (allWf_singleton (wf3t hdl hsa hdl))
    | ult =>
      dsimp only; split <;> exact allWf_singleton (wf2t hdl hsa)
    | ule | ugt | uge =>
      dsimp only; split
      · exact allWf_singleton (wf1 hdl)
      · split <;> exact allWf_singleton (wf2t hdl hsa)
    | _ => exact allWf_singleton rfl
  · by_cases hw0 : w = 0
    · subst hw0; simp only [beq_self_eq_true, ↓reduceIte]
      exact allWf_singleton (wf1 hdl)
    · have hne0 : (w == 0) = false := beq_false_of_ne hw0
      simp only [hne0, Bool.false_eq_true, ↓reduceIte]
      cases QbeToRB64.widthOfNat? w with
      | some bw =>
        cases o with
        | slt => exact allWf_singleton (wf2t hdl hsa)
        | sge | sle | sgt =>
          dsimp only; split
          · exact allWf_singleton (wf1 hdl)
          · exact allWf_singleton (wf2t hdl hsa)
        | _ => exact allWf_singleton rfl
      | none =>
        have hsext := emitSextFixed_wf (fns := fns) (caller := caller) (UInt16.ofNat depth) sa w
          (Nat.pos_of_ne_zero hw0) hw64 hdl hsa
        rcases hs : QbeToRB64.emitSextFixed (UInt16.ofNat depth) sa w with ⟨pre, ta⟩
        rw [hs] at hsext
        have hta := hsext.2
        cases o with
        | slt | sge => exact allWf_append hsext.1 (allWf_singleton (wf2t hdl hta))
        | sle | sgt =>
          dsimp only; split
          · exact allWf_singleton (wf1 hdl)
          · exact allWf_append hsext.1 (allWf_singleton (wf2t hdl hta))
        | _ => exact allWf_singleton rfl

private theorem emitCmpRR_wf {fns : Array RB64.FnInfo} {caller : RB64.FnInfo}
    (h65 : caller.numSlots.toNat < 65536)
    (depth : Nat) (o : CmpOp) (w : Nat) (hw64 : w ≤ 64) (sa sb : Slot)
    (hsa : sa.toNat < caller.numSlots.toNat) (hsb : sb.toNat < caller.numSlots.toNat)
    (hd : depth + 2 ≤ caller.numSlots.toNat) :
    AllWf fns caller (QbeToRB64.emitCmpRR depth o w sa sb) := by
  have hdl := u16_lt (lt_of_add hd) h65
  dsimp only [QbeToRB64.emitCmpRR]
  split
  · cases o with
    | eq | ne | ult | uge => exact allWf_singleton (wf3t hdl hsa hsb)
    | ugt | ule => exact allWf_singleton (wf3t hdl hsb hsa)
    | _ => exact allWf_singleton rfl
  · by_cases hw0 : w = 0
    · subst hw0; simp only [beq_self_eq_true, ↓reduceIte]
      exact allWf_singleton (wf1 hdl)
    · have hne0 : (w == 0) = false := beq_false_of_ne hw0
      simp only [hne0, Bool.false_eq_true, ↓reduceIte]
      have ht1 := u16_lt hd h65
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
      | slt | sge => exact allWf_singleton (wf3t hdl hta htb)
      | sgt | sle => exact allWf_singleton (wf3t hdl htb hta)
      | _ => exact allWf_singleton rfl

private theorem emitCmp_wf {fns : Array RB64.FnInfo} {caller : RB64.FnInfo}
    (h65 : caller.numSlots.toNat < 65536)
    (depth w : Nat) (hw64 : w ≤ 64) (o : CmpOp) {t : Ty} (a b : Arg K t)
    (ha : ArgInScope depth a) (hb : ArgInScope depth b)
    (hd : depth + 2 ≤ caller.numSlots.toNat) :
    AllWf fns caller (QbeToRB64.emitCmp depth o w a b) := by
  have hle := le_of_add hd
  have hdl := u16_lt (lt_of_add hd) h65
  have hd1 : depth + 1 ≤ caller.numSlots.toNat := add_le_of_add hd (by decide)
  cases a with
  | var i =>
    have hi := slotOf_lt_ns ha hle h65
    cases b with
    | var j =>
      exact emitCmpRR_wf h65 depth o w hw64 _ _ hi (slotOf_lt_ns hb hle h65) hd
    | imm c =>
      exact emitCmpRI_wf h65 depth o w hw64 _ (encVal c) hi hd1
  | imm c1 =>
    cases b with
    | var j =>
      exact emitCmpRI_wf h65 depth o.swap w hw64 _ (encVal c1) (slotOf_lt_ns hb hle h65) hd1
    | imm c2 =>
      exact allWf_singleton (wf1 hdl)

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
    have hdl := u16_lt hreq h65
    exact ⟨allWf_singleton (wf1 hdl), allWf_singleton (wf1 hdl), allWf_singleton (wf1 hdl)⟩
  · have hpos : 0 < n := Nat.pos_of_ne_zero hn0
    have hne0 : (n == 0) = false := beq_false_of_ne hn0
    by_cases hn64e : n = 64
    · subst hn64e; simp only [beq_self_eq_true, Bool.or_true, ↓reduceIte] at hreq
      refine ⟨?_, ?_, ?_⟩
      · exact emitShiftFixed_wf h65 depth 64 (by decide) a b .sll .slli ha hb hreq
          (fun _ _ _ hd hx hy => wf3 hd hx hy)
          (fun _ _ _ hd hx hlt => wf3 hd hx (u8_lt_64 hlt))
      · exact emitShiftFixed_wf h65 depth 64 (by decide) a b .srl .srli ha hb hreq
          (fun _ _ _ hd hx hy => wf3 hd hx hy)
          (fun _ _ _ hd hx hlt => wf3 hd hx (u8_lt_64 hlt))
      · exact emitShiftFixed_wf h65 depth 64 (by decide) a b .sra .srai ha hb hreq
          (fun _ _ _ hd hx hy => wf3 hd hx hy)
          (fun _ _ _ hd hx hlt => wf3 hd hx (u8_lt_64 hlt))
    · have hne64 : (n == 64) = false := beq_false_of_ne hn64e
      by_cases hn32 : n = 32
      · subst hn32; simp only [beq_self_eq_true, Bool.true_or, Bool.or_true, ↓reduceIte] at hreq
        have hle := Nat.le_of_lt hreq
        have hdl := u16_lt hreq h65
        refine ⟨?_, ?_, ?_⟩
        · exact emitShiftFixed_wf h65 depth 32 (by decide) a b .sllzw .sllizw ha hb hreq
            (fun _ _ _ hd hx hy => wf3 hd hx hy)
            (fun _ _ _ hd hx hlt => wf3 hd hx (u8_lt_32 hlt))
        · exact emitShiftFixed_wf h65 depth 32 (by decide) a b .srlzw .srli ha hb hreq
            (fun _ _ _ hd hx hy => wf3 hd hx hy)
            (fun _ _ _ hd hx hlt => wf3 hd hx (u8_lt_64 (Nat.lt_trans hlt (by decide))))
        · cases a with
          | var i =>
            have hi := slotOf_lt_ns ha hle h65
            cases b with
            | imm c =>
              have hamt := u8_lt_32 (Nat.mod_lt c.toNat (by decide))
              exact allWf_cons (wf3 hdl hi hamt) (allWf_singleton (wf2 hdl hdl))
            | var j =>
              have hj := slotOf_lt_ns hb hle h65
              exact allWf_singleton (wf3 hdl hi hj)
          | imm c1 =>
            cases b with
            | imm c2 =>
              have hamt := u8_lt_32 (Nat.mod_lt c2.toNat (by decide))
              exact allWf_cons (wf1 hdl)
                (allWf_cons (wf3 hdl hdl hamt) (allWf_singleton (wf2 hdl hdl)))
            | var j =>
              have hj := slotOf_lt_ns hb hle h65
              exact allWf_cons (wf1 hdl) (allWf_singleton (wf3 hdl hdl hj))
      · have hne32 : (n == 32) = false := beq_false_of_ne hn32
        simp only [hne0, hne32, hne64, Bool.or_self, Bool.false_eq_true, ↓reduceIte] at hreq
        have hle := le_of_add hreq
        have hlt0 := lt_of_add hreq
        have hlt1 := add_lt_of_add hreq (by decide : 1 < 3)
        have hdl := u16_lt hlt0 h65
        have hnlt64 : n < 64 := Nat.lt_of_le_of_ne hn64 hn64e
        have hsh : (UInt8.ofNat (64 - n)).toNat < 64 := u8_lt_64 (Nat.sub_lt (by decide) hpos)
        refine ⟨?_, ?_, ?_⟩
        · change AllWf fns caller
            (if n == 0 then _ else if n == 64 then _ else if n == 32 then _ else _)
          simp only [hne0, hne64, hne32, Bool.false_eq_true, ↓reduceIte]
          cases b with
          | imm c =>
            have hm := materializeArg_wf (fns := fns) h65 depth depth a ha hle hlt0
            rcases h1 : QbeToRB64.materializeArg depth depth a with ⟨pre, sa, sc⟩
            rw [h1] at hm
            have hsa := hm.2.1
            have hamt := u8_lt_64 (Nat.lt_trans (Nat.mod_lt c.toNat hpos) hnlt64)
            exact allWf_append hm.1
              (allWf_cons (wf3 hdl hsa hamt) (allWf_singleton (wf2 hdl hdl)))
          | var j =>
            have hm1 := materializeArg_wf (fns := fns) h65 depth (depth + 1) a ha hle hlt1
            rcases h1 : QbeToRB64.materializeArg depth (depth + 1) a with ⟨pre1, sa, sc1⟩
            rw [h1] at hm1
            have hsc1_lt : sc1 < caller.numSlots.toNat := Nat.lt_of_le_of_lt hm1.2.2.2 hreq
            have hm2 := materializeArg_wf (fns := fns) h65 depth sc1 (.var j : Arg K (.bits n)) hb
              hle hsc1_lt
            rcases h2 : QbeToRB64.materializeArg depth sc1 (.var j : Arg K (.bits n)) with
              ⟨pre2, sb, sc2⟩
            rw [h2] at hm2
            have hsc2_eq : sc2 = sc1 := hm2.2.2.1
            have htn := u16_lt (hsc2_eq ▸ hsc1_lt) h65
            have hsa := hm1.2.1; have hsb := hm2.2.1
            exact allWf_append (allWf_append hm1.1 hm2.1)
              (allWf_cons (wf1 htn) (allWf_cons (wf3 htn hsb htn)
                (allWf_cons (wf3 hdl hsa htn) (allWf_singleton (wf2 hdl hdl)))))
        · change AllWf fns caller
            (if n == 0 then _ else if n == 64 then _ else if n == 32 then _ else _)
          simp only [hne0, hne64, hne32, Bool.false_eq_true, ↓reduceIte]
          cases b with
          | imm c =>
            have hm := materializeArg_wf (fns := fns) h65 depth depth a ha hle hlt0
            rcases h1 : QbeToRB64.materializeArg depth depth a with ⟨pre, sa, sc⟩
            rw [h1] at hm
            have hsa := hm.2.1
            have hamt := u8_lt_64 (Nat.lt_trans (Nat.mod_lt c.toNat hpos) hnlt64)
            exact allWf_append hm.1 (allWf_singleton (wf3 hdl hsa hamt))
          | var j =>
            have hm1 := materializeArg_wf (fns := fns) h65 depth (depth + 1) a ha hle hlt1
            rcases h1 : QbeToRB64.materializeArg depth (depth + 1) a with ⟨pre1, sa, sc1⟩
            rw [h1] at hm1
            have hsc1_lt : sc1 < caller.numSlots.toNat := Nat.lt_of_le_of_lt hm1.2.2.2 hreq
            have hm2 := materializeArg_wf (fns := fns) h65 depth sc1 (.var j : Arg K (.bits n)) hb
              hle hsc1_lt
            rcases h2 : QbeToRB64.materializeArg depth sc1 (.var j : Arg K (.bits n)) with
              ⟨pre2, sb, sc2⟩
            rw [h2] at hm2
            have hsc2_eq : sc2 = sc1 := hm2.2.2.1
            have htn := u16_lt (hsc2_eq ▸ hsc1_lt) h65
            have hsa := hm1.2.1; have hsb := hm2.2.1
            exact allWf_append (allWf_append hm1.1 hm2.1)
              (allWf_cons (wf1 htn) (allWf_cons (wf3 htn hsb htn)
                (allWf_singleton (wf3 hdl hsa htn))))
        · change AllWf fns caller
            (if n == 0 then _ else if n == 64 then _ else if n == 32 then _ else _)
          simp only [hne0, hne64, hne32, Bool.false_eq_true, ↓reduceIte]
          cases b with
          | imm c =>
            have hm := materializeArg_wf (fns := fns) h65 depth depth a ha hle hlt0
            rcases h1 : QbeToRB64.materializeArg depth depth a with ⟨pre, sa, sc⟩
            rw [h1] at hm
            have hsa := hm.2.1
            have hsum := u8_add_64_sub_mod (c := c.toNat) hpos hn64
            exact allWf_append hm.1
              (allWf_cons (wf3 hdl hsa hsh) (allWf_cons (wf3 hdl hdl hsum)
                (allWf_singleton (wf2 hdl hdl))))
          | var j =>
            have hm1 := materializeArg_wf (fns := fns) h65 depth (depth + 1) a ha hle hlt1
            rcases h1 : QbeToRB64.materializeArg depth (depth + 1) a with ⟨pre1, sa, sc1⟩
            rw [h1] at hm1
            have hsc1_lt : sc1 < caller.numSlots.toNat := Nat.lt_of_le_of_lt hm1.2.2.2 hreq
            have hm2 := materializeArg_wf (fns := fns) h65 depth sc1 (.var j : Arg K (.bits n)) hb
              hle hsc1_lt
            rcases h2 : QbeToRB64.materializeArg depth sc1 (.var j : Arg K (.bits n)) with
              ⟨pre2, sb, sc2⟩
            rw [h2] at hm2
            have hsc2_eq : sc2 = sc1 := hm2.2.2.1
            have htn := u16_lt (hsc2_eq ▸ hsc1_lt) h65
            have hsa := hm1.2.1; have hsb := hm2.2.1
            exact allWf_append (allWf_append hm1.1 hm2.1)
              (allWf_cons (wf3 hdl hsa hsh) (allWf_cons (wf3 hdl hdl hsh)
                (allWf_cons (wf1 htn) (allWf_cons (wf3 htn hsb htn)
                  (allWf_cons (wf3 hdl hdl htn) (allWf_singleton (wf2 hdl hdl)))))))

private theorem emitOp_wf_rot (fns : Array RB64.FnInfo) (caller : RB64.FnInfo)
    (h65 : caller.numSlots.toNat < 65536) (depth n : Nat) (hn64 : n ≤ 64)
    (a b : Arg K (.bits n)) (ha : ArgInScope depth a) (hb : ArgInScope depth b)
    (hreq : (if n == 0 then depth + 1 else if n == 64 then depth + 2 else depth + 6) ≤
      caller.numSlots.toNat) :
    AllWf fns caller (QbeToRB64.emitOp depth ⟨.rotl (.bits n), (a, b, ())⟩) ∧
    AllWf fns caller (QbeToRB64.emitOp depth ⟨.rotr (.bits n), (a, b, ())⟩) := by
  by_cases hn0 : n = 0
  · subst hn0; simp only [beq_self_eq_true, ↓reduceIte] at hreq
    have hdl := u16_lt hreq h65
    exact ⟨allWf_singleton (wf1 hdl), allWf_singleton (wf1 hdl)⟩
  · have hpos : 0 < n := Nat.pos_of_ne_zero hn0
    have hne0 : (n == 0) = false := beq_false_of_ne hn0
    by_cases hn64e : n = 64
    · subst hn64e
      have hne0' : (64 == 0) = false := by decide
      simp only [hne0', beq_self_eq_true, Bool.false_eq_true, ↓reduceIte] at hreq
      have hle := le_of_add hreq
      have hdl := u16_lt (lt_of_add hreq) h65
      refine ⟨?_, ?_⟩
      · cases a with
        | imm c1 =>
          cases b with
          | imm c2 => exact allWf_singleton (wf1 hdl)
          | var j =>
            exact emitBinNoImm_wf h65 depth (.imm c1) (.var j) .rol ha hb hreq
              (fun _ _ _ hd hx hy => wf3 hd hx hy)
        | var i =>
          cases b with
          | imm c =>
            have hi := slotOf_lt_ns ha hle h65
            change AllWf fns caller (if c.toNat % 64 == 0 then _ else _)
            by_cases hamt : c.toNat % 64 = 0
            · simp only [hamt, beq_self_eq_true, ↓reduceIte]
              exact allWf_singleton (wf2 hdl hi)
            · have hne : (c.toNat % 64 == 0) = false := beq_false_of_ne hamt
              simp only [hne, Bool.false_eq_true, ↓reduceIte]
              have hr := u8_lt_64 (Nat.sub_lt (by decide) (Nat.pos_of_ne_zero hamt))
              exact allWf_singleton (wf3 hdl hi hr)
          | var j =>
            exact emitBinNoImm_wf h65 depth (.var i) (.var j) .rol ha hb hreq
              (fun _ _ _ hd hx hy => wf3 hd hx hy)
      · cases a with
        | imm c1 =>
          cases b with
          | imm c2 => exact allWf_singleton (wf1 hdl)
          | var j =>
            exact emitBinNoImm_wf h65 depth (.imm c1) (.var j) .ror ha hb hreq
              (fun _ _ _ hd hx hy => wf3 hd hx hy)
        | var i =>
          cases b with
          | imm c =>
            have hi := slotOf_lt_ns ha hle h65
            change AllWf fns caller (if c.toNat % 64 == 0 then _ else _)
            by_cases hamt : c.toNat % 64 = 0
            · simp only [hamt, beq_self_eq_true, ↓reduceIte]
              exact allWf_singleton (wf2 hdl hi)
            · have hne : (c.toNat % 64 == 0) = false := beq_false_of_ne hamt
              simp only [hne, Bool.false_eq_true, ↓reduceIte]
              have hr := u8_lt_64 (Nat.mod_lt c.toNat (by decide : 0 < 64))
              exact allWf_singleton (wf3 hdl hi hr)
          | var j =>
            exact emitBinNoImm_wf h65 depth (.var i) (.var j) .ror ha hb hreq
              (fun _ _ _ hd hx hy => wf3 hd hx hy)
    · have hne64 : (n == 64) = false := beq_false_of_ne hn64e
      simp only [hne0, hne64, Bool.false_eq_true, ↓reduceIte] at hreq
      have hle := le_of_add hreq
      have hdl := u16_lt (lt_of_add hreq) h65
      have hd1 : depth + 1 ≤ caller.numSlots.toNat := add_le_of_add hreq (by decide)
      have hlt1 := add_lt_of_add hreq (by decide : 1 < 6)
      have hnlt64 : n < 64 := Nat.lt_of_le_of_ne hn64 hn64e
      refine ⟨?_, ?_⟩
      · change AllWf fns caller (if n == 0 then _ else if n == 64 then _ else _)
        simp only [hne0, hne64, Bool.false_eq_true, ↓reduceIte]
        cases b with
        | imm c =>
          by_cases hamt : c.toNat % n = 0
          · simp only [hamt, beq_self_eq_true, ↓reduceIte]
            exact emitMoveArg_wf h65 depth a ha hd1
          · have hne : (c.toNat % n == 0) = false := beq_false_of_ne hamt
            simp only [hne, Bool.false_eq_true, ↓reduceIte]
            have hm := materializeArg_wf (fns := fns) h65 depth (depth + 1) a ha hle hlt1
            rcases h1 : QbeToRB64.materializeArg depth (depth + 1) a with ⟨pre, sa, sc1⟩
            rw [h1] at hm
            have hsa := hm.2.1
            have htlo := u16_lt (step1_lt_of_add hm.2.2.2 hreq (by decide)) h65
            have h1lt := u8_lt_64 (Nat.lt_trans (Nat.mod_lt c.toNat hpos) hnlt64)
            have h2lt := u8_lt_64 (Nat.lt_of_le_of_lt (Nat.sub_le n (c.toNat % n)) hnlt64)
            exact allWf_append hm.1
              (allWf_cons (wf3 htlo hsa h1lt) (allWf_cons (wf3 hdl hsa h2lt)
                (allWf_cons (wf3 hdl htlo hdl) (allWf_singleton (wf2 hdl hdl)))))
        | var j =>
          have hm1 := materializeArg_wf (fns := fns) h65 depth (depth + 1) a ha hle hlt1
          rcases h1 : QbeToRB64.materializeArg depth (depth + 1) a with ⟨pre1, sa, sc1⟩
          rw [h1] at hm1
          have hm2 := materializeArg_wf (fns := fns) h65 depth sc1 (.var j : Arg K (.bits n)) hb
            hle (step1_lt_of_add hm1.2.2.2 hreq (by decide))
          rcases h2 : QbeToRB64.materializeArg depth sc1 (.var j : Arg K (.bits n)) with
            ⟨pre2, sb, sc2⟩
          rw [h2] at hm2
          have hsc2 : sc2 ≤ depth + 2 := hm2.2.2.1 ▸ hm1.2.2.2
          have htn := u16_lt (Nat.lt_of_le_of_lt hsc2 (add_lt_of_add hreq (by decide))) h65
          have hta := u16_lt (step_add_lt hsc2 hreq (j := 1) (by decide)) h65
          have htr := u16_lt (step_add_lt hsc2 hreq (j := 2) (by decide)) h65
          have htl := u16_lt (step_add_lt hsc2 hreq (j := 3) (by decide)) h65
          have hsa := hm1.2.1; have hsb := hm2.2.1
          exact allWf_append (allWf_append hm1.1 hm2.1)
            (allWf_cons (wf1 htn) (allWf_cons (wf3 hta hsb htn)
              (allWf_cons (wf3 htr htn hta) (allWf_cons (wf3 htl hsa hta)
                (allWf_cons (wf3 hdl hsa htr) (allWf_cons (wf3 hdl htl hdl)
                  (allWf_singleton (wf2 hdl hdl))))))))
      · change AllWf fns caller (if n == 0 then _ else if n == 64 then _ else _)
        simp only [hne0, hne64, Bool.false_eq_true, ↓reduceIte]
        cases b with
        | imm c =>
          by_cases hamt : c.toNat % n = 0
          · simp only [hamt, beq_self_eq_true, ↓reduceIte]
            exact emitMoveArg_wf h65 depth a ha hd1
          · have hne : (c.toNat % n == 0) = false := beq_false_of_ne hamt
            simp only [hne, Bool.false_eq_true, ↓reduceIte]
            have hm := materializeArg_wf (fns := fns) h65 depth (depth + 1) a ha hle hlt1
            rcases h1 : QbeToRB64.materializeArg depth (depth + 1) a with ⟨pre, sa, sc1⟩
            rw [h1] at hm
            have hsa := hm.2.1
            have htlo := u16_lt (step1_lt_of_add hm.2.2.2 hreq (by decide)) h65
            have h1lt := u8_lt_64 (Nat.lt_trans (Nat.mod_lt c.toNat hpos) hnlt64)
            have h2lt := u8_lt_64 (Nat.lt_of_le_of_lt (Nat.sub_le n (c.toNat % n)) hnlt64)
            exact allWf_append hm.1
              (allWf_cons (wf3 htlo hsa h1lt) (allWf_cons (wf3 hdl hsa h2lt)
                (allWf_cons (wf3 hdl htlo hdl) (allWf_singleton (wf2 hdl hdl)))))
        | var j =>
          have hm1 := materializeArg_wf (fns := fns) h65 depth (depth + 1) a ha hle hlt1
          rcases h1 : QbeToRB64.materializeArg depth (depth + 1) a with ⟨pre1, sa, sc1⟩
          rw [h1] at hm1
          have hm2 := materializeArg_wf (fns := fns) h65 depth sc1 (.var j : Arg K (.bits n)) hb
            hle (step1_lt_of_add hm1.2.2.2 hreq (by decide))
          rcases h2 : QbeToRB64.materializeArg depth sc1 (.var j : Arg K (.bits n)) with
            ⟨pre2, sb, sc2⟩
          rw [h2] at hm2
          have hsc2 : sc2 ≤ depth + 2 := hm2.2.2.1 ▸ hm1.2.2.2
          have htn := u16_lt (Nat.lt_of_le_of_lt hsc2 (add_lt_of_add hreq (by decide))) h65
          have hta := u16_lt (step_add_lt hsc2 hreq (j := 1) (by decide)) h65
          have htr := u16_lt (step_add_lt hsc2 hreq (j := 2) (by decide)) h65
          have htl := u16_lt (step_add_lt hsc2 hreq (j := 3) (by decide)) h65
          have hsa := hm1.2.1; have hsb := hm2.2.1
          exact allWf_append (allWf_append hm1.1 hm2.1)
            (allWf_cons (wf1 htn) (allWf_cons (wf3 hta hsb htn)
              (allWf_cons (wf3 htr htn hta) (allWf_cons (wf3 htl hsa hta)
                (allWf_cons (wf3 hdl hsa htr) (allWf_cons (wf3 hdl htl hdl)
                  (allWf_singleton (wf2 hdl hdl))))))))

private theorem emitOp_wf_addc (fns : Array RB64.FnInfo) (caller : RB64.FnInfo)
    (h65 : caller.numSlots.toNat < 65536) (depth n : Nat) (hsup : n ≤ 64)
    (a b : Arg K (.bits n)) (c0 : Arg K .bool)
    (ha : ArgInScope depth a) (hb : ArgInScope depth b) (hc0 : ArgInScope depth c0)
    (hreq : (if n == 64 then depth + 3 else depth + 5) ≤ caller.numSlots.toNat) :
    AllWf fns caller (QbeToRB64.emitOp depth ⟨.addc n, (a, b, c0, ())⟩) := by
  by_cases hn64 : n = 64
  · subst hn64; simp only [beq_self_eq_true, ↓reduceIte] at hreq
    exact emitTern2_wf h65 depth a b c0 .addc ha hb hc0 hreq
      (fun _ _ _ _ _ hd0 hd1 hx hy hz => wf5 hd0 hd1 hx hy hz)
  · have hne64 : (n == 64) = false := beq_false_of_ne hn64
    simp only [hne64, Bool.false_eq_true, ↓reduceIte] at hreq
    have hle := le_of_add hreq
    have hd0 := u16_lt (lt_of_add hreq) h65
    have hd1 := u16_lt (add_lt_of_add hreq (by decide : 1 < 5)) h65
    have hlt2 := add_lt_of_add hreq (by decide : 2 < 5)
    change AllWf fns caller (if n == 64 then _ else if n == 0 then _ else _)
    simp only [hne64, Bool.false_eq_true, ↓reduceIte]
    by_cases hn0 : n = 0
    · subst hn0; simp only [beq_self_eq_true, ↓reduceIte]
      have hm := materializeArg_wf (fns := fns) h65 depth (depth + 2) c0 hc0 hle hlt2
      rcases h1 : QbeToRB64.materializeArg depth (depth + 2) c0 with ⟨pre, sc, _⟩
      rw [h1] at hm; have hsc := hm.2.1
      exact allWf_append hm.1 (allWf_cons (wf1 hd0) (allWf_singleton (wf2t hd1 hsc)))
    · have hne0 : (n == 0) = false := beq_false_of_ne hn0
      simp only [hne0, Bool.false_eq_true, ↓reduceIte]
      have hm0 := materializeArg_wf (fns := fns) h65 depth (depth + 2) a ha hle hlt2
      rcases e0 : QbeToRB64.materializeArg depth (depth + 2) a with ⟨p0, sa, sc1⟩
      rw [e0] at hm0
      have hm1 := materializeArg_wf (fns := fns) h65 depth sc1 b hb hle
        (step1_lt_of_add hm0.2.2.2 hreq (by decide))
      rcases e1 : QbeToRB64.materializeArg depth sc1 b with ⟨p1, sb, sc2⟩
      rw [e1] at hm1
      have hm2 := materializeArg_wf (fns := fns) h65 depth sc2 c0 hc0 hle
        (Nat.lt_of_le_of_lt (le_add1_of_le hm1.2.2.2 hm0.2.2.2) hreq)
      rcases e2 : QbeToRB64.materializeArg depth sc2 c0 with ⟨p2, sc, _⟩
      rw [e2] at hm2
      have hsa := hm0.2.1; have hsb := hm1.2.1; have hsc := hm2.2.1
      have hnlt := u8_lt_64 (Nat.lt_of_le_of_ne hsup hn64)
      exact allWf_append (allWf_append (allWf_append hm0.1 hm1.1) hm2.1)
        (allWf_cons (wf2t hd1 hsc) (allWf_cons (wf3 hd0 hsa hsb)
          (allWf_cons (wf3 hd0 hd0 hd1) (allWf_cons (wf3 hd1 hd0 hnlt)
            (allWf_singleton (wf2 hd0 hd0))))))

private theorem emitOp_wf_subb (fns : Array RB64.FnInfo) (caller : RB64.FnInfo)
    (h65 : caller.numSlots.toNat < 65536) (depth n : Nat)
    (a b : Arg K (.bits n)) (c0 : Arg K .bool)
    (ha : ArgInScope depth a) (hb : ArgInScope depth b) (hc0 : ArgInScope depth c0)
    (hreq : depth + 3 ≤ caller.numSlots.toNat) :
    AllWf fns caller (QbeToRB64.emitOp depth ⟨.subb n, (a, b, c0, ())⟩) := by
  have hle := le_of_add hreq
  have hd0 := u16_lt (lt_of_add hreq) h65
  have hd1 := u16_lt (add_lt_of_add hreq (by decide : 1 < 3)) h65
  by_cases hn64 : n = 64
  · subst hn64
    exact emitTern2_wf h65 depth a b c0 .subb ha hb hc0 hreq
      (fun _ _ _ _ _ hd0 hd1 hx hy hz => wf5 hd0 hd1 hx hy hz)
  · have hne64 : (n == 64) = false := beq_false_of_ne hn64
    change AllWf fns caller (if n == 64 then _ else if n == 0 then _ else _)
    simp only [hne64, Bool.false_eq_true, ↓reduceIte]
    by_cases hn0 : n = 0
    · subst hn0; simp only [beq_self_eq_true, ↓reduceIte]
      have hm := materializeArg_wf (fns := fns) h65 depth (depth + 2) c0 hc0 hle hreq
      rcases h1 : QbeToRB64.materializeArg depth (depth + 2) c0 with ⟨pre, sc, _⟩
      rw [h1] at hm; have hsc := hm.2.1
      exact allWf_append hm.1 (allWf_cons (wf1 hd0) (allWf_singleton (wf2t hd1 hsc)))
    · have hne0 : (n == 0) = false := beq_false_of_ne hn0
      simp only [hne0, Bool.false_eq_true, ↓reduceIte]
      exact allWf_append (emitTern2_wf h65 depth a b c0 .subb ha hb hc0 hreq
        (fun _ _ _ _ _ hd0 hd1 hx hy hz => wf5 hd0 hd1 hx hy hz))
        (allWf_singleton (wf2 hd0 hd0))

private theorem emitOp_wf_umulw (fns : Array RB64.FnInfo) (caller : RB64.FnInfo)
    (h65 : caller.numSlots.toNat < 65536) (depth n : Nat) (hsup : n ≤ 64)
    (a b : Arg K (.bits n)) (ha : ArgInScope depth a) (hb : ArgInScope depth b)
    (hreq : (if n == 0 || n == 64 then depth + 2 else depth + 5) ≤ caller.numSlots.toNat) :
    AllWf fns caller (QbeToRB64.emitOp depth ⟨.umulw n, (a, b, ())⟩) := by
  by_cases hn0 : n = 0
  · subst hn0; simp only [beq_self_eq_true, Bool.true_or, ↓reduceIte] at hreq
    have hd0 := u16_lt (lt_of_add hreq) h65
    have hd1 := u16_lt hreq h65
    exact allWf_cons (wf1 hd0) (allWf_singleton (wf1 hd1))
  · have hne0 : (n == 0) = false := beq_false_of_ne hn0
    by_cases hn64 : n = 64
    · subst hn64; simp only [beq_self_eq_true, Bool.or_true, ↓reduceIte] at hreq
      exact emitBin2_wf h65 depth a b .umulw ha hb hreq
        (fun _ _ _ _ hd0 hd1 hx hy => wf4 hd0 hd1 hx hy)
    · have hne64 : (n == 64) = false := beq_false_of_ne hn64
      simp only [hne0, hne64, Bool.or_self, Bool.false_eq_true, ↓reduceIte] at hreq
      have hle := le_of_add hreq
      have hd0 := u16_lt (lt_of_add hreq) h65
      have hd1 := u16_lt (add_lt_of_add hreq (by decide : 1 < 5)) h65
      change AllWf fns caller (if n == 0 then _ else if n == 64 then _ else if n == 32 then _ else
        if n < 32 then _ else _)
      simp only [hne0, hne64, Bool.false_eq_true, ↓reduceIte]
      have hm1 := materializeArg_wf (fns := fns) h65 depth (depth + 2) a ha hle
        (add_lt_of_add hreq (by decide : 2 < 5))
      rcases h1 : QbeToRB64.materializeArg depth (depth + 2) a with ⟨pre1, sa, sc1⟩
      rw [h1] at hm1
      have hm2 := materializeArg_wf (fns := fns) h65 depth sc1 b hb hle
        (step1_lt_of_add hm1.2.2.2 hreq (by decide))
      rcases h2 : QbeToRB64.materializeArg depth sc1 b with ⟨pre2, sb, sc2⟩
      rw [h2] at hm2
      have hsa := hm1.2.1; have hsb := hm2.2.1
      by_cases hn32 : n = 32
      · subst hn32; simp only [beq_self_eq_true, ↓reduceIte]
        exact allWf_append (allWf_append hm1.1 hm2.1)
          (allWf_cons (wf3 hd0 hsa hsb) (allWf_cons (wf2t hd1 hd0)
            (allWf_singleton (wf2 hd0 hd0))))
      · have hne32 : (n == 32) = false := beq_false_of_ne hn32
        simp only [hne32, Bool.false_eq_true, ↓reduceIte]
        have hnlt := u8_lt_64 (Nat.lt_of_le_of_ne hsup hn64)
        by_cases hlt32 : n < 32
        · simp only [hlt32, ↓reduceIte]
          exact allWf_append (allWf_append hm1.1 hm2.1)
            (allWf_cons (wf3 hd0 hsa hsb) (allWf_cons (wf3 hd1 hd0 hnlt)
              (allWf_singleton (wf2 hd0 hd0))))
        · simp only [hlt32, ↓reduceIte]
          have ht := u16_lt (Nat.lt_of_le_of_lt (le_add1_of_le hm2.2.2.2 hm1.2.2.2) hreq) h65
          have h64m := u8_lt_64 (Nat.sub_lt (by decide) (Nat.pos_of_ne_zero hn0))
          exact allWf_append (allWf_append hm1.1 hm2.1)
            (allWf_cons (wf4 hd0 hd1 hsa hsb) (allWf_cons (wf3 hd1 hd1 h64m)
              (allWf_cons (wf3 ht hd0 hnlt) (allWf_cons (wf3 hd1 hd1 ht)
                (allWf_cons (wf2 hd1 hd1) (allWf_singleton (wf2 hd0 hd0)))))))

private theorem emitOp_wf_smulw (fns : Array RB64.FnInfo) (caller : RB64.FnInfo)
    (h65 : caller.numSlots.toNat < 65536) (depth n : Nat) (hsup : n ≤ 64)
    (a b : Arg K (.bits n)) (ha : ArgInScope depth a) (hb : ArgInScope depth b)
    (hreq : (if n == 0 then depth + 2 else depth + 7) ≤ caller.numSlots.toNat) :
    AllWf fns caller (QbeToRB64.emitOp depth ⟨.smulw n, (a, b, ())⟩) := by
  by_cases hn0 : n = 0
  · subst hn0; simp only [beq_self_eq_true, ↓reduceIte] at hreq
    have hd0 := u16_lt (lt_of_add hreq) h65
    have hd1 := u16_lt hreq h65
    exact allWf_cons (wf1 hd0) (allWf_singleton (wf1 hd1))
  · have hne0 : (n == 0) = false := beq_false_of_ne hn0
    simp only [hne0, Bool.false_eq_true, ↓reduceIte] at hreq
    have hle := le_of_add hreq
    have hd0 := u16_lt (lt_of_add hreq) h65
    have hd1 := u16_lt (add_lt_of_add hreq (by decide : 1 < 7)) h65
    change AllWf fns caller (if n == 0 then _ else _)
    simp only [hne0, Bool.false_eq_true, ↓reduceIte]
    have hm1 := materializeArg_wf (fns := fns) h65 depth (depth + 2) a ha hle
      (add_lt_of_add hreq (by decide : 2 < 7))
    rcases h1 : QbeToRB64.materializeArg depth (depth + 2) a with ⟨pre1, sa0, sc1⟩
    rw [h1] at hm1
    have hm2 := materializeArg_wf (fns := fns) h65 depth sc1 b hb hle
      (step1_lt_of_add hm1.2.2.2 hreq (by decide))
    rcases h2 : QbeToRB64.materializeArg depth sc1 b with ⟨pre2, sb0, sc2⟩
    rw [h2] at hm2
    have hsc2 : sc2 ≤ depth + 4 := le_add1_of_le hm2.2.2.2 hm1.2.2.2
    have htsa := u16_lt (Nat.lt_of_le_of_lt hsc2 (add_lt_of_add hreq (by decide : 4 < 7))) h65
    have htsb := u16_lt (step_add_lt hsc2 hreq (j := 1) (by decide)) h65
    have htm := u16_lt (step_add_lt hsc2 hreq (j := 2) (by decide)) h65
    have hsA := emitSextFixed_wf (fns := fns) (caller := caller) (UInt16.ofNat sc2) sa0 n
      (Nat.pos_of_ne_zero hn0) hsup htsa hm1.2.1
    rcases eA : QbeToRB64.emitSextFixed (UInt16.ofNat sc2) sa0 n with ⟨pA, sa⟩
    rw [eA] at hsA
    have hsB := emitSextFixed_wf (fns := fns) (caller := caller) (UInt16.ofNat (sc2 + 1)) sb0 n
      (Nat.pos_of_ne_zero hn0) hsup htsb hm2.2.1
    rcases eB : QbeToRB64.emitSextFixed (UInt16.ofNat (sc2 + 1)) sb0 n with ⟨pB, sb⟩
    rw [eB] at hsB
    have hsa := hsA.2; have hsb := hsB.2
    have hcore : AllWf fns caller [.umulw (UInt16.ofNat depth) (UInt16.ofNat (depth + 1)) sa sb,
        .srai (UInt16.ofNat (sc2 + 2)) sa 63,
        .and (UInt16.ofNat (sc2 + 2)) sb (UInt16.ofNat (sc2 + 2)),
        .sub (UInt16.ofNat (depth + 1)) (UInt16.ofNat (depth + 1)) (UInt16.ofNat (sc2 + 2)),
        .srai (UInt16.ofNat (sc2 + 2)) sb 63,
        .and (UInt16.ofNat (sc2 + 2)) sa (UInt16.ofNat (sc2 + 2)),
        .sub (UInt16.ofNat (depth + 1)) (UInt16.ofNat (depth + 1)) (UInt16.ofNat (sc2 + 2))] :=
      allWf_cons (wf4 hd0 hd1 hsa hsb) (allWf_cons (wf2t htm hsa) (allWf_cons (wf3 htm hsb htm)
        (allWf_cons (wf3 hd1 hd1 htm) (allWf_cons (wf2t htm hsb)
          (allWf_cons (wf3 htm hsa htm) (allWf_singleton (wf3 hd1 hd1 htm)))))))
    refine allWf_append
      (allWf_append (allWf_append (allWf_append (allWf_append hm1.1 hm2.1) hsA.1) hsB.1) hcore) ?_
    by_cases hn64 : n = 64
    · subst hn64; simp only [beq_self_eq_true, ↓reduceIte]; exact allWf_nil
    · have hne64 : (n == 64) = false := beq_false_of_ne hn64
      simp only [hne64, Bool.false_eq_true, ↓reduceIte]
      have h64m := u8_lt_64 (Nat.sub_lt (by decide) (Nat.pos_of_ne_zero hn0))
      have hnlt := u8_lt_64 (Nat.lt_of_le_of_ne hsup hn64)
      exact allWf_cons (wf3 hd1 hd1 h64m) (allWf_cons (wf3 htm hd0 hnlt)
        (allWf_cons (wf3 hd1 hd1 htm) (allWf_cons (wf2 hd1 hd1)
          (allWf_singleton (wf2 hd0 hd0)))))

private theorem emitOp_wf_add (fns : Array RB64.FnInfo) (caller : RB64.FnInfo)
    (h65 : caller.numSlots.toNat < 65536) (depth n : Nat)
    (a b : Arg K (.bits n)) (ha : ArgInScope depth a) (hb : ArgInScope depth b)
    (hreq : depth + 1 ≤ caller.numSlots.toNat) :
    AllWf fns caller (QbeToRB64.emitOp depth ⟨.add (.bits n), (a, b, ())⟩) := by
  have hdl := u16_lt hreq h65
  change AllWf fns caller (if n == 0 then _ else if n == 64 then _ else if n == 32 then _ else _)
  split; · exact allWf_singleton (wf1 hdl)
  split
  · exact emitBinComm_wf h65 depth a b .add mkAddI64 ha hb hreq
      (fun _ _ _ hd hx hy => wf3 hd hx hy) (fun _ _ imm hd hx => mkAddI64_wf imm hd hx)
  split
  · exact emitBinComm_wf h65 depth a b .addzw .addizw ha hb hreq
      (fun _ _ _ hd hx hy => wf3 hd hx hy) (fun _ _ _ hd hx => wf2 hd hx)
  exact allWf_append (emitBinComm_wf h65 depth a b .add mkAddI64 ha hb hreq
    (fun _ _ _ hd hx hy => wf3 hd hx hy) (fun _ _ imm hd hx => mkAddI64_wf imm hd hx))
    (allWf_singleton (wf2 hdl hdl))

private theorem emitOp_wf_sub (fns : Array RB64.FnInfo) (caller : RB64.FnInfo)
    (h65 : caller.numSlots.toNat < 65536) (depth n : Nat)
    (a b : Arg K (.bits n)) (ha : ArgInScope depth a) (hb : ArgInScope depth b)
    (hreq : depth + 1 ≤ caller.numSlots.toNat) :
    AllWf fns caller (QbeToRB64.emitOp depth ⟨.sub (.bits n), (a, b, ())⟩) := by
  have hdl := u16_lt hreq h65
  change AllWf fns caller (if n == 0 then _ else if n == 64 then _ else if n == 32 then _ else _)
  split; · exact allWf_singleton (wf1 hdl)
  split; · exact emitSubW_wf h65 depth a b false ha hb hreq
  split; · exact emitSubW_wf h65 depth a b true ha hb hreq
  exact allWf_append (emitSubW_wf h65 depth a b false ha hb hreq) (allWf_singleton (wf2 hdl hdl))

private theorem emitOp_wf_mul (fns : Array RB64.FnInfo) (caller : RB64.FnInfo)
    (h65 : caller.numSlots.toNat < 65536) (depth n : Nat)
    (a b : Arg K (.bits n)) (ha : ArgInScope depth a) (hb : ArgInScope depth b)
    (hreq : depth + 2 ≤ caller.numSlots.toNat) :
    AllWf fns caller (QbeToRB64.emitOp depth ⟨.mul (.bits n), (a, b, ())⟩) := by
  have hdl := u16_lt (lt_of_add hreq) h65
  change AllWf fns caller (if n == 0 then _ else if n == 64 then _ else if n == 32 then _ else _)
  split; · exact allWf_singleton (wf1 hdl)
  split
  · exact emitBinNoImm_wf h65 depth a b .mul ha hb hreq (fun _ _ _ hd hx hy => wf3 hd hx hy)
  split
  · exact emitBinNoImm_wf h65 depth a b .mulzw ha hb hreq (fun _ _ _ hd hx hy => wf3 hd hx hy)
  exact allWf_append
    (emitBinNoImm_wf h65 depth a b .mul ha hb hreq (fun _ _ _ hd hx hy => wf3 hd hx hy))
    (allWf_singleton (wf2 hdl hdl))

private theorem emitOp_wf_bswap (fns : Array RB64.FnInfo) (caller : RB64.FnInfo)
    (h65 : caller.numSlots.toNat < 65536) (depth n : Nat)
    (a : Arg K (.bits n)) (ha : ArgInScope depth a) (hreq : depth + 1 ≤ caller.numSlots.toNat) :
    AllWf fns caller (QbeToRB64.emitOp depth ⟨.bswap (.bits n), (a, ())⟩) := by
  have hdl := u16_lt hreq h65
  let nb := 8 * (n / 8)
  change AllWf fns caller (if nb == 0 then _ else if nb == 64 then _ else _)
  by_cases hnb0 : nb = 0
  · simp only [hnb0, beq_self_eq_true, ↓reduceIte]
    exact allWf_singleton (wf1 hdl)
  · have hne0 : (nb == 0) = false := beq_false_of_ne hnb0
    simp only [hne0, Bool.false_eq_true, ↓reduceIte]
    split; · exact emitUnary_wf h65 depth a .rev8 ha hreq (fun _ _ hd hx => wf2 hd hx)
    have hsh := u8_lt_64 (Nat.sub_lt (by decide) (Nat.pos_of_ne_zero hnb0))
    exact emitUnary_wf h65 depth a (fun dst sa => .opt (.bswapw dst sa (UInt8.ofNat (64 - nb))))
      ha hreq (fun _ _ hd hx => wf3 hd hx hsh)

private theorem emitOp_wf_clz (fns : Array RB64.FnInfo) (caller : RB64.FnInfo)
    (h65 : caller.numSlots.toNat < 65536) (depth n : Nat)
    (a : Arg K (.bits n)) (ha : ArgInScope depth a) (hreq : depth + 1 ≤ caller.numSlots.toNat) :
    AllWf fns caller (QbeToRB64.emitOp depth ⟨.clz n, (a, ())⟩) := by
  have hdl := u16_lt hreq h65
  change AllWf fns caller (if n == 0 then _ else if n == 64 then _ else _)
  by_cases hn0 : n = 0
  · subst hn0; simp only [beq_self_eq_true, ↓reduceIte]
    exact allWf_singleton (wf1 hdl)
  · have hne0 : (n == 0) = false := beq_false_of_ne hn0
    simp only [hne0, Bool.false_eq_true, ↓reduceIte]
    split; · exact emitUnary_wf h65 depth a .clz ha hreq (fun _ _ hd hx => wf2 hd hx)
    have hsh := u8_lt_64 (Nat.sub_lt (by decide) (Nat.pos_of_ne_zero hn0))
    exact emitUnary_wf h65 depth a (fun dst sa => .opt (.clzw dst sa (UInt8.ofNat (64 - n))))
      ha hreq (fun _ _ hd hx => wf3 hd hx hsh)

private theorem emitOp_wf_ctz (fns : Array RB64.FnInfo) (caller : RB64.FnInfo)
    (h65 : caller.numSlots.toNat < 65536) (depth n : Nat) (hsup : n ≤ 64)
    (a : Arg K (.bits n)) (ha : ArgInScope depth a) (hreq : depth + 1 ≤ caller.numSlots.toNat) :
    AllWf fns caller (QbeToRB64.emitOp depth ⟨.ctz n, (a, ())⟩) := by
  have hdl := u16_lt hreq h65
  change AllWf fns caller (if n == 0 then _ else if n == 64 then _ else _)
  by_cases hn0 : n = 0
  · subst hn0; simp only [beq_self_eq_true, ↓reduceIte]
    exact allWf_singleton (wf1 hdl)
  · have hne0 : (n == 0) = false := beq_false_of_ne hn0
    simp only [hne0, Bool.false_eq_true, ↓reduceIte]
    split; · exact emitUnary_wf h65 depth a .ctz ha hreq (fun _ _ hd hx => wf2 hd hx)
    have hnb : (UInt8.ofNat n).toNat = n := by
      rw [UInt8.toNat_ofNat', Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt hsup (by decide))]
    exact emitUnary_wf h65 depth a (fun dst sa => .opt (.ctzw dst sa (UInt8.ofNat n)))
      ha hreq (fun _ _ hd hx =>
        wf_and (wf_and (wf2 hd hx) (decide_eq_true (hnb.symm ▸ Nat.pos_of_ne_zero hn0)))
          (decide_eq_true (hnb.symm ▸ hsup)))

private theorem emitOp_wf_sext (fns : Array RB64.FnInfo) (caller : RB64.FnInfo)
    (h65 : caller.numSlots.toNat < 65536) (depth m n : Nat) (hm64 : m ≤ 64)
    (a : Arg K (.bits m)) (ha : ArgInScope depth a) (hreq : depth + 1 ≤ caller.numSlots.toNat) :
    AllWf fns caller (QbeToRB64.emitOp depth ⟨.sext m n, (a, ())⟩) := by
  have hdl := u16_lt hreq h65
  change AllWf fns caller
    (if !(m ≤ n) then (if n == 0 then _ else if n == 32 then _ else _)
    else if m == 0 then _ else if m == n then _ else _)
  split
  · split; · exact allWf_singleton (wf1 hdl)
    split; · exact emitUnary_wf h65 depth a .zextw ha hreq (fun _ _ hd hx => wf2 hd hx)
    exact emitUnary_wf h65 depth a (fun dst sa => .andi dst sa (widthMask n)) ha hreq
      (fun _ _ hd hx => wf2 hd hx)
  by_cases hm0 : m = 0
  · subst hm0; simp only [beq_self_eq_true, ↓reduceIte]
    exact allWf_singleton (wf1 hdl)
  · have hne0 : (m == 0) = false := beq_false_of_ne hm0
    simp only [hne0, Bool.false_eq_true, ↓reduceIte]
    split; · exact emitMoveArg_wf h65 depth a ha hreq
    have hm := materializeArg_wf (fns := fns) h65 depth depth a ha (Nat.le_of_lt hreq) hreq
    rcases h1 : QbeToRB64.materializeArg depth depth a with ⟨pre, sa, _⟩
    rw [h1] at hm
    have hs := emitSextFixed_wf (fns := fns) (caller := caller) (UInt16.ofNat depth) sa m
      (Nat.pos_of_ne_zero hm0) hm64 hdl hm.2.1
    rcases e1 : QbeToRB64.emitSextFixed (UInt16.ofNat depth) sa m with ⟨ext, _⟩
    rw [e1] at hs
    exact allWf_append (allWf_append hm.1 hs.1) (emitMaskTo_wf _ n hdl)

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
  | copy _ | declassify _ | bitcast _ _ _ =>
    rcases args with ⟨a, ⟨⟩⟩
    exact emitMoveArg_wf h65 depth a hin.1 hreq
  | add t =>
    dsimp only [opReqSlotsNorm] at hreq
    rcases args with ⟨a, b, ⟨⟩⟩; rcases hin with ⟨ha, hb, _⟩
    cases t with
    | bool =>
      exact emitBinComm_wf h65 depth a b .xor .xori ha hb hreq
        (fun _ _ _ hd hx hy => wf3 hd hx hy) (fun _ _ _ hd hx => wf2 hd hx)
    | bits n => exact emitOp_wf_add fns caller h65 depth n a b ha hb hreq
    | float _ | pair _ _ => dsimp only [opCodeFiSupported, tyFiSupported] at hsup; cases hsup
  | sub t =>
    dsimp only [opReqSlotsNorm] at hreq
    rcases args with ⟨a, b, ⟨⟩⟩; rcases hin with ⟨ha, hb, _⟩
    cases t with
    | bool =>
      exact emitBinComm_wf h65 depth a b .xor .xori ha hb hreq
        (fun _ _ _ hd hx hy => wf3 hd hx hy) (fun _ _ _ hd hx => wf2 hd hx)
    | bits n => exact emitOp_wf_sub fns caller h65 depth n a b ha hb hreq
    | float _ | pair _ _ => dsimp only [opCodeFiSupported, tyFiSupported] at hsup; cases hsup
  | mul t =>
    dsimp only [opReqSlotsNorm] at hreq
    rcases args with ⟨a, b, ⟨⟩⟩; rcases hin with ⟨ha, hb, _⟩
    cases t with
    | bool =>
      exact emitBinComm_wf h65 depth a b .and .andi ha hb (add_le_of_add hreq (by decide))
        (fun _ _ _ hd hx hy => wf3 hd hx hy) (fun _ _ _ hd hx => wf2 hd hx)
    | bits n => exact emitOp_wf_mul fns caller h65 depth n a b ha hb hreq
    | float _ | pair _ _ => dsimp only [opCodeFiSupported, tyFiSupported] at hsup; cases hsup
  | neg t =>
    dsimp only [opReqSlotsNorm] at hreq
    rcases args with ⟨a, ⟨⟩⟩; rcases hin with ⟨ha, _⟩
    cases t with
    | bool => exact emitMoveArg_wf h65 depth a ha hreq
    | bits n =>
      have hdl := u16_lt hreq h65
      exact ite_wf (allWf_singleton (wf1 hdl))
        (allWf_append (emitUnary_wf h65 depth a .neg ha hreq (fun _ _ hd hx => wf2 hd hx))
          (emitMaskTo_wf _ n hdl))
    | float _ | pair _ _ => dsimp only [opCodeFiSupported, tyFiSupported] at hsup; cases hsup
  | and t =>
    dsimp only [opReqSlotsNorm] at hreq
    rcases args with ⟨a, b, ⟨⟩⟩; rcases hin with ⟨ha, hb, _⟩
    cases t with
    | bool | bits _ =>
      exact emitBinComm_wf h65 depth a b .and .andi ha hb hreq
        (fun _ _ _ hd hx hy => wf3 hd hx hy) (fun _ _ _ hd hx => wf2 hd hx)
    | float _ | pair _ _ => dsimp only [opCodeFiSupported, tyFiSupported] at hsup; cases hsup
  | or t =>
    dsimp only [opReqSlotsNorm] at hreq
    rcases args with ⟨a, b, ⟨⟩⟩; rcases hin with ⟨ha, hb, _⟩
    cases t with
    | bool | bits _ =>
      exact emitBinComm_wf h65 depth a b .or .ori ha hb hreq
        (fun _ _ _ hd hx hy => wf3 hd hx hy) (fun _ _ _ hd hx => wf2 hd hx)
    | float _ | pair _ _ => dsimp only [opCodeFiSupported, tyFiSupported] at hsup; cases hsup
  | xor t =>
    dsimp only [opReqSlotsNorm] at hreq
    rcases args with ⟨a, b, ⟨⟩⟩; rcases hin with ⟨ha, hb, _⟩
    cases t with
    | bool | bits _ =>
      exact emitBinComm_wf h65 depth a b .xor mkXorI ha hb hreq
        (fun _ _ _ hd hx hy => wf3 hd hx hy) (fun _ _ imm hd hx => mkXorI_wf imm hd hx)
    | float _ | pair _ _ => dsimp only [opCodeFiSupported, tyFiSupported] at hsup; cases hsup
  | not t =>
    dsimp only [opReqSlotsNorm] at hreq
    rcases args with ⟨a, ⟨⟩⟩; rcases hin with ⟨ha, _⟩
    cases t with
    | bool =>
      exact emitUnary_wf h65 depth a (fun d sa => .xori d sa 1) ha hreq
        (fun _ _ hd hx => wf2 hd hx)
    | bits n =>
      have hdl := u16_lt hreq h65
      exact ite_wf (allWf_singleton (wf1 hdl))
        (ite_wf (emitUnary_wf h65 depth a .not ha hreq (fun _ _ hd hx => wf2 hd hx))
          (emitUnary_wf h65 depth a (fun d sa => .xori d sa (widthMask n)) ha hreq
            (fun _ _ hd hx => wf2 hd hx)))
    | float _ | pair _ _ => dsimp only [opCodeFiSupported, tyFiSupported] at hsup; cases hsup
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
  | bswap t =>
    dsimp only [opReqSlotsNorm] at hreq
    rcases args with ⟨a, ⟨⟩⟩; rcases hin with ⟨ha, _⟩
    cases t with
    | bits n => exact emitOp_wf_bswap fns caller h65 depth n a ha hreq
    | bool => exact emitMoveArg_wf h65 depth a ha hreq
    | float _ | pair _ _ => exact allWf_singleton rfl
  | clz n =>
    dsimp only [opReqSlotsNorm] at hreq
    rcases args with ⟨a, ⟨⟩⟩; rcases hin with ⟨ha, _⟩
    exact emitOp_wf_clz fns caller h65 depth n a ha hreq
  | ctz n =>
    dsimp only [opReqSlotsNorm] at hreq
    dsimp only [opCodeFiSupported] at hsup; simp only [decide_eq_true_eq] at hsup
    rcases args with ⟨a, ⟨⟩⟩; rcases hin with ⟨ha, _⟩
    exact emitOp_wf_ctz fns caller h65 depth n hsup a ha hreq
  | popcnt n =>
    dsimp only [opReqSlotsNorm] at hreq
    rcases args with ⟨a, ⟨⟩⟩; rcases hin with ⟨ha, _⟩
    have hdl := u16_lt hreq h65
    exact ite_wf (allWf_singleton (wf1 hdl))
      (emitUnary_wf h65 depth a .cpop ha hreq (fun _ _ hd hx => wf2 hd hx))
  | zext m n =>
    dsimp only [opReqSlotsNorm] at hreq
    rcases args with ⟨a, ⟨⟩⟩; rcases hin with ⟨ha, _⟩
    have hdl := u16_lt hreq h65
    exact ite_wf (emitMoveArg_wf h65 depth a ha hreq)
      (ite_wf (allWf_singleton (wf1 hdl))
        (ite_wf (emitUnary_wf h65 depth a .zextw ha hreq (fun _ _ hd hx => wf2 hd hx))
          (emitUnary_wf h65 depth a (fun dst sa => .andi dst sa (widthMask n)) ha hreq
            (fun _ _ hd hx => wf2 hd hx))))
  | sext m n =>
    dsimp only [opReqSlotsNorm] at hreq
    rcases args with ⟨a, ⟨⟩⟩; rcases hin with ⟨ha, _⟩
    dsimp only [opCodeFiSupported] at hsup; simp only [Bool.and_eq_true, decide_eq_true_eq] at hsup
    exact emitOp_wf_sext fns caller h65 depth m n hsup.1 a ha hreq
  | trunc m n =>
    dsimp only [opReqSlotsNorm] at hreq
    rcases args with ⟨a, ⟨⟩⟩; rcases hin with ⟨ha, _⟩
    have hdl := u16_lt hreq h65
    exact ite_wf (emitMoveArg_wf h65 depth a ha hreq)
      (ite_wf (allWf_singleton (wf1 hdl))
        (ite_wf (emitMoveArg_wf h65 depth a ha hreq)
          (ite_wf (emitUnary_wf h65 depth a .zextw ha hreq (fun _ _ hd hx => wf2 hd hx))
            (emitUnary_wf h65 depth a (fun dst sa => .andi dst sa (widthMask n)) ha hreq
              (fun _ _ hd hx => wf2 hd hx)))))
  | ofBool n =>
    dsimp only [opReqSlotsNorm] at hreq
    rcases args with ⟨c0, ⟨⟩⟩; rcases hin with ⟨hc0, _⟩
    have hdl := u16_lt hreq h65
    exact ite_wf (allWf_singleton (wf1 hdl)) (emitMoveArg_wf h65 depth c0 hc0 hreq)
  | udiv n =>
    dsimp only [opReqSlotsNorm] at hreq
    rcases args with ⟨a, b, ⟨⟩⟩; rcases hin with ⟨ha, hb, _⟩
    change AllWf fns caller (if n == 0 then _ else _)
    cases hn0 : (n == 0)
    · simp only [Bool.false_eq_true, ↓reduceIte]
      exact emitBinNoImm_wf h65 depth a b .udivt ha hb hreq (fun _ _ _ hd hx hy => wf3 hd hx hy)
    · simp only [↓reduceIte]; exact allWf_singleton rfl
  | urem n =>
    dsimp only [opReqSlotsNorm] at hreq
    rcases args with ⟨a, b, ⟨⟩⟩; rcases hin with ⟨ha, hb, _⟩
    change AllWf fns caller (if n == 0 then _ else _)
    cases hn0 : (n == 0)
    · simp only [Bool.false_eq_true, ↓reduceIte]
      exact emitBinNoImm_wf h65 depth a b .uremt ha hb hreq (fun _ _ _ hd hx hy => wf3 hd hx hy)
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
        (fun _ _ _ _ hd hx hy => wf3 hd hx hy)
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
        (fun _ _ _ _ hd hx hy => wf3 hd hx hy)
  | udiv0 n =>
    dsimp only [opReqSlotsNorm] at hreq
    rcases args with ⟨a, b, ⟨⟩⟩; rcases hin with ⟨ha, hb, _⟩
    have hdl := u16_lt (lt_of_add hreq) h65
    exact ite_wf (allWf_singleton (wf1 hdl))
      (emitBinNoImm_wf h65 depth a b .udivz ha hb hreq (fun _ _ _ hd hx hy => wf3 hd hx hy))
  | sdiv0 n =>
    rcases args with ⟨a, b, ⟨⟩⟩; rcases hin with ⟨ha, hb, _⟩
    dsimp only [opCodeFiSupported] at hsup; simp only [decide_eq_true_eq] at hsup
    dsimp only [opReqSlotsNorm] at hreq
    change AllWf fns caller (if n == 0 then _ else _)
    by_cases hn0 : n = 0
    · subst hn0; simp only [beq_self_eq_true, Bool.true_or, ↓reduceIte] at hreq ⊢
      have hdl := u16_lt (lt_of_add hreq) h65
      exact allWf_singleton (wf1 hdl)
    · have hne0 : (n == 0) = false := beq_false_of_ne hn0
      simp only [hne0, Bool.false_or, Bool.false_eq_true, ↓reduceIte] at hreq ⊢
      exact emitSignedDiv_wf h65 depth n (Nat.pos_of_ne_zero hn0) hsup a b .sdivz ha hb hreq
        (fun _ _ _ _ hd hx hy => wf3 hd hx hy)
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
        (fun _ _ _ _ hd hx hy hz => wf4 hd hx hy hz)
  | addc n =>
    rcases args with ⟨a, b, c0, ⟨⟩⟩; rcases hin with ⟨ha, hb, hc0, _⟩
    dsimp only [opCodeFiSupported] at hsup; simp only [decide_eq_true_eq] at hsup
    dsimp only [opReqSlotsNorm] at hreq
    exact emitOp_wf_addc fns caller h65 depth n hsup a b c0 ha hb hc0 hreq
  | subb n =>
    rcases args with ⟨a, b, c0, ⟨⟩⟩; rcases hin with ⟨ha, hb, hc0, _⟩
    dsimp only [opReqSlotsNorm] at hreq
    exact emitOp_wf_subb fns caller h65 depth n a b c0 ha hb hc0 hreq
  | umulw n =>
    rcases args with ⟨a, b, ⟨⟩⟩; rcases hin with ⟨ha, hb, _⟩
    dsimp only [opCodeFiSupported] at hsup; simp only [decide_eq_true_eq] at hsup
    dsimp only [opReqSlotsNorm] at hreq
    exact emitOp_wf_umulw fns caller h65 depth n hsup a b ha hb hreq
  | smulw n =>
    rcases args with ⟨a, b, ⟨⟩⟩; rcases hin with ⟨ha, hb, _⟩
    dsimp only [opCodeFiSupported] at hsup; simp only [decide_eq_true_eq] at hsup
    dsimp only [opReqSlotsNorm] at hreq
    exact emitOp_wf_smulw fns caller h65 depth n hsup a b ha hb hreq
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
  have hdl := u16_lt hd h65
  have hmat := materializeArg_wf (fns := fns) h65 depth depth a ha (Nat.le_of_lt hd) hd
  have hsa := hmat.2.1
  dsimp only [QbeToRB64.emitLoad]
  refine allWf_append hmat.1 ?_
  cases t with
  | bool => exact allWf_singleton (wf2 hdl hsa)
  | float _ | pair _ _ => exact allWf_singleton rfl
  | bits n =>
    dsimp only
    match (n + 7) / 8 with
    | 1 | 4 | 8 =>
      refine allWf_cons (wf2 hdl hsa) ?_
      split; · exact allWf_nil
      exact allWf_singleton (wf2 hdl hdl)
    | 2 =>
      refine allWf_cons (wf2t hdl hsa) ?_
      split; · exact allWf_nil
      exact allWf_singleton (wf2 hdl hdl)
    | 0 | 3 | 5 | 6 | 7 | _ + 9 => exact allWf_singleton rfl

theorem emitStore_wf (fns : Array RB64.FnInfo) (caller : RB64.FnInfo)
    (h65 : caller.numSlots.toNat < 65536)
    (depth : Nat) {t : Ty} (v : Arg K t) (a : Arg K i64)
    (hv : ArgInScope depth v) (ha : ArgInScope depth a)
    (hd : depth + 2 ≤ caller.numSlots.toNat) :
    AllWf fns caller (QbeToRB64.emitStore depth v a) := by
  have hle := le_of_add hd
  have hm1 := materializeArg_wf (fns := fns) h65 depth depth v hv hle (lt_of_add hd)
  rcases h1 : QbeToRB64.materializeArg depth depth v with ⟨pre1, sv, sc1⟩
  rw [h1] at hm1
  have hm2 := materializeArg_wf (fns := fns) h65 depth sc1 a ha hle
    (Nat.lt_of_le_of_lt hm1.2.2.2 hd)
  rcases h2 : QbeToRB64.materializeArg depth sc1 a with ⟨pre2, sa, sc2⟩
  rw [h2] at hm2
  have hsv := hm1.2.1; have hsa := hm2.2.1
  dsimp only [QbeToRB64.emitStore]; rw [h1, h2]
  refine allWf_append (allWf_append hm1.1 hm2.1) ?_
  cases t with
  | bool => exact allWf_singleton (wf2 hsv hsa)
  | float _ | pair _ _ => exact allWf_singleton rfl
  | bits n =>
    dsimp only
    match (n + 7) / 8 with
    | 1 | 4 | 8 => exact allWf_singleton (wf2 hsv hsa)
    | 2 => exact allWf_singleton (wf2t hsv hsa)
    | 0 | 3 | 5 | 6 | 7 | _ + 9 => exact allWf_singleton rfl

theorem emitArgsTo_wf (fns : Array RB64.FnInfo) (caller : RB64.FnInfo)
    (h65 : caller.numSlots.toNat < 65536) (depth : Nat) :
    {ts : List Ty} → (dstBase : Nat) → (args : Tup (Arg K) ts) →
    ArgsInScope depth args → depth ≤ caller.numSlots.toNat →
    dstBase + ts.length ≤ caller.numSlots.toNat →
    AllWf fns caller (QbeToRB64.emitArgsTo depth dstBase args)
  | [], _, (), _, _, _ => allWf_nil
  | _ :: ts, dstBase, (a, as), ⟨ha, has⟩, hd, hdst => by
    have hdst' : dstBase + 1 + ts.length ≤ caller.numSlots.toNat := by
      simpa only [List.length_cons, Nat.add_assoc, Nat.add_comm 1 ts.length] using hdst
    have h1 := emitSrcMove_wf (fns := fns) (d := UInt16.ofNat dstBase)
      (src := jumpSrcOfArg depth a) (u16_lt (le_of_add hdst') h65) (by
        intro s hs
        cases a with
        | var i =>
          dsimp only [jumpSrcOfArg] at hs; injection hs with h; subst h
          exact slotOf_lt_ns ha hd h65
        | imm _ => cases hs)
    exact allWf_cons h1 (emitArgsTo_wf fns caller h65 depth (dstBase + 1) as has hd hdst')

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
      dsimp only [RB64.Instr.wf, RB64.CoreOp.wf]
      rw [hrc, List.length_nil, UInt16.toNat_zero, Nat.add_zero]
      exact decide_eq_true (Nat.zero_le _))
  | cons r0 rs0 =>
    rcases vs with ⟨a0, as0⟩
    have hle := le_of_add hd
    cases rs0 with
    | nil =>
      rcases as0 with ⟨⟩
      cases a0 with
      | var i =>
        have hi := slotOf_lt_ns hvs.1 hle h65
        exact allWf_singleton (by
          dsimp only [RB64.Instr.wf, RB64.CoreOp.wf]
          rw [hrc, List.length_singleton]
          exact decide_eq_true hi)
      | imm c =>
        have hpre := emitArgsTo_wf fns caller h65 depth depth (ts := [r0]) (.imm c, ()) hvs hle hd
        have hdl := u16_toNat_ofNat_lt (Nat.lt_of_le_of_lt hle h65)
        exact allWf_append hpre (allWf_singleton (by
          dsimp only [RB64.Instr.wf, RB64.CoreOp.wf]
          rw [hrc, hdl]; exact decide_eq_true hd))
    | cons r1 rs1 =>
      have hpre := emitArgsTo_wf fns caller h65 depth depth (ts := r0 :: r1 :: rs1)
        (a0, as0) hvs hle hd
      have hdl := u16_toNat_ofNat_lt (Nat.lt_of_le_of_lt hle h65)
      exact allWf_append hpre (allWf_singleton (by
        dsimp only [RB64.Instr.wf, RB64.CoreOp.wf]
        rw [hrc, hdl]; exact decide_eq_true hd))

private theorem collectJumpMoves_bounds {depth : Nat} (hd65 : depth < 65536) :
    {ts : List Ty} → (dstBase : Nat) → (args : Tup (Arg K) ts) →
    ArgsInScope depth args → dstBase + ts.length < 65536 →
    (collectJumpMoves depth dstBase args).length ≤ ts.length ∧
    ∀ m ∈ collectJumpMoves depth dstBase args,
      m.1.toNat < dstBase + ts.length ∧ ∀ s, m.2 = .slot s → s.toNat < depth
  | [], _, (), _, _ => ⟨Nat.le_refl _, fun _ h => by cases h⟩
  | _ :: ts, dstBase, (a, as), ⟨ha, has⟩, hbd => by
    have hsum : dstBase + 1 + ts.length = dstBase + (ts.length + 1) := by
      rw [Nat.add_assoc, Nat.add_comm 1 ts.length]
    have hbd' : dstBase + 1 + ts.length < 65536 := hsum ▸ hbd
    have ih := collectJumpMoves_bounds hd65 (dstBase + 1) as has hbd'
    have hdst : (UInt16.ofNat dstBase).toNat = dstBase :=
      u16_toNat_ofNat_lt (Nat.lt_of_le_of_lt (Nat.le_add_right _ _) hbd)
    have hbase_lt : dstBase < dstBase + (ts.length + 1) :=
      Nat.lt_add_of_pos_right (Nat.succ_pos _)
    dsimp only [collectJumpMoves]
    cases hjs : jumpSrcOfArg depth a with
    | imm _ =>
      refine ⟨Nat.succ_le_succ ih.1, fun m hm => ?_⟩
      simp only [List.mem_cons] at hm
      rcases hm with rfl | hm
      · exact ⟨by dsimp only; rw [hdst]; exact hbase_lt, fun _ hs => by cases hs⟩
      · have h2 := ih.2 m hm; exact ⟨hsum ▸ h2.1, h2.2⟩
    | slot sv =>
      have hsv : sv.toNat < depth := by
        cases a with
        | var i =>
          dsimp only [jumpSrcOfArg] at hjs; injection hjs with h; subst h
          exact (slotOf_toNat ha hd65).2
        | imm _ => cases hjs
      by_cases heq : UInt16.ofNat dstBase == sv
      · simp only [heq, ↓reduceIte]
        exact ⟨Nat.le_succ_of_le ih.1, fun m hm => by
          have h2 := ih.2 m hm; exact ⟨hsum ▸ h2.1, h2.2⟩⟩
      · simp only [heq, Bool.false_eq_true, ↓reduceIte]
        refine ⟨Nat.succ_le_succ ih.1, fun m hm => ?_⟩
        simp only [List.mem_cons] at hm
        rcases hm with rfl | hm
        · exact ⟨by dsimp only; rw [hdst]; exact hbase_lt, fun s hs => by
            injection hs with h; subst h; exact hsv⟩
        · have h2 := ih.2 m hm; exact ⟨hsum ▸ h2.1, h2.2⟩

theorem emitJumpMoves_wf (fns : Array RB64.FnInfo) (caller : RB64.FnInfo)
    (h65 : caller.numSlots.toNat < 65536)
    (depth dstBase tgtPc : Nat) {ts : List Ty} (args : Tup (Arg K) ts)
    (hargs : ArgsInScope depth args)
    (hreq : max depth (dstBase + ts.length) + ts.length ≤ caller.numSlots.toNat)
    (htgt : RB64.tgtInRange caller (UInt32.ofNat tgtPc) = true) :
    AllWf fns caller (QbeToRB64.emitJumpMoves depth dstBase tgtPc args) := by
  have hmax_le : max depth (dstBase + ts.length) ≤ caller.numSlots.toNat := le_of_add hreq
  have hdep_le : depth ≤ caller.numSlots.toNat := Nat.le_trans (Nat.le_max_left _ _) hmax_le
  have hdst_le : dstBase + ts.length ≤ caller.numSlots.toNat :=
    Nat.le_trans (Nat.le_max_right _ _) hmax_le
  have hcb := collectJumpMoves_bounds (Nat.lt_of_le_of_lt hdep_le h65) dstBase args hargs
    (Nat.lt_of_le_of_lt hdst_le h65)
  dsimp only [QbeToRB64.emitJumpMoves]
  split
  · intro ins h
    simp only [List.mem_append, List.mem_map, List.mem_singleton] at h
    rcases h with ⟨⟨d, src⟩, hm, rfl⟩ | rfl
    · have hm' := hcb.2 (d, src) hm
      dsimp only at hm'
      exact emitSrcMove_wf (fns := fns) (d := d) (src := src) (Nat.lt_of_lt_of_le hm'.1 hdst_le)
        (fun s hs => Nat.lt_of_lt_of_le (hm'.2 s hs) hdep_le)
    · dsimp only [RB64.Instr.wf]; exact htgt
  · let scratchBase := max depth (dstBase + ts.length)
    intro ins h
    simp only [List.mem_append, List.mem_mapIdx, List.mem_singleton] at h
    rcases h with (⟨k, hk, rfl⟩ | ⟨k, hk, rfl⟩) | rfl
    · have hm' := hcb.2 _ (List.getElem_mem hk)
      have hk_ts : k < ts.length := Nat.lt_of_lt_of_le hk hcb.1
      have hdsc := u16_lt (Nat.lt_of_lt_of_le (Nat.add_lt_add_left hk_ts scratchBase) hreq) h65
      exact emitSrcMove_wf (fns := fns) (d := UInt16.ofNat (scratchBase + k))
        (src := (collectJumpMoves depth dstBase args)[k].2) hdsc
        (fun s hs => Nat.lt_of_lt_of_le (hm'.2 s hs) hdep_le)
    · have hm' := hcb.2 _ (List.getElem_mem hk)
      have hk_ts : k < ts.length := Nat.lt_of_lt_of_le hk hcb.1
      have hdsc := u16_lt
        (Nat.lt_of_lt_of_le (Nat.add_lt_add_left hk_ts (max depth (dstBase + ts.length))) hreq) h65
      rcases hmk : (collectJumpMoves depth dstBase args)[k] with ⟨dk, srck⟩
      rw [hmk] at hm'
      exact wf2 (Nat.lt_of_lt_of_le hm'.1 hdst_le) hdsc
    · dsimp only [RB64.Instr.wf]; exact htgt

end LeanQbe.T.FastInterp.RB64
