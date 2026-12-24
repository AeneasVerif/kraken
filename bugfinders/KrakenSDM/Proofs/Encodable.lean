module

public import KrakenSDM.Proofs.MemFieldsN

open Kraken.X64

/-!
# The encoder covers exactly the encodable instructions

`encodings_ne_nil_iff`: the encoder produces an encoding of `i` exactly when `i` is in scope and an
assembler accepts it (`Instr.inScope`, `Instr.isEncodable`), under any one valuation of its
constants. That alone does not make the theorems non-vacuous where a constant depends on the
instruction's own length; `Placeable` (proved in `Proofs/Placeable.lean`) covers that.

The proof follows the encoder: a row encodes when each operand fits and the REX rule holds for the
row as a whole (`Row.encode_isSome'`), which `rexInfo` computes operand by operand. Each operand's
contribution is then stated in Kraken's terms (`Place.info_ofReg`, `Place.info_ofRm`), and each
instruction's rows are checked against `isEncodable`.
-/

@[expose] public section

namespace KrakenSDM.Spec

theorem memFields_isSome (val : Val) (wide : Bool) (m : AddrExpr) :
    (memFields val wide m).isSome = (m.inScope && m.ok val) := by
  obtain ⟨base, idx, disp⟩ := m
  simp only [memFields, AddrExpr.inScope, AddrExpr.ok]
  generalize val disp = d
  by_cases hf : fitsSigned 32 d.toInt = true <;>
    rcases base with _ | _ | _ <;> rcases idx with _ | ⟨i, sc⟩ <;>
    simp [hf, guard, Option.bind, failure, noBaseFields] <;> (try split) <;> simp_all [bne]

/-- What a memory operand contributes: REX.B and REX.X bits. -/
theorem memFields_rex (val : Val) (wide : Bool) (m : AddrExpr) (mod rm b x : Nat) (tail : List UInt8)
    (h : memFields val wide m = some (mod, rm, b, x, tail)) : (b != 0 || x != 0) = m.needsRex := by
  obtain ⟨base, idx, disp⟩ := m
  have hb : ∀ r : Reg64, (r.num / 8 != 0) = decide (8 ≤ r.num) := by intro r; cases r <;> decide
  simp only [memFields, AddrExpr.needsRex] at h ⊢
  generalize hv : val disp = d at h
  by_cases hf : fitsSigned 32 d.toInt = true <;> simp [hf, guard, failure] at h
  rcases base with _ | bb | _
  · rcases idx with _ | ⟨i, sc⟩
    · simp only [noBaseFields, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨-, -, rfl, rfl, -⟩ := h; rfl
    · simp only [noBaseFields] at h
      split at h
      · cases h
      · simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨-, -, rfl, rfl, -⟩ := h; simp [hb]
  · rcases idx with _ | ⟨i, sc⟩
    · by_cases h4 : bb.num % 8 = 4 <;> simp [h4] at h <;> obtain ⟨-, -, rfl, rfl, -⟩ := h <;>
        simpa using hb bb
    · have hi' : (i != Reg64.rsp) = true := by
        cases hh : (i != Reg64.rsp)
        · simp [hh] at h
        · rfl
      simp only [hi', ite_true] at h
      simp at h
      obtain ⟨-, -, rfl, rfl, -⟩ := h; simp [hb]
  · rcases idx with _ | _ <;> simp at h
    obtain ⟨-, -, rfl, rfl, -⟩ := h; rfl

/-- The REX prefix the fields need. -/
def rexUsed (f : Fields) : Bool := f.rexW || f.rexR != 0 || f.rexX != 0 || f.rexB != 0 || f.needRex

theorem finish_isSome (f : Fields) (form : FormName) (n : Int) :
    (f.finish form n).isSome = !(rexUsed f && f.noRex) := by
  simp only [Fields.finish, Fields.rex?, rexUsed]
  split
  · rename_i h; simp [Option.bind, h]
  · rename_i h
    show (some _ : Option Enc).isSome = _
    cases hu : (f.rexW || f.rexR != 0 || f.rexX != 0 || f.rexB != 0 || f.needRex) <;>
      cases hn : f.noRex <;> simp_all

/-- A row succeeds exactly when every operand fits and the REX rule holds for the result. -/
theorem Row.encode_isSome (val : Val) (wide : Bool) (r : Row) :
    (r.encode val wide).isSome = match r.places.foldlM (Place.apply val wide) r.base with
      | some f => !(rexUsed f && f.noRex) | none => false := by
  simp only [Row.encode]
  cases r.places.foldlM (Place.apply val wide) r.base <;> simp [Option.bind, finish_isSome]

/-- The fields that decide the REX prefix. -/
def Fields.rexPart (f : Fields) : Bool × Nat × Nat × Nat × Bool × Bool :=
  (f.rexW, f.rexR, f.rexX, f.rexB, f.needRex, f.noRex)

theorem memFields_wide (val : Val) (wide : Bool) (m : AddrExpr) :
    (memFields val wide m).map (fun (_, _, b, x, _) => (b, x)) =
      (memFields val false m).map (fun (_, _, b, x, _) => (b, x)) := by
  obtain ⟨base, idx, disp⟩ := m
  simp only [memFields]
  generalize val disp = d
  by_cases hf : fitsSigned 32 d.toInt = true <;> simp [hf, guard, failure, Option.bind]
  rcases base with _ | b | _ <;> rcases idx with _ | ⟨i, sc⟩ <;> simp
  · split <;> simp
  · cases i != Reg64.rsp <;> simp

/-- The displacement size (`wide`) changes `mod` and the displacement bytes only, not what decides
the REX prefix. -/
theorem Place.apply_wide (val : Val) (wide : Bool) (p : Place) (f g : Fields) (h : f.rexPart = g.rexPart) :
    (p.apply val wide f).map Fields.rexPart = (p.apply val false g).map Fields.rexPart := by
  simp only [Fields.rexPart, Prod.mk.injEq] at h
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  cases p with
  | rmMem m =>
    have hm := memFields_wide val wide m
    simp only [Place.apply]
    cases hw : memFields val wide m <;> cases hf : memFields val false m <;> rw [hw, hf] at hm <;>
      simp_all [Option.bind, Fields.rexPart]
  | rmMemN m n =>
    have hm := memFields_wide val wide m
    rw [← memFieldsN_bx val wide n m, ← memFieldsN_bx val false n m] at hm
    simp only [Place.apply]
    cases hw : memFieldsN val wide n m <;> cases hf : memFieldsN val false n m <;> rw [hw, hf] at hm <;>
      simp_all [Option.bind, Fields.rexPart]
  | _ => simp [Place.apply, Fields.rexPart, h1, h2, h3, h4, h5, h6]

theorem foldl_wide (val : Val) (wide : Bool) (ps : List Place) (f g : Fields) (h : f.rexPart = g.rexPart) :
    (ps.foldlM (Place.apply val wide) f).map Fields.rexPart =
      (ps.foldlM (Place.apply val false) g).map Fields.rexPart := by
  induction ps generalizing f g with
  | nil => simpa using h
  | cons p ps ih =>
    have hp := Place.apply_wide val wide p f g h
    simp only [List.foldlM_cons]
    cases ha : p.apply val wide f <;> cases hb : p.apply val false g <;> rw [ha, hb] at hp <;>
      simp only [Option.map_none, Option.map_some, reduceCtorEq, Option.some.injEq] at hp
    · rfl
    · exact ih _ _ hp

/-- Whether a row encodes does not depend on the displacement size, so the encodability proofs
look at the shortest one. -/
theorem Row.encode_isSome_wide (val : Val) (r : Row) :
    (r.encode val true).isSome = (r.encode val false).isSome := by
  rw [Row.encode_isSome, Row.encode_isSome]
  have h := foldl_wide val true r.places r.base r.base rfl
  cases ha : r.places.foldlM (Place.apply val true) r.base <;>
    cases hb : r.places.foldlM (Place.apply val false) r.base <;> rw [ha, hb] at h <;>
    simp only [Option.map_none, Option.map_some, reduceCtorEq, Option.some.injEq] at h
  simp only [Fields.rexPart, Prod.mk.injEq] at h
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  simp [rexUsed, h1, h2, h3, h4, h5, h6]

/-- A mandatory `F2` or `F3` does not change whether a row encodes. -/
theorem Row.encode_withRep_isSome (val : Val) (r : Row) (rp : RepPrefix) :
    ((r.withRep rp).encode val false).isSome = (r.encode val false).isSome := by
  rw [Row.encode_isSome, Row.encode_isSome]
  have h := foldl_wide val false r.places { r.base with rep := some rp } r.base rfl
  simp only [Row.withRep]
  cases ha : r.places.foldlM (Place.apply val false) { r.base with rep := some rp } <;>
    cases hb : r.places.foldlM (Place.apply val false) r.base <;> rw [ha, hb] at h <;>
    simp only [Option.map_none, Option.map_some, reduceCtorEq, Option.some.injEq] at h
  simp only [Fields.rexPart, Prod.mk.injEq] at h
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  simp [rexUsed, h1, h2, h3, h4, h5, h6]

/-- An address-size prefix `67` does not change whether a row encodes. -/
theorem Row.encode_withAsz_isSome (val : Val) (r : Row) (a : Bool) :
    ((r.withAsz a).encode val false).isSome = (r.encode val false).isSome := by
  rw [Row.encode_isSome, Row.encode_isSome]
  have h := foldl_wide val false r.places { r.base with asz := a } r.base rfl
  simp only [Row.withAsz]
  cases ha : r.places.foldlM (Place.apply val false) { r.base with asz := a } <;>
    cases hb : r.places.foldlM (Place.apply val false) r.base <;> rw [ha, hb] at h <;>
    simp only [Option.map_none, Option.map_some, reduceCtorEq, Option.some.injEq] at h
  simp only [Fields.rexPart, Prod.mk.injEq] at h
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  simp [rexUsed, h1, h2, h3, h4, h5, h6]

/-- What the operands of a row add to the REX decision: whether REX is needed, and whether it is
forbidden. -/
structure RexInfo where
  need : Bool
  forbid : Bool

/-- An operand's contribution, or `none` if it cannot be encoded. -/
def Place.info (val : Val) : Place → Option RexInfo
  | .reg n need no => some ⟨decide (8 ≤ n) || need, no⟩
  | .rmReg n need no => some ⟨decide (8 ≤ n) || need, no⟩
  | .rmMem m => if m.inScope && m.ok val then some ⟨m.needsRex, false⟩ else none
  | .opReg n need no => some ⟨decide (8 ≤ n) || need, no⟩
  | .digit _ => some ⟨false, false⟩
  | .imm _ => some ⟨false, false⟩
  | .rmBytes .. => some ⟨false, false⟩
  | .rmMemN m _ => if m.inScope && m.ok val then some ⟨m.needsRex, false⟩ else none

def RexInfo.add (val : Val) (a : RexInfo) (p : Place) : Option RexInfo :=
  (p.info val).map fun i => ⟨a.need || i.need, a.forbid || i.forbid⟩

def Place.usesR : Place → Bool | .reg .. => true | _ => false
def Place.usesB : Place → Bool | .rmReg .. | .rmMem _ | .opReg .. | .rmMemN .. => true | _ => false

/-- The REX bits a place sets are still clear in `f`. -/
def Place.fresh (p : Place) (f : Fields) : Prop :=
  (p.usesR → f.rexR = 0) ∧ (p.usesB → f.rexB = 0 ∧ f.rexX = 0)

theorem ne_zero_div8 (n : Nat) : (n / 8 != 0) = decide (8 ≤ n) := by
  by_cases h : 8 ≤ n
  · have : n / 8 ≠ 0 := by omega
    simp [this, h]
  · have : n / 8 = 0 := by omega
    simp [this, h]

theorem Place.apply_step (val : Val) (wide : Bool) (p : Place) (f : Fields) (h : p.fresh f) :
    match p.apply val wide f, (⟨rexUsed f, f.noRex⟩ : RexInfo).add val p with
    | some f', some i => rexUsed f' = i.need ∧ f'.noRex = i.forbid
    | none, none => True
    | _, _ => False := by
  obtain ⟨hR, hB⟩ := h
  cases p with
  | reg n need no =>
    simp only [Place.usesR, forall_const] at hR
    simp [Place.apply, RexInfo.add, Place.info, rexUsed, hR, ne_zero_div8]
    cases f.rexW <;> cases decide (8 ≤ n) <;> cases need <;> simp
  | rmReg n need no =>
    obtain ⟨hb, hx⟩ := hB rfl
    simp [Place.apply, RexInfo.add, Place.info, rexUsed, hb, hx, ne_zero_div8]
    cases f.rexW <;> cases decide (8 ≤ n) <;> cases need <;> simp
  | rmMem m =>
    obtain ⟨hb, hx⟩ := hB rfl
    have hs := memFields_isSome val wide m
    simp only [Place.apply, RexInfo.add, Place.info]
    cases hr : memFields val wide m with
    | none =>
      rw [hr] at hs
      simp [Option.bind, ← hs]
    | some v =>
      obtain ⟨mod, rm, b, x, tail⟩ := v
      have hbx := memFields_rex val wide m mod rm b x tail hr
      rw [hr] at hs
      simp only [Option.isSome_some] at hs
      simp [Option.bind, ← hs, rexUsed, hb, hx, ← hbx]
      cases f.rexW <;> cases f.rexR != 0 <;> cases f.needRex <;> cases b != 0 <;> cases x != 0 <;> simp
  | rmMemN m n =>
    obtain ⟨hb, hx⟩ := hB rfl
    have hs := memFields_isSome val wide m
    rw [← memFieldsN_isSome val wide n m] at hs
    simp only [Place.apply, RexInfo.add, Place.info]
    cases hr : memFieldsN val wide n m with
    | none =>
      rw [hr] at hs
      simp [Option.bind, ← hs]
    | some v =>
      obtain ⟨mod, rm, b, x, tail⟩ := v
      obtain ⟨mod', t', hr', -⟩ := memFieldsN_some val wide n m mod rm b x tail hr
      have hbx := memFields_rex val wide m mod' rm b x t' hr'
      rw [hr] at hs
      simp only [Option.isSome_some] at hs
      simp [Option.bind, ← hs, rexUsed, hb, hx, ← hbx]
      cases f.rexW <;> cases f.rexR != 0 <;> cases f.needRex <;> cases b != 0 <;> cases x != 0 <;> simp
  | opReg n need no =>
    obtain ⟨hb, hx⟩ := hB rfl
    simp [Place.apply, RexInfo.add, Place.info, rexUsed, hb, hx, ne_zero_div8]
    cases f.rexW <;> cases decide (8 ≤ n) <;> cases need <;> simp
  | digit n => simp [Place.apply, RexInfo.add, Place.info, rexUsed]
  | imm bs => simp [Place.apply, RexInfo.add, Place.info, rexUsed]
  | rmBytes mod rm tail => simp [Place.apply, RexInfo.add, Place.info, rexUsed]

/-- Two places of one row set different REX bits. -/
def Place.disjoint (p q : Place) : Prop := ¬(p.usesR ∧ q.usesR) ∧ ¬(p.usesB ∧ q.usesB)

theorem Place.apply_keeps (val : Val) (wide : Bool) (p q : Place) (f f' : Fields)
    (h : p.apply val wide f = some f') (hq : q.fresh f)
    (hd : p.disjoint q) : q.fresh f' := by
  obtain ⟨hR, hB⟩ := hq
  obtain ⟨dR, dB⟩ := hd
  cases p with
  | reg n need no =>
    simp only [Place.apply, Option.some.injEq] at h; subst h
    refine ⟨fun hu => absurd ⟨rfl, hu⟩ dR, fun hu => hB hu⟩
  | rmReg n need no =>
    simp only [Place.apply, Option.some.injEq] at h; subst h
    exact ⟨fun hu => hR hu, fun hu => absurd ⟨rfl, hu⟩ dB⟩
  | rmMem m =>
    simp only [Place.apply, Option.bind_eq_bind] at h
    cases hr : memFields val wide m <;> simp [hr, Option.bind] at h
    subst h
    exact ⟨fun hu => hR hu, fun hu => absurd ⟨rfl, hu⟩ dB⟩
  | rmMemN m n =>
    simp only [Place.apply, Option.bind_eq_bind] at h
    cases hr : memFieldsN val wide n m <;> simp [hr, Option.bind] at h
    subst h
    exact ⟨fun hu => hR hu, fun hu => absurd ⟨rfl, hu⟩ dB⟩
  | opReg n need no =>
    simp only [Place.apply, Option.some.injEq] at h; subst h
    exact ⟨fun hu => hR hu, fun hu => absurd ⟨rfl, hu⟩ dB⟩
  | digit n =>
    simp only [Place.apply, Option.some.injEq] at h; subst h; exact ⟨hR, hB⟩
  | imm bs =>
    simp only [Place.apply, Option.some.injEq] at h; subst h; exact ⟨hR, hB⟩
  | rmBytes mod rm tail =>
    simp only [Place.apply, Option.some.injEq] at h; subst h; exact ⟨hR, hB⟩

/-- The REX decision for a list of places, starting from `a`; `none` if one cannot be encoded. -/
def rexInfo (val : Val) (a : RexInfo) (ps : List Place) : Option RexInfo := ps.foldlM (RexInfo.add val) a

theorem foldl_apply (val : Val) (wide : Bool) (ps : List Place) (f : Fields) (hf : ∀ q ∈ ps, q.fresh f)
    (hd : ps.Pairwise Place.disjoint) :
    match ps.foldlM (Place.apply val wide) f, rexInfo val ⟨rexUsed f, f.noRex⟩ ps with
    | some f', some i => rexUsed f' = i.need ∧ f'.noRex = i.forbid
    | none, none => True
    | _, _ => False := by
  induction ps generalizing f with
  | nil => simp [rexInfo]
  | cons p ps ih =>
    have hs := Place.apply_step val wide p f (hf p (by simp))
    simp only [List.foldlM_cons, rexInfo]
    cases ha : p.apply val wide f <;> cases hi : (⟨rexUsed f, f.noRex⟩ : RexInfo).add val p <;> rw [ha, hi] at hs <;>
      simp only at hs
    · simp [Option.bind]
    · rename_i f' i
      obtain ⟨h1, h2⟩ := hs
      have := ih f' (fun q hq => Place.apply_keeps val wide p q f f' ha (hf q (by simp [hq]))
        (List.rel_of_pairwise_cons hd hq)) hd.of_cons
      simp only [rexInfo] at this ⊢
      rw [show (i : RexInfo) = ⟨rexUsed f', f'.noRex⟩ by cases i; simp_all]
      exact this

/-- A row encodes exactly when its operands fit and the REX rule holds. -/
theorem Row.encode_isSome' (val : Val) (wide : Bool) (r : Row) (hf : ∀ q ∈ r.places, q.fresh r.base)
    (hd : r.places.Pairwise Place.disjoint) :
    (r.encode val wide).isSome = match rexInfo val ⟨rexUsed r.base, r.base.noRex⟩ r.places with
      | some i => !(i.need && i.forbid) | none => false := by
  have h := foldl_apply val wide r.places r.base hf hd
  rw [Row.encode_isSome]
  revert h
  cases r.places.foldlM (Place.apply val wide) r.base <;> cases rexInfo val ⟨rexUsed r.base, r.base.noRex⟩ r.places <;>
    simp only [imp_self, false_implies]
  rintro ⟨h1, h2⟩; rw [h1, h2]

theorem regNum_needsRex {w} (r : Reg w) : r.needsRex = (decide (8 ≤ (regNum r).1) || (regNum r).2.1) := by
  cases r with
  | low r w => cases w <;> cases r <;> decide
  | _ => decide

theorem regNum_isHigh {w} (r : Reg w) : r.isHigh = (regNum r).2.2 := by
  cases r with
  | low r w => cases w <;> rfl
  | _ => rfl

@[simp] theorem Place.info_ofReg {w} (val : Val) (r : Reg w) : (Place.ofReg r).info val = some ⟨r.needsRex, r.isHigh⟩ := by
  simp [Place.ofReg, Place.info, regNum_needsRex, regNum_isHigh]

@[simp] theorem Place.info_ofRm {w} (val : Val) (o : RegOrMem w) :
    (Place.ofRm o).info val = if o.inScope && o.ok val then some ⟨o.needsRex, o.isHigh⟩ else none := by
  cases o <;> simp [Place.ofRm, Place.info, regNum_needsRex, regNum_isHigh, RegOrMem.inScope, RegOrMem.ok,
    RegOrMem.needsRex, RegOrMem.isHigh]

@[simp] theorem Place.info_digit (val : Val) (n : Nat) : (Place.digit n).info val = some ⟨false, false⟩ := rfl
@[simp] theorem Place.info_imm (val : Val) (bs : List UInt8) : (Place.imm bs).info val = some ⟨false, false⟩ :=
  rfl

@[simp] theorem Place.usesR_ofReg {w} (r : Reg w) : (Place.ofReg r).usesR = true := rfl
@[simp] theorem Place.usesB_ofReg {w} (r : Reg w) : (Place.ofReg r).usesB = false := rfl
@[simp] theorem Place.usesR_ofRm {w} (o : RegOrMem w) : (Place.ofRm o).usesR = false := by cases o <;> rfl
@[simp] theorem Place.usesB_ofRm {w} (o : RegOrMem w) : (Place.ofRm o).usesB = true := by cases o <;> rfl

@[simp] theorem Place.usesR_digits (f : FormName) : ∀ p ∈ f.digits, p.usesR = false := by
  simp only [FormName.digits]; split <;> simp [Place.usesR]
@[simp] theorem Place.usesB_digits (f : FormName) : ∀ p ∈ f.digits, p.usesB = false := by
  simp only [FormName.digits]; split <;> simp [Place.usesB]

theorem rexInfo_digits (val : Val) (a : RexInfo) (f : FormName) (ps : List Place) :
    rexInfo val a (f.digits ++ ps) = rexInfo val a ps := by
  simp only [FormName.digits]; split <;> simp [rexInfo, RexInfo.add, Place.info]

/-- A form's row encodes exactly when its operands fit and the REX rule holds. -/
theorem formRow_encode_isSome (val : Val) (form : FormName) (osz rexW : Bool) (ps : List Place)
    (hd : ps.Pairwise Place.disjoint) :
    ((formRow form osz rexW ps).encode val false).isSome =
      match rexInfo val ⟨rexW, false⟩ ps with | some i => !(i.need && i.forbid) | none => false := by
  have hd' : (form.digits ++ ps).Pairwise Place.disjoint := by
    refine List.pairwise_append.mpr ⟨?_, hd, fun p hp q _ => ?_⟩
    · simp only [FormName.digits]; split <;> simp
    · simp [Place.disjoint, Place.usesR_digits form p hp, Place.usesB_digits form p hp]
  rw [Row.encode_isSome' _ _ _ (fun q _ => ⟨fun _ => rfl, fun _ => ⟨rfl, rfl⟩⟩) hd']
  simp only [formRow, rexInfo_digits]
  cases rexW <;> rfl

/-- A row built by `row` encodes exactly when its operands fit and the REX rule holds. -/
theorem row_encode_isSome (val : Val) (w : Width) (form : FormName) (ps : List Place)
    (hd : ps.Pairwise Place.disjoint) :
    ((row w form ps).encode val false).isSome =
      match rexInfo val ⟨w == .W64, false⟩ ps with | some i => !(i.need && i.forbid) | none => false :=
  formRow_encode_isSome val form _ _ ps hd

/-- The same for `row64` and `row0`, which never set `REX.W`. -/
theorem row64_encode_isSome (val : Val) (w : Width) (form : FormName) (ps : List Place)
    (hd : ps.Pairwise Place.disjoint) :
    ((row64 w form ps).encode val false).isSome =
      match rexInfo val ⟨false, false⟩ ps with | some i => !(i.need && i.forbid) | none => false :=
  formRow_encode_isSome val form _ _ ps hd

theorem row0_encode_isSome (val : Val) (form : FormName) (ps : List Place) (hd : ps.Pairwise Place.disjoint) :
    ((row0 form ps).encode val false).isSome =
      match rexInfo val ⟨false, false⟩ ps with | some i => !(i.need && i.forbid) | none => false :=
  formRow_encode_isSome val form _ _ ps hd

/-- A mandatory `F2` or `F3` does not change whether a row encodes. -/
theorem row0_withRep_encode_isSome (val : Val) (form : FormName) (ps : List Place) (rp : RepPrefix)
    (hd : ps.Pairwise Place.disjoint) :
    (((row0 form ps).withRep rp).encode val false).isSome =
      match rexInfo val ⟨false, false⟩ ps with | some i => !(i.need && i.forbid) | none => false := by
  have hd' : (form.digits ++ ps).Pairwise Place.disjoint := by
    refine List.pairwise_append.mpr ⟨?_, hd, fun p hp q _ => ?_⟩
    · simp only [FormName.digits]; split <;> simp
    · simp [Place.disjoint, Place.usesR_digits form p hp, Place.usesB_digits form p hp]
  rw [Row.encode_isSome' _ _ _ (fun q _ => ⟨fun _ => rfl, fun _ => ⟨rfl, rfl⟩⟩) hd']
  simp only [Row.withRep, row0, formRow, rexInfo_digits]
  rfl

/-- `encodings` is non-empty exactly when some row encodes, with the shortest displacement. -/
theorem encodings_isEmpty (i : Instr) (val : Val) :
    (encodings i val).isEmpty = !((rows i val).any fun r => (r.encode val false).isSome) := by
  simp only [encodings]
  induction rows i val with
  | nil => rfl
  | cons r rs ih =>
    have happ : ∀ (a b : List Enc), (a ++ b).isEmpty = (a.isEmpty && b.isEmpty) := by
      intro a b; cases a <;> simp
    rw [List.flatMap_cons, happ, ih, List.any_cons]
    have hw := Row.encode_isSome_wide val r
    simp only [Row.encodings]
    cases h0 : r.encode val false <;> cases h1 : r.encode val true <;> simp_all <;> split <;> simp

/-- The REX decision of a row whose operands are `[digit or nothing] ++ [reg?] ++ [rm] ++ [imm?]`,
in Kraken's terms. -/
theorem rexInfo_ofRm {w} (val : Val) (a : RexInfo) (o : RegOrMem w) :
    rexInfo val a [.ofRm o] = if o.inScope && o.ok val then some ⟨a.need || o.needsRex, a.forbid || o.isHigh⟩ else none := by
  simp only [rexInfo, List.foldlM, RexInfo.add, Place.info_ofRm]
  cases o.inScope && o.ok val <;> rfl

theorem rexInfo_cons_digit (val : Val) (a : RexInfo) (n : Nat) (ps : List Place) :
    rexInfo val a (.digit n :: ps) = rexInfo val ⟨a.need, a.forbid⟩ ps := by
  simp [rexInfo, List.foldlM, RexInfo.add, Place.info_digit]

theorem rexInfo_cons_reg {w} (val : Val) (a : RexInfo) (r : Reg w) (ps : List Place) :
    rexInfo val a (.ofReg r :: ps) = rexInfo val ⟨a.need || r.needsRex, a.forbid || r.isHigh⟩ ps := by
  simp [rexInfo, List.foldlM, RexInfo.add, Place.info_ofReg]

theorem rexInfo_imm (val : Val) (a : RexInfo) (bs : List UInt8) : rexInfo val a [.imm bs] = some a := by
  simp [rexInfo, List.foldlM, RexInfo.add, Place.info_imm]

theorem rexInfo_append (val : Val) (a : RexInfo) (ps qs : List Place) :
    rexInfo val a (ps ++ qs) = (rexInfo val a ps).bind fun b => rexInfo val b qs := by
  simp [rexInfo, List.foldlM_append]

theorem rexInfo_ofRm_imm {w} (val : Val) (a : RexInfo) (o : RegOrMem w) (bs : List UInt8) :
    rexInfo val a [.ofRm o, .imm bs] =
      if o.inScope && o.ok val then some ⟨a.need || o.needsRex, a.forbid || o.isHigh⟩ else none := by
  rw [show [Place.ofRm o, .imm bs] = [.ofRm o] ++ [.imm bs] from rfl, rexInfo_append, rexInfo_ofRm]
  cases o.inScope && o.ok val <;> simp [rexInfo_imm]

theorem rows_mul (w : Width) (src : RegOrMem w) (val : Val) :
    rows (.regular .W64 w (.mul src)) val = mulRows w src := rfl

theorem inScope_mul (w : Width) (src : RegOrMem w) : (Instr.regular .W64 w (.mul src)).inScope = src.inScope := rfl

theorem isEncodable_mul (w : Width) (src : RegOrMem w) (val : Val) :
    (Instr.regular .W64 w (.mul src)).isEncodable val = (src.ok val && rexOk w src.needsRex src.isHigh) := rfl

theorem mul_encodable (w : Width) (src : RegOrMem w) (val : Val) :
    (encodings (.regular .W64 w (.mul src)) val).isEmpty =
      !((Instr.regular .W64 w (.mul src)).inScope && (Instr.regular .W64 w (.mul src)).isEncodable val) := by
  rw [encodings_isEmpty, rows_mul, inScope_mul, isEncodable_mul]
  simp only [mulRows, List.any_cons, List.any_nil, Bool.or_false]
  rw [row_encode_isSome _ _ _ _ (by simp [Place.disjoint, Place.usesR, Place.usesB]),
    rexInfo_ofRm]
  simp only [rexOk]
  cases src.inScope <;> cases src.ok val <;> cases src.isHigh <;> cases src.needsRex <;> cases w <;> rfl

/-- `inc`, `dec`, `neg` and `not`: a `/digit` and `ModRM.r/m`, like `mul`. -/
theorem un_encodable (op : UnOp) (w : Width) (src : RegOrMem w) (val : Val)
    (mk : RegOrMem w → Operation w) (hrows : ∀ v, rows (.regular .W64 w (mk src)) v = unRows op w src)
    (hscope : (Instr.regular .W64 w (mk src)).inScope = src.inScope)
    (henc : (Instr.regular .W64 w (mk src)).isEncodable val = (src.ok val && rexOk w src.needsRex src.isHigh)) :
    (encodings (.regular .W64 w (mk src)) val).isEmpty =
      !((Instr.regular .W64 w (mk src)).inScope && (Instr.regular .W64 w (mk src)).isEncodable val) := by
  rw [encodings_isEmpty, hrows, hscope, henc]
  simp only [unRows, List.any_cons, List.any_nil, Bool.or_false]
  rw [row_encode_isSome _ _ _ _ (by simp [Place.disjoint, Place.usesR, Place.usesB]),
    rexInfo_ofRm]
  simp only [rexOk]
  cases src.inScope <;> cases src.ok val <;> cases src.isHigh <;> cases src.needsRex <;> cases w <;> rfl

theorem rexInfo_reg_rm {w w'} (val : Val) (a : RexInfo) (r : Reg w) (o : RegOrMem w') :
    rexInfo val a [.ofReg r, .ofRm o] = if o.inScope && o.ok val then
      some ⟨a.need || r.needsRex || o.needsRex, a.forbid || r.isHigh || o.isHigh⟩ else none := by
  rw [rexInfo_cons_reg, rexInfo_ofRm]

theorem rexInfo_reg_mem {w} (val : Val) (a : RexInfo) (r : Reg w) (m : AddrExpr) :
    rexInfo val a [.ofReg r, .rmMem m] = if m.inScope && m.ok val then
      some ⟨a.need || r.needsRex || m.needsRex, a.forbid || r.isHigh⟩ else none := by
  rw [rexInfo_cons_reg, show Place.rmMem m = Place.ofRm (w := .W64) (.mem m) from rfl, rexInfo_ofRm]
  simp [RegOrMem.inScope, RegOrMem.ok, RegOrMem.needsRex, RegOrMem.isHigh]

theorem immFields_isSome (w : Width) (v : Int64) : (immFields w v).isSome = immOk w v := by
  simp only [immFields, immOk]
  by_cases h : w == .W64 <;> simp only [h, ite_true, ite_false, Bool.false_eq_true]
  · by_cases hc : fitsSigned 32 v.toInt = true <;> simp [guard, Option.bind, failure, hc]
  · by_cases hc : -(2 ^ (w.bits - 1) : Int) ≤ v.toInt ∧ v.toInt < 2 ^ w.bits <;>
      simp [guard, Option.bind, failure, hc] <;> simp_all

/-- The two-operand ALU operations, which `aluRows` encodes. -/
def AluInstr (w : Width) (mk : Dst w → Operand w → Operation w) (op : AluOp) : Prop :=
  ∀ dst src val, rows (.regular .W64 w (mk dst src)) val = aluRows op val w dst src ∧
    (Instr.regular .W64 w (mk dst src)).inScope =
      (dst.inScope && (match src with | .regOrMem s => s.inScope | .imm _ => true)) ∧
    (∀ s, (Instr.regular .W64 w (mk dst (.regOrMem s))).isEncodable val =
      (!(isMem dst && isMem s) && dst.ok val && s.ok val &&
        rexOk w (dst.needsRex || s.needsRex) (dst.isHigh || s.isHigh))) ∧
    (∀ c, (Instr.regular .W64 w (mk dst (.imm c))).isEncodable val =
      (immOk w (val c) && dst.ok val && rexOk w dst.needsRex dst.isHigh))

theorem AluInstr.add (w : Width) : AluInstr w .add .add := fun _ _ _ => ⟨rfl, rfl, fun _ => rfl, fun _ => rfl⟩
theorem AluInstr.sub (w : Width) : AluInstr w .sub .sub := fun _ _ _ => ⟨rfl, rfl, fun _ => rfl, fun _ => rfl⟩
theorem AluInstr.adc (w : Width) : AluInstr w .adc .adc := fun _ _ _ => ⟨rfl, rfl, fun _ => rfl, fun _ => rfl⟩
theorem AluInstr.sbb (w : Width) : AluInstr w .sbb .sbb := fun _ _ _ => ⟨rfl, rfl, fun _ => rfl, fun _ => rfl⟩
theorem AluInstr.and (w : Width) : AluInstr w .and .and := fun _ _ _ => ⟨rfl, rfl, fun _ => rfl, fun _ => rfl⟩
theorem AluInstr.or (w : Width) : AluInstr w .or .or := fun _ _ _ => ⟨rfl, rfl, fun _ => rfl, fun _ => rfl⟩
theorem AluInstr.xor (w : Width) : AluInstr w .xor .xor := fun _ _ _ => ⟨rfl, rfl, fun _ => rfl, fun _ => rfl⟩
theorem AluInstr.cmp (w : Width) : AluInstr w .cmp .cmp := fun _ _ _ => ⟨rfl, rfl, fun _ => rfl, fun _ => rfl⟩

/-- `mk` at a 32-bit address size: the rows at 64 bits with a `67` (`rows32`), in scope where its
memory operand is (`memOf?`, `memInScope32`), and encodable where it is at 64 bits. -/
def AluInstr32 (w : Width) (mk : Dst w → Operand w → Operation w) : Prop :=
  ∀ dst src val, rows (.regular .W32 w (mk dst src)) val = rows32 (memOf? dst src) (rows (.regular .W64 w (mk dst src)) val) ∧
    (Instr.regular .W32 w (mk dst src)).inScope = memInScope32 (memOf? dst src) ∧
    (Instr.regular .W32 w (mk dst src)).isEncodable val = (Instr.regular .W64 w (mk dst src)).isEncodable val

theorem AluInstr32.add (w : Width) : AluInstr32 w .add := fun _ src _ => ⟨rfl, rfl, by cases src <;> rfl⟩
theorem AluInstr32.sub (w : Width) : AluInstr32 w .sub := fun _ src _ => ⟨rfl, rfl, by cases src <;> rfl⟩
theorem AluInstr32.adc (w : Width) : AluInstr32 w .adc := fun _ src _ => ⟨rfl, rfl, by cases src <;> rfl⟩
theorem AluInstr32.sbb (w : Width) : AluInstr32 w .sbb := fun _ src _ => ⟨rfl, rfl, by cases src <;> rfl⟩
theorem AluInstr32.and (w : Width) : AluInstr32 w .and := fun _ src _ => ⟨rfl, rfl, by cases src <;> rfl⟩
theorem AluInstr32.or (w : Width) : AluInstr32 w .or := fun _ src _ => ⟨rfl, rfl, by cases src <;> rfl⟩
theorem AluInstr32.xor (w : Width) : AluInstr32 w .xor := fun _ src _ => ⟨rfl, rfl, by cases src <;> rfl⟩
theorem AluInstr32.cmp (w : Width) : AluInstr32 w .cmp := fun _ src _ => ⟨rfl, rfl, by cases src <;> rfl⟩
theorem AluInstr32.test (w : Width) : AluInstr32 w .test := fun _ src _ => ⟨rfl, rfl, by cases src <;> rfl⟩

theorem alu_imm_encodable (w : Width) (mk : Dst w → Operand w → Operation w) (op : AluOp) (hop : AluInstr w mk op)
    (dst : Dst w) (c : ConstExpr) (val : Val) :
    (encodings (.regular .W64 w (mk dst (.imm c))) val).isEmpty =
      !((Instr.regular .W64 w (mk dst (.imm c))).inScope &&
        (Instr.regular .W64 w (mk dst (.imm c))).isEncodable val) := by
  obtain ⟨hrows, hscope, -, henc⟩ := hop dst (.imm c) val
  rw [hscope, henc]
  rw [encodings_isEmpty]
  have hdi : ∀ {w} (o : RegOrMem w) (bs : List UInt8), [Place.ofRm o, .imm bs].Pairwise Place.disjoint := by
    intros; simp [Place.disjoint, Place.usesR, Place.usesB]
  have hri : ∀ a o bs, rexInfo val a [Place.ofRm (w := w) o, .imm bs] =
      if o.inScope && o.ok val then some ⟨a.need || o.needsRex, a.forbid || o.isHigh⟩ else none := by
    intros; rw [rexInfo_ofRm_imm]
  simp only [hrows, aluRows]
  generalize hc : val c = v
  try simp only [Option.bind_some]
  have hi := immFields_isSome w v
  cases hf : immFields w v with
  | none =>
    rw [hf] at hi
    simp [← hi]
  | some sf =>
    obtain ⟨short, full⟩ := sf
    rw [hf] at hi
    simp only [Option.isSome_some] at hi
    -- Every row puts `dst` in r/m (or uses the accumulator form, which has the same REX decision
    -- as `rax`), so any row encodes exactly when the generic one does.
    have hgen : ∀ form bs,
        ((row w form [.ofRm dst, .imm bs]).encode val false).isSome =
          (dst.inScope && dst.ok val && rexOk w dst.needsRex dst.isHigh) := by
      intro form bs
      rw [row_encode_isSome _ _ _ _ (hdi _ _), hri]
      simp only [rexOk]
      cases dst.inScope <;> cases dst.ok val <;> cases dst.needsRex <;> cases dst.isHigh <;> cases w <;> rfl
    have hacc : ∀ form bs,
        ((row w form [.imm bs]).encode val false).isSome = true := by
      intro form bs
      rw [row_encode_isSome _ _ _ _ (by simp), rexInfo_imm]; cases w <;> rfl
    simp only [← hi, Bool.true_and]
    have hrax : ∀ (w : Width), ((RegOrMem.reg (Reg.low .rax w)).inScope && (RegOrMem.reg (Reg.low .rax w)).ok val &&
        rexOk w (RegOrMem.reg (Reg.low .rax w)).needsRex (RegOrMem.reg (Reg.low .rax w)).isHigh) = true := by
      intro w; cases w <;> rfl
    by_cases hb : w == .W8 <;>
      simp only [hb, ite_true, ite_false, Bool.false_eq_true, List.any_append, List.any_cons, List.any_nil,
        Bool.or_false] <;>
      (try cases short) <;>
      simp only [Option.toList, List.map_nil, List.map_cons, List.any_nil, List.any_cons, Bool.false_or,
        Bool.or_false, hgen, Bool.or_self] <;>
      split <;> simp only [List.any_cons, List.any_nil, Bool.or_false, hacc, hrax,
        Bool.or_true, Bool.and_true] <;>
      simp [Bool.and_assoc] <;>
      (have := hrax w; simp only [Bool.and_eq_true] at this; exact ⟨this.1.1, this.1.2, this.2⟩)

theorem alu_encodable (w : Width) (mk : Dst w → Operand w → Operation w) (op : AluOp) (hop : AluInstr w mk op)
    (dst : Dst w) (src : Operand w) (val : Val) :
    (encodings (.regular .W64 w (mk dst src)) val).isEmpty =
      !((Instr.regular .W64 w (mk dst src)).inScope && (Instr.regular .W64 w (mk dst src)).isEncodable val) := by
  have hd2 : ∀ {w w'} (r : Reg w) (o : RegOrMem w'), [Place.ofReg r, .ofRm o].Pairwise Place.disjoint := by
    intros; simp [Place.disjoint]
  have hdm : ∀ {w} (r : Reg w) (m : AddrExpr), [Place.ofReg r, .rmMem m].Pairwise Place.disjoint := by
    intros; simp [Place.disjoint, Place.usesR, Place.usesB, Place.ofReg]
  rcases src with s | c
  case imm => exact alu_imm_encodable w mk op hop _ c val
  obtain ⟨hrows, hscope, henc, -⟩ := hop dst (.regOrMem s) val
  rw [encodings_isEmpty, hrows, hscope, henc s]
  rcases dst with d | md <;> rcases s with s | ms
  · simp only [aluRows, List.any_cons, List.any_nil, Bool.or_false]
    rw [row_encode_isSome _ _ _ _ (hd2 _ _), row_encode_isSome _ _ _ _ (hd2 _ _), rexInfo_reg_rm, rexInfo_reg_rm]
    simp only [rexOk, RegOrMem.inScope, RegOrMem.ok, RegOrMem.needsRex,
      RegOrMem.isHigh, isMem]
    cases d.needsRex <;> cases s.needsRex <;> cases d.isHigh <;> cases s.isHigh <;> cases w <;> rfl
  · -- reg ← mem
    simp only [aluRows, List.any_cons, List.any_nil, Bool.or_false]
    rw [row_encode_isSome _ _ _ _ (hdm _ _), rexInfo_reg_mem]
    simp only [rexOk, RegOrMem.inScope, RegOrMem.ok, RegOrMem.needsRex,
      RegOrMem.isHigh, isMem]
    cases ms.inScope <;> cases ms.ok val <;> cases ms.needsRex <;> cases d.needsRex <;> cases d.isHigh <;>
      cases w <;> rfl
  · -- mem ← reg
    simp only [aluRows, List.any_cons, List.any_nil, Bool.or_false]
    rw [row_encode_isSome _ _ _ _ (hdm _ _), rexInfo_reg_mem]
    simp only [rexOk, RegOrMem.inScope, RegOrMem.ok, RegOrMem.needsRex,
      RegOrMem.isHigh, isMem]
    cases md.inScope <;> cases md.ok val <;> cases md.needsRex <;> cases s.needsRex <;> cases s.isHigh <;>
      cases w <;> rfl
  · -- mem ← mem
    simp [aluRows, isMem]

@[simp] theorem Place.usesR_imm (bs : List UInt8) : (Place.imm bs).usesR = false := rfl
@[simp] theorem Place.usesB_imm (bs : List UInt8) : (Place.imm bs).usesB = false := rfl

/-! Per-constructor equations for `rows`, `Instr.inScope` and `Instr.isEncodable`, by `rfl`. Rewrite
with these (or the simp set `instr_eqns`) instead of unfolding the large matches with `simp`, which
costs seconds per use and grows with every arm. -/

theorem rows_shld (w : Width) (dst : Dst w) (src : Reg w) (count : ShiftCountExpr) (val : Val) :
    rows (.regular .W64 w (.shld dst src count)) val = shldRows val w dst src count := rfl
theorem inScope_shld (w : Width) (dst : Dst w) (src : Reg w) (count : ShiftCountExpr) :
    (Instr.regular .W64 w (.shld dst src count)).inScope = dst.inScope := rfl
theorem isEncodable_shld (w : Width) (dst : Dst w) (src : Reg w) (count : ShiftCountExpr) (val : Val) :
    (Instr.regular .W64 w (.shld dst src count)).isEncodable val =
      (w != .W8 && dst.ok val && rexOk w (dst.needsRex || src.needsRex) (dst.isHigh || src.isHigh) &&
        (match count with
          | .cl => true
          | .imm8 c => (-128 ≤ (val c).toInt ∧ (val c).toInt < 256))) := rfl

theorem rows_shrd (w : Width) (dst : Dst w) (src : Reg w) (count : ShiftCountExpr) (val : Val) :
    rows (.regular .W64 w (.shrd dst src count)) val = shrdRows val w dst src count := rfl
theorem inScope_shrd (w : Width) (dst : Dst w) (src : Reg w) (count : ShiftCountExpr) :
    (Instr.regular .W64 w (.shrd dst src count)).inScope = dst.inScope := rfl
theorem isEncodable_shrd (w : Width) (dst : Dst w) (src : Reg w) (count : ShiftCountExpr) (val : Val) :
    (Instr.regular .W64 w (.shrd dst src count)).isEncodable val =
      (w != .W8 && dst.ok val && rexOk w (dst.needsRex || src.needsRex) (dst.isHigh || src.isHigh) &&
        (match count with
          | .cl => true
          | .imm8 c => (-128 ≤ (val c).toInt ∧ (val c).toInt < 256))) := rfl

theorem rows_jcc (w : Width) (cc : CondCode) (l : Label) (val : Val) :
    rows (.regular .W64 w (.jcc cc l)) val = jccRows cc (val (relTo l)) := rfl
theorem inScope_jcc (w : Width) (cc : CondCode) (l : Label) : (Instr.regular .W64 w (.jcc cc l)).inScope = true := rfl
theorem isEncodable_jcc (w : Width) (cc : CondCode) (l : Label) (val : Val) :
    (Instr.regular .W64 w (.jcc cc l)).isEncodable val =
      fitsSigned 32 (val (relTo l)).toInt := rfl

theorem rows_jrcxz (w : Width) (l : Label) (val : Val) :
    rows (.regular .W64 w (.jrcxz l)) val = jrcxzRows .JRCXZ_RELBRb (val (relTo l)) := rfl
theorem inScope_jrcxz (w : Width) (l : Label) : (Instr.regular .W64 w (.jrcxz l)).inScope = true := rfl
theorem isEncodable_jrcxz (w : Width) (l : Label) (val : Val) :
    (Instr.regular .W64 w (.jrcxz l)).isEncodable val = fitsSigned 8 (val (relTo l)).toInt := rfl
theorem rows_jrcxz32 (w : Width) (l : Label) (val : Val) :
    rows (.regular .W32 w (.jrcxz l)) val =
      (jrcxzRows .JECXZ_RELBRb_1 (val (relTo l))).map (·.withAsz true) := rfl
theorem inScope_jrcxz32 (w : Width) (l : Label) : (Instr.regular .W32 w (.jrcxz l)).inScope = true := rfl
theorem isEncodable_jrcxz32 (w : Width) (l : Label) (val : Val) :
    (Instr.regular .W32 w (.jrcxz l)).isEncodable val = fitsSigned 8 (val (relTo l)).toInt := rfl

theorem rows_loop (w : Width) (c : Option ZfCond) (l : Label) (val : Val) :
    rows (.regular .W64 w (.loop c l)) val = jrcxzRows (loopForm c) (val (relTo l)) := rfl
theorem inScope_loop (w : Width) (c : Option ZfCond) (l : Label) :
    (Instr.regular .W64 w (.loop c l)).inScope = true := rfl
theorem isEncodable_loop (w : Width) (c : Option ZfCond) (l : Label) (val : Val) :
    (Instr.regular .W64 w (.loop c l)).isEncodable val = fitsSigned 8 (val (relTo l)).toInt := rfl
theorem rows_loop32 (w : Width) (c : Option ZfCond) (l : Label) (val : Val) :
    rows (.regular .W32 w (.loop c l)) val =
      (jrcxzRows (loopForm c) (val (relTo l))).map (·.withAsz true) := rfl
theorem inScope_loop32 (w : Width) (c : Option ZfCond) (l : Label) :
    (Instr.regular .W32 w (.loop c l)).inScope = true := rfl
theorem isEncodable_loop32 (w : Width) (c : Option ZfCond) (l : Label) (val : Val) :
    (Instr.regular .W32 w (.loop c l)).isEncodable val = fitsSigned 8 (val (relTo l)).toInt := rfl

theorem rows_test (w : Width) (a : RegOrMem w) (b : Operand w) (val : Val) :
    rows (.regular .W64 w (.test a b)) val = testRows val w a b := rfl
theorem inScope_test (w : Width) (a : RegOrMem w) (b : Operand w) :
    (Instr.regular .W64 w (.test a b)).inScope =
      (a.inScope && (match b with | .regOrMem s => s.inScope | .imm _ => true)) := rfl
theorem isEncodable_test_rm (w : Width) (a b : RegOrMem w) (val : Val) :
    (Instr.regular .W64 w (.test a (.regOrMem b))).isEncodable val =
      (!(isMem a && isMem b) && a.ok val && b.ok val && rexOk w (a.needsRex || b.needsRex) (a.isHigh || b.isHigh)) :=
  rfl
theorem isEncodable_test_imm (w : Width) (a : RegOrMem w) (c : ConstExpr) (val : Val) :
    (Instr.regular .W64 w (.test a (.imm c))).isEncodable val = (immOk w (val c) && a.ok val && rexOk w a.needsRex a.isHigh) :=
  rfl

theorem rows_div (w : Width) (src : RegOrMem w) (val : Val) :
    rows (.regular .W64 w (.div src)) val = divRows w src := rfl
theorem inScope_div (w : Width) (src : RegOrMem w) : (Instr.regular .W64 w (.div src)).inScope = src.inScope := rfl
theorem isEncodable_div (w : Width) (src : RegOrMem w) (val : Val) :
    (Instr.regular .W64 w (.div src)).isEncodable val = (src.ok val && rexOk w src.needsRex src.isHigh) := rfl
theorem rows_idiv (w : Width) (src : RegOrMem w) (val : Val) :
    rows (.regular .W64 w (.idiv src)) val = idivRows w src := rfl
theorem inScope_idiv (w : Width) (src : RegOrMem w) : (Instr.regular .W64 w (.idiv src)).inScope = src.inScope := rfl
theorem isEncodable_idiv (w : Width) (src : RegOrMem w) (val : Val) :
    (Instr.regular .W64 w (.idiv src)).isEncodable val = (src.ok val && rexOk w src.needsRex src.isHigh) := rfl

theorem rows_imul1 (w : Width) (src : RegOrMem w) (val : Val) :
    rows (.regular .W64 w (.imul1 src)) val = imul1Rows w src := rfl
theorem inScope_imul1 (w : Width) (src : RegOrMem w) : (Instr.regular .W64 w (.imul1 src)).inScope = src.inScope := rfl
theorem isEncodable_imul1 (w : Width) (src : RegOrMem w) (val : Val) :
    (Instr.regular .W64 w (.imul1 src)).isEncodable val = (src.ok val && rexOk w src.needsRex src.isHigh) := rfl

/-- `Instr.isEncodable` of two- and three-operand `imul`. -/
def imulOk (val : Val) (w : Width) : Option (Dst w) → RegOrMem w → Operand w → Bool
  | none, .reg _, .regOrMem src => w != .W8 && src.ok val
  | none, .reg _, .imm c => w != .W8 && immOk w (val c)
  | some (.reg _), src, .imm c => w != .W8 && immOk w (val c) && src.ok val
  | _, _, _ => false

theorem rows_imul (w : Width) (dst : Option (Dst w)) (src1 : RegOrMem w) (src2 : Operand w) (val : Val) :
    rows (.regular .W64 w (.imul dst src1 src2)) val = imulRows val w dst src1 src2 := rfl
theorem inScope_imul (w : Width) (dst : Option (Dst w)) (src1 : RegOrMem w) (src2 : Operand w) :
    (Instr.regular .W64 w (.imul dst src1 src2)).inScope =
      (src1.inScope && (match src2 with | .regOrMem s => s.inScope | .imm _ => true)) := rfl
theorem isEncodable_imul (w : Width) (dst : Option (Dst w)) (src1 : RegOrMem w) (src2 : Operand w) (val : Val) :
    (Instr.regular .W64 w (.imul dst src1 src2)).isEncodable val = imulOk val w dst src1 src2 := by
  rcases dst with _ | (_ | _) <;> rcases src1 with _ | _ <;> rcases src2 with (_ | _) | _ <;> rfl
theorem inScope_imul32 (w : Width) (dst : Option (Dst w)) (src1 : RegOrMem w) (src2 : Operand w) :
    (Instr.regular .W32 w (.imul dst src1 src2)).inScope = memInScope32 (memOf? src1 src2) := rfl
theorem isEncodable_imul32 (w : Width) (dst : Option (Dst w)) (src1 : RegOrMem w) (src2 : Operand w) (val : Val) :
    (Instr.regular .W32 w (.imul dst src1 src2)).isEncodable val = imulOk val w dst src1 src2 := by
  rcases dst with _ | (_ | _) <;> rcases src1 with _ | _ <;> rcases src2 with (_ | _) | _ <;> rfl

theorem rows_lea (w : Width) (d : Reg w) (m : AddrExpr) (val : Val) :
    rows (.regular .W64 w (.lea d m)) val = leaRows w d m := rfl
theorem inScope_lea (w : Width) (d : Reg w) (m : AddrExpr) : (Instr.regular .W64 w (.lea d m)).inScope = m.inScope := rfl
theorem isEncodable_lea (w : Width) (d : Reg w) (m : AddrExpr) (val : Val) :
    (Instr.regular .W64 w (.lea d m)).isEncodable val = (w != .W8 && m.ok val && rexOk w (d.needsRex || m.needsRex) d.isHigh) :=
  rfl

theorem rows_cmov (w : Width) (cc : CondCode) (d : Reg w) (src : RegOrMem w) (val : Val) :
    rows (.regular .W64 w (.cmovcc cc d src)) val = cmovRows cc w d src := rfl
theorem inScope_cmov (w : Width) (cc : CondCode) (d : Reg w) (src : RegOrMem w) :
    (Instr.regular .W64 w (.cmovcc cc d src)).inScope = src.inScope := rfl
theorem isEncodable_cmov (w : Width) (cc : CondCode) (d : Reg w) (src : RegOrMem w) (val : Val) :
    (Instr.regular .W64 w (.cmovcc cc d src)).isEncodable val =
      (w != .W8 && src.ok val && rexOk w (d.needsRex || src.needsRex) (d.isHigh || src.isHigh)) := rfl

theorem rows_set (w : Width) (cc : CondCode) (d : Dst w) (val : Val) :
    rows (.regular .W64 w (.setcc cc d)) val = setRows cc w d := rfl
theorem inScope_set (w : Width) (cc : CondCode) (d : Dst w) : (Instr.regular .W64 w (.setcc cc d)).inScope = d.inScope :=
  rfl
theorem isEncodable_set (w : Width) (cc : CondCode) (d : Dst w) (val : Val) :
    (Instr.regular .W64 w (.setcc cc d)).isEncodable val = (w == .W8 && d.ok val && rexOk w d.needsRex d.isHigh) := rfl

theorem rows_mov (w : Width) (dst : Dst w) (src : Operand w) (val : Val) :
    rows (.regular .W64 w (.mov dst src)) val = movRows val w dst src := rfl
theorem inScope_mov (w : Width) (dst : Dst w) (src : Operand w) :
    (Instr.regular .W64 w (.mov dst src)).inScope =
      (dst.inScope && (match src with | .regOrMem s => s.inScope | .imm _ => true)) := rfl
theorem isEncodable_mov_rm (w : Width) (dst : Dst w) (src : RegOrMem w) (val : Val) :
    (Instr.regular .W64 w (.mov dst (.regOrMem src))).isEncodable val =
      (!(isMem dst && isMem src) && (dst.ok val && src.ok val &&
        rexOk w (dst.needsRex || src.needsRex) (dst.isHigh || src.isHigh) || moffsOk val dst src)) := rfl

/-- A `moffs` row always encodes: it names no register that needs or forbids a REX prefix. -/
theorem moffsRows_any {w : Width} (val : Val) (r : Reg w) (m : AddrExpr) (load : Bool) :
    (moffsRows val r m load).any (fun r => (r.encode val false).isSome) = (moffsAddr val r m).isSome := by
  simp only [moffsRows]
  cases moffsAddr val r m with
  | none => rfl
  | some a =>
    simp only [List.any_cons, List.any_nil, Bool.or_false, Option.isSome_some]
    rw [row_encode_isSome _ _ _ _ (by simp), rexInfo_imm]
    cases w <;> rfl

/-- A `moffs` operand is an absolute address, which is in scope. -/
theorem moffsAddr_inScope {w : Width} (val : Val) (r : Reg w) (m : AddrExpr) (h : (moffsAddr val r m).isSome = true) :
    m.inScope = true := by
  obtain ⟨base, idx, disp⟩ := m
  simp only [moffsAddr] at h
  split at h
  · simp_all [AddrExpr.inScope]
  · simp at h
theorem isEncodable_mov_imm (w : Width) (dst : Dst w) (c : ConstExpr) (val : Val) :
    (Instr.regular .W64 w (.mov dst (.imm c))).isEncodable val =
      ((w == .W64 && !isMem dst || immOk w (val c)) && dst.ok val &&
        rexOk w dst.needsRex dst.isHigh) := rfl

theorem rows_push (w : Width) (src : Operand w) (val : Val) :
    rows (.regular .W64 w (.push src)) val = pushRows val w src := rfl
theorem inScope_push (w : Width) (src : Operand w) :
    (Instr.regular .W64 w (.push src)).inScope = (match src with | .regOrMem s => s.inScope | .imm _ => true) := rfl
theorem isEncodable_push_rm (w : Width) (src : RegOrMem w) (val : Val) :
    (Instr.regular .W64 w (.push (.regOrMem src))).isEncodable val = ((w == .W64 || w == .W16) && src.ok val) := rfl
theorem isEncodable_push_imm (w : Width) (c : ConstExpr) (val : Val) :
    (Instr.regular .W64 w (.push (.imm c))).isEncodable val = ((w == .W64 || w == .W16) && immOk w (val c)) := rfl

theorem rows_pop (w : Width) (dst : Dst w) (val : Val) : rows (.regular .W64 w (.pop dst)) val = popRows w dst := rfl
theorem inScope_pop (w : Width) (dst : Dst w) : (Instr.regular .W64 w (.pop dst)).inScope = dst.inScope := rfl
theorem isEncodable_pop (w : Width) (dst : Dst w) (val : Val) :
    (Instr.regular .W64 w (.pop dst)).isEncodable val = ((w == .W64 || w == .W16) && dst.ok val) := rfl

theorem shld_encodable (w : Width) (dst : Dst w) (src : Reg w) (count : ShiftCountExpr) (val : Val) :
    (encodings (.regular .W64 w (.shld dst src count)) val).isEmpty =
      !((Instr.regular .W64 w (.shld dst src count)).inScope &&
        (Instr.regular .W64 w (.shld dst src count)).isEncodable val) := by
  rw [encodings_isEmpty]
  have hd2 : [Place.ofReg src, .ofRm dst].Pairwise Place.disjoint := by simp [Place.disjoint]
  have hd3 : ∀ bs, [Place.ofReg src, .ofRm dst, .imm bs].Pairwise Place.disjoint := by
    intro bs; simp [Place.disjoint]
  have hfin : ∀ (inS ok : Bool), (match (if inS && ok then
        some (⟨(w == .W64) || src.needsRex || dst.needsRex, false || src.isHigh || dst.isHigh⟩ : RexInfo)
        else none) with | some i => !(i.need && i.forbid) | none => false) =
      (inS && ok && rexOk w (dst.needsRex || src.needsRex) (dst.isHigh || src.isHigh)) := by
    intro inS ok
    cases inS <;> cases ok <;> simp only [Bool.and_false, Bool.false_and, Bool.and_self, ite_true,
      Bool.false_eq_true, ite_false, rexOk] <;>
      cases dst.needsRex <;> cases src.needsRex <;> cases dst.isHigh <;> cases src.isHigh <;> cases w <;> rfl
  rw [rows_shld, inScope_shld, isEncodable_shld]
  simp only [shldRows]
  by_cases hb : w = .W8
  · subst hb; simp [show (Width.W8 == Width.W8) = true from rfl, bne]
  · have hb' : (w == .W8) = false := by cases w <;> first | rfl | exact absurd rfl hb
    simp only [hb', ite_false, Bool.false_eq_true, bne, Bool.not_false, Bool.true_and]
    rcases count with _ | c
    · simp only [List.any_cons, List.any_nil, Bool.or_false]
      rw [row_encode_isSome _ _ _ _ hd2, rexInfo_reg_rm, hfin]
      cases dst.inScope <;> simp
    · generalize hc : val c = v
      simp only [hc]
      by_cases hv : -128 ≤ v.toInt ∧ v.toInt < 256
      · simp only [hv, and_self, ite_true, decide_true, List.any_cons, List.any_nil, Bool.or_false]
        rw [row_encode_isSome _ _ _ _ (hd3 _), rexInfo_cons_reg, rexInfo_ofRm_imm]
        simp only [Bool.or_assoc] at hfin ⊢
        rw [hfin]
        cases dst.inScope <;> simp
      · simp only [hv, ite_false, decide_false, List.any_nil, Bool.and_false, Bool.not_false]

theorem shrd_encodable (w : Width) (dst : Dst w) (src : Reg w) (count : ShiftCountExpr) (val : Val) :
    (encodings (.regular .W64 w (.shrd dst src count)) val).isEmpty =
      !((Instr.regular .W64 w (.shrd dst src count)).inScope &&
        (Instr.regular .W64 w (.shrd dst src count)).isEncodable val) := by
  rw [encodings_isEmpty]
  have hd2 : [Place.ofReg src, .ofRm dst].Pairwise Place.disjoint := by simp [Place.disjoint]
  have hd3 : ∀ bs, [Place.ofReg src, .ofRm dst, .imm bs].Pairwise Place.disjoint := by
    intro bs; simp [Place.disjoint]
  have hfin : ∀ (inS ok : Bool), (match (if inS && ok then
        some (⟨(w == .W64) || src.needsRex || dst.needsRex, false || src.isHigh || dst.isHigh⟩ : RexInfo)
        else none) with | some i => !(i.need && i.forbid) | none => false) =
      (inS && ok && rexOk w (dst.needsRex || src.needsRex) (dst.isHigh || src.isHigh)) := by
    intro inS ok
    cases inS <;> cases ok <;> simp only [Bool.and_false, Bool.false_and, Bool.and_self, ite_true,
      Bool.false_eq_true, ite_false, rexOk] <;>
      cases dst.needsRex <;> cases src.needsRex <;> cases dst.isHigh <;> cases src.isHigh <;> cases w <;> rfl
  rw [rows_shrd, inScope_shrd, isEncodable_shrd]
  simp only [shrdRows]
  by_cases hb : w = .W8
  · subst hb; simp [show (Width.W8 == Width.W8) = true from rfl, bne]
  · have hb' : (w == .W8) = false := by cases w <;> first | rfl | exact absurd rfl hb
    simp only [hb', ite_false, Bool.false_eq_true, bne, Bool.not_false, Bool.true_and]
    rcases count with _ | c
    · simp only [List.any_cons, List.any_nil, Bool.or_false]
      rw [row_encode_isSome _ _ _ _ hd2, rexInfo_reg_rm, hfin]
      cases dst.inScope <;> simp
    · generalize hc : val c = v
      simp only [hc]
      by_cases hv : -128 ≤ v.toInt ∧ v.toInt < 256
      · simp only [hv, and_self, ite_true, decide_true, List.any_cons, List.any_nil, Bool.or_false]
        rw [row_encode_isSome _ _ _ _ (hd3 _), rexInfo_cons_reg, rexInfo_ofRm_imm]
        simp only [Bool.or_assoc] at hfin ⊢
        rw [hfin]
        cases dst.inScope <;> simp
      · simp only [hv, ite_false, decide_false, List.any_nil, Bool.and_false, Bool.not_false]

/-- A shift count an assembler accepts: `cl`, or an 8-bit immediate read as signed or unsigned. -/
def shiftCountOk (val : Val) : ShiftCountExpr → Bool
  | .cl => true
  | .imm8 c => (-128 ≤ (val c).toInt ∧ (val c).toInt < 256)

theorem shift_encodable (op : ShiftOp) (w : Width) (dst : Dst w) (count : ShiftCountExpr) (val : Val)
    (mk : Dst w → ShiftCountExpr → Operation w)
    (hrows : ∀ v, rows (.regular .W64 w (mk dst count)) v = shiftRows op v w dst count)
    (hscope : (Instr.regular .W64 w (mk dst count)).inScope = dst.inScope)
    (henc : (Instr.regular .W64 w (mk dst count)).isEncodable val =
      (dst.ok val && rexOk w dst.needsRex dst.isHigh && shiftCountOk val count)) :
    (encodings (.regular .W64 w (mk dst count)) val).isEmpty =
      !((Instr.regular .W64 w (mk dst count)).inScope && (Instr.regular .W64 w (mk dst count)).isEncodable val) := by
  rw [encodings_isEmpty, hrows, hscope, henc]
  have h1 : ∀ f : FormName, ((row w f [.ofRm dst]).encode val false).isSome =
      (dst.inScope && dst.ok val && rexOk w dst.needsRex dst.isHigh) := by
    intro f
    rw [row_encode_isSome _ _ _ _ (by simp [Place.disjoint, Place.usesR, Place.usesB]), rexInfo_ofRm]
    simp only [rexOk]
    cases dst.inScope <;> cases dst.ok val <;> cases dst.isHigh <;> cases dst.needsRex <;> cases w <;> rfl
  have h2 : ∀ (f : FormName) (bs : List UInt8), ((row w f [.ofRm dst, .imm bs]).encode val false).isSome =
      (dst.inScope && dst.ok val && rexOk w dst.needsRex dst.isHigh) := by
    intro f bs
    rw [row_encode_isSome _ _ _ _ (by simp [Place.disjoint, Place.usesR, Place.usesB]), rexInfo_ofRm_imm]
    simp only [rexOk]
    cases dst.inScope <;> cases dst.ok val <;> cases dst.isHigh <;> cases dst.needsRex <;> cases w <;> rfl
  rcases count with _ | c
  · simp only [shiftRows, shiftCountOk, List.any_cons, List.any_nil, Bool.or_false, h1, Bool.and_true,
      Bool.and_assoc]
  · generalize hc : val c = v
    by_cases hv : -128 ≤ v.toInt ∧ v.toInt < 256
    · simp only [shiftRows, shiftCountOk, hc, hv, and_self, ite_true, decide_true, List.any_cons, h2,
        Bool.and_true, Bool.and_assoc]
      split <;> simp only [h1, List.any_cons, List.any_nil, Bool.or_false, Bool.and_assoc, Bool.or_self]
    · simp only [shiftRows, shiftCountOk, hc, hv, ite_false, decide_false, List.any_nil, Bool.and_false, Bool.not_false]

theorem jcc_encodable (w : Width) (cc : CondCode) (l : Label) (val : Val) :
    (encodings (.regular .W64 w (.jcc cc l)) val).isEmpty =
      !((Instr.regular .W64 w (.jcc cc l)).inScope && (Instr.regular .W64 w (.jcc cc l)).isEncodable val) := by
  rw [encodings_isEmpty]
  have hrow : ∀ form (bs : List UInt8), ((row0 form [.imm bs]).encode val false).isSome = true := by
    intro form bs
    rw [row0_encode_isSome _ _ _ (by simp), rexInfo_imm]; rfl
  rw [rows_jcc, inScope_jcc, isEncodable_jcc]
  simp only [jccRows, Bool.true_and]
  generalize val (relTo l) = rel
  have h8 : fitsSigned 8 rel.toInt = true → fitsSigned 32 rel.toInt = true := by
    simp only [fitsSigned, decide_eq_true_eq]; omega
  by_cases hs : fitsSigned 8 rel.toInt = true <;> by_cases hn : fitsSigned 32 rel.toInt = true <;>
    simp [hs, hn, hrow] at * <;> simp_all

/-- `jrcxzRows` gives an encoding exactly when the displacement fits in 8 bits. -/
theorem jrcxzRows_any (form : FormName) (rel : Int64) (val : Val) :
    ((jrcxzRows form rel).any fun r => (r.encode val false).isSome) = fitsSigned 8 rel.toInt := by
  have hrow : ∀ (bs : List UInt8), ((row0 form [.imm bs]).encode val false).isSome = true := by
    intro bs
    rw [row0_encode_isSome _ _ _ (by simp), rexInfo_imm]; rfl
  simp only [jrcxzRows]
  by_cases hs : fitsSigned 8 rel.toInt = true <;> simp [hs, hrow]

theorem jrcxz_encodable (w : Width) (l : Label) (val : Val) :
    (encodings (.regular .W64 w (.jrcxz l)) val).isEmpty =
      !((Instr.regular .W64 w (.jrcxz l)).inScope && (Instr.regular .W64 w (.jrcxz l)).isEncodable val) := by
  rw [encodings_isEmpty, rows_jrcxz, inScope_jrcxz, isEncodable_jrcxz, jrcxzRows_any, Bool.true_and]

theorem jrcxz32_encodable (w : Width) (l : Label) (val : Val) :
    (encodings (.regular .W32 w (.jrcxz l)) val).isEmpty =
      !((Instr.regular .W32 w (.jrcxz l)).inScope && (Instr.regular .W32 w (.jrcxz l)).isEncodable val) := by
  rw [encodings_isEmpty, rows_jrcxz32, inScope_jrcxz32, isEncodable_jrcxz32, Bool.true_and,
    List.any_map]
  simp only [Function.comp_def, Row.encode_withAsz_isSome]
  rw [jrcxzRows_any]

theorem loop_encodable (w : Width) (c : Option ZfCond) (l : Label) (val : Val) :
    (encodings (.regular .W64 w (.loop c l)) val).isEmpty =
      !((Instr.regular .W64 w (.loop c l)).inScope && (Instr.regular .W64 w (.loop c l)).isEncodable val) := by
  rw [encodings_isEmpty, rows_loop, inScope_loop, isEncodable_loop, jrcxzRows_any, Bool.true_and]

theorem loop32_encodable (w : Width) (c : Option ZfCond) (l : Label) (val : Val) :
    (encodings (.regular .W32 w (.loop c l)) val).isEmpty =
      !((Instr.regular .W32 w (.loop c l)).inScope && (Instr.regular .W32 w (.loop c l)).isEncodable val) := by
  rw [encodings_isEmpty, rows_loop32, inScope_loop32, isEncodable_loop32, Bool.true_and,
    List.any_map]
  simp only [Function.comp_def, Row.encode_withAsz_isSome]
  rw [jrcxzRows_any]

/-- `Instr.isEncodable` of an SSE `op xmm, xmm/m128` with one form each way (`psRows`). -/
def psOk (val : Val) : (aw : AvxWidth) → AvxDst aw → AvxRegOrMem aw → Bool
  | .W128, .avx (.xmm d), src => d.num < 16 && (match src with | .avx (.xmm s) => s.num < 16 | .mem m => m.ok val)
  | _, _, _ => false

theorem ps_encodable (rr rm : FormName) (aw : AvxWidth) (dst : AvxDst aw) (src : AvxRegOrMem aw) (val : Val)
    (i : Instr) (hrows : rows i val = psRows rr rm aw dst src)
    (hok : (i.inScope && i.isEncodable val) = (dst.inScope && src.inScope && psOk val aw dst src)) :
    (encodings i val).isEmpty = !(i.inScope && i.isEncodable val) := by
  rw [encodings_isEmpty, hrows, hok]
  have hrow := row0_encode_isSome val
  rcases dst with (d | d | d) | md
  · cases src with
    | avx r =>
      cases r with
      | xmm s =>
        simp only [psRows, psOk, AvxRegOrMem.inScope, Bool.true_and]
        by_cases hd : d.num < 16 <;> by_cases hs : s.num < 16 <;>
          simp only [hd, hs, decide_true, decide_false, ite_true, ite_false,
            Option.toList, List.map_nil, List.map_cons, List.any_nil, List.any_cons, Bool.or_false,
            Bool.and_true, Bool.and_false]
        rw [hrow _ _ (by simp [Place.disjoint, Place.usesR, Place.usesB])]
        simp [rexInfo, List.foldlM, RexInfo.add, Place.info]
    | mem m =>
      simp only [psRows, psOk, AvxRegOrMem.inScope, Bool.true_and]
      by_cases hd : d.num < 16 <;>
        simp only [hd, decide_true, decide_false, ite_true, ite_false,
          Option.toList, List.map_nil, List.map_cons, List.any_nil, List.any_cons, Bool.or_false,
          Bool.and_false, Bool.true_and, Bool.false_and]
      rw [hrow _ _ (by simp [Place.disjoint, Place.usesR, Place.usesB])]
      simp only [rexInfo, List.foldlM, RexInfo.add, Place.info]
      cases m.inScope <;> cases m.ok val <;> simp
  all_goals simp [psRows, psOk]

theorem paddd_encodable (aw : AvxWidth) (dst : AvxDst aw) (src : AvxRegOrMem aw) (val : Val) :
    (encodings (.avx .W64 aw (.padd .W32 dst src)) val).isEmpty =
      !((Instr.avx .W64 aw (.padd .W32 dst src)).inScope && (Instr.avx .W64 aw (.padd .W32 dst src)).isEncodable val) :=
  ps_encodable .PADDD_XMMdq_XMMdq .PADDD_XMMdq_MEMdq aw dst src val _
    (by rcases aw with _ | _ | _ <;> rcases dst with (d | d | d) | md <;> rfl)
    (by rcases aw with _ | _ | _ <;> rcases dst with (d | d | d) | md <;> rfl)

/-- The SSE `op xmm, xmm/m128, imm8` rows (`palignr`, `pblendw`) are non-empty exactly when the
instruction is in scope and encodable. -/
theorem sseImm_encodable (rr mem : FormName) (aw : AvxWidth) (dst : AvxDst aw) (src : AvxRegOrMem aw)
    (c : ConstExpr) (val : Val) (i : Instr) (hrows : rows i val = sseImmRows rr mem val aw dst src c)
    (hok : (i.inScope && i.isEncodable val) =
      match aw with
      | .W128 => (dst.inScope && src.inScope && sseImmOk val dst src c)
      | _ => false) :
    (encodings i val).isEmpty = !(i.inScope && i.isEncodable val) := by
  rw [encodings_isEmpty, hrows, hok]
  have hrow := row0_encode_isSome val
  rcases aw with _ | _ | _ <;> rcases dst with (d | d | d) | md <;>
    simp only [sseImmRows, sseImmOk, List.any_nil, Bool.not_false, Bool.false_and, Bool.and_false]
  all_goals try rfl
  simp only [imm8Ok]
  generalize hc : val c = v
  rcases src with (s | s | s) | m
  · simp only [AvxRegOrMem.inScope, Bool.true_and]
    by_cases hd : d.num < 16 <;> by_cases hs : s.num < 16 <;> by_cases hv : -128 ≤ v.toInt ∧ v.toInt < 256 <;>
      simp only [hd, hs, hv, and_self, and_false, false_and, decide_true, decide_false, ite_true, ite_false,
        Option.toList, List.map_nil, List.map_cons, List.any_nil, List.any_cons, Bool.or_false,
        Bool.and_true, Bool.and_false, Bool.not_false, Bool.not_true]
    rw [hrow _ _ (by simp [Place.disjoint, Place.usesR, Place.usesB])]
    simp [rexInfo, List.foldlM, RexInfo.add, Place.info]
  · simp only [AvxRegOrMem.inScope, Bool.true_and]
    by_cases hd : d.num < 16 <;> by_cases hv : -128 ≤ v.toInt ∧ v.toInt < 256 <;>
      simp only [hd, hv, and_self, and_false, false_and, decide_true, decide_false, ite_true, ite_false,
        Option.toList, List.map_nil, List.map_cons, List.any_nil, List.any_cons, Bool.or_false,
        Bool.and_true, Bool.and_false, Bool.not_false, Bool.true_and, Bool.false_and]
    rw [hrow _ _ (by simp [Place.disjoint, Place.usesR, Place.usesB])]
    simp only [rexInfo, List.foldlM, RexInfo.add, Place.info]
    cases m.inScope <;> cases m.ok val <;> simp

/-- `Instr.isEncodable` of an SSE move (`SseMov.rows`). -/
def movOk (val : Val) : (aw : AvxWidth) → AvxDst aw → AvxRegOrMem aw → Bool
  | .W128, dst, src => sseMovOk val dst src
  | _, _, _ => false

theorem sseMovRows_encodable (k : SseMov) (aw : AvxWidth) (dst : AvxDst aw) (src : AvxRegOrMem aw) (val : Val)
    (i : Instr) (hrows : rows i val = k.rows aw dst src)
    (hok : (i.inScope && i.isEncodable val) = (dst.inScope && src.inScope && movOk val aw dst src)) :
    (encodings i val).isEmpty = !(i.inScope && i.isEncodable val) := by
  rw [encodings_isEmpty, hrows, hok]
  have hrow := row0_encode_isSome val
  rcases aw with _ | _ | _ <;> rcases dst with (d | d | d) | md <;> rcases src with (s | s | s) | ms <;>
    simp only [SseMov.rows, movOk, sseMovOk, AvxRegOrMem.inScope] <;>
    (try rfl) <;> (try simp; done)
  · by_cases hd : d.num < 16 <;> by_cases hs : s.num < 16 <;>
      simp only [hd, hs, and_self, and_true, and_false, ite_true, ite_false, List.any_nil,
        decide_true, decide_false, Bool.and_false, Bool.and_true, Bool.not_true, Bool.not_false]
    simp only [List.any_cons, List.any_nil, Bool.or_false]
    rw [hrow _ _ (by simp [Place.disjoint, Place.usesR, Place.usesB])]
    simp [rexInfo, List.foldlM, RexInfo.add, Place.info]
  · by_cases hd : d.num < 16
    case neg => simp [hd]
    simp only [hd, ite_true, decide_true, Bool.true_and]
    simp only [List.any_cons, List.any_nil, Bool.or_false]
    rw [hrow _ _ (by simp [Place.disjoint, Place.usesR, Place.usesB])]
    simp only [rexInfo, List.foldlM, RexInfo.add, Place.info]
    cases ms.inScope <;> cases ms.ok val <;> simp
  · by_cases hs : s.num < 16
    case neg => simp [hs]
    simp only [hs, ite_true, decide_true, Bool.true_and]
    simp only [List.any_cons, List.any_nil, Bool.or_false]
    rw [hrow _ _ (by simp [Place.disjoint, Place.usesR, Place.usesB])]
    simp only [rexInfo, List.foldlM, RexInfo.add, Place.info]
    cases md.inScope <;> cases md.ok val <;> simp

theorem sseMov_encodable (aw : AvxWidth) (dst : AvxDst aw) (src : AvxRegOrMem aw) (val : Val) :
    (encodings (.avx .W64 aw (.movdqa dst src)) val).isEmpty =
      !((Instr.avx .W64 aw (.movdqa dst src)).inScope && (Instr.avx .W64 aw (.movdqa dst src)).isEncodable val) :=
  sseMovRows_encodable .movdqa aw dst src val _ rfl (by rcases aw with _ | _ | _ <;> rcases dst with (d | d | d) | md <;> rfl)

theorem movups_encodable (aw : AvxWidth) (dst : AvxDst aw) (src : AvxRegOrMem aw) (val : Val) :
    (encodings (.avx .W64 aw (.movups dst src)) val).isEmpty =
      !((Instr.avx .W64 aw (.movups dst src)).inScope && (Instr.avx .W64 aw (.movups dst src)).isEncodable val) :=
  sseMovRows_encodable .movups aw dst src val _ rfl (by rcases aw with _ | _ | _ <;> rcases dst with (d | d | d) | md <;> rfl)

theorem movdqu_encodable (aw : AvxWidth) (dst : AvxDst aw) (src : AvxRegOrMem aw) (val : Val) :
    (encodings (.avx .W64 aw (.movdqu dst src)) val).isEmpty =
      !((Instr.avx .W64 aw (.movdqu dst src)).inScope && (Instr.avx .W64 aw (.movdqu dst src)).isEncodable val) := by
  rw [encodings_isEmpty, show rows _ val = movdquRows aw dst src from rfl,
    show (_ && _) = (dst.inScope && src.inScope && movOk val aw dst src) from (by rcases aw with _ | _ | _ <;> rcases dst with (d | d | d) | md <;> rfl)]
  have hrow := row0_withRep_encode_isSome val
  rcases aw with _ | _ | _ <;> rcases dst with (d | d | d) | md <;> rcases src with (s | s | s) | ms <;>
    simp only [movdquRows, SseMov.rows, movOk, sseMovOk, AvxRegOrMem.inScope] <;>
    (try rfl) <;> (try simp; done)
  · by_cases hd : d.num < 16 <;> by_cases hs : s.num < 16 <;>
      simp only [hd, hs, and_self, and_true, and_false, ite_true, ite_false, List.any_nil, List.map_nil,
        decide_true, decide_false, Bool.and_false, Bool.and_true, Bool.not_true, Bool.not_false]
    simp only [List.map_cons, List.map_nil, List.any_cons, List.any_nil, Bool.or_false]
    rw [hrow _ _ _ (by simp [Place.disjoint, Place.usesR, Place.usesB])]
    simp [rexInfo, List.foldlM, RexInfo.add, Place.info]
  · by_cases hd : d.num < 16
    case neg => simp [hd]
    simp only [hd, ite_true, decide_true, Bool.true_and]
    simp only [List.map_cons, List.map_nil, List.any_cons, List.any_nil, Bool.or_false]
    rw [hrow _ _ _ (by simp [Place.disjoint, Place.usesR, Place.usesB])]
    simp only [rexInfo, List.foldlM, RexInfo.add, Place.info]
    cases ms.inScope <;> cases ms.ok val <;> simp
  · by_cases hs : s.num < 16
    case neg => simp [hs]
    simp only [hs, ite_true, decide_true, Bool.true_and]
    simp only [List.map_cons, List.map_nil, List.any_cons, List.any_nil, Bool.or_false]
    rw [hrow _ _ _ (by simp [Place.disjoint, Place.usesR, Place.usesB])]
    simp only [rexInfo, List.foldlM, RexInfo.add, Place.info]
    cases md.inScope <;> cases md.ok val <;> simp

theorem movaps_encodable (aw : AvxWidth) (dst : AvxDst aw) (src : AvxRegOrMem aw) (val : Val) :
    (encodings (.avx .W64 aw (.movaps dst src)) val).isEmpty =
      !((Instr.avx .W64 aw (.movaps dst src)).inScope && (Instr.avx .W64 aw (.movaps dst src)).isEncodable val) :=
  sseMovRows_encodable .movaps aw dst src val _ rfl (by rcases aw with _ | _ | _ <;> rcases dst with (d | d | d) | md <;> rfl)

theorem addps_encodable (aw : AvxWidth) (dst : AvxDst aw) (src : AvxRegOrMem aw) (val : Val) :
    (encodings (.avx .W64 aw (.addps dst src)) val).isEmpty =
      !((Instr.avx .W64 aw (.addps dst src)).inScope && (Instr.avx .W64 aw (.addps dst src)).isEncodable val) :=
  ps_encodable _ _ aw dst src val _ rfl (by rcases aw with _ | _ | _ <;> rcases dst with (d | d | d) | md <;> rfl)

theorem subps_encodable (aw : AvxWidth) (dst : AvxDst aw) (src : AvxRegOrMem aw) (val : Val) :
    (encodings (.avx .W64 aw (.subps dst src)) val).isEmpty =
      !((Instr.avx .W64 aw (.subps dst src)).inScope && (Instr.avx .W64 aw (.subps dst src)).isEncodable val) :=
  ps_encodable _ _ aw dst src val _ rfl (by rcases aw with _ | _ | _ <;> rcases dst with (d | d | d) | md <;> rfl)

theorem test_encodable (w : Width) (a : RegOrMem w) (b : Operand w) (val : Val) :
    (encodings (.regular .W64 w (.test a b)) val).isEmpty =
      !((Instr.regular .W64 w (.test a b)).inScope && (Instr.regular .W64 w (.test a b)).isEncodable val) := by
  rw [encodings_isEmpty, rows_test, inScope_test]
  have hd2 : ∀ {w w'} (r : Reg w) (o : RegOrMem w'), [Place.ofReg r, .ofRm o].Pairwise Place.disjoint := by
    intros; simp [Place.disjoint]
  rcases b with (s | ms) | c
  · rw [isEncodable_test_rm]
    simp only [testRows, List.any_cons, List.any_nil, Bool.or_false]
    rw [row_encode_isSome _ _ _ _ (hd2 _ _), rexInfo_reg_rm]
    rcases a with r | m
    · simp only [rexOk, RegOrMem.inScope, RegOrMem.ok, RegOrMem.needsRex, RegOrMem.isHigh, isMem]
      cases r.needsRex <;> cases r.isHigh <;> cases s.needsRex <;> cases s.isHigh <;> cases w <;> rfl
    · simp only [rexOk, RegOrMem.inScope, RegOrMem.ok, RegOrMem.needsRex, RegOrMem.isHigh, isMem]
      by_cases h1 : m.inScope <;> by_cases h2 : m.ok val <;> simp [h1, h2] <;>
        cases m.needsRex <;> cases s.needsRex <;> cases s.isHigh <;> cases w <;> simp
  · rcases a with r | ma
    · rw [isEncodable_test_rm]
      simp only [testRows, List.any_cons, List.any_nil, Bool.or_false]
      rw [row_encode_isSome _ _ _ _ (hd2 _ _), rexInfo_reg_rm]
      simp only [rexOk, RegOrMem.inScope, RegOrMem.ok, RegOrMem.needsRex, RegOrMem.isHigh, isMem]
      by_cases h1 : ms.inScope <;> by_cases h2 : ms.ok val <;> simp [h1, h2] <;>
        cases ms.needsRex <;> cases r.needsRex <;> cases r.isHigh <;> cases w <;> simp
    · simp [isEncodable_test_rm, testRows, isMem]
  · rw [isEncodable_test_imm]
    simp only [testRows]
    generalize hc : val c = v
    try simp only [Option.bind_some]
    have hi := immFields_isSome w v
    cases hf : immFields w v with
    | none => rw [hf] at hi; simp [← hi]
    | some sf =>
      obtain ⟨short, full⟩ := sf
      rw [hf] at hi
      simp only [Option.isSome_some] at hi
      have hgen : ∀ form, ((row w form [.ofRm a, .imm full]).encode val false).isSome =
          (a.inScope && a.ok val && rexOk w a.needsRex a.isHigh) := by
        intro form
        rw [row_encode_isSome _ _ _ _ (by simp [Place.disjoint, Place.usesR, Place.usesB]), rexInfo_ofRm_imm]
        simp only [rexOk]
        cases a.inScope <;> cases a.ok val <;> cases a.needsRex <;> cases a.isHigh <;> cases w <;> rfl
      have hacc : ∀ form bs, ((row w form [.imm bs]).encode val false).isSome = true := by
        intro form bs
        rw [row_encode_isSome _ _ _ _ (by simp), rexInfo_imm]; cases w <;> rfl
      simp only [List.any_append, List.any_cons, List.any_nil, Bool.or_false, hgen, ← hi, Bool.true_and]
      split
      · simp only [List.any_cons, List.any_nil, hacc, Bool.or_true, Bool.or_false]
        cases w <;> rfl
      · simp [Bool.and_assoc]

theorem rexInfo_opReg {w} (val : Val) (a : RexInfo) (r : Reg w) (ps : List Place) :
    rexInfo val a (.ofOpReg r :: ps) = rexInfo val ⟨a.need || r.needsRex, a.forbid || r.isHigh⟩ ps := by
  simp [rexInfo, List.foldlM, RexInfo.add, Place.ofOpReg, Place.info, regNum_needsRex, regNum_isHigh]

@[simp] theorem Place.usesR_ofOpReg {w} (r : Reg w) : (Place.ofOpReg r).usesR = false := rfl
@[simp] theorem Place.usesB_ofOpReg {w} (r : Reg w) : (Place.ofOpReg r).usesB = true := rfl

/-- Two-operand moves to or from a register or memory, as in `alu_encodable`. -/
theorem rr_rows_encodable {w w'} (val : Val) (d : Reg w) (s : RegOrMem w') (form : FormName) :
    ((row w form [.ofReg d, .ofRm s]).encode val false).isSome =
      (s.inScope && s.ok val && rexOk w (d.needsRex || s.needsRex) (d.isHigh || s.isHigh)) := by
  rw [row_encode_isSome _ _ _ _ (by simp [Place.disjoint]), rexInfo_reg_rm]
  simp only [rexOk]
  cases s.inScope <;> cases s.ok val <;> cases d.needsRex <;> cases s.needsRex <;> cases d.isHigh <;>
    cases s.isHigh <;> cases w <;> rfl

theorem RegOrMem.isHigh_ne8 {w} (o : RegOrMem w) (hw : w ≠ .W8) : o.isHigh = false := by
  rcases o with r | m
  · cases r <;> first | rfl | exact absurd rfl hw
  · rfl

theorem adx_encodable (adox : Bool) (w : Width) (d : Reg w) (src : RegOrMem w) (val : Val)
    (mk : Reg w → RegOrMem w → Operation w) (hrows : ∀ v, rows (.regular .W64 w (mk d src)) v = adxRows adox w d src)
    (hscope : (Instr.regular .W64 w (mk d src)).inScope = src.inScope)
    (henc : (Instr.regular .W64 w (mk d src)).isEncodable val = ((w == .W32 || w == .W64) && src.ok val)) :
    (encodings (.regular .W64 w (mk d src)) val).isEmpty =
      !((Instr.regular .W64 w (mk d src)).inScope && (Instr.regular .W64 w (mk d src)).isEncodable val) := by
  rw [encodings_isEmpty, hrows, hscope, henc]
  have hgen : ∀ (f : FormName) (osz W : Bool) (d : Reg w) (o : RegOrMem w), (w == .W32 || w == .W64) = true →
      ((formRow f osz W [.ofReg d, .ofRm o]).encode val false).isSome = (o.inScope && o.ok val) := by
    intro f osz W d o hw
    have h8 : w ≠ .W8 := by rintro rfl; simp (config := {decide := true}) at hw
    have hd : d.isHigh = false := RegOrMem.isHigh_ne8 (.reg d) h8
    have ho : o.isHigh = false := RegOrMem.isHigh_ne8 o h8
    rw [formRow_encode_isSome _ _ _ _ _ (by simp [Place.disjoint]), rexInfo_reg_rm, hd, ho]
    cases o.inScope <;> cases o.ok val <;> simp
  simp only [adxRows]
  by_cases hw : (w == .W32 || w == .W64) = true
  · simp only [hw, ite_true, List.any_cons, List.any_nil, Bool.or_false, Bool.true_and]
    cases adox
    · simp only [Bool.false_eq_true, ite_false]; rw [hgen _ _ _ _ _ hw]
    · simp only [ite_true, Row.encode_withRep_isSome, row]; rw [hgen _ _ _ _ _ hw]
  · simp only [Bool.not_eq_true] at hw
    simp [hw]

theorem imul1_encodable (w : Width) (src : RegOrMem w) (val : Val) :
    (encodings (.regular .W64 w (.imul1 src)) val).isEmpty =
      !((Instr.regular .W64 w (.imul1 src)).inScope && (Instr.regular .W64 w (.imul1 src)).isEncodable val) := by
  rw [encodings_isEmpty]
  rw [rows_imul1, inScope_imul1, isEncodable_imul1]
  simp only [imul1Rows, List.any_cons, List.any_nil, Bool.or_false]
  rw [row_encode_isSome _ _ _ _ (by simp [Place.disjoint, Place.usesR, Place.usesB]),
    rexInfo_ofRm]
  simp only [rexOk]
  cases src.inScope <;> cases src.ok val <;> cases src.isHigh <;> cases src.needsRex <;> cases w <;> rfl

theorem div_encodable (w : Width) (src : RegOrMem w) (val : Val) :
    (encodings (.regular .W64 w (.div src)) val).isEmpty =
      !((Instr.regular .W64 w (.div src)).inScope && (Instr.regular .W64 w (.div src)).isEncodable val) := by
  rw [encodings_isEmpty]
  rw [rows_div, inScope_div, isEncodable_div]
  simp only [divRows, List.any_cons, List.any_nil, Bool.or_false]
  rw [row_encode_isSome _ _ _ _ (by simp [Place.disjoint, Place.usesR, Place.usesB]),
    rexInfo_ofRm]
  simp only [rexOk]
  cases src.inScope <;> cases src.ok val <;> cases src.isHigh <;> cases src.needsRex <;> cases w <;> rfl

theorem idiv_encodable (w : Width) (src : RegOrMem w) (val : Val) :
    (encodings (.regular .W64 w (.idiv src)) val).isEmpty =
      !((Instr.regular .W64 w (.idiv src)).inScope && (Instr.regular .W64 w (.idiv src)).isEncodable val) := by
  rw [encodings_isEmpty]
  rw [rows_idiv, inScope_idiv, isEncodable_idiv]
  simp only [idivRows, List.any_cons, List.any_nil, Bool.or_false]
  rw [row_encode_isSome _ _ _ _ (by simp [Place.disjoint, Place.usesR, Place.usesB]),
    rexInfo_ofRm]
  simp only [rexOk]
  cases src.inScope <;> cases src.ok val <;> cases src.isHigh <;> cases src.needsRex <;> cases w <;> rfl

/-- A row of `imul d, s, c` encodes exactly when `s` does: no 8-bit form, so no REX conflict. -/
theorem imul_imm_row_isSome (val : Val) (w : Width) (hw : w ≠ .W8) (d : Reg w) (s : RegOrMem w) (form : FormName)
    (bs : List UInt8) :
    ((row w form [.ofReg d, .ofRm s, .imm bs]).encode val false).isSome = (s.inScope && s.ok val) := by
  have hd : d.isHigh = false := RegOrMem.isHigh_ne8 (.reg d) hw
  have hs := RegOrMem.isHigh_ne8 s hw
  rw [row_encode_isSome _ _ _ _ (by simp [Place.disjoint] <;> simp [Place.usesR, Place.usesB]), rexInfo_cons_reg,
    rexInfo_ofRm_imm, hd, hs]
  cases s.inScope <;> cases s.ok val <;> simp

/-- `imul d, s, c`: its rows encode exactly when the immediate and `s` do. -/
theorem imul_imm_encodable (val : Val) (w : Width) (hw : w ≠ .W8) (d : Reg w) (s : RegOrMem w) (c : ConstExpr) :
    ((imulImmRows val w d s c).any fun r => (r.encode val false).isSome) =
      (immOk w (val c) && s.inScope && s.ok val) := by
  have hgen := imul_imm_row_isSome val w hw d s
  simp only [imulImmRows]
  generalize hc : val c = v
  try simp only [Option.bind_some]
  have hi := immFields_isSome w v
  cases hf : immFields w v with
  | none => rw [hf] at hi; simp [← hi]
  | some sf =>
    obtain ⟨short, full⟩ := sf
    rw [hf] at hi
    simp only [Option.isSome_some] at hi
    cases short <;> simp [hgen, ← hi]

theorem imul_encodable (w : Width) (dst : Option (Dst w)) (src1 : RegOrMem w) (src2 : Operand w) (val : Val) :
    (encodings (.regular .W64 w (.imul dst src1 src2)) val).isEmpty =
      !((Instr.regular .W64 w (.imul dst src1 src2)).inScope &&
        (Instr.regular .W64 w (.imul dst src1 src2)).isEncodable val) := by
  rw [encodings_isEmpty, rows_imul, inScope_imul, isEncodable_imul]
  simp only [imulRows]
  by_cases h8 : w = .W8
  · subst h8
    rcases dst with _ | (_ | _) <;> rcases src1 with _ | _ <;> rcases src2 with (_ | _) | _ <;>
      simp (config := {decide := true}) [imulOk]
  have hb : (w == .W8) = false := by cases w <;> first | exact absurd rfl h8 | rfl
  have hb' : (w != .W8) = true := by simp [bne, hb]
  simp only [hb, Bool.false_eq_true, ite_false]
  congr 1
  rcases dst with _ | (d | _) <;> rcases src1 with r | m <;> rcases src2 with (s | s) | c <;>
    simp only [imulOk, List.any_nil, List.any_cons, Bool.or_false, hb', Bool.true_and,
      imul_imm_encodable val w h8, RegOrMem.inScope, Bool.and_true, Bool.true_and, Bool.and_false]
  all_goals try
    have hq : ∀ q : Reg w, q.isHigh = false := fun q => RegOrMem.isHigh_ne8 (.reg q) h8
    rw [rr_rows_encodable]
    simp [rexOk, hq, RegOrMem.inScope, RegOrMem.isHigh]
  all_goals first
    | rfl
    | (simp [RegOrMem.ok, Bool.and_comm, Bool.and_left_comm]; done)
    | (cases immOk w (val c) <;> cases m.inScope <;> simp; done)

theorem movx_encodable (sx : Bool) (w w' : Width) (dst : Dst w) (src : RegOrMem w') (val : Val)
    (mk : Dst w → RegOrMem w' → Operation w) (hrows : ∀ v, rows (.regular .W64 w (mk dst src)) v = movxRows sx w w' dst src)
    (hscope : (Instr.regular .W64 w (mk dst src)).inScope = (dst.inScope && src.inScope))
    (henc : (Instr.regular .W64 w (mk dst src)).isEncodable val =
      (!isMem dst && (w'.bits < w.bits && (w' != .W32 || (sx && w == .W64)) ||
          ((w' == .W16 && w == .W16 || sx && w' == .W32 && w == .W32) && !isMem src)) && src.ok val &&
        rexOk w (dst.needsRex || src.needsRex) (dst.isHigh || src.isHigh))) :
    (encodings (.regular .W64 w (mk dst src)) val).isEmpty =
      !((Instr.regular .W64 w (mk dst src)).inScope && (Instr.regular .W64 w (mk dst src)).isEncodable val) := by
  rw [encodings_isEmpty, hrows, hscope, henc]
  rcases dst with d | m
  · have h := fun form => rr_rows_encodable val d src form
    cases sx <;> cases w <;> cases w' <;> rcases src with s | s <;>
      simp only [movxRows, isMem, Option.toList, List.map_cons, List.map_nil, List.any_cons, List.any_nil,
        Bool.or_false, h] <;>
      simp [Width.bits, RegOrMem.inScope, RegOrMem.ok, RegOrMem.needsRex, RegOrMem.isHigh,
        show (Width.W8 != Width.W32) = true from rfl, show (Width.W16 != Width.W32) = true from rfl,
        show (Width.W32 != Width.W32) = false from rfl, show (Width.W64 != Width.W32) = true from rfl, Bool.or_assoc, show (Width.W64 == Width.W64) = true from rfl, show (Width.W8 == Width.W32) = false from rfl, show (Width.W16 == Width.W32) = false from rfl, show (Width.W32 == Width.W32) = true from rfl, show (Width.W64 == Width.W32) = false from rfl, show (Width.W8 == Width.W16) = false from rfl, show (Width.W8 == Width.W64) = false from rfl, show (Width.W16 == Width.W16) = true from rfl, show (Width.W16 == Width.W64) = false from rfl, show (Width.W32 == Width.W16) = false from rfl, show (Width.W32 == Width.W64) = false from rfl, show (Width.W64 == Width.W16) = false from rfl]
  · simp [movxRows, isMem, RegOrMem.inScope]


theorem rows_movbe (w : Width) (dst src : RegOrMem w) (val : Val) :
    rows (.regular .W64 w (.movbe dst src)) val = movbeRows w dst src := rfl

theorem inScope_movbe (w : Width) (dst src : RegOrMem w) :
    (Instr.regular .W64 w (.movbe dst src)).inScope =
      (w != .W8 && isMem dst != isMem src && dst.inScope && src.inScope) := rfl

theorem isEncodable_movbe (w : Width) (dst src : RegOrMem w) (val : Val) :
    (Instr.regular .W64 w (.movbe dst src)).isEncodable val =
      (dst.ok val && src.ok val && rexOk w (dst.needsRex || src.needsRex) (dst.isHigh || src.isHigh)) := rfl

theorem movbe_encodable (w : Width) (dst src : RegOrMem w) (val : Val) :
    (encodings (.regular .W64 w (.movbe dst src)) val).isEmpty =
      !((Instr.regular .W64 w (.movbe dst src)).inScope &&
        (Instr.regular .W64 w (.movbe dst src)).isEncodable val) := by
  rw [encodings_isEmpty, rows_movbe, inScope_movbe, isEncodable_movbe]
  by_cases h8 : w = .W8
  · subst h8; rfl
  have hb : (w == .W8) = false := by cases w <;> first | exact absurd rfl h8 | rfl
  have hb' : (w != .W8) = true := by simp [bne, hb]
  rcases dst with d | m <;> rcases src with s | m' <;>
    simp only [movbeRows, hb, hb', Bool.false_eq_true, ite_false, Bool.true_and, List.any_nil, List.any_cons,
      Bool.or_false, rr_rows_encodable] <;>
    simp [isMem, RegOrMem.inScope, RegOrMem.ok, RegOrMem.needsRex, RegOrMem.isHigh, Bool.or_comm, Bool.or_assoc,
        Bool.and_comm, Bool.and_left_comm]

theorem lea_encodable (w : Width) (d : Reg w) (m : AddrExpr) (val : Val) :
    (encodings (.regular .W64 w (.lea d m)) val).isEmpty =
      !((Instr.regular .W64 w (.lea d m)).inScope && (Instr.regular .W64 w (.lea d m)).isEncodable val) := by
  rw [encodings_isEmpty]
  rw [rows_lea, inScope_lea, isEncodable_lea]
  simp only [leaRows]
  cases w <;> simp only [show (Width.W8 == Width.W8) = true from rfl, show (Width.W16 == Width.W8) = false from rfl,
      show (Width.W32 == Width.W8) = false from rfl, show (Width.W64 == Width.W8) = false from rfl,
      ite_true, ite_false, Bool.false_eq_true, List.any_nil, List.any_cons, Bool.or_false]
  · simp [show (Width.W8 != Width.W8) = false from rfl]
  all_goals
    rw [row_encode_isSome _ _ _ _ (by simp [Place.disjoint, Place.usesR, Place.usesB, Place.ofReg]), rexInfo_reg_mem]
    simp only [rexOk]
    cases m.inScope <;> cases m.ok val <;> cases d.needsRex <;> cases m.needsRex <;> cases d.isHigh <;> rfl

theorem cmov_encodable (w : Width) (cc : CondCode) (d : Reg w) (src : RegOrMem w) (val : Val) :
    (encodings (.regular .W64 w (.cmovcc cc d src)) val).isEmpty =
      !((Instr.regular .W64 w (.cmovcc cc d src)).inScope &&
        (Instr.regular .W64 w (.cmovcc cc d src)).isEncodable val) := by
  rw [encodings_isEmpty]
  rw [rows_cmov, inScope_cmov, isEncodable_cmov]
  simp only [cmovRows]
  cases w <;> simp only [show (Width.W8 == Width.W8) = true from rfl, show (Width.W16 == Width.W8) = false from rfl,
      show (Width.W32 == Width.W8) = false from rfl, show (Width.W64 == Width.W8) = false from rfl,
      show (Width.W8 != Width.W8) = false from rfl, show (Width.W16 != Width.W8) = true from rfl,
      show (Width.W32 != Width.W8) = true from rfl, show (Width.W64 != Width.W8) = true from rfl,
      ite_true, ite_false, Bool.false_eq_true, List.any_nil, List.any_cons, Bool.or_false, Bool.false_and,
      Bool.true_and, Bool.and_false, Bool.not_false]
  all_goals rw [rr_rows_encodable, Bool.and_assoc]

theorem set_encodable (w : Width) (cc : CondCode) (d : Dst w) (val : Val) :
    (encodings (.regular .W64 w (.setcc cc d)) val).isEmpty =
      !((Instr.regular .W64 w (.setcc cc d)).inScope && (Instr.regular .W64 w (.setcc cc d)).isEncodable val) := by
  rw [encodings_isEmpty]
  rw [rows_set, inScope_set, isEncodable_set]
  simp only [setRows]
  cases w <;> simp only [show (Width.W8 == Width.W8) = true from rfl, show (Width.W16 == Width.W8) = false from rfl,
      show (Width.W32 == Width.W8) = false from rfl, show (Width.W64 == Width.W8) = false from rfl,
      show (Width.W8 != Width.W8) = false from rfl, show (Width.W16 != Width.W8) = true from rfl,
      show (Width.W32 != Width.W8) = true from rfl, show (Width.W64 != Width.W8) = true from rfl,
      ite_true, ite_false, Bool.false_eq_true, List.any_nil, List.any_cons, Bool.or_false, Bool.false_and,
      Bool.true_and, Bool.and_false, Bool.not_false]
  rw [row0_encode_isSome _ _ _ (by simp [Place.disjoint, Place.usesR, Place.usesB]), rexInfo_cons_digit,
    rexInfo_ofRm]
  simp only [rexOk]
  cases d.inScope <;> cases d.ok val <;> cases d.needsRex <;> cases d.isHigh <;> rfl

theorem rows_bswap (w : Width) (d : Reg w) (val : Val) :
    rows (.regular .W64 w (.bswap d)) val = bswapRows w d := rfl

theorem inScope_bswap (w : Width) (d : Reg w) : (Instr.regular .W64 w (.bswap d)).inScope = true := rfl

theorem isEncodable_bswap (w : Width) (d : Reg w) (val : Val) :
    (Instr.regular .W64 w (.bswap d)).isEncodable val = ((w == .W32 || w == .W64) && rexOk w d.needsRex d.isHigh) := rfl

theorem bswap_encodable (w : Width) (d : Reg w) (val : Val) :
    (encodings (.regular .W64 w (.bswap d)) val).isEmpty =
      !((Instr.regular .W64 w (.bswap d)).inScope && (Instr.regular .W64 w (.bswap d)).isEncodable val) := by
  rw [encodings_isEmpty, rows_bswap, inScope_bswap, isEncodable_bswap]
  simp only [bswapRows]
  cases w <;> simp only [show (Width.W8 == Width.W32 || Width.W8 == Width.W64) = false from rfl,
    show (Width.W16 == Width.W32 || Width.W16 == Width.W64) = false from rfl,
    show (Width.W32 == Width.W32 || Width.W32 == Width.W64) = true from rfl,
    show (Width.W64 == Width.W32 || Width.W64 == Width.W64) = true from rfl, ite_true, ite_false,
    Bool.false_eq_true, List.any_nil, List.any_cons, Bool.or_false, Bool.true_and, Bool.false_and]
  all_goals try rfl
  all_goals
    rw [row_encode_isSome _ _ _ _ (by simp), rexInfo_opReg]
    simp only [rexInfo, List.foldlM, rexOk]
    cases d.needsRex <;> cases d.isHigh <;> rfl

theorem flag_encodable (w : Width) (op : Operation w) (hop : op = .cld ∨ op = .std ∨ op = .nop) (val : Val) :
    (encodings (.regular .W64 w op) val).isEmpty =
      !((Instr.regular .W64 w op).inScope && (Instr.regular .W64 w op).isEncodable val) := by
  rcases hop with rfl | rfl | rfl <;> rw [encodings_isEmpty] <;>
    rw [show ∀ v, rows (.regular .W64 w _) v = [row0 _ []] from fun _ => rfl] <;>
    simp only [List.any_cons, List.any_nil, Bool.or_false] <;>
    rw [row0_encode_isSome _ _ _ (by simp)] <;> rfl

theorem mov_encodable (w : Width) (dst : Dst w) (src : Operand w) (val : Val) :
    (encodings (.regular .W64 w (.mov dst src)) val).isEmpty =
      !((Instr.regular .W64 w (.mov dst src)).inScope && (Instr.regular .W64 w (.mov dst src)).isEncodable val) := by
  rw [encodings_isEmpty, rows_mov, inScope_mov]
  have hd2 : ∀ {w w'} (r : Reg w) (o : RegOrMem w'), [Place.ofReg r, .ofRm o].Pairwise Place.disjoint := by
    intros; simp [Place.disjoint]
  have hdm : ∀ {w} (r : Reg w) (m : AddrExpr), [Place.ofReg r, .rmMem m].Pairwise Place.disjoint := by
    intros; simp [Place.disjoint, Place.usesR, Place.usesB, Place.ofReg]
  rcases src with s | c
  · rw [isEncodable_mov_rm]
    rcases dst with d | md <;> rcases s with s | ms
    · simp only [movRows, List.any_cons, List.any_nil, Bool.or_false]
      rw [row_encode_isSome _ _ _ _ (hd2 _ _), row_encode_isSome _ _ _ _ (hd2 _ _), rexInfo_reg_rm, rexInfo_reg_rm]
      simp only [rexOk, RegOrMem.inScope, RegOrMem.ok, RegOrMem.needsRex, RegOrMem.isHigh, isMem]
      cases d.needsRex <;> cases s.needsRex <;> cases d.isHigh <;> cases s.isHigh <;> cases w <;> rfl
    · simp only [movRows, List.any_cons]
      rw [row_encode_isSome _ _ _ _ (hdm _ _), rexInfo_reg_mem, moffsRows_any]
      have hi := moffsAddr_inScope val d ms
      simp only [rexOk, RegOrMem.inScope, RegOrMem.ok, RegOrMem.needsRex, RegOrMem.isHigh, isMem, moffsOk]
      revert hi
      cases (moffsAddr val d ms).isSome <;> cases ms.inScope <;> cases ms.ok val <;> cases ms.needsRex <;>
        cases d.needsRex <;> cases d.isHigh <;> cases w <;> simp
    · simp only [movRows, List.any_cons]
      rw [row_encode_isSome _ _ _ _ (hdm _ _), rexInfo_reg_mem, moffsRows_any]
      have hi := moffsAddr_inScope val s md
      simp only [rexOk, RegOrMem.inScope, RegOrMem.ok, RegOrMem.needsRex, RegOrMem.isHigh, isMem, moffsOk]
      revert hi
      cases (moffsAddr val s md).isSome <;> cases md.inScope <;> cases md.ok val <;> cases md.needsRex <;>
        cases s.needsRex <;> cases s.isHigh <;> cases w <;> simp
    · simp [movRows, isMem]
  · rw [isEncodable_mov_imm]
    simp only [movRows]
    have hgen : ∀ form bs,
        ((row w form [.ofRm dst, .imm bs]).encode val false).isSome =
          (dst.inScope && dst.ok val && rexOk w dst.needsRex dst.isHigh) := by
      intro form bs
      rw [row_encode_isSome _ _ _ _ (by simp [Place.disjoint, Place.usesR, Place.usesB]), rexInfo_ofRm_imm]
      simp only [rexOk]
      cases dst.inScope <;> cases dst.ok val <;> cases dst.needsRex <;> cases dst.isHigh <;> cases w <;> rfl
    generalize hc : val c = v
    try simp only [Option.isSome_some]
    have hi := immFields_isSome w v
    rcases dst with d | m
    · have hop : ∀ form bs,
          ((row w form [.ofOpReg d, .imm bs]).encode val false).isSome =
            rexOk w d.needsRex d.isHigh := by
        intro form bs
        rw [row_encode_isSome _ _ _ _ (by simp [Place.disjoint, Place.usesR, Place.usesB]), rexInfo_opReg,
          rexInfo_imm]
        simp only [rexOk]
        cases d.needsRex <;> cases d.isHigh <;> cases w <;> rfl
      cases hf : immFields w v with
      | none =>
        rw [hf] at hi
        cases w <;> simp_all (config := {decide := true}) [isMem, RegOrMem.inScope, RegOrMem.ok, RegOrMem.needsRex,
          RegOrMem.isHigh, Option.toList]
      | some sf =>
        rw [hf] at hi
        cases w <;> simp_all (config := {decide := true}) [isMem, RegOrMem.inScope, RegOrMem.ok, RegOrMem.needsRex,
          RegOrMem.isHigh, Option.toList]
    · cases hf : immFields w v with
      | none =>
        rw [hf] at hi
        cases w <;> simp_all (config := {decide := true}) [isMem]
      | some sf =>
        rw [hf] at hi
        cases w <;> simp_all (config := {decide := true}) [isMem, Bool.or_assoc]

/-- A register of 16 or 64 bits is never `ah`..`dh`. -/
theorem Reg.isHigh_wide {w} (r : Reg w) (hw : (w == .W64 || w == .W16) = true) : r.isHigh = false := by
  cases r with
  | low => rfl
  | _ => exact absurd hw (by decide)

/-- `push` and `pop` from or to a register or memory, at 16 or 64 bits. -/
theorem stack_rm_encodable {w} (val : Val) (hw : (w == .W64 || w == .W16) = true) (o : RegOrMem w)
    (fr fm form : FormName) :
    ((match o with
      | .reg r => [row64 w fr [.ofOpReg r], row64 w form [.ofRm (.reg r)]]
      | .mem m => [row64 w fm [.rmMem m]]).any fun r => (r.encode val false).isSome) =
      (o.inScope && o.ok val) := by
  rcases o with r | m
  · simp only [List.any_cons, List.any_nil, Bool.or_false]
    rw [row64_encode_isSome _ _ _ _ (by simp),
      row64_encode_isSome _ _ _ _ (by simp [Place.disjoint, Place.usesB]),
      rexInfo_opReg, rexInfo_ofRm]
    simp [rexInfo, RegOrMem.inScope, RegOrMem.ok, RegOrMem.isHigh, Reg.isHigh_wide r hw]
  · simp only [List.any_cons, List.any_nil, Bool.or_false]
    rw [row64_encode_isSome _ _ _ _ (by simp [Place.disjoint, Place.usesR, Place.usesB]),
      show (Place.rmMem m) = Place.ofRm (.mem m : RegOrMem w) from rfl, rexInfo_ofRm]
    simp only [RegOrMem.inScope, RegOrMem.ok, RegOrMem.isHigh]
    by_cases h1 : m.inScope = true <;> by_cases h2 : m.ok val = true <;> simp [h1, h2]

theorem push_encodable (w : Width) (src : Operand w) (val : Val) :
    (encodings (.regular .W64 w (.push src)) val).isEmpty =
      !((Instr.regular .W64 w (.push src)).inScope && (Instr.regular .W64 w (.push src)).isEncodable val) := by
  rw [encodings_isEmpty, rows_push, inScope_push]
  by_cases hw : (w == .W64 || w == .W16) = true
  · have hacc : ∀ form bs, ((row64 w form [.imm bs]).encode val false).isSome = true := by
      intro form bs
      rw [row64_encode_isSome _ _ _ _ (by simp), rexInfo_imm]; rfl
    rcases src with o | c
    · have h := stack_rm_encodable val hw o .PUSH_GPRv_50_0 .PUSH_MEMv .PUSH_GPRv_FFr6
      rw [isEncodable_push_rm]
      rcases o with r | m <;> simp only [pushRows, hw, Bool.not_true, Bool.false_eq_true, ite_false,
        Bool.true_and] at h ⊢ <;> rw [h]
    · rw [isEncodable_push_imm]
      simp only [pushRows, hw, Bool.not_true, Bool.false_eq_true, ite_false, Bool.true_and]
      generalize hc : val c = v
      have hi := immFields_isSome w v
      try simp only [Option.bind_some]
      cases hf : immFields w v with
      | none => rw [hf] at hi; simp [← hi]
      | some sf =>
        obtain ⟨short, full⟩ := sf
        rw [hf] at hi
        simp only [Option.isSome_some] at hi
        rw [← hi]
        cases short <;> simp [Option.toList, hacc]
  · simp only [Bool.not_eq_true] at hw
    rcases src with o | c <;> simp [pushRows, isEncodable_push_rm, isEncodable_push_imm, hw]

theorem pop_encodable (w : Width) (dst : Dst w) (val : Val) :
    (encodings (.regular .W64 w (.pop dst)) val).isEmpty =
      !((Instr.regular .W64 w (.pop dst)).inScope && (Instr.regular .W64 w (.pop dst)).isEncodable val) := by
  rw [encodings_isEmpty, rows_pop, inScope_pop, isEncodable_pop]
  by_cases hw : (w == .W64 || w == .W16) = true
  · have h := stack_rm_encodable val hw dst .POP_GPRv_58_0 .POP_MEMv .POP_GPRv_8F
    rcases dst with r | m <;> simp only [popRows, hw, Bool.not_true, Bool.false_eq_true, ite_false,
      Bool.true_and] at h ⊢ <;> rw [h]
  · simp only [Bool.not_eq_true] at hw
    simp [popRows, hw]

theorem branch_encodable (w : Width) (call : Bool) (t : RelRegOrMem) (val : Val) (mk : RelRegOrMem → Operation w)
    (hrows : rows (.regular .W64 w (mk t)) val = branchRows val call t)
    (hscope : (Instr.regular .W64 w (mk t)).inScope = t.inScope)
    (henc : (Instr.regular .W64 w (mk t)).isEncodable val = t.ok val) :
    (encodings (.regular .W64 w (mk t)) val).isEmpty =
      !((Instr.regular .W64 w (mk t)).inScope && (Instr.regular .W64 w (mk t)).isEncodable val) := by
  rw [encodings_isEmpty, hrows, hscope, henc]
  have hrow : ∀ form (bs : List UInt8), ((row0 form [.imm bs]).encode val false).isSome = true := by
    intro form bs
    rw [row0_encode_isSome _ _ _ (by simp), rexInfo_imm]; rfl
  rcases t with c | r | m
  · simp only [branchRows, RelRegOrMem.inScope, RelRegOrMem.ok, Bool.true_and]
    generalize val c = rel
    try simp only
    by_cases h32 : fitsSigned 32 rel.toInt = true
    · split <;> simp [h32, hrow]
    · have h8 : fitsSigned 8 rel.toInt = false := by
        revert h32; simp only [fitsSigned, decide_eq_true_eq, decide_eq_false_iff_not]; omega
      simp [h32, h8]
  · simp only [branchRows, List.any_cons, List.any_nil, Bool.or_false, RelRegOrMem.inScope, RelRegOrMem.ok]
    rw [row64_encode_isSome _ _ _ _ (by simp [Place.disjoint, Place.usesB]), rexInfo_ofRm]
    simp [RegOrMem.inScope, RegOrMem.ok, RegOrMem.isHigh, Reg.isHigh_wide r rfl]
  · simp only [branchRows, List.any_cons, List.any_nil, Bool.or_false, RelRegOrMem.inScope, RelRegOrMem.ok]
    rw [row64_encode_isSome _ _ _ _ (by simp [Place.disjoint, Place.usesR, Place.usesB]),
      show (Place.rmMem m) = Place.ofRm (.mem m : RegOrMem .W64) from rfl, rexInfo_ofRm]
    simp only [RegOrMem.inScope, RegOrMem.ok, RegOrMem.isHigh]
    by_cases h1 : m.inScope = true <;> by_cases h2 : m.ok val = true <;> simp [h1, h2]

theorem pshufb_encodable (aw : AvxWidth) (dst : AvxDst aw) (src : AvxRegOrMem aw) (val : Val) :
    (encodings (.avx .W64 aw (.pshufb dst src)) val).isEmpty =
      !((Instr.avx .W64 aw (.pshufb dst src)).inScope && (Instr.avx .W64 aw (.pshufb dst src)).isEncodable val) :=
  ps_encodable _ _ aw dst src val _ rfl (by rcases aw with _ | _ | _ <;> rcases dst with (d | d | d) | md <;> rfl)

theorem punpckl_encodable (n : Width) (aw : AvxWidth) (dst : AvxDst aw) (src : AvxRegOrMem aw) (val : Val) :
    (encodings (.avx .W64 aw (.punpckl n dst src)) val).isEmpty =
      !((Instr.avx .W64 aw (.punpckl n dst src)).inScope && (Instr.avx .W64 aw (.punpckl n dst src)).isEncodable val) :=
  ps_encodable (punpckForm false n false) (punpckForm false n true) aw dst src val _ rfl
    (by rcases aw with _ | _ | _ <;> rcases dst with (d | d | d) | md <;> rfl)

theorem punpckh_encodable (n : Width) (aw : AvxWidth) (dst : AvxDst aw) (src : AvxRegOrMem aw) (val : Val) :
    (encodings (.avx .W64 aw (.punpckh n dst src)) val).isEmpty =
      !((Instr.avx .W64 aw (.punpckh n dst src)).inScope && (Instr.avx .W64 aw (.punpckh n dst src)).isEncodable val) :=
  ps_encodable (punpckForm true n false) (punpckForm true n true) aw dst src val _ rfl
    (by rcases aw with _ | _ | _ <;> rcases dst with (d | d | d) | md <;> rfl)

/-- An instruction with no rows that is not encodable has no encodings, as it should. -/
theorem encodings_nil (i : Instr) (val : Val) (hr : rows i val = []) (he : i.isEncodable val = false) :
    (encodings i val).isEmpty = !(i.inScope && i.isEncodable val) := by
  simp [encodings, hr, he]

theorem sha256msg1_encodable (aw : AvxWidth) (dst : AvxDst .W128) (src : AvxRegOrMem .W128) (val : Val) :
    (encodings (.avx .W64 aw (.sha256msg1 dst src)) val).isEmpty =
      !((Instr.avx .W64 aw (.sha256msg1 dst src)).inScope && (Instr.avx .W64 aw (.sha256msg1 dst src)).isEncodable val) := by
  cases aw
  case W128 => exact ps_encodable _ _ .W128 dst src val _ rfl (by rcases dst with (d | d | d) | md <;> rfl)
  all_goals exact encodings_nil _ _ rfl rfl

theorem sha256msg2_encodable (aw : AvxWidth) (dst : AvxDst .W128) (src : AvxRegOrMem .W128) (val : Val) :
    (encodings (.avx .W64 aw (.sha256msg2 dst src)) val).isEmpty =
      !((Instr.avx .W64 aw (.sha256msg2 dst src)).inScope && (Instr.avx .W64 aw (.sha256msg2 dst src)).isEncodable val) := by
  cases aw
  case W128 => exact ps_encodable _ _ .W128 dst src val _ rfl (by rcases dst with (d | d | d) | md <;> rfl)
  all_goals exact encodings_nil _ _ rfl rfl

theorem sha256rnds2_encodable (aw : AvxWidth) (dst : AvxDst .W128) (src : AvxRegOrMem .W128) (val : Val) :
    (encodings (.avx .W64 aw (.sha256rnds2 dst src)) val).isEmpty =
      !((Instr.avx .W64 aw (.sha256rnds2 dst src)).inScope && (Instr.avx .W64 aw (.sha256rnds2 dst src)).isEncodable val) := by
  cases aw
  case W128 => exact ps_encodable _ _ .W128 dst src val _ rfl (by rcases dst with (d | d | d) | md <;> rfl)
  all_goals exact encodings_nil _ _ rfl rfl

/-- A `vexRow` with a register in `ModRM.reg` and a register in `ModRM.r/m` always encodes: a VEX
prefix has no REX restriction. -/
theorem vexRow_rr_isSome (val : Val) (form : FormName) (vvvv a b : Nat) (hd : form.digits = []) :
    ((vexRow form vvvv [.reg a false false, .rmReg b false false]).encode val false).isSome = true := by
  simp [Row.encode, vexRow, hd, List.foldlM, Place.apply, Fields.finish, Fields.rex?]

/-- A `vexRow` with a register in `ModRM.reg` and memory in `ModRM.r/m` encodes exactly when the
memory operand does. -/
theorem vexRow_rm_isSome (val : Val) (form : FormName) (vvvv a : Nat) (m : AddrExpr) (hd : form.digits = []) :
    ((vexRow form vvvv [.reg a false false, .rmMem m]).encode val false).isSome = (m.inScope && m.ok val) := by
  rw [← memFields_isSome val false m]
  cases hm : memFields val false m <;>
    simp [Row.encode, vexRow, hd, List.foldlM, Place.apply, Fields.finish, Fields.rex?, hm]

theorem vexMovRows_encodable (x y : VexMov) (aw : AvxWidth) (dst : AvxDst aw) (src : AvxRegOrMem aw) (val : Val)
    (i : Instr) (hrows : rows i val = VexMov.rows x y aw dst src)
    (hok : (i.inScope && i.isEncodable val) = (dst.inScope && src.inScope && vexMovOk val aw dst src))
    (hx : x.rrLoad.digits = [] ∧ x.rrStore.digits = [] ∧ x.load.digits = [] ∧ x.store.digits = [])
    (hy : y.rrLoad.digits = [] ∧ y.rrStore.digits = [] ∧ y.load.digits = [] ∧ y.store.digits = []) :
    (encodings i val).isEmpty = !(i.inScope && i.isEncodable val) := by
  rw [encodings_isEmpty, hrows, hok]
  rcases aw with _ | _ | _ <;> rcases dst with (d | d | d) | md <;> rcases src with (s | s | s) | ms <;>
    simp only [VexMov.rows, VexMov.rowsRR, VexMov.rowsLoad, VexMov.rowsStore, vexMovOk, AvxRegOrMem.inScope] <;>
    (try rfl) <;> (try simp; done)
  all_goals first
    | (by_cases hd : d.num < 16 <;> by_cases hs : s.num < 16 <;>
        simp [hd, hs, vexRow_rr_isSome, hx.1, hx.2.1, hy.1, hy.2.1])
    | (by_cases hd : d.num < 16 <;>
        simp [hd, vexRow_rm_isSome, hx.2.2.1, hy.2.2.1, Bool.and_comm])
    | (by_cases hs : s.num < 16 <;>
        simp [hs, vexRow_rm_isSome, hx.2.2.2, hy.2.2.2, Bool.and_comm])

/-! EVEX rows (`evexRow`): registers always encode; a memory operand (`Place.rmMemN`) exactly
when `memFields` does (`memFieldsN_isSome`). -/

theorem evexRow_rr_isSome (val : Val) (form : FormName) (vvvv a b : Nat) (ps : List Place) (hd : form.digits = [])
    (hps : ps = [] ∨ ∃ bs, ps = [.imm bs]) :
    ((evexRow form vvvv ([.reg a false false, .rmReg b false false] ++ ps)).encode val false).isSome = true := by
  rcases hps with rfl | ⟨bs, rfl⟩ <;>
    simp [Row.encode, evexRow, hd, List.foldlM, Place.apply, Fields.finish, Fields.rex?]

theorem evexRow_rm_isSome (val : Val) (form : FormName) (vvvv a k : Nat) (m : AddrExpr) (ps : List Place)
    (hd : form.digits = []) (hps : ps = [] ∨ ∃ bs, ps = [.imm bs]) :
    ((evexRow form vvvv ([.reg a false false, .rmMemN m k] ++ ps)).encode val false).isSome = (m.inScope && m.ok val) := by
  rw [← memFields_isSome val false m, ← memFieldsN_isSome val false k m]
  rcases hps with rfl | ⟨bs, rfl⟩ <;>
  cases hm : memFieldsN val false k m <;>
    simp [Row.encode, evexRow, hd, List.foldlM, Place.apply, Fields.finish, Fields.rex?, hm]

theorem evexRow_ri_isSome (val : Val) (form : FormName) (vvvv b n : Nat) (bs : List UInt8)
    (hd : form.digits = [.digit n]) :
    ((evexRow form vvvv [.rmReg b false false, .imm bs]).encode val false).isSome = true := by
  simp [Row.encode, evexRow, hd, List.foldlM, Place.apply, Fields.finish, Fields.rex?]

theorem evexRow_mi_isSome (val : Val) (form : FormName) (vvvv k n : Nat) (m : AddrExpr) (bs : List UInt8)
    (hd : form.digits = [.digit n]) :
    ((evexRow form vvvv [.rmMemN m k, .imm bs]).encode val false).isSome = (m.inScope && m.ok val) := by
  rw [← memFields_isSome val false m, ← memFieldsN_isSome val false k m]
  cases hm : memFieldsN val false k m <;>
    simp [Row.encode, evexRow, hd, List.foldlM, Place.apply, Fields.finish, Fields.rex?, hm]

theorem evexRow_rr_isSome0 (val : Val) (form : FormName) (vvvv a b : Nat) (hd : form.digits = []) :
    ((evexRow form vvvv [.reg a false false, .rmReg b false false]).encode val false).isSome = true :=
  evexRow_rr_isSome val form vvvv a b [] hd (.inl rfl)

theorem evexRow_rm_isSome0 (val : Val) (form : FormName) (vvvv a k : Nat) (m : AddrExpr) (hd : form.digits = []) :
    ((evexRow form vvvv [.reg a false false, .rmMemN m k]).encode val false).isSome = (m.inScope && m.ok val) :=
  evexRow_rm_isSome val form vvvv a k m [] hd (.inl rfl)

theorem vmovIn_encodable (aw : AvxWidth) (n : Width) (d : AvxReg aw) (src : RegOrMem n) (val : Val) :
    (encodings (.avx .W64 aw (.vmovIn n d src)) val).isEmpty =
      !((Instr.avx .W64 aw (.vmovIn n d src)).inScope && (Instr.avx .W64 aw (.vmovIn n d src)).isEncodable val) := by
  cases aw <;>
  rw [encodings_isEmpty, show rows (.avx .W64 _ (.vmovIn n d src)) val = vmovInRows _ n d src from rfl,
    show (Instr.avx .W64 _ (.vmovIn n d src)).inScope = src.inScope from rfl,
    show (Instr.avx .W64 _ (.vmovIn n d src)).isEncodable val = vmovGprOk val _ n d src from rfl] <;>
  rcases d with d | d | d <;> rcases src with (⟨r⟩ | _ | _ | _ | _) | m <;> (try cases n) <;>
    simp only [vmovInRows, vmovGprOk, RegOrMem.inScope] <;> (try rfl)
  all_goals by_cases hd : d.num < 16 <;>
    simp [hd, vexRow_rr_isSome val .VMOVD_XMMdq_GPR32d_1 0 _ _ rfl, vexRow_rr_isSome val .VMOVQ_XMMdq_GPR64q 0 _ _ rfl, vexRow_rm_isSome val .VMOVD_XMMdq_MEMd_1 0 _ _ rfl, vexRow_rm_isSome val .VMOVQ_XMMdq_MEMq_7E_1 0 _ _ rfl,
      evexRow_rr_isSome0 val .VMOVD_XMMu32_GPR32u32_AVX512_1 0 _ _ rfl,
      evexRow_rr_isSome0 val .VMOVQ_XMMu64_GPR64u64_AVX512 0 _ _ rfl,
      evexRow_rm_isSome0 val .VMOVD_XMMu32_MEMu32_AVX512_1 0 _ _ _ rfl,
      evexRow_rm_isSome0 val .VMOVQ_XMMu64_MEMu64_AVX512_0 0 _ _ _ rfl, Place.evexMem,
      Bool.and_comm]

theorem vmovOut_encodable (aw : AvxWidth) (n : Width) (dst : Dst n) (s : AvxReg aw) (val : Val) :
    (encodings (.avx .W64 aw (.vmovOut n dst s)) val).isEmpty =
      !((Instr.avx .W64 aw (.vmovOut n dst s)).inScope && (Instr.avx .W64 aw (.vmovOut n dst s)).isEncodable val) := by
  cases aw <;>
  rw [encodings_isEmpty, show rows (.avx .W64 _ (.vmovOut n dst s)) val = vmovOutRows _ n dst s from rfl,
    show (Instr.avx .W64 _ (.vmovOut n dst s)).inScope = dst.inScope from rfl,
    show (Instr.avx .W64 _ (.vmovOut n dst s)).isEncodable val = vmovGprOk val _ n s dst from rfl] <;>
  rcases s with s | s | s <;> rcases dst with (⟨r⟩ | _ | _ | _ | _) | m <;> (try cases n) <;>
    simp only [vmovOutRows, vmovGprOk, RegOrMem.inScope] <;> (try rfl)
  all_goals by_cases hs : s.num < 16 <;>
    simp [hs, vexRow_rr_isSome val .VMOVD_GPR32d_XMMd_1 0 _ _ rfl, vexRow_rr_isSome val .VMOVQ_GPR64q_XMMq 0 _ _ rfl, vexRow_rm_isSome val .VMOVD_MEMd_XMMd_1 0 _ _ rfl, vexRow_rm_isSome val .VMOVQ_MEMq_XMMq_D6_1 0 _ _ rfl,
      evexRow_rr_isSome0 val .VMOVD_GPR32u32_XMMu32_AVX512_1 0 _ _ rfl,
      evexRow_rr_isSome0 val .VMOVQ_GPR64u64_XMMu64_AVX512 0 _ _ rfl,
      evexRow_rm_isSome0 val .VMOVD_MEMu32_XMMu32_AVX512_1 0 _ _ _ rfl,
      evexRow_rm_isSome0 val .VMOVQ_MEMu64_XMMu64_AVX512_0 0 _ _ _ rfl, Place.evexMem,
      Bool.and_comm]

theorem vmovq_encodable (aw : AvxWidth) (d s : AvxReg aw) (val : Val) :
    (encodings (.avx .W64 aw (.vmovq d s)) val).isEmpty =
      !((Instr.avx .W64 aw (.vmovq d s)).inScope && (Instr.avx .W64 aw (.vmovq d s)).isEncodable val) := by
  cases aw <;>
  rw [encodings_isEmpty, show rows (.avx .W64 _ (.vmovq d s)) val = vmovqRows _ d s from rfl,
    show (Instr.avx .W64 _ (.vmovq d s)).inScope = true from rfl,
    show (Instr.avx .W64 _ (.vmovq d s)).isEncodable val = vmovqOk _ d s from rfl] <;>
  rcases d with d | d | d <;> rcases s with s | s | s <;> simp only [vmovqRows, vmovqOk] <;> (try rfl)
  by_cases hd : d.num < 16 <;> by_cases hs : s.num < 16 <;>
    simp [hd, hs, vexRow_rr_isSome val .VMOVQ_XMMdq_XMMq_7E 0 _ _ rfl, vexRow_rr_isSome val .VMOVQ_XMMdq_XMMq_D6 0 _ _ rfl,
      evexRow_rr_isSome0 val .VMOVQ_XMMu64_XMMu64_AVX512_0 0 _ _ rfl]

theorem vpaddd_encodable (aw : AvxWidth) (dst : AvxDst aw) (a b : AvxRegOrMem aw) (val : Val) :
    (encodings (.avx .W64 aw (.vpadd .W32 dst a b)) val).isEmpty =
      !((Instr.avx .W64 aw (.vpadd .W32 dst a b)).inScope && (Instr.avx .W64 aw (.vpadd .W32 dst a b)).isEncodable val) := by
  rw [encodings_isEmpty, show rows (.avx .W64 aw (.vpadd .W32 dst a b)) val = vpadddRows aw dst a b from rfl,
    show (Instr.avx .W64 aw (.vpadd .W32 dst a b)).inScope = (dst.inScope && a.inScope && b.inScope) from rfl,
    show (Instr.avx .W64 aw (.vpadd .W32 dst a b)).isEncodable val = vpadddOk val aw dst a b by cases aw <;> rfl]
  have rr := fun f v x y hd => evexRow_rr_isSome0 val f v x y hd
  have rm := fun f v x k m hd => evexRow_rm_isSome0 val f v x k m hd
  have vx := fun v x y => vexRow_rr_isSome val .VPADDD_XMMdq_XMMdq_XMMdq v x y rfl
  have vy := fun v x y => vexRow_rr_isSome val .VPADDD_YMMqq_YMMqq_YMMqq v x y rfl
  have lx := fun v x m => vexRow_rm_isSome val .VPADDD_XMMdq_XMMdq_MEMdq v x m rfl
  have ly := fun v x m => vexRow_rm_isSome val .VPADDD_YMMqq_YMMqq_MEMqq v x m rfl
  rcases aw with _ | _ | _ <;> rcases dst with (d | d | d) | md <;> rcases a with (x | x | x) | ma <;>
    rcases b with (y | y | y) | mb <;>
    simp only [vpadddOk, AvxRegOrMem.inScope, Bool.true_and, Bool.and_true, Bool.and_false]
  all_goals first
    | (simp only [vpadddRows, vpadddVexRows, vpadddEvexRows]; rfl)
    | (by_cases hd : d.num < 16 <;> by_cases hx : x.num < 16 <;> by_cases hy : y.num < 16 <;>
        simp [vpadddRows, vpadddVexRows, vpadddEvexRows, byWidth, AvxReg.base, hd, hx, hy, vx, vy,
          rr _ _ _ _ (rfl : FormName.digits .VPADDD_XMMu32_MASKmskw_XMMu32_XMMu32_AVX512_MASK = []),
          rr _ _ _ _ (rfl : FormName.digits .VPADDD_YMMu32_MASKmskw_YMMu32_YMMu32_AVX512_MASK = []),
          rr _ _ _ _ (rfl : FormName.digits .VPADDD_ZMMu32_MASKmskw_ZMMu32_ZMMu32_AVX512_MASK = []),
          ← Option.not_isSome])
    | (by_cases hd : d.num < 16 <;> by_cases hx : x.num < 16 <;>
        simp [vpadddRows, vpadddVexRows, vpadddEvexRows, byWidth, AvxReg.base, Place.evexMem, hd, hx, lx, ly,
          rm _ _ _ _ _ (rfl : FormName.digits .VPADDD_XMMu32_MASKmskw_XMMu32_MEMu32_AVX512_MASK = []),
          rm _ _ _ _ _ (rfl : FormName.digits .VPADDD_YMMu32_MASKmskw_YMMu32_MEMu32_AVX512_MASK = []),
          rm _ _ _ _ _ (rfl : FormName.digits .VPADDD_ZMMu32_MASKmskw_ZMMu32_MEMu32_AVX512_MASK = []),
          Bool.and_comm, ← Option.not_isSome])

/-- A `vexRow` with a register in `ModRM.r/m` and an immediate always encodes. -/
theorem vexRow_ri_isSome (val : Val) (form : FormName) (vvvv b : Nat) (bs : List UInt8) (n : Nat)
    (hd : form.digits = [.digit n]) :
    ((vexRow form vvvv [.rmReg b false false, .imm bs]).encode val false).isSome = true := by
  simp [Row.encode, vexRow, hd, List.foldlM, Place.apply, Fields.finish, Fields.rex?]

theorem vzeroupper_encodable (aw : AvxWidth) (val : Val) :
    (encodings (.avx .W64 aw .vzeroupper) val).isEmpty =
      !((Instr.avx .W64 aw .vzeroupper).inScope && (Instr.avx .W64 aw .vzeroupper).isEncodable val) := by
  cases aw <;>
  rw [encodings_isEmpty, show rows (.avx .W64 _ .vzeroupper) val = [vexRow .VZEROUPPER 0 []] from rfl,
    show (Instr.avx .W64 _ .vzeroupper).inScope = true from rfl,
    show (Instr.avx .W64 _ .vzeroupper).isEncodable val = true from rfl] <;>
  simp [Row.encode, vexRow, FormName.digits, form_encoding, List.foldlM, Fields.finish, Fields.rex?]

/-- `vmovdqu` (`vmovdquRows`), as `vmovups_encodable`. -/
theorem vmovdqu_encodable (aw : AvxWidth) (dst : AvxDst aw) (src : AvxRegOrMem aw) (val : Val) :
    (encodings (.avx .W64 aw (.vmovdqu dst src)) val).isEmpty =
      !((Instr.avx .W64 aw (.vmovdqu dst src)).inScope && (Instr.avx .W64 aw (.vmovdqu dst src)).isEncodable val) := by
  rw [encodings_isEmpty, show rows (.avx .W64 aw (.vmovdqu dst src)) val = vmovdquRows aw dst src from rfl,
    show (Instr.avx .W64 aw (.vmovdqu dst src)).inScope = (dst.inScope && src.inScope) from rfl,
    show (Instr.avx .W64 aw (.vmovdqu dst src)).isEncodable val = evexMovOk val aw dst src by
      cases aw <;> rfl]
  have rr := fun f v a b hd => evexRow_rr_isSome val f v a b [] hd (.inl rfl)
  have rm := fun f v a k m hd => evexRow_rm_isSome val f v a k m [] hd (.inl rfl)
  simp only [List.append_nil] at rr rm
  have hdig : ∀ aw, (EvexMov.vmovdqu32 aw).rrLoad.digits = [] ∧ (EvexMov.vmovdqu32 aw).load.digits = [] ∧
      (EvexMov.vmovdqu32 aw).store.digits = [] := fun aw => by cases aw <;> exact ⟨rfl, rfl, rfl⟩
  have erl := fun a b => rr (EvexMov.vmovdqu32 aw).rrLoad 0 a b (hdig aw).1
  have elo := fun a m => rm (EvexMov.vmovdqu32 aw).load 0 a (EvexMov.vmovdqu32 aw).load.encoding.disp8n m (hdig aw).2.1
  have est := fun a m => rm (EvexMov.vmovdqu32 aw).store 0 a (EvexMov.vmovdqu32 aw).store.encoding.disp8n m (hdig aw).2.2
  have vx := fun a b => vexRow_rr_isSome val .VMOVDQU_XMMdq_XMMdq_6F 0 a b rfl
  have vy := fun a b => vexRow_rr_isSome val .VMOVDQU_YMMqq_YMMqq_6F 0 a b rfl
  have lx := fun a m => vexRow_rm_isSome val .VMOVDQU_XMMdq_MEMdq 0 a m rfl
  have ly := fun a m => vexRow_rm_isSome val .VMOVDQU_YMMqq_MEMqq 0 a m rfl
  have sx := fun a m => vexRow_rm_isSome val .VMOVDQU_MEMdq_XMMdq 0 a m rfl
  have sy := fun a m => vexRow_rm_isSome val .VMOVDQU_MEMqq_YMMqq 0 a m rfl
  rcases aw with _ | _ | _ <;> rcases dst with (d | d | d) | md <;> rcases src with (s | s | s) | ms <;>
    simp only [evexMovOk, AvxRegOrMem.inScope, Bool.true_and, Bool.and_true, Bool.and_false]
  all_goals first
    | (simp only [vmovdquRows, VexMov.rows, EvexMov.rows]; rfl)
    | (by_cases hd : d.num < 16 <;> by_cases hs : s.num < 16 <;>
        simp [vmovdquRows, VexMov.rows, VexMov.rowsRR, EvexMov.rows, AvxReg.base, hd, hs, vx, vy, erl,
          VexMov.vmovdqu128, VexMov.vmovdqu256, FormName.digits, form_encoding, ← Option.not_isSome])
    | (by_cases hd : d.num < 16 <;>
        simp [vmovdquRows, VexMov.rows, VexMov.rowsLoad, EvexMov.rows, AvxReg.base, Place.evexMem, hd,
          lx, ly, sx, sy, elo, est, VexMov.vmovdqu128, VexMov.vmovdqu256, FormName.digits, form_encoding, ← Option.not_isSome])
    | (by_cases hs : s.num < 16 <;>
        simp [vmovdquRows, VexMov.rows, VexMov.rowsStore, EvexMov.rows, AvxReg.base, Place.evexMem, hs,
          lx, ly, sx, sy, elo, est, VexMov.vmovdqu128, VexMov.vmovdqu256, FormName.digits, form_encoding,
          Bool.and_comm, ← Option.not_isSome])
    | simp [vmovdquRows, VexMov.rows, EvexMov.rows, AvxReg.base, Place.evexMem, erl, elo, est, (hdig _).2.1,
        Bool.and_comm]


theorem rows_mulx (w : Width) (hi lo : Reg w) (src : RegOrMem w) (val : Val) :
    rows (.regular .W64 w (.mulx hi lo src)) val = mulxRows w hi lo src := rfl

theorem inScope_mulx (w : Width) (hi lo : Reg w) (src : RegOrMem w) :
    (Instr.regular .W64 w (.mulx hi lo src)).inScope = src.inScope := rfl

theorem isEncodable_mulx (w : Width) (hi lo : Reg w) (src : RegOrMem w) (val : Val) :
    (Instr.regular .W64 w (.mulx hi lo src)).isEncodable val = ((w == .W32 || w == .W64) && src.ok val) := rfl

theorem mulxForm_digits (q m : Bool) : (mulxForm q m).digits = [] := by
  cases q <;> cases m <;> rfl

theorem mulx_encodable (w : Width) (hi lo : Reg w) (src : RegOrMem w) (val : Val) :
    (encodings (.regular .W64 w (.mulx hi lo src)) val).isEmpty =
      !((Instr.regular .W64 w (.mulx hi lo src)).inScope && (Instr.regular .W64 w (.mulx hi lo src)).isEncodable val) := by
  rw [encodings_isEmpty, rows_mulx, inScope_mulx, isEncodable_mulx]
  cases w
  case W8 | W16 => cases src.inScope <;> rfl
  all_goals
    have hb : (Width.W32 == Width.W32) = true ∧ (Width.W32 == Width.W64) = false ∧ (Width.W64 == Width.W64) = true ∧
        (Width.W64 == Width.W32) = false := ⟨rfl, rfl, rfl, rfl⟩
    cases hi with
    | low h _ =>
      cases lo with
      | low l _ =>
        rcases src with s | m
        · cases s with
          | low s _ =>
            simp (config := {decide := true}) [mulxRows, Place.ofReg, Place.ofRm, regNum, isMem,
              vexRow_rr_isSome _ _ _ _ _ (mulxForm_digits _ _), RegOrMem.inScope, RegOrMem.ok, hb]
        · simp (config := {decide := true}) [mulxRows, Place.ofReg, Place.ofRm, regNum, isMem,
            vexRow_rm_isSome _ _ _ _ _ (mulxForm_digits _ _), RegOrMem.inScope, RegOrMem.ok, hb]

theorem imm8Place_isSome (val : Val) (c : ConstExpr) : (imm8Place val c).isSome = imm8Ok val c := by
  simp only [imm8Place, imm8Ok]
  generalize val c = v
  by_cases hv : -128 ≤ v.toInt ∧ v.toInt < 256 <;> simp [hv]

theorem evexMov_encodable (f : AvxWidth → EvexMov) (aw : AvxWidth) (dst : AvxDst aw) (src : AvxRegOrMem aw)
    (val : Val) (i : Instr) (hrows : rows i val = EvexMov.rows f aw dst src)
    (hok : (i.inScope && i.isEncodable val) = (dst.inScope && src.inScope && evexMovOk val aw dst src))
    (hf : ∀ aw, (f aw).rrLoad.digits = [] ∧ (f aw).rrStore.digits = [] ∧ (f aw).load.digits = [] ∧
      (f aw).store.digits = []) :
    (encodings i val).isEmpty = !(i.inScope && i.isEncodable val) := by
  rw [encodings_isEmpty, hrows, hok]
  obtain ⟨h1, h2, h3, h4⟩ := hf aw
  rcases dst with d | md <;> rcases src with s | ms <;>
    simp only [EvexMov.rows, evexMovOk, AvxRegOrMem.inScope, Place.evexMem]
  · have := evexRow_rr_isSome val (f aw).rrLoad 0 d.base.num s.base.num [] h1 (.inl rfl)
    simp only [List.append_nil] at this
    simp [this]
  · have := evexRow_rm_isSome val (f aw).load 0 d.base.num (f aw).load.encoding.disp8n ms [] h3 (.inl rfl)
    simp only [List.append_nil] at this
    simp [this]
  · have := evexRow_rm_isSome val (f aw).store 0 s.base.num (f aw).store.encoding.disp8n md [] h4 (.inl rfl)
    simp only [List.append_nil] at this
    simp [this, Bool.and_comm]
  · simp

/-- `vmovups` (`vmovupsRows`): its VEX rows where they exist, its EVEX rows elsewhere; together they
encode what `evexMovOk` admits. -/
theorem vmovups_encodable (aw : AvxWidth) (dst : AvxDst aw) (src : AvxRegOrMem aw) (val : Val) :
    (encodings (.avx .W64 aw (.vmovups dst src)) val).isEmpty =
      !((Instr.avx .W64 aw (.vmovups dst src)).inScope && (Instr.avx .W64 aw (.vmovups dst src)).isEncodable val) := by
  rw [encodings_isEmpty, show rows (.avx .W64 aw (.vmovups dst src)) val = vmovupsRows aw dst src from rfl,
    show (Instr.avx .W64 aw (.vmovups dst src)).inScope = (dst.inScope && src.inScope) from rfl,
    show (Instr.avx .W64 aw (.vmovups dst src)).isEncodable val = evexMovOk val aw dst src by
      cases aw <;> rfl]
  have rr := fun f v a b hd => evexRow_rr_isSome val f v a b [] hd (.inl rfl)
  have rm := fun f v a k m hd => evexRow_rm_isSome val f v a k m [] hd (.inl rfl)
  simp only [List.append_nil] at rr rm
  have hdig : ∀ aw, (EvexMov.vmovups aw).rrLoad.digits = [] ∧ (EvexMov.vmovups aw).load.digits = [] ∧
      (EvexMov.vmovups aw).store.digits = [] := fun aw => by cases aw <;> exact ⟨rfl, rfl, rfl⟩
  have erl := fun a b => rr (EvexMov.vmovups aw).rrLoad 0 a b (hdig aw).1
  have elo := fun a m => rm (EvexMov.vmovups aw).load 0 a (EvexMov.vmovups aw).load.encoding.disp8n m (hdig aw).2.1
  have est := fun a m => rm (EvexMov.vmovups aw).store 0 a (EvexMov.vmovups aw).store.encoding.disp8n m (hdig aw).2.2
  have vx := fun a b => vexRow_rr_isSome val .VMOVUPS_XMMdq_XMMdq_10 0 a b rfl
  have vy := fun a b => vexRow_rr_isSome val .VMOVUPS_YMMqq_YMMqq_10 0 a b rfl
  have lx := fun a m => vexRow_rm_isSome val .VMOVUPS_XMMdq_MEMdq 0 a m rfl
  have ly := fun a m => vexRow_rm_isSome val .VMOVUPS_YMMqq_MEMqq 0 a m rfl
  have sx := fun a m => vexRow_rm_isSome val .VMOVUPS_MEMdq_XMMdq 0 a m rfl
  have sy := fun a m => vexRow_rm_isSome val .VMOVUPS_MEMqq_YMMqq 0 a m rfl
  rcases aw with _ | _ | _ <;> rcases dst with (d | d | d) | md <;> rcases src with (s | s | s) | ms <;>
    simp only [evexMovOk, AvxRegOrMem.inScope, Bool.true_and, Bool.and_true, Bool.and_false]
  all_goals first
    | (simp only [vmovupsRows, VexMov.rows, EvexMov.rows]; rfl)
    | (by_cases hd : d.num < 16 <;> by_cases hs : s.num < 16 <;>
        simp [vmovupsRows, VexMov.rows, VexMov.rowsRR, EvexMov.rows, AvxReg.base, hd, hs, vx, vy, erl,
          VexMov.vmovups128, VexMov.vmovups256, FormName.digits, form_encoding, ← Option.not_isSome])
    | (by_cases hd : d.num < 16 <;>
        simp [vmovupsRows, VexMov.rows, VexMov.rowsLoad, EvexMov.rows, AvxReg.base, Place.evexMem, hd,
          lx, ly, sx, sy, elo, est, VexMov.vmovups128, VexMov.vmovups256, FormName.digits, form_encoding, ← Option.not_isSome])
    | (by_cases hs : s.num < 16 <;>
        simp [vmovupsRows, VexMov.rows, VexMov.rowsStore, EvexMov.rows, AvxReg.base, Place.evexMem, hs,
          lx, ly, sx, sy, elo, est, VexMov.vmovups128, VexMov.vmovups256, FormName.digits, form_encoding,
          Bool.and_comm, ← Option.not_isSome])
    | simp [vmovupsRows, VexMov.rows, EvexMov.rows, AvxReg.base, Place.evexMem, erl, elo, est, (hdig _).2.1,
        Bool.and_comm]

/-- `vmovaps` (`vmovapsRows`), as `vmovups_encodable`. -/
theorem vmovaps_encodable (aw : AvxWidth) (dst : AvxDst aw) (src : AvxRegOrMem aw) (val : Val) :
    (encodings (.avx .W64 aw (.vmovaps dst src)) val).isEmpty =
      !((Instr.avx .W64 aw (.vmovaps dst src)).inScope && (Instr.avx .W64 aw (.vmovaps dst src)).isEncodable val) := by
  rw [encodings_isEmpty, show rows (.avx .W64 aw (.vmovaps dst src)) val = vmovapsRows aw dst src from rfl,
    show (Instr.avx .W64 aw (.vmovaps dst src)).inScope = (dst.inScope && src.inScope) from rfl,
    show (Instr.avx .W64 aw (.vmovaps dst src)).isEncodable val = evexMovOk val aw dst src by
      cases aw <;> rfl]
  have rr := fun f v a b hd => evexRow_rr_isSome val f v a b [] hd (.inl rfl)
  have rm := fun f v a k m hd => evexRow_rm_isSome val f v a k m [] hd (.inl rfl)
  simp only [List.append_nil] at rr rm
  have hdig : ∀ aw, (EvexMov.vmovaps aw).rrLoad.digits = [] ∧ (EvexMov.vmovaps aw).load.digits = [] ∧
      (EvexMov.vmovaps aw).store.digits = [] := fun aw => by cases aw <;> exact ⟨rfl, rfl, rfl⟩
  have erl := fun a b => rr (EvexMov.vmovaps aw).rrLoad 0 a b (hdig aw).1
  have elo := fun a m => rm (EvexMov.vmovaps aw).load 0 a (EvexMov.vmovaps aw).load.encoding.disp8n m (hdig aw).2.1
  have est := fun a m => rm (EvexMov.vmovaps aw).store 0 a (EvexMov.vmovaps aw).store.encoding.disp8n m (hdig aw).2.2
  have vx := fun a b => vexRow_rr_isSome val .VMOVAPS_XMMdq_XMMdq_28 0 a b rfl
  have vy := fun a b => vexRow_rr_isSome val .VMOVAPS_YMMqq_YMMqq_28 0 a b rfl
  have lx := fun a m => vexRow_rm_isSome val .VMOVAPS_XMMdq_MEMdq 0 a m rfl
  have ly := fun a m => vexRow_rm_isSome val .VMOVAPS_YMMqq_MEMqq 0 a m rfl
  have sx := fun a m => vexRow_rm_isSome val .VMOVAPS_MEMdq_XMMdq 0 a m rfl
  have sy := fun a m => vexRow_rm_isSome val .VMOVAPS_MEMqq_YMMqq 0 a m rfl
  rcases aw with _ | _ | _ <;> rcases dst with (d | d | d) | md <;> rcases src with (s | s | s) | ms <;>
    simp only [evexMovOk, AvxRegOrMem.inScope, Bool.true_and, Bool.and_true, Bool.and_false]
  all_goals first
    | (simp only [vmovapsRows, VexMov.rows, EvexMov.rows]; rfl)
    | (by_cases hd : d.num < 16 <;> by_cases hs : s.num < 16 <;>
        simp [vmovapsRows, VexMov.rows, VexMov.rowsRR, EvexMov.rows, AvxReg.base, hd, hs, vx, vy, erl,
          VexMov.vmovaps128, VexMov.vmovaps256, FormName.digits, form_encoding, ← Option.not_isSome])
    | (by_cases hd : d.num < 16 <;>
        simp [vmovapsRows, VexMov.rows, VexMov.rowsLoad, EvexMov.rows, AvxReg.base, Place.evexMem, hd,
          lx, ly, sx, sy, elo, est, VexMov.vmovaps128, VexMov.vmovaps256, FormName.digits, form_encoding, ← Option.not_isSome])
    | (by_cases hs : s.num < 16 <;>
        simp [vmovapsRows, VexMov.rows, VexMov.rowsStore, EvexMov.rows, AvxReg.base, Place.evexMem, hs,
          lx, ly, sx, sy, elo, est, VexMov.vmovaps128, VexMov.vmovaps256, FormName.digits, form_encoding,
          Bool.and_comm, ← Option.not_isSome])
    | simp [vmovapsRows, VexMov.rows, EvexMov.rows, AvxReg.base, Place.evexMem, erl, elo, est, (hdig _).2.1,
        Bool.and_comm]

/-- `vmovdqa` (`vmovdqaRows`), as `vmovups_encodable`, with `vmovdqa32` as its EVEX form. -/
theorem vmovdqa_encodable (aw : AvxWidth) (dst : AvxDst aw) (src : AvxRegOrMem aw) (val : Val) :
    (encodings (.avx .W64 aw (.vmovdqa dst src)) val).isEmpty =
      !((Instr.avx .W64 aw (.vmovdqa dst src)).inScope && (Instr.avx .W64 aw (.vmovdqa dst src)).isEncodable val) := by
  rw [encodings_isEmpty, show rows (.avx .W64 aw (.vmovdqa dst src)) val = vmovdqaRows aw dst src from rfl,
    show (Instr.avx .W64 aw (.vmovdqa dst src)).inScope = (dst.inScope && src.inScope) from rfl,
    show (Instr.avx .W64 aw (.vmovdqa dst src)).isEncodable val = evexMovOk val aw dst src by
      cases aw <;> rfl]
  have rr := fun f v a b hd => evexRow_rr_isSome val f v a b [] hd (.inl rfl)
  have rm := fun f v a k m hd => evexRow_rm_isSome val f v a k m [] hd (.inl rfl)
  simp only [List.append_nil] at rr rm
  have hdig : ∀ aw, (EvexMov.vmovdqa32 aw).rrLoad.digits = [] ∧ (EvexMov.vmovdqa32 aw).load.digits = [] ∧
      (EvexMov.vmovdqa32 aw).store.digits = [] := fun aw => by cases aw <;> exact ⟨rfl, rfl, rfl⟩
  have erl := fun a b => rr (EvexMov.vmovdqa32 aw).rrLoad 0 a b (hdig aw).1
  have elo := fun a m => rm (EvexMov.vmovdqa32 aw).load 0 a (EvexMov.vmovdqa32 aw).load.encoding.disp8n m (hdig aw).2.1
  have est := fun a m => rm (EvexMov.vmovdqa32 aw).store 0 a (EvexMov.vmovdqa32 aw).store.encoding.disp8n m (hdig aw).2.2
  have vx := fun a b => vexRow_rr_isSome val .VMOVDQA_XMMdq_XMMdq_6F 0 a b rfl
  have vy := fun a b => vexRow_rr_isSome val .VMOVDQA_YMMqq_YMMqq_6F 0 a b rfl
  have lx := fun a m => vexRow_rm_isSome val .VMOVDQA_XMMdq_MEMdq 0 a m rfl
  have ly := fun a m => vexRow_rm_isSome val .VMOVDQA_YMMqq_MEMqq 0 a m rfl
  have sx := fun a m => vexRow_rm_isSome val .VMOVDQA_MEMdq_XMMdq 0 a m rfl
  have sy := fun a m => vexRow_rm_isSome val .VMOVDQA_MEMqq_YMMqq 0 a m rfl
  rcases aw with _ | _ | _ <;> rcases dst with (d | d | d) | md <;> rcases src with (s | s | s) | ms <;>
    simp only [evexMovOk, AvxRegOrMem.inScope, Bool.true_and, Bool.and_true, Bool.and_false]
  all_goals first
    | (simp only [vmovdqaRows, VexMov.rows, EvexMov.rows]; rfl)
    | (by_cases hd : d.num < 16 <;> by_cases hs : s.num < 16 <;>
        simp [vmovdqaRows, VexMov.rows, VexMov.rowsRR, EvexMov.rows, AvxReg.base, hd, hs, vx, vy, erl,
          VexMov.vmovdqa128, VexMov.vmovdqa256, FormName.digits, form_encoding, ← Option.not_isSome])
    | (by_cases hd : d.num < 16 <;>
        simp [vmovdqaRows, VexMov.rows, VexMov.rowsLoad, EvexMov.rows, AvxReg.base, Place.evexMem, hd,
          lx, ly, sx, sy, elo, est, VexMov.vmovdqa128, VexMov.vmovdqa256, FormName.digits, form_encoding, ← Option.not_isSome])
    | (by_cases hs : s.num < 16 <;>
        simp [vmovdqaRows, VexMov.rows, VexMov.rowsStore, EvexMov.rows, AvxReg.base, Place.evexMem, hs,
          lx, ly, sx, sy, elo, est, VexMov.vmovdqa128, VexMov.vmovdqa256, FormName.digits, form_encoding,
          Bool.and_comm, ← Option.not_isSome])
    | simp [vmovdqaRows, VexMov.rows, EvexMov.rows, AvxReg.base, Place.evexMem, erl, elo, est, (hdig _).2.1,
        Bool.and_comm]

theorem rows_shiftx (op : ShiftX) (w : Width) (d : Reg w) (src : RegOrMem w) (cnt : Reg w) (val : Val)
    (i : Instr) (hi : i = .regular .W64 w (.shlx d src cnt) ∧ op = .shlx ∨
      i = .regular .W64 w (.shrx d src cnt) ∧ op = .shrx ∨ i = .regular .W64 w (.sarx d src cnt) ∧ op = .sarx) :
    rows i val = shiftxRows op w d src cnt ∧ i.inScope = src.inScope ∧
      i.isEncodable val = ((w == .W32 || w == .W64) && src.ok val) := by
  rcases hi with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> exact ⟨rfl, rfl, rfl⟩

theorem shiftxForm_digits (op : ShiftX) (q m : Bool) : (shiftxForm op q m).digits = [] := by
  cases op <;> cases q <;> cases m <;> rfl

/-- `shlx`, `shrx`, `sarx` (`shiftxRows`), as `mulx_encodable`. -/
theorem shiftx_encodable (op : ShiftX) (w : Width) (d : Reg w) (src : RegOrMem w) (cnt : Reg w) (val : Val)
    (i : Instr) (hi : i = .regular .W64 w (.shlx d src cnt) ∧ op = .shlx ∨
      i = .regular .W64 w (.shrx d src cnt) ∧ op = .shrx ∨ i = .regular .W64 w (.sarx d src cnt) ∧ op = .sarx) :
    (encodings i val).isEmpty = !(i.inScope && i.isEncodable val) := by
  obtain ⟨hr, hs, he⟩ := rows_shiftx op w d src cnt val i hi
  rw [encodings_isEmpty, hr, hs, he]
  cases w
  case W8 | W16 => cases src.inScope <;> rfl
  all_goals
    have hb : (Width.W32 == Width.W32) = true ∧ (Width.W32 == Width.W64) = false ∧ (Width.W64 == Width.W64) = true ∧
        (Width.W64 == Width.W32) = false := ⟨rfl, rfl, rfl, rfl⟩
    cases d with
    | low h _ =>
      cases cnt with
      | low l _ =>
        rcases src with s | m
        · cases s with
          | low s _ =>
            simp (config := {decide := true}) [shiftxRows, Place.ofReg, Place.ofRm, regNum, isMem,
              vexRow_rr_isSome _ _ _ _ _ (shiftxForm_digits _ _ _), RegOrMem.inScope, RegOrMem.ok, hb]
        · simp (config := {decide := true}) [shiftxRows, Place.ofReg, Place.ofRm, regNum, isMem,
            vexRow_rm_isSome _ _ _ _ _ (shiftxForm_digits _ _ _), RegOrMem.inScope, RegOrMem.ok, hb]

theorem bmi3Form_digits (op : Bmi3) (q m : Bool) : (bmi3Form op q m).digits = [] := by
  cases op <;> cases q <;> cases m <;> rfl

/-- `andn`, `bextr`, `bzhi`, `pdep`, `pext` (`bmi3Rows`), as `shiftx_encodable`. -/
theorem bmi3_encodable (op : Bmi3) (w : Width) (d : Reg w) (src : RegOrMem w) (v : Reg w) (val : Val)
    (i : Instr) (hr : rows i val = bmi3Rows op w d src v) (hs : i.inScope = src.inScope)
    (he : i.isEncodable val = ((w == .W32 || w == .W64) && src.ok val)) :
    (encodings i val).isEmpty = !(i.inScope && i.isEncodable val) := by
  rw [encodings_isEmpty, hr, hs, he]
  cases w
  case W8 | W16 => cases src.inScope <;> rfl
  all_goals
    have hb : (Width.W32 == Width.W32) = true ∧ (Width.W32 == Width.W64) = false ∧ (Width.W64 == Width.W64) = true ∧
        (Width.W64 == Width.W32) = false := ⟨rfl, rfl, rfl, rfl⟩
    cases d with
    | low h _ =>
      cases v with
      | low l _ =>
        rcases src with s | m
        · cases s with
          | low s _ =>
            simp (config := {decide := true}) [bmi3Rows, Place.ofReg, Place.ofRm, regNum, isMem,
              vexRow_rr_isSome _ _ _ _ _ (bmi3Form_digits _ _ _), RegOrMem.inScope, RegOrMem.ok, hb]
        · simp (config := {decide := true}) [bmi3Rows, Place.ofReg, Place.ofRm, regNum, isMem,
            vexRow_rm_isSome _ _ _ _ _ (bmi3Form_digits _ _ _), RegOrMem.inScope, RegOrMem.ok, hb]

/-- A `vexRow` with an opcode digit in `ModRM.reg` and a register in `ModRM.r/m` always encodes. -/
theorem vexRow_dr_isSome (val : Val) (form : FormName) (vvvv n b : Nat) (hd : form.digits = [.digit n]) :
    ((vexRow form vvvv [.rmReg b false false]).encode val false).isSome = true := by
  simp [Row.encode, vexRow, hd, List.foldlM, Place.apply, Fields.finish, Fields.rex?]

/-- A `vexRow` with an opcode digit in `ModRM.reg` and memory in `ModRM.r/m` encodes exactly when
the memory operand does. -/
theorem vexRow_dm_isSome (val : Val) (form : FormName) (vvvv n : Nat) (m : AddrExpr)
    (hd : form.digits = [.digit n]) :
    ((vexRow form vvvv [.rmMem m]).encode val false).isSome = (m.inScope && m.ok val) := by
  rw [← memFields_isSome val false m]
  cases hm : memFields val false m <;>
    simp [Row.encode, vexRow, hd, List.foldlM, Place.apply, Fields.finish, Fields.rex?, hm]

theorem blsForm_digits (op : Bls) (q m : Bool) : ∃ n, (blsForm op q m).digits = [.digit n] := by
  cases op <;> cases q <;> cases m <;> exact ⟨_, rfl⟩

theorem blsRow_r_isSome (val : Val) (op : Bls) (q : Bool) (vvvv b : Nat) :
    ((vexRow (blsForm op q false) vvvv [.rmReg b false false]).encode val false).isSome = true :=
  let ⟨_, hn⟩ := blsForm_digits op q false; vexRow_dr_isSome val _ vvvv _ b hn

theorem blsRow_m_isSome (val : Val) (op : Bls) (q : Bool) (vvvv : Nat) (m : AddrExpr) :
    ((vexRow (blsForm op q true) vvvv [.rmMem m]).encode val false).isSome = (m.inScope && m.ok val) :=
  let ⟨_, hn⟩ := blsForm_digits op q true; vexRow_dm_isSome val _ vvvv _ m hn

/-- `blsi`, `blsmsk`, `blsr` (`blsRows`), as `shiftx_encodable`. -/
theorem bls_encodable (op : Bls) (w : Width) (d : Reg w) (src : RegOrMem w) (val : Val)
    (i : Instr) (hr : rows i val = blsRows op w d src) (hs : i.inScope = src.inScope)
    (he : i.isEncodable val = ((w == .W32 || w == .W64) && src.ok val)) :
    (encodings i val).isEmpty = !(i.inScope && i.isEncodable val) := by
  rw [encodings_isEmpty, hr, hs, he]
  cases w
  case W8 | W16 => cases src.inScope <;> rfl
  all_goals
    have hb : (Width.W32 == Width.W32) = true ∧ (Width.W32 == Width.W64) = false ∧ (Width.W64 == Width.W64) = true ∧
        (Width.W64 == Width.W32) = false := ⟨rfl, rfl, rfl, rfl⟩
    cases d with
    | low h _ =>
      rcases src with s | m
      · cases s with
        | low s _ =>
          simp (config := {decide := true}) [blsRows, Place.ofReg, Place.ofRm, regNum, isMem,
            blsRow_r_isSome, RegOrMem.inScope, RegOrMem.ok, hb]
      · simp (config := {decide := true}) [blsRows, Place.ofReg, Place.ofRm, regNum, isMem,
          blsRow_m_isSome, RegOrMem.inScope, RegOrMem.ok, hb]

/-- A `vexRow` with registers in `ModRM.reg` and `ModRM.r/m` and an immediate always encodes. -/
theorem vexRow_rri_isSome (val : Val) (form : FormName) (vvvv a b : Nat) (bs : List UInt8) (hd : form.digits = []) :
    ((vexRow form vvvv [.reg a false false, .rmReg b false false, .imm bs]).encode val false).isSome = true := by
  simp [Row.encode, vexRow, hd, List.foldlM, Place.apply, Fields.finish, Fields.rex?]

/-- A `vexRow` with a register in `ModRM.reg`, memory in `ModRM.r/m` and an immediate encodes exactly
when the memory operand does. -/
theorem vexRow_rmi_isSome (val : Val) (form : FormName) (vvvv a : Nat) (m : AddrExpr) (bs : List UInt8)
    (hd : form.digits = []) :
    ((vexRow form vvvv [.reg a false false, .rmMem m, .imm bs]).encode val false).isSome = (m.inScope && m.ok val) := by
  rw [← memFields_isSome val false m]
  cases hm : memFields val false m <;>
    simp [Row.encode, vexRow, hd, List.foldlM, Place.apply, Fields.finish, Fields.rex?, hm]

theorem rows_rorx (w : Width) (d : Reg w) (src : RegOrMem w) (c : ConstExpr) (val : Val) :
    rows (.regular .W64 w (.rorx d src c)) val = rorxRows val w d src c := rfl

theorem inScope_rorx (w : Width) (d : Reg w) (src : RegOrMem w) (c : ConstExpr) :
    (Instr.regular .W64 w (.rorx d src c)).inScope = src.inScope := rfl

theorem isEncodable_rorx (w : Width) (d : Reg w) (src : RegOrMem w) (c : ConstExpr) (val : Val) :
    (Instr.regular .W64 w (.rorx d src c)).isEncodable val =
      ((w == .W32 || w == .W64) && src.ok val && imm8Ok val c) := rfl

theorem rorxForm_digits (q m : Bool) : (rorxForm q m).digits = [] := by
  cases q <;> cases m <;> rfl

/-- `rorx` (`rorxRows`): as `mulx_encodable`, with an 8-bit immediate. -/
theorem rorx_encodable (w : Width) (d : Reg w) (src : RegOrMem w) (c : ConstExpr) (val : Val) :
    (encodings (.regular .W64 w (.rorx d src c)) val).isEmpty =
      !((Instr.regular .W64 w (.rorx d src c)).inScope && (Instr.regular .W64 w (.rorx d src c)).isEncodable val) := by
  rw [encodings_isEmpty, rows_rorx, inScope_rorx, isEncodable_rorx]
  have hi := imm8Place_isSome val c
  cases w
  case W8 | W16 => cases src.inScope <;> rfl
  all_goals
    have hb : (Width.W32 == Width.W32) = true ∧ (Width.W32 == Width.W64) = false ∧ (Width.W64 == Width.W64) = true ∧
        (Width.W64 == Width.W32) = false := ⟨rfl, rfl, rfl, rfl⟩
    simp only [rorxRows, hb, Bool.true_or, Bool.or_true, ite_true, Bool.true_and]
    cases hp : imm8Place val c with
    | none => rw [hp] at hi; simp [← hi]
    | some ip =>
      rw [hp] at hi
      obtain ⟨bs, rfl⟩ : ∃ bs, ip = .imm bs := by
        simp only [imm8Place] at hp; split at hp <;> (try split at hp) <;> simp at hp; exact ⟨_, hp.symm⟩
      cases d with
      | low h _ =>
        rcases src with s | m
        · cases s with
          | low s _ =>
            simp (config := {decide := true}) [Place.ofReg, Place.ofRm, regNum, isMem, ← hi,
              vexRow_rri_isSome _ _ _ _ _ _ (rorxForm_digits _ _), RegOrMem.inScope, RegOrMem.ok]
        · simp (config := {decide := true}) [Place.ofReg, Place.ofRm, regNum, isMem, ← hi,
            vexRow_rmi_isSome _ _ _ _ _ _ (rorxForm_digits _ _), RegOrMem.inScope, RegOrMem.ok]

theorem vmovdqu32_encodable (aw : AvxWidth) (dst : AvxDst aw) (src : AvxRegOrMem aw) (val : Val) :
    (encodings (.avx .W64 aw (.vmovdqu32 dst src)) val).isEmpty =
      !((Instr.avx .W64 aw (.vmovdqu32 dst src)).inScope && (Instr.avx .W64 aw (.vmovdqu32 dst src)).isEncodable val) :=
  evexMov_encodable .vmovdqu32 aw dst src val _ rfl (by cases aw <;> rfl)
    (fun aw => by cases aw <;> exact ⟨rfl, rfl, rfl, rfl⟩)

theorem vmovdqa32_encodable (aw : AvxWidth) (dst : AvxDst aw) (src : AvxRegOrMem aw) (val : Val) :
    (encodings (.avx .W64 aw (.vmovdqa32 dst src)) val).isEmpty =
      !((Instr.avx .W64 aw (.vmovdqa32 dst src)).inScope && (Instr.avx .W64 aw (.vmovdqa32 dst src)).isEncodable val) :=
  evexMov_encodable .vmovdqa32 aw dst src val _ rfl (by cases aw <;> rfl)
    (fun aw => by cases aw <;> exact ⟨rfl, rfl, rfl, rfl⟩)

theorem vpternlog_encodable (n : Width) (hn : n = .W32 ∨ n = .W64) (aw : AvxWidth) (dst : AvxDst aw)
    (a b : AvxRegOrMem aw) (c : ConstExpr) (val : Val) :
    (encodings (.avx .W64 aw (.vpternlog n dst a b c)) val).isEmpty =
      !((Instr.avx .W64 aw (.vpternlog n dst a b c)).inScope &&
        (Instr.avx .W64 aw (.vpternlog n dst a b c)).isEncodable val) := by
  rw [encodings_isEmpty, show rows (.avx .W64 aw (.vpternlog n dst a b c)) val = vpternlogRows val n aw dst a b c by
      rcases hn with rfl | rfl <;> rfl,
    show (Instr.avx .W64 aw (.vpternlog n dst a b c)).inScope = (dst.inScope && a.inScope && b.inScope) by
      rcases hn with rfl | rfl <;> rfl,
    show (Instr.avx .W64 aw (.vpternlog n dst a b c)).isEncodable val = vpternlogdOk val aw dst a b c by
      rcases hn with rfl | rfl <;> cases aw <;> rfl]
  have hi := imm8Place_isSome val c
  rcases dst with d | md
  · rcases a with x | ma
    · rcases b with y | mb
      · simp only [vpternlogRows, vpternlogdOk, AvxRegOrMem.inScope]
        cases hp : imm8Place val c with
        | none => rw [hp] at hi; simp [← hi]
        | some ip =>
          rw [hp] at hi
          obtain ⟨bs, rfl⟩ : ∃ bs, ip = .imm bs := by
            simp only [imm8Place] at hp; split at hp <;> (try split at hp) <;> simp at hp; exact ⟨_, hp.symm⟩
          have := fun f => evexRow_rr_isSome val f x.base.num d.base.num y.base.num [.imm bs]
          simp only [List.cons_append, List.nil_append] at this
          rcases hn with rfl | rfl <;> cases aw <;>
            simp only [ternFormRR, byWidth, List.any_cons, List.any_nil, Bool.or_false] <;>
            rw [this] <;> first | simp [← hi] | rfl | exact .inr ⟨bs, rfl⟩
      · simp only [vpternlogRows, vpternlogdOk, AvxRegOrMem.inScope, Place.evexMem]
        cases hp : imm8Place val c with
        | none => rw [hp] at hi; simp [← hi]
        | some ip =>
          rw [hp] at hi
          obtain ⟨bs, rfl⟩ : ∃ bs, ip = .imm bs := by
            simp only [imm8Place] at hp; split at hp <;> (try split at hp) <;> simp at hp; exact ⟨_, hp.symm⟩
          have := fun f k => evexRow_rm_isSome val f x.base.num d.base.num k mb [.imm bs]
          simp only [List.cons_append, List.nil_append] at this
          rcases hn with rfl | rfl <;> cases aw <;>
            simp only [ternFormM, byWidth, List.any_cons, List.any_nil, Bool.or_false] <;>
            rw [this] <;> first | simp [← hi, Bool.and_comm] | rfl | exact .inr ⟨bs, rfl⟩
    · rcases b with y | mb <;> simp [vpternlogRows, vpternlogdOk, AvxRegOrMem.inScope]
  · rcases a with x | ma <;> rcases b with y | mb <;> simp [vpternlogRows, vpternlogdOk, AvxRegOrMem.inScope]

/-! ### Permutes (kraken#206): `vpshufb`, `vshufps`, `vpermi2q`, `vpermi2d`, `vinserti64x4` -/

/-- A `vexRow` with registers in `ModRM.reg` and `ModRM.r/m`, then nothing or an immediate, always
encodes. -/
theorem vexRow_rr_isSomeT (val : Val) (form : FormName) (vvvv a b : Nat) (ps : List Place)
    (hd : form.digits = []) (hps : ps = [] ∨ ∃ bs, ps = [.imm bs]) :
    ((vexRow form vvvv ([.reg a false false, .rmReg b false false] ++ ps)).encode val false).isSome = true := by
  rcases hps with rfl | ⟨bs, rfl⟩ <;>
    simp [Row.encode, vexRow, hd, List.foldlM, Place.apply, Fields.finish, Fields.rex?]

/-- A `vexRow` with a register in `ModRM.reg` and memory in `ModRM.r/m`, then nothing or an
immediate, encodes exactly when the memory operand does. -/
theorem vexRow_rm_isSomeT (val : Val) (form : FormName) (vvvv a : Nat) (m : AddrExpr) (ps : List Place)
    (hd : form.digits = []) (hps : ps = [] ∨ ∃ bs, ps = [.imm bs]) :
    ((vexRow form vvvv ([.reg a false false, .rmMem m] ++ ps)).encode val false).isSome = (m.inScope && m.ok val) := by
  rw [← memFields_isSome val false m]
  rcases hps with rfl | ⟨bs, rfl⟩ <;>
  cases hm : memFields val false m <;>
    simp [Row.encode, vexRow, hd, List.foldlM, Place.apply, Fields.finish, Fields.rex?, hm]

/-- The forms of `F` take a register in `ModRM.reg` (no opcode digit). -/
structure Avx3Forms.Ok (F : Avx3Forms) : Prop where
  vex : ∀ aw rr rm, F.vex aw = some (rr, rm) → rr.digits = [] ∧ rm.digits = []
  rr : ∀ aw, (F.evexRR aw).digits = []
  rm : ∀ aw, (F.evexRM aw).digits = []

theorem Avx3Forms.vpshufb_ok : Avx3Forms.vpshufb.Ok :=
  ⟨fun aw _ _ h => (by cases aw <;> cases h <;> exact ⟨rfl, rfl⟩), fun aw => (by cases aw <;> rfl),
    fun aw => (by cases aw <;> rfl)⟩

theorem Avx3Forms.vshufps_ok : Avx3Forms.vshufps.Ok :=
  ⟨fun aw _ _ h => (by cases aw <;> cases h <;> exact ⟨rfl, rfl⟩), fun aw => (by cases aw <;> rfl),
    fun aw => (by cases aw <;> rfl)⟩

theorem Avx3Forms.vpclmulqdq_ok : Avx3Forms.vpclmulqdq.Ok :=
  ⟨fun aw _ _ h => (by cases aw <;> cases h <;> exact ⟨rfl, rfl⟩), fun aw => (by cases aw <;> rfl),
    fun aw => (by cases aw <;> rfl)⟩

theorem Avx3Forms.vpermi2d_ok : Avx3Forms.vpermi2d.Ok :=
  ⟨fun _ _ _ h => (by cases h), fun aw => (by cases aw <;> rfl), fun aw => (by cases aw <;> rfl)⟩

theorem Avx3Forms.vpermi2q_ok : Avx3Forms.vpermi2q.Ok :=
  ⟨fun _ _ _ h => (by cases h), fun aw => (by cases aw <;> rfl), fun aw => (by cases aw <;> rfl)⟩

theorem Avx3Forms.vpermi2w_ok : Avx3Forms.vpermi2w.Ok :=
  ⟨fun _ _ _ h => (by cases h), fun aw => (by cases aw <;> rfl), fun aw => (by cases aw <;> rfl)⟩

theorem Avx3Forms.vpermi2b_ok : Avx3Forms.vpermi2b.Ok :=
  ⟨fun _ _ _ h => (by cases h), fun aw => (by cases aw <;> rfl), fun aw => (by cases aw <;> rfl)⟩

theorem vpermForms_ok (n : Width) : (vpermForms n).Ok := by
  cases n <;>
    exact ⟨fun aw _ _ h => (by cases aw <;> cases h <;> exact ⟨rfl, rfl⟩), fun aw => (by cases aw <;> rfl),
      fun aw => (by cases aw <;> rfl)⟩

theorem vpunpckForms_ok (high : Bool) (n : Width) : (vpunpckForms high n).Ok := by
  cases high <;> cases n <;>
    exact ⟨fun aw _ _ h => (by cases aw <;> cases h <;> exact ⟨rfl, rfl⟩), fun aw => (by cases aw <;> rfl),
      fun aw => (by cases aw <;> rfl)⟩

/-- `avx3Rows` encodes exactly the shapes of `vpadddOk`: registers, the last source also memory. -/
theorem avx3Rows_any (F : Avx3Forms) (hF : F.Ok) (tail : List Place) (ht : tail = [] ∨ ∃ bs, tail = [.imm bs])
    (val : Val) (aw : AvxWidth) (dst : AvxDst aw) (a b : AvxRegOrMem aw) :
    (avx3Rows F tail aw dst a b).any (fun r => (r.encode val false).isSome) =
      (dst.inScope && a.inScope && b.inScope && vpadddOk val aw dst a b) := by
  rcases dst with d | md
  · rcases a with x | ma
    · rcases b with y | mb
      · have he := evexRow_rr_isSome val (F.evexRR aw) x.base.num d.base.num y.base.num tail (hF.rr aw) ht
        simp only [List.cons_append, List.nil_append] at he
        simp only [avx3Rows, vpadddOk, AvxRegOrMem.inScope, Bool.true_and]
        cases hv : F.vex aw with
        | none => simp [hv, he]
        | some p =>
          obtain ⟨rr, rm⟩ := p
          have hx := vexRow_rr_isSomeT val rr x.base.num d.base.num y.base.num tail (hF.vex aw rr rm hv).1 ht
          simp only [List.cons_append, List.nil_append] at hx
          by_cases h16 : d.base.num < 16 ∧ x.base.num < 16 ∧ y.base.num < 16 <;> simp [hv, h16, he, hx]
      · have he := evexRow_rm_isSome val (F.evexRM aw) x.base.num d.base.num
          (F.evexRM aw).encoding.disp8n mb tail (hF.rm aw) ht
        simp only [List.cons_append, List.nil_append] at he
        simp only [avx3Rows, vpadddOk, AvxRegOrMem.inScope, Bool.true_and]
        cases hv : F.vex aw with
        | none => simp [hv, Place.evexMem, he, Bool.and_comm]
        | some p =>
          obtain ⟨rr, rm⟩ := p
          have hx := vexRow_rm_isSomeT val rm x.base.num d.base.num mb tail (hF.vex aw rr rm hv).2 ht
          simp only [List.cons_append, List.nil_append] at hx
          by_cases h16 : d.base.num < 16 ∧ x.base.num < 16 <;>
            simp [hv, h16, Place.evexMem, he, hx, Bool.and_comm]
    · rcases b with y | mb <;> simp [avx3Rows, vpadddOk, AvxRegOrMem.inScope]
  · rcases a with x | ma <;> rcases b with y | mb <;> simp [avx3Rows, vpadddOk, AvxRegOrMem.inScope]

theorem vpshufb_encodable (aw : AvxWidth) (dst : AvxDst aw) (a b : AvxRegOrMem aw) (val : Val) :
    (encodings (.avx .W64 aw (.vpshufb dst a b)) val).isEmpty =
      !((Instr.avx .W64 aw (.vpshufb dst a b)).inScope && (Instr.avx .W64 aw (.vpshufb dst a b)).isEncodable val) := by
  rw [encodings_isEmpty, show rows (.avx .W64 aw (.vpshufb dst a b)) val = avx3Rows .vpshufb [] aw dst a b from rfl,
    show (Instr.avx .W64 aw (.vpshufb dst a b)).inScope = (dst.inScope && a.inScope && b.inScope) from rfl,
    show (Instr.avx .W64 aw (.vpshufb dst a b)).isEncodable val = vpadddOk val aw dst a b by cases aw <;> rfl,
    avx3Rows_any _ Avx3Forms.vpshufb_ok _ (.inl rfl)]

theorem vpermi2q_encodable (aw : AvxWidth) (dst : AvxDst aw) (a b : AvxRegOrMem aw) (val : Val) :
    (encodings (.avx .W64 aw (.vpermi2 .W64 dst a b)) val).isEmpty =
      !((Instr.avx .W64 aw (.vpermi2 .W64 dst a b)).inScope && (Instr.avx .W64 aw (.vpermi2 .W64 dst a b)).isEncodable val) := by
  rw [encodings_isEmpty, show rows (.avx .W64 aw (.vpermi2 .W64 dst a b)) val = avx3Rows .vpermi2q [] aw dst a b from rfl,
    show (Instr.avx .W64 aw (.vpermi2 .W64 dst a b)).inScope = (dst.inScope && a.inScope && b.inScope) from rfl,
    show (Instr.avx .W64 aw (.vpermi2 .W64 dst a b)).isEncodable val = vpadddOk val aw dst a b by cases aw <;> rfl,
    avx3Rows_any _ Avx3Forms.vpermi2q_ok _ (.inl rfl)]

theorem vpermi2d_encodable (aw : AvxWidth) (dst : AvxDst aw) (a b : AvxRegOrMem aw) (val : Val) :
    (encodings (.avx .W64 aw (.vpermi2 .W32 dst a b)) val).isEmpty =
      !((Instr.avx .W64 aw (.vpermi2 .W32 dst a b)).inScope && (Instr.avx .W64 aw (.vpermi2 .W32 dst a b)).isEncodable val) := by
  rw [encodings_isEmpty, show rows (.avx .W64 aw (.vpermi2 .W32 dst a b)) val = avx3Rows .vpermi2d [] aw dst a b from rfl,
    show (Instr.avx .W64 aw (.vpermi2 .W32 dst a b)).inScope = (dst.inScope && a.inScope && b.inScope) from rfl,
    show (Instr.avx .W64 aw (.vpermi2 .W32 dst a b)).isEncodable val = vpadddOk val aw dst a b by cases aw <;> rfl,
    avx3Rows_any _ Avx3Forms.vpermi2d_ok _ (.inl rfl)]

/-! ### `padd`, `vpadd` at every lane width, and the bitwise operations (kraken#349, #350) -/

theorem Avx3Forms.vpaddb_ok : Avx3Forms.vpaddb.Ok :=
  ⟨fun aw _ _ h => (by cases aw <;> cases h <;> exact ⟨rfl, rfl⟩), fun aw => (by cases aw <;> rfl),
    fun aw => (by cases aw <;> rfl)⟩

theorem Avx3Forms.vpaddw_ok : Avx3Forms.vpaddw.Ok :=
  ⟨fun aw _ _ h => (by cases aw <;> cases h <;> exact ⟨rfl, rfl⟩), fun aw => (by cases aw <;> rfl),
    fun aw => (by cases aw <;> rfl)⟩

theorem Avx3Forms.vpaddq_ok : Avx3Forms.vpaddq.Ok :=
  ⟨fun aw _ _ h => (by cases aw <;> cases h <;> exact ⟨rfl, rfl⟩), fun aw => (by cases aw <;> rfl),
    fun aw => (by cases aw <;> rfl)⟩

/-- `vpadd` at every lane width: `vpaddd`'s rows (`vpaddd_encodable`) or `avx3Rows`. -/
theorem vpadd_encodable (n : Width) (aw : AvxWidth) (dst : AvxDst aw) (a b : AvxRegOrMem aw) (val : Val) :
    (encodings (.avx .W64 aw (.vpadd n dst a b)) val).isEmpty =
      !((Instr.avx .W64 aw (.vpadd n dst a b)).inScope && (Instr.avx .W64 aw (.vpadd n dst a b)).isEncodable val) := by
  have hs : (Instr.avx .W64 aw (.vpadd n dst a b)).inScope = (dst.inScope && a.inScope && b.inScope) := rfl
  have he : (Instr.avx .W64 aw (.vpadd n dst a b)).isEncodable val = vpadddOk val aw dst a b := by
    cases aw <;> rfl
  cases n
  case W32 => exact vpaddd_encodable aw dst a b val
  case W8 =>
    rw [encodings_isEmpty, show rows (.avx .W64 aw (.vpadd .W8 dst a b)) val = avx3Rows .vpaddb [] aw dst a b from rfl,
      hs, he, avx3Rows_any _ Avx3Forms.vpaddb_ok _ (.inl rfl)]
  case W16 =>
    rw [encodings_isEmpty, show rows (.avx .W64 aw (.vpadd .W16 dst a b)) val = avx3Rows .vpaddw [] aw dst a b from rfl,
      hs, he, avx3Rows_any _ Avx3Forms.vpaddw_ok _ (.inl rfl)]
  case W64 =>
    rw [encodings_isEmpty, show rows (.avx .W64 aw (.vpadd .W64 dst a b)) val = avx3Rows .vpaddq [] aw dst a b from rfl,
      hs, he, avx3Rows_any _ Avx3Forms.vpaddq_ok _ (.inl rfl)]

/-- The forms of `F` take a register in `ModRM.reg` (no opcode digit). -/
structure Vex3Forms.Ok (F : Vex3Forms) : Prop where
  rr128 : F.rr128.digits = []
  rm128 : F.rm128.digits = []
  rr256 : F.rr256.digits = []
  rm256 : F.rm256.digits = []

/-- `vex3Rows` encodes exactly the shapes of `vex3Ok`. -/
theorem vex3Rows_any (F : Vex3Forms) (hF : F.Ok) (val : Val) (aw : AvxWidth) (dst : AvxDst aw)
    (a b : AvxRegOrMem aw) :
    (vex3Rows F aw dst a b).any (fun r => (r.encode val false).isSome) =
      (dst.inScope && a.inScope && b.inScope && vex3Ok val aw dst a b) := by
  have vx := fun v x y => vexRow_rr_isSome val F.rr128 v x y hF.rr128
  have vy := fun v x y => vexRow_rr_isSome val F.rr256 v x y hF.rr256
  have lx := fun v x m => vexRow_rm_isSome val F.rm128 v x m hF.rm128
  have ly := fun v x m => vexRow_rm_isSome val F.rm256 v x m hF.rm256
  rcases aw with _ | _ | _ <;> rcases dst with (d | d | d) | md <;> rcases a with (x | x | x) | ma <;>
    rcases b with (y | y | y) | mb <;>
    simp only [vex3Rows, vex3Ok, AvxRegOrMem.inScope, Bool.true_and, Bool.and_true, Bool.and_false,
      List.any_nil]
  all_goals first
    | rfl
    | (by_cases hd : d.num < 16 <;> by_cases hx : x.num < 16 <;> by_cases hy : y.num < 16 <;>
        simp [hd, hx, hy, vx, vy])
    | (by_cases hd : d.num < 16 <;> by_cases hx : x.num < 16 <;>
        simp [hd, hx, lx, ly, Bool.and_comm])

theorem Vex3Forms.vpand_ok : Vex3Forms.vpand.Ok := ⟨rfl, rfl, rfl, rfl⟩
theorem Vex3Forms.vpandn_ok : Vex3Forms.vpandn.Ok := ⟨rfl, rfl, rfl, rfl⟩
theorem Vex3Forms.vpor_ok : Vex3Forms.vpor.Ok := ⟨rfl, rfl, rfl, rfl⟩
theorem Vex3Forms.vpxor_ok : Vex3Forms.vpxor.Ok := ⟨rfl, rfl, rfl, rfl⟩

/-- `vpand`, `vpandn`, `vpor`, `vpxor` (`vex3Rows`): VEX only. -/
theorem vex3_encodable (F : Vex3Forms) (hF : F.Ok) (aw : AvxWidth) (dst : AvxDst aw) (a b : AvxRegOrMem aw)
    (val : Val) (i : Instr) (hrows : rows i val = vex3Rows F aw dst a b)
    (hs : i.inScope = (dst.inScope && a.inScope && b.inScope)) (he : i.isEncodable val = vex3Ok val aw dst a b) :
    (encodings i val).isEmpty = !(i.inScope && i.isEncodable val) := by
  rw [encodings_isEmpty, hrows, hs, he, vex3Rows_any F hF]

theorem Vex3Forms.vpcmpeq_ok (n : Width) : (Vex3Forms.vpcmpeq n).Ok := by
  cases n <;> exact ⟨rfl, rfl, rfl, rfl⟩

/-- The SSE2 rows of `movd`/`movq` into an xmm register (`movToAvxRows`). -/
theorem movToAvx_encodable (aw : AvxWidth) (n : Width) (d : AvxReg aw) (src : RegOrMem n) (val : Val) :
    (encodings (.avx .W64 aw (.movToAvx n d src)) val).isEmpty =
      !((Instr.avx .W64 aw (.movToAvx n d src)).inScope &&
        (Instr.avx .W64 aw (.movToAvx n d src)).isEncodable val) := by
  rw [encodings_isEmpty, show rows (.avx .W64 _ (.movToAvx n d src)) val = movToAvxRows _ n d src from rfl,
    show (Instr.avx .W64 _ (.movToAvx n d src)).inScope = src.inScope from rfl,
    show (Instr.avx .W64 aw (.movToAvx n d src)).isEncodable val = sseMovGprOk val aw n d src by cases aw <;> rfl]
  rcases d with d | d | d <;> rcases src with (⟨r⟩ | _ | _ | _ | _) | m <;> (try cases n) <;>
    simp only [movToAvxRows, sseMovGprOk, RegOrMem.inScope] <;> (try rfl)
  all_goals by_cases hd : d.num < 16 <;> simp only [hd, ite_true, ite_false, decide_true, decide_false,
    List.any_nil, List.any_cons, Bool.or_false, Bool.not_true, Bool.not_false, Bool.true_and,
    Bool.false_and, Bool.and_false]
  all_goals first
    | rw [row0_encode_isSome val _ _ (by simp [Place.disjoint, Place.usesR, Place.usesB])]
    | rw [row_encode_isSome val _ _ _ (by simp [Place.disjoint, Place.usesR, Place.usesB])]
    | rw [row0_withRep_encode_isSome val _ _ _ (by simp [Place.disjoint, Place.usesR, Place.usesB])]
  all_goals simp only [rexInfo, List.foldlM, RexInfo.add, Place.info]
  all_goals first | rfl | (cases m.inScope <;> cases m.ok val <;> simp) | simp

/-- The SSE2 rows of `movd`/`movq` out of an xmm register (`movFromAvxRows`). -/
theorem movFromAvx_encodable (aw : AvxWidth) (n : Width) (dst : Dst n) (s : AvxReg aw) (val : Val) :
    (encodings (.avx .W64 aw (.movFromAvx n dst s)) val).isEmpty =
      !((Instr.avx .W64 aw (.movFromAvx n dst s)).inScope &&
        (Instr.avx .W64 aw (.movFromAvx n dst s)).isEncodable val) := by
  rw [encodings_isEmpty, show rows (.avx .W64 _ (.movFromAvx n dst s)) val = movFromAvxRows _ n dst s from rfl,
    show (Instr.avx .W64 _ (.movFromAvx n dst s)).inScope = dst.inScope from rfl,
    show (Instr.avx .W64 aw (.movFromAvx n dst s)).isEncodable val = sseMovGprOk val aw n s dst by cases aw <;> rfl]
  rcases s with s | s | s <;> rcases dst with (⟨r⟩ | _ | _ | _ | _) | m <;> (try cases n) <;>
    simp only [movFromAvxRows, sseMovGprOk, RegOrMem.inScope] <;> (try rfl)
  all_goals by_cases hs : s.num < 16 <;> simp only [hs, ite_true, ite_false, decide_true, decide_false,
    List.any_nil, List.any_cons, Bool.or_false, Bool.not_true, Bool.not_false, Bool.true_and,
    Bool.false_and, Bool.and_false]
  all_goals first
    | rw [row0_encode_isSome val _ _ (by simp [Place.disjoint, Place.usesR, Place.usesB])]
    | rw [row_encode_isSome val _ _ _ (by simp [Place.disjoint, Place.usesR, Place.usesB])]
  all_goals simp only [rexInfo, List.foldlM, RexInfo.add, Place.info]
  all_goals first | rfl | (cases m.inScope <;> cases m.ok val <;> simp) | simp

theorem vpermi2w_encodable (aw : AvxWidth) (dst : AvxDst aw) (a b : AvxRegOrMem aw) (val : Val) :
    (encodings (.avx .W64 aw (.vpermi2 .W16 dst a b)) val).isEmpty =
      !((Instr.avx .W64 aw (.vpermi2 .W16 dst a b)).inScope && (Instr.avx .W64 aw (.vpermi2 .W16 dst a b)).isEncodable val) := by
  rw [encodings_isEmpty, show rows (.avx .W64 aw (.vpermi2 .W16 dst a b)) val = avx3Rows .vpermi2w [] aw dst a b from rfl,
    show (Instr.avx .W64 aw (.vpermi2 .W16 dst a b)).inScope = (dst.inScope && a.inScope && b.inScope) from rfl,
    show (Instr.avx .W64 aw (.vpermi2 .W16 dst a b)).isEncodable val = vpadddOk val aw dst a b by cases aw <;> rfl,
    avx3Rows_any _ Avx3Forms.vpermi2w_ok _ (.inl rfl)]

/-- `vperm`: `avx3Rows` of `vpermForms n` at the vector lengths it has (`permWidth`), none
elsewhere. -/
theorem vperm_encodable (n : Width) (aw : AvxWidth) (dst : AvxDst aw) (a b : AvxRegOrMem aw) (val : Val) :
    (encodings (.avx .W64 aw (.vperm n dst a b)) val).isEmpty =
      !((Instr.avx .W64 aw (.vperm n dst a b)).inScope && (Instr.avx .W64 aw (.vperm n dst a b)).isEncodable val) := by
  rw [encodings_isEmpty, show rows (.avx .W64 aw (.vperm n dst a b)) val = vpermRows n aw dst a b from rfl,
    show (Instr.avx .W64 aw (.vperm n dst a b)).inScope =
      (permWidth n aw && dst.inScope && a.inScope && b.inScope) from rfl,
    show (Instr.avx .W64 aw (.vperm n dst a b)).isEncodable val = vpadddOk val aw dst a b by cases aw <;> rfl,
    vpermRows]
  cases permWidth n aw
  · rfl
  · rw [if_pos rfl, avx3Rows_any _ (vpermForms_ok n) _ (.inl rfl), Bool.true_and]

theorem vpermi2b_encodable (aw : AvxWidth) (dst : AvxDst aw) (a b : AvxRegOrMem aw) (val : Val) :
    (encodings (.avx .W64 aw (.vpermi2 .W8 dst a b)) val).isEmpty =
      !((Instr.avx .W64 aw (.vpermi2 .W8 dst a b)).inScope && (Instr.avx .W64 aw (.vpermi2 .W8 dst a b)).isEncodable val) := by
  rw [encodings_isEmpty, show rows (.avx .W64 aw (.vpermi2 .W8 dst a b)) val = avx3Rows .vpermi2b [] aw dst a b from rfl,
    show (Instr.avx .W64 aw (.vpermi2 .W8 dst a b)).inScope = (dst.inScope && a.inScope && b.inScope) from rfl,
    show (Instr.avx .W64 aw (.vpermi2 .W8 dst a b)).isEncodable val = vpadddOk val aw dst a b by cases aw <;> rfl,
    avx3Rows_any _ Avx3Forms.vpermi2b_ok _ (.inl rfl)]

theorem vpunpckl_encodable (n : Width) (aw : AvxWidth) (dst : AvxDst aw) (a b : AvxRegOrMem aw) (val : Val) :
    (encodings (.avx .W64 aw (.vpunpckl n dst a b)) val).isEmpty =
      !((Instr.avx .W64 aw (.vpunpckl n dst a b)).inScope && (Instr.avx .W64 aw (.vpunpckl n dst a b)).isEncodable val) := by
  rw [encodings_isEmpty, show rows (.avx .W64 aw (.vpunpckl n dst a b)) val = avx3Rows (vpunpckForms false n) [] aw dst a b from rfl,
    show (Instr.avx .W64 aw (.vpunpckl n dst a b)).inScope = (dst.inScope && a.inScope && b.inScope) from rfl,
    show (Instr.avx .W64 aw (.vpunpckl n dst a b)).isEncodable val = vpadddOk val aw dst a b by cases aw <;> rfl,
    avx3Rows_any _ (vpunpckForms_ok false n) _ (.inl rfl)]

theorem vpunpckh_encodable (n : Width) (aw : AvxWidth) (dst : AvxDst aw) (a b : AvxRegOrMem aw) (val : Val) :
    (encodings (.avx .W64 aw (.vpunpckh n dst a b)) val).isEmpty =
      !((Instr.avx .W64 aw (.vpunpckh n dst a b)).inScope && (Instr.avx .W64 aw (.vpunpckh n dst a b)).isEncodable val) := by
  rw [encodings_isEmpty, show rows (.avx .W64 aw (.vpunpckh n dst a b)) val = avx3Rows (vpunpckForms true n) [] aw dst a b from rfl,
    show (Instr.avx .W64 aw (.vpunpckh n dst a b)).inScope = (dst.inScope && a.inScope && b.inScope) from rfl,
    show (Instr.avx .W64 aw (.vpunpckh n dst a b)).isEncodable val = vpadddOk val aw dst a b by cases aw <;> rfl,
    avx3Rows_any _ (vpunpckForms_ok true n) _ (.inl rfl)]

/-- An `imm8Place` is an immediate. -/
theorem imm8Place_imm {val : Val} {c : ConstExpr} {ip : Place} (hp : imm8Place val c = some ip) :
    ∃ bs, ip = .imm bs := by
  simp only [imm8Place] at hp; split at hp <;> (try split at hp) <;> simp at hp; exact ⟨_, hp.symm⟩

theorem vshufps_encodable (aw : AvxWidth) (dst : AvxDst aw) (a b : AvxRegOrMem aw) (c : ConstExpr) (val : Val) :
    (encodings (.avx .W64 aw (.vshufps dst a b c)) val).isEmpty =
      !((Instr.avx .W64 aw (.vshufps dst a b c)).inScope && (Instr.avx .W64 aw (.vshufps dst a b c)).isEncodable val) := by
  rw [encodings_isEmpty, show rows (.avx .W64 aw (.vshufps dst a b c)) val = vshufpsRows val aw dst a b c from rfl,
    show (Instr.avx .W64 aw (.vshufps dst a b c)).inScope = (dst.inScope && a.inScope && b.inScope) from rfl,
    show (Instr.avx .W64 aw (.vshufps dst a b c)).isEncodable val = vpternlogdOk val aw dst a b c by cases aw <;> rfl]
  have hi := imm8Place_isSome val c
  simp only [vshufpsRows]
  cases hp : imm8Place val c with
  | none =>
    rw [hp] at hi
    rcases dst with d | md <;> rcases a with x | ma <;> rcases b with y | mb <;> simp [vpternlogdOk, ← hi]
  | some ip =>
    rw [hp] at hi
    obtain ⟨bs, rfl⟩ := imm8Place_imm hp
    rw [avx3Rows_any _ Avx3Forms.vshufps_ok _ (.inr ⟨bs, rfl⟩)]
    rcases dst with d | md <;> rcases a with x | ma <;> rcases b with y | mb <;>
      simp [vpadddOk, vpternlogdOk, ← hi]

theorem vpclmulqdq_encodable (aw : AvxWidth) (dst : AvxDst aw) (a b : AvxRegOrMem aw) (c : ConstExpr) (val : Val) :
    (encodings (.avx .W64 aw (.vpclmulqdq dst a b c)) val).isEmpty =
      !((Instr.avx .W64 aw (.vpclmulqdq dst a b c)).inScope &&
        (Instr.avx .W64 aw (.vpclmulqdq dst a b c)).isEncodable val) := by
  rw [encodings_isEmpty, show rows (.avx .W64 aw (.vpclmulqdq dst a b c)) val = vpclmulqdqRows val aw dst a b c from rfl,
    show (Instr.avx .W64 aw (.vpclmulqdq dst a b c)).inScope = (dst.inScope && a.inScope && b.inScope) from rfl,
    show (Instr.avx .W64 aw (.vpclmulqdq dst a b c)).isEncodable val = vpternlogdOk val aw dst a b c by cases aw <;> rfl]
  have hi := imm8Place_isSome val c
  simp only [vpclmulqdqRows]
  cases hp : imm8Place val c with
  | none =>
    rw [hp] at hi
    rcases dst with d | md <;> rcases a with x | ma <;> rcases b with y | mb <;> simp [vpternlogdOk, ← hi]
  | some ip =>
    rw [hp] at hi
    obtain ⟨bs, rfl⟩ := imm8Place_imm hp
    rw [avx3Rows_any _ Avx3Forms.vpclmulqdq_ok _ (.inr ⟨bs, rfl⟩)]
    rcases dst with d | md <;> rcases a with x | ma <;> rcases b with y | mb <;>
      simp [vpadddOk, vpternlogdOk, ← hi]

theorem vperm2i128_encodable (dst : AvxDst .W256) (a b : AvxRegOrMem .W256) (c : ConstExpr) (val : Val) :
    (encodings (.avx .W64 .W256 (.vperm2i128 dst a b c)) val).isEmpty =
      !((Instr.avx .W64 .W256 (.vperm2i128 dst a b c)).inScope &&
        (Instr.avx .W64 .W256 (.vperm2i128 dst a b c)).isEncodable val) := by
  rw [encodings_isEmpty,
    show rows (.avx .W64 .W256 (.vperm2i128 dst a b c)) val = vperm2i128Rows val dst a b c from rfl,
    show (Instr.avx .W64 .W256 (.vperm2i128 dst a b c)).inScope = (dst.inScope && a.inScope && b.inScope) from rfl,
    show (Instr.avx .W64 .W256 (.vperm2i128 dst a b c)).isEncodable val = vperm2i128Ok val dst a b c from rfl]
  have hi := imm8Place_isSome val c
  rcases dst with (d | d | d) | md <;> rcases a with (x | x | x) | ma <;> rcases b with (y | y | y) | mb
  all_goals first
    | (simp only [vperm2i128Rows, vperm2i128Ok, AvxRegOrMem.inScope, List.any_nil, Bool.and_false,
        Bool.not_false]; done)
    | skip
  all_goals simp only [vperm2i128Rows, vperm2i128Ok, AvxRegOrMem.inScope, Bool.true_and]
  · cases hp : imm8Place val c with
    | none => rw [hp] at hi; simp [← hi]
    | some ip =>
      rw [hp] at hi
      obtain ⟨bs, rfl⟩ := imm8Place_imm hp
      have := vexRow_rr_isSomeT val .VPERM2I128_YMMqq_YMMqq_YMMqq_IMMb x.num d.num y.num [.imm bs] rfl (.inr ⟨bs, rfl⟩)
      simp only [List.cons_append, List.nil_append] at this
      by_cases hd : d.num < 16 <;> by_cases hx : x.num < 16 <;> by_cases hy : y.num < 16 <;>
        simp [hd, hx, hy, this, ← hi]
  · cases hp : imm8Place val c with
    | none => rw [hp] at hi; simp [← hi]
    | some ip =>
      rw [hp] at hi
      obtain ⟨bs, rfl⟩ := imm8Place_imm hp
      have := vexRow_rm_isSomeT val .VPERM2I128_YMMqq_YMMqq_MEMqq_IMMb x.num d.num mb [.imm bs] rfl (.inr ⟨bs, rfl⟩)
      simp only [List.cons_append, List.nil_append] at this
      by_cases hd : d.num < 16 <;> by_cases hx : x.num < 16 <;> simp [hd, hx, this, ← hi]

theorem vinserti64x4_encodable (aw : AvxWidth) (dst : AvxDst .W512) (a : AvxRegOrMem .W512) (b : AvxRegOrMem .W256)
    (c : ConstExpr) (val : Val) :
    (encodings (.avx .W64 aw (.vinserti64x4 dst a b c)) val).isEmpty =
      !((Instr.avx .W64 aw (.vinserti64x4 dst a b c)).inScope &&
        (Instr.avx .W64 aw (.vinserti64x4 dst a b c)).isEncodable val) := by
  rw [encodings_isEmpty,
    show rows (.avx .W64 aw (.vinserti64x4 dst a b c)) val = vinserti64x4Rows val aw dst a b c from rfl,
    show (Instr.avx .W64 aw (.vinserti64x4 dst a b c)).inScope = (dst.inScope && a.inScope && b.inScope) from rfl,
    show (Instr.avx .W64 aw (.vinserti64x4 dst a b c)).isEncodable val = vinserti64x4Ok val aw dst a b c by
      cases aw <;> rfl]
  have hi := imm8Place_isSome val c
  rcases aw with _ | _ | _ <;> rcases dst with d | md <;> rcases a with x | ma <;> rcases b with y | mb <;>
    simp only [vinserti64x4Rows, vinserti64x4Ok, AvxRegOrMem.inScope, List.any_nil, Bool.and_false,
      Bool.false_and, Bool.not_false, Bool.true_and]
  · cases hp : imm8Place val c with
    | none => rw [hp] at hi; simp [← hi]
    | some ip =>
      rw [hp] at hi
      obtain ⟨bs, rfl⟩ := imm8Place_imm hp
      have := evexRow_rr_isSome val .VINSERTI64X4_ZMMu64_MASKmskw_ZMMu64_YMMu64_IMM8_AVX512_MASK
        x.base.num d.base.num y.base.num [.imm bs] rfl (.inr ⟨bs, rfl⟩)
      simp only [List.cons_append, List.nil_append] at this
      simp [this, ← hi]
  · cases hp : imm8Place val c with
    | none => rw [hp] at hi; simp [← hi]
    | some ip =>
      rw [hp] at hi
      obtain ⟨bs, rfl⟩ := imm8Place_imm hp
      have := evexRow_rm_isSome val .VINSERTI64X4_ZMMu64_MASKmskw_ZMMu64_MEMu64_IMM8_AVX512_MASK
        x.base.num d.base.num FormName.VINSERTI64X4_ZMMu64_MASKmskw_ZMMu64_MEMu64_IMM8_AVX512_MASK.encoding.disp8n
        mb [.imm bs] rfl (.inr ⟨bs, rfl⟩)
      simp only [List.cons_append, List.nil_append] at this
      simp [Place.evexMem, this, ← hi, Bool.and_comm]


theorem vprord_encodable (aw : AvxWidth) (dst : AvxDst aw) (src : AvxRegOrMem aw) (c : ConstExpr) (val : Val) :
    (encodings (.avx .W64 aw (.vpror .W32 dst src c)) val).isEmpty =
      !((Instr.avx .W64 aw (.vpror .W32 dst src c)).inScope && (Instr.avx .W64 aw (.vpror .W32 dst src c)).isEncodable val) := by
  rw [encodings_isEmpty, show rows (.avx .W64 aw (.vpror .W32 dst src c)) val = vprordRows val aw dst src c from rfl,
    show (Instr.avx .W64 aw (.vpror .W32 dst src c)).inScope = (dst.inScope && src.inScope) from rfl,
    show (Instr.avx .W64 aw (.vpror .W32 dst src c)).isEncodable val = vprordOk val aw dst src c by
      cases aw <;> rfl]
  have hi := imm8Place_isSome val c
  rcases dst with d | md
  · rcases src with x | ms
    · simp only [vprordRows, vprordOk, AvxRegOrMem.inScope]
      cases hp : imm8Place val c with
      | none => rw [hp] at hi; simp [← hi]
      | some ip =>
        rw [hp] at hi
        obtain ⟨bs, rfl⟩ : ∃ bs, ip = .imm bs := by
          simp only [imm8Place] at hp; split at hp <;> (try split at hp) <;> simp at hp; exact ⟨_, hp.symm⟩
        have := fun f => evexRow_ri_isSome val f d.base.num x.base.num 0 bs
        cases aw <;> simp only [byWidth, List.any_cons, List.any_nil, Bool.or_false] <;>
          rw [this] <;> first | simp [← hi] | rfl
    · simp only [vprordRows, vprordOk, AvxRegOrMem.inScope, Place.evexMem]
      cases hp : imm8Place val c with
      | none => rw [hp] at hi; simp [← hi]
      | some ip =>
        rw [hp] at hi
        obtain ⟨bs, rfl⟩ : ∃ bs, ip = .imm bs := by
          simp only [imm8Place] at hp; split at hp <;> (try split at hp) <;> simp at hp; exact ⟨_, hp.symm⟩
        have := fun f k => evexRow_mi_isSome val f d.base.num k 0 ms bs
        cases aw <;> simp only [byWidth, List.any_cons, List.any_nil, Bool.or_false] <;>
          rw [this] <;> first | simp [← hi, Bool.and_comm] | rfl
  · rcases src with x | ms <;> simp [vprordRows, vprordOk, AvxRegOrMem.inScope]

/-- `vpsrld` (`vpsrldRows`): its VEX row in the shapes VEX reaches, its EVEX rows elsewhere; together
they encode what `vpsrldOk` admits. -/
theorem vpsrld_encodable (aw : AvxWidth) (dst : AvxDst aw) (src : AvxRegOrMem aw) (c : ConstExpr) (val : Val) :
    (encodings (.avx .W64 aw (.vpsrl .W32 dst src (.imm8 c))) val).isEmpty =
      !((Instr.avx .W64 aw (.vpsrl .W32 dst src (.imm8 c))).inScope && (Instr.avx .W64 aw (.vpsrl .W32 dst src (.imm8 c))).isEncodable val) := by
  rw [encodings_isEmpty, show rows (.avx .W64 aw (.vpsrl .W32 dst src (.imm8 c))) val = vpsrldRows val aw dst src c from rfl,
    show (Instr.avx .W64 aw (.vpsrl .W32 dst src (.imm8 c))).inScope = (dst.inScope && src.inScope) from rfl,
    show (Instr.avx .W64 aw (.vpsrl .W32 dst src (.imm8 c))).isEncodable val = vpsrldOk val aw dst src c by
      cases aw <;> rfl]
  have hi := imm8Place_isSome val c
  simp only [vpsrldRows]
  split
  · rename_i hs
    rcases aw with _ | _ | _ <;> rcases dst with (d | d | d) | md <;> rcases src with (x | x | x) | ms <;>
      simp only [vpsrldVexShape, Bool.false_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hs <;>
      simp only [vpsrldVexRows, vpsrldOk, AvxRegOrMem.inScope, imm8Ok, Bool.true_and] <;>
      generalize val c = v <;>
      by_cases hv : -128 ≤ v.toInt ∧ v.toInt < 256 <;>
        simp [hs.1, hs.2, hv, vexRow_ri_isSome val .VPSRLD_XMMdq_XMMdq_IMMb _ _ _ 2 rfl,
          vexRow_ri_isSome val .VPSRLD_YMMqq_YMMqq_IMMb _ _ _ 2 rfl]
  · rcases dst with d | md
    · rcases src with x | ms
      · simp only [vpsrldEvexRows, vpsrldOk, AvxRegOrMem.inScope]
        cases hp : imm8Place val c with
        | none => rw [hp] at hi; simp [← hi]
        | some ip =>
          rw [hp] at hi
          obtain ⟨bs, rfl⟩ : ∃ bs, ip = .imm bs := by
            simp only [imm8Place] at hp; split at hp <;> (try split at hp) <;> simp at hp; exact ⟨_, hp.symm⟩
          have := fun f => evexRow_ri_isSome val f d.base.num x.base.num 2 bs
          cases aw <;> simp only [byWidth, List.any_cons, List.any_nil, Bool.or_false] <;>
            rw [this] <;> first | simp [← hi] | rfl
      · simp only [vpsrldEvexRows, vpsrldOk, AvxRegOrMem.inScope, Place.evexMem]
        cases hp : imm8Place val c with
        | none => rw [hp] at hi; simp [← hi]
        | some ip =>
          rw [hp] at hi
          obtain ⟨bs, rfl⟩ : ∃ bs, ip = .imm bs := by
            simp only [imm8Place] at hp; split at hp <;> (try split at hp) <;> simp at hp; exact ⟨_, hp.symm⟩
          have := fun f k => evexRow_mi_isSome val f d.base.num k 2 ms bs
          cases aw <;> simp only [byWidth, List.any_cons, List.any_nil, Bool.or_false] <;>
            rw [this] <;> first | simp [← hi, Bool.and_comm] | rfl
    · rcases src with x | ms <;> simp [vpsrldEvexRows, vpsrldOk, AvxRegOrMem.inScope]

theorem vprorq_encodable (aw : AvxWidth) (dst : AvxDst aw) (src : AvxRegOrMem aw) (c : ConstExpr) (val : Val) :
    (encodings (.avx .W64 aw (.vpror .W64 dst src c)) val).isEmpty =
      !((Instr.avx .W64 aw (.vpror .W64 dst src c)).inScope && (Instr.avx .W64 aw (.vpror .W64 dst src c)).isEncodable val) := by
  rw [encodings_isEmpty, show rows (.avx .W64 aw (.vpror .W64 dst src c)) val = vprorqRows val aw dst src c from rfl,
    show (Instr.avx .W64 aw (.vpror .W64 dst src c)).inScope = (dst.inScope && src.inScope) from rfl,
    show (Instr.avx .W64 aw (.vpror .W64 dst src c)).isEncodable val = vprordOk val aw dst src c by
      cases aw <;> rfl]
  have hi := imm8Place_isSome val c
  rcases dst with d | md
  · rcases src with x | ms
    · simp only [vprorqRows, vprordOk, AvxRegOrMem.inScope]
      cases hp : imm8Place val c with
      | none => rw [hp] at hi; simp [← hi]
      | some ip =>
        rw [hp] at hi
        obtain ⟨bs, rfl⟩ := imm8Place_imm hp
        have := fun f => evexRow_ri_isSome val f d.base.num x.base.num 0 bs
        cases aw <;> simp only [byWidth, List.any_cons, List.any_nil, Bool.or_false] <;>
          rw [this] <;> first | simp [← hi] | rfl
    · simp only [vprorqRows, vprordOk, AvxRegOrMem.inScope, Place.evexMem]
      cases hp : imm8Place val c with
      | none => rw [hp] at hi; simp [← hi]
      | some ip =>
        rw [hp] at hi
        obtain ⟨bs, rfl⟩ := imm8Place_imm hp
        have := fun f k => evexRow_mi_isSome val f d.base.num k 0 ms bs
        cases aw <;> simp only [byWidth, List.any_cons, List.any_nil, Bool.or_false] <;>
          rw [this] <;> first | simp [← hi, Bool.and_comm] | rfl
  · rcases src with x | ms <;> simp [vprorqRows, vprordOk, AvxRegOrMem.inScope]

/-- The `/digit`s of a packed shift's forms (`PShift`): one on the forms by an immediate, none on
the others. -/
structure PShift.Digits (f : PShift) : Prop where
  vexImm₁ : ∃ n, f.vexImm.1.digits = [.digit n]
  vexImm₂ : ∃ n, f.vexImm.2.digits = [.digit n]
  vexReg₁ : f.vexReg.1.digits = []
  vexReg₂ : f.vexReg.2.digits = []
  vexMem₁ : f.vexMem.1.digits = []
  vexMem₂ : f.vexMem.2.digits = []
  evexImm : ∀ aw, ∃ n, (f.evexImm aw).digits = [.digit n]
  evexImmMem : ∀ aw, ∃ n, (f.evexImmMem aw).digits = [.digit n]
  evexReg : ∀ aw, (f.evexReg aw).digits = []
  evexMem : ∀ aw, (f.evexMem aw).digits = []

theorem pshiftForms_digits {l : Bool} {n : Width} {f : PShift} (h : pshiftForms l n = some f) : f.Digits := by
  cases l <;> cases n <;> simp only [pshiftForms, Option.some.injEq, reduceCtorEq] at h <;> subst h <;>
    exact ⟨⟨_, rfl⟩, ⟨_, rfl⟩, rfl, rfl, rfl, rfl, fun aw => by cases aw <;> exact ⟨_, rfl⟩,
      fun aw => by cases aw <;> exact ⟨_, rfl⟩, fun aw => by cases aw <;> rfl, fun aw => by cases aw <;> rfl⟩

/-- An instruction without rows, out of scope. -/
theorem encodings_nil_scope (i : Instr) (val : Val) (hr : rows i val = []) (hs : i.inScope = false) :
    (encodings i val).isEmpty = !(i.inScope && i.isEncodable val) := by
  simp [encodings, hr, hs]

/-- The rows of a packed shift `vpsll n`/`vpsrl n` (`vshiftRows`) are non-empty exactly when the
instruction is in scope and `vshiftOk`. -/
theorem vshift_encodable (f : PShift) (hf : f.Digits) (aw : AvxWidth) (dst : AvxDst aw) (src : AvxRegOrMem aw)
    (c : AvxShiftCount) (val : Val) (i : Instr) (hrows : rows i val = vshiftRows f val aw dst src c)
    (hok : (i.inScope && i.isEncodable val) =
      (c.inScope && dst.inScope && src.inScope && vshiftOk val aw dst src c)) :
    (encodings i val).isEmpty = !(i.inScope && i.isEncodable val) := by
  rw [encodings_isEmpty, hrows, hok]
  obtain ⟨⟨n₁, hi₁⟩, ⟨n₂, hi₂⟩, hr₁, hr₂, hm₁, hm₂, hei, heim, her, hem⟩ := hf
  unfold vshiftRows
  split
  · rename_i hs
    rcases aw with _ | _ | _ <;> rcases dst with (d | d | d) | md <;> rcases src with (x | x | x) | ms <;>
      simp only [vshiftVexShape, Bool.false_eq_true] at hs
    all_goals
      simp only [vexShiftRows]
      rcases c with ((y | y | y) | my) | v
      · simp only [Bool.and_eq_true, decide_eq_true_eq] at hs
        simp [vexShiftRow, hs.1.1, hs.1.2, hs.2, vexRow_rr_isSome _ _ _ _ _ hr₁, vexRow_rr_isSome _ _ _ _ _ hr₂,
          vshiftOk, AvxRegOrMem.inScope, AvxShiftCount.inScope]
      · simp [vexShiftRow, vexRow_rm_isSome _ _ _ _ _ hm₁, vexRow_rm_isSome _ _ _ _ _ hm₂, vshiftOk,
          AvxRegOrMem.inScope, AvxShiftCount.inScope, Bool.and_comm]
      · have hi := imm8Place_isSome val v
        simp only [vexShiftRow]
        cases hp : imm8Place val v with
        | none => rw [hp] at hi; simp [vshiftOk, ← hi, AvxShiftCount.inScope, AvxRegOrMem.inScope]
        | some ip =>
          rw [hp] at hi
          obtain ⟨bs, rfl⟩ := imm8Place_imm hp
          simp [vexRow_ri_isSome _ _ _ _ _ _ hi₁, vexRow_ri_isSome _ _ _ _ _ _ hi₂, vshiftOk, ← hi,
            AvxShiftCount.inScope, AvxRegOrMem.inScope]
  · rcases dst with d | md
    · rcases src with x | ms <;> rcases c with (y | my) | v
      · have := evexRow_rr_isSome val (f.evexReg aw) x.base.num d.base.num y.base.num [] (her aw) (.inl rfl)
        simp only [List.append_nil] at this
        simp [evexShiftRows, this, vshiftOk, AvxRegOrMem.inScope, AvxShiftCount.inScope]
      · have := evexRow_rm_isSome val (f.evexMem aw) x.base.num d.base.num (f.evexMem aw).encoding.disp8n my []
          (hem aw) (.inl rfl)
        simp only [List.append_nil] at this
        simp [evexShiftRows, Place.evexMem, this, vshiftOk, AvxRegOrMem.inScope, AvxShiftCount.inScope, Bool.and_comm]
      · have hi := imm8Place_isSome val v
        obtain ⟨k, hk⟩ := hei aw
        simp only [evexShiftRows]
        cases hp : imm8Place val v with
        | none => rw [hp] at hi; simp [vshiftOk, ← hi]
        | some ip =>
          rw [hp] at hi
          obtain ⟨bs, rfl⟩ := imm8Place_imm hp
          simp [evexRow_ri_isSome val _ d.base.num x.base.num k bs hk, vshiftOk, ← hi, AvxShiftCount.inScope,
            AvxRegOrMem.inScope]
      · simp [evexShiftRows, vshiftOk]
      · simp [evexShiftRows, vshiftOk]
      · have hi := imm8Place_isSome val v
        obtain ⟨k, hk⟩ := heim aw
        simp only [evexShiftRows, Place.evexMem]
        cases hp : imm8Place val v with
        | none => rw [hp] at hi; simp [vshiftOk, ← hi]
        | some ip =>
          rw [hp] at hi
          obtain ⟨bs, rfl⟩ := imm8Place_imm hp
          simp [evexRow_mi_isSome val _ d.base.num _ k ms bs hk, vshiftOk, ← hi, AvxShiftCount.inScope,
            AvxRegOrMem.inScope, Bool.and_comm]
    · rcases src with x | ms <;> rcases c with (y | my) | v <;> simp [evexShiftRows, vshiftOk]

/-- The legacy SSE2 rows of a packed shift `psll n`/`psrl n` (`sseShiftRows`) are non-empty exactly
when the instruction is in scope and `sseShiftOk`. -/
theorem sseShift_encodable (f : PShift) (aw : AvxWidth) (dst : AvxDst aw) (c : AvxShiftCount) (val : Val)
    (i : Instr) (hrows : rows i val = sseShiftRows f val aw dst c)
    (hok : (i.inScope && i.isEncodable val) = (c.inScope && dst.inScope && sseShiftOk val aw dst c)) :
    (encodings i val).isEmpty = !(i.inScope && i.isEncodable val) := by
  rw [encodings_isEmpty, hrows, hok]
  have hrow := row0_encode_isSome val
  rcases aw with _ | _ | _ <;> rcases dst with (d | d | d) | md <;>
    rcases c with ((s | s | s) | m) | v <;>
    simp only [sseShiftRows, sseShiftOk, List.any_nil, Bool.not_false, Bool.false_and, Bool.and_false]
  all_goals try rfl
  · simp only [AvxShiftCount.inScope, AvxRegOrMem.inScope, Bool.true_and]
    by_cases hd : d.num < 16 <;> by_cases hs : s.num < 16 <;>
      simp only [hd, hs, and_self, and_false, false_and, decide_true, decide_false, ite_true, ite_false,
        List.any_nil, List.any_cons, Bool.or_false, Bool.and_true, Bool.and_false, Bool.not_false, Bool.not_true]
    rw [hrow _ _ (by simp [Place.disjoint, Place.usesR, Place.usesB])]
    simp [rexInfo, List.foldlM, RexInfo.add, Place.info]
  · simp only [AvxShiftCount.inScope, AvxRegOrMem.inScope, Bool.true_and]
    by_cases hd : d.num < 16 <;>
      simp only [hd, decide_true, decide_false, ite_true, ite_false,
        List.any_nil, List.any_cons, Bool.or_false, Bool.and_true, Bool.and_false, Bool.not_false, Bool.true_and,
        Bool.false_and]
    rw [hrow _ _ (by simp [Place.disjoint, Place.usesR, Place.usesB])]
    simp only [rexInfo, List.foldlM, RexInfo.add, Place.info]
    cases m.inScope <;> cases m.ok val <;> simp
  · have hi := imm8Place_isSome val v
    simp only [AvxShiftCount.inScope, AvxRegOrMem.inScope, Bool.true_and]
    cases hp : imm8Place val v with
    | none => rw [hp] at hi; simp [← hi]
    | some ip =>
      rw [hp] at hi
      obtain ⟨bs, rfl⟩ := imm8Place_imm hp
      by_cases hd : d.num < 16 <;>
        simp only [hd, decide_true, decide_false, ite_true, ite_false, List.any_nil, List.any_cons,
          Bool.or_false, Bool.and_true, Bool.and_false, Bool.not_false, Bool.true_and, Bool.false_and, ← hi]
      rw [hrow _ _ (by simp [Place.disjoint, Place.usesR, Place.usesB])]
      simp [rexInfo, List.foldlM, RexInfo.add, Place.info]

theorem vpsrl_encodable (n : Width) (aw : AvxWidth) (dst : AvxDst aw) (src : AvxRegOrMem aw) (c : AvxShiftCount)
    (val : Val) :
    (encodings (.avx .W64 aw (.vpsrl n dst src c)) val).isEmpty =
      !((Instr.avx .W64 aw (.vpsrl n dst src c)).inScope &&
        (Instr.avx .W64 aw (.vpsrl n dst src c)).isEncodable val) := by
  cases n
  case W8 => exact encodings_nil_scope _ _ rfl rfl
  case W16 =>
    exact vshift_encodable _ (pshiftForms_digits (l := false) (n := .W16) rfl) aw dst src c val
      (.avx .W64 aw (.vpsrl .W16 dst src c)) rfl (by cases aw <;> rfl)
  case W64 =>
    exact vshift_encodable _ (pshiftForms_digits (l := false) (n := .W64) rfl) aw dst src c val
      (.avx .W64 aw (.vpsrl .W64 dst src c)) rfl (by cases aw <;> rfl)
  case W32 =>
    cases c
    case imm8 c => exact vpsrld_encodable aw dst src c val
    case regOrMem r =>
      exact vshift_encodable _ (pshiftForms_digits (l := false) (n := .W32) rfl) aw dst src _ val
        (.avx .W64 aw (.vpsrl .W32 dst src (.regOrMem r))) rfl (by cases aw <;> rfl)

theorem vpsll_encodable (n : Width) (aw : AvxWidth) (dst : AvxDst aw) (src : AvxRegOrMem aw) (c : AvxShiftCount)
    (val : Val) :
    (encodings (.avx .W64 aw (.vpsll n dst src c)) val).isEmpty =
      !((Instr.avx .W64 aw (.vpsll n dst src c)).inScope &&
        (Instr.avx .W64 aw (.vpsll n dst src c)).isEncodable val) := by
  cases n
  case W8 => exact encodings_nil_scope _ _ rfl rfl
  case W16 =>
    exact vshift_encodable _ (pshiftForms_digits (l := true) (n := .W16) rfl) aw dst src c val
      (.avx .W64 aw (.vpsll .W16 dst src c)) rfl (by cases aw <;> rfl)
  case W32 =>
    exact vshift_encodable _ (pshiftForms_digits (l := true) (n := .W32) rfl) aw dst src c val
      (.avx .W64 aw (.vpsll .W32 dst src c)) rfl (by cases aw <;> rfl)
  case W64 =>
    exact vshift_encodable _ (pshiftForms_digits (l := true) (n := .W64) rfl) aw dst src c val
      (.avx .W64 aw (.vpsll .W64 dst src c)) rfl (by cases aw <;> rfl)

theorem psll_encodable (n : Width) (aw : AvxWidth) (dst : AvxDst aw) (c : AvxShiftCount) (val : Val) :
    (encodings (.avx .W64 aw (.psll n dst c)) val).isEmpty =
      !((Instr.avx .W64 aw (.psll n dst c)).inScope &&
        (Instr.avx .W64 aw (.psll n dst c)).isEncodable val) := by
  cases n
  case W8 => exact encodings_nil_scope _ _ rfl rfl
  case W16 =>
    exact sseShift_encodable _ aw dst c val (.avx .W64 aw (.psll .W16 dst c)) rfl (by cases aw <;> rfl)
  case W32 =>
    exact sseShift_encodable _ aw dst c val (.avx .W64 aw (.psll .W32 dst c)) rfl (by cases aw <;> rfl)
  case W64 =>
    exact sseShift_encodable _ aw dst c val (.avx .W64 aw (.psll .W64 dst c)) rfl (by cases aw <;> rfl)

theorem psrl_encodable (n : Width) (aw : AvxWidth) (dst : AvxDst aw) (c : AvxShiftCount) (val : Val) :
    (encodings (.avx .W64 aw (.psrl n dst c)) val).isEmpty =
      !((Instr.avx .W64 aw (.psrl n dst c)).inScope &&
        (Instr.avx .W64 aw (.psrl n dst c)).isEncodable val) := by
  cases n
  case W8 => exact encodings_nil_scope _ _ rfl rfl
  case W16 =>
    exact sseShift_encodable _ aw dst c val (.avx .W64 aw (.psrl .W16 dst c)) rfl (by cases aw <;> rfl)
  case W32 =>
    exact sseShift_encodable _ aw dst c val (.avx .W64 aw (.psrl .W32 dst c)) rfl (by cases aw <;> rfl)
  case W64 =>
    exact sseShift_encodable _ aw dst c val (.avx .W64 aw (.psrl .W64 dst c)) rfl (by cases aw <;> rfl)

/-- A memory operand in scope at a 32-bit address size is in scope at 64 bits. -/
theorem inScope_of_memInScope32 {w} (d : RegOrMem w) (h : memInScope32 d.mem? = true) : d.inScope = true := by
  rcases d with _ | ⟨base, idx, disp⟩
  · rfl
  · rcases base with _ | _ | _ <;> rcases idx with _ | _ <;> first | rfl | cases h

/-- A two-operand instruction whose memory operand is in scope at a 32-bit address size is in scope
at 64 bits. -/
theorem inScope_of_memOf32 {w} (dst : RegOrMem w) (src : Operand w) : memInScope32 (memOf? dst src) = true →
    (dst.inScope && (match src with | .regOrMem s => s.inScope | .imm _ => true)) = true := by
  intro h
  rcases dst with d | m <;> rcases src with (s | s) | c
  · cases h
  · simpa [RegOrMem.inScope] using inScope_of_memInScope32 (.mem s : RegOrMem w) h
  · cases h
  · simpa [RegOrMem.inScope] using inScope_of_memInScope32 (.mem m : RegOrMem w) h
  · cases h
  · simpa [RegOrMem.inScope] using inScope_of_memInScope32 (.mem m : RegOrMem w) h

/-- A memory operand in scope at a 32-bit address size is in scope at 64 bits. -/
theorem AddrExpr.inScope_of_inScope32 (m : AddrExpr) (h : m.inScope32 = true) : m.inScope = true :=
  inScope_of_memInScope32 (w := .W64) (.mem m) h

/-- The operands of a two-operand SSE instruction whose memory operand is in scope at a 32-bit
address size are in scope at 64 bits. -/
theorem inScope_of_avxMem32 {w} (dst : AvxDst w) (src : AvxRegOrMem w) (h : memInScope32 (avxMem? dst src) = true) :
    (dst.inScope && src.inScope) = true := by
  rcases dst with d | m <;> rcases src with s | m'
  · cases h
  · simp only [avxMem?, memInScope32, Option.any_some] at h
    simp [AvxRegOrMem.inScope, AddrExpr.inScope_of_inScope32 _ h]
  · simp only [avxMem?, memInScope32, Option.any_some] at h
    simp [AvxRegOrMem.inScope, AddrExpr.inScope_of_inScope32 _ h]
  · cases h

/-- The operands of a three-operand vector instruction whose memory operand (`avxMem3?`) is in scope
at a 32-bit address size are in scope at 64 bits. -/
theorem inScope_of_avxMem3 {w} (dst : AvxDst w) (a b : AvxRegOrMem w) (h : memInScope32 (avxMem3? dst a b) = true) :
    (dst.inScope && a.inScope && b.inScope) = true := by
  rcases dst with d | m <;> rcases a with s | m' <;> rcases b with t | m'' <;> try cases h
  simp only [avxMem3?, memInScope32, Option.any_some] at h
  simp [AvxRegOrMem.inScope, AddrExpr.inScope_of_inScope32 _ h]

/-- `vinserti64x4`'s memory source in scope at a 32-bit address size is in scope at 64 bits. -/
theorem inScope_of_avxMemIns {w} (dst : AvxDst w) (a : AvxRegOrMem w) (b : AvxRegOrMem .W256)
    (h : memInScope32 (avxMemIns? dst a b) = true) : (dst.inScope && a.inScope && b.inScope) = true := by
  rcases dst with d | m <;> rcases a with s | m' <;> rcases b with t | m'' <;> try cases h
  simp only [avxMemIns?, memInScope32, Option.any_some] at h
  simp [AvxRegOrMem.inScope, AddrExpr.inScope_of_inScope32 _ h]

/-- `movsx`/`movzx`: a memory source in scope at a 32-bit address size, into a register, is in
scope at 64 bits. -/
theorem inScope_of_movxMem {w w'} (d : RegOrMem w) (s : RegOrMem w') (h : memInScope32 (movxMem? d s) = true) :
    (d.inScope && s.inScope) = true := by
  rcases d with _ | _
  · rw [inScope_of_memInScope32 s h]; rfl
  · cases h

/-- `movbe`: a memory operand in scope at a 32-bit address size, with a register, is in scope at 64
bits. -/
theorem inScope_of_movbeMem {w} (d s : RegOrMem w) (hw : (w != .W8) = true)
    (h : memInScope32 (movbeMem? d s) = true) :
    (Instr.regular .W64 w (.movbe d s)).inScope = true := by
  rw [inScope_movbe]; simp only [hw, Bool.true_and]
  rcases d with _ | _ <;> rcases s with _ | _ <;> first | cases h | skip
  · rw [inScope_of_memInScope32 (.mem _) h]; rfl
  · rw [inScope_of_memInScope32 (.mem _) h]; rfl

/-! ## `tzcnt`, `lzcnt`, `popcnt`, `bsr`, `bsf`, `btc`, `xchg` -/

theorem cnt_encodable (op : CntOp) (w : Width) (d : Reg w) (src : RegOrMem w) (val : Val)
    (mk : Reg w → RegOrMem w → Operation w) (hrows : ∀ v, rows (.regular .W64 w (mk d src)) v = cntRows op w d src)
    (hscope : (Instr.regular .W64 w (mk d src)).inScope = src.inScope)
    (henc : (Instr.regular .W64 w (mk d src)).isEncodable val =
      (w != .W8 && src.ok val && rexOk w (d.needsRex || src.needsRex) (d.isHigh || src.isHigh))) :
    (encodings (.regular .W64 w (mk d src)) val).isEmpty =
      !((Instr.regular .W64 w (mk d src)).inScope && (Instr.regular .W64 w (mk d src)).isEncodable val) := by
  rw [encodings_isEmpty, hrows, hscope, henc]
  by_cases hb : w = .W8
  · subst hb; simp [cntRows, show (Width.W8 == Width.W8) = true from rfl, bne]
  · have hb' : (w == .W8) = false := by cases w <;> first | rfl | exact absurd rfl hb
    simp only [cntRows, hb', ite_false, Bool.false_eq_true, bne, Bool.not_false, Bool.true_and]
    cases op.f3 <;> simp only [ite_true, ite_false, Bool.false_eq_true, List.any_cons, List.any_nil,
      Bool.or_false, Row.encode_withRep_isSome, rr_rows_encodable, Bool.and_assoc]

theorem rows_bt (op : BtOp) (w : Width) (dst : Dst w) (src : Operand w) (val : Val) :
    rows (.regular .W64 w (op.op dst src)) val = btRows op val w dst src := by cases op <;> rfl

theorem rows_btc (w : Width) (dst : Dst w) (src : Operand w) (val : Val) :
    rows (.regular .W64 w (.btc dst src)) val = btRows .btc val w dst src := rfl

theorem inScope_bt (op : BtOp) (w : Width) (dst : Dst w) (src : Operand w) :
    (Instr.regular .W64 w (op.op dst src)).inScope =
      (dst.inScope && (match src with | .regOrMem s => s.inScope | .imm _ => true)) := by cases op <;> rfl

theorem inScope_btc (w : Width) (dst : Dst w) (src : Operand w) :
    (Instr.regular .W64 w (.btc dst src)).inScope =
      (dst.inScope && (match src with | .regOrMem s => s.inScope | .imm _ => true)) := rfl

theorem isEncodable_bt (op : BtOp) (w : Width) (dst : Dst w) (src : Operand w) (val : Val) :
    (Instr.regular .W64 w (op.op dst src)).isEncodable val = (match src with
      | .regOrMem (.reg s) => w != .W8 && dst.ok val && rexOk w (s.needsRex || dst.needsRex) (s.isHigh || dst.isHigh)
      | .regOrMem (.mem _) => false
      | .imm c => w != .W8 && dst.ok val && rexOk w dst.needsRex dst.isHigh && imm8Ok val c) := by
  cases op <;> rcases src with (s | m) | c <;> rfl

theorem bt_encodable (op : BtOp) (w : Width) (dst : Dst w) (src : Operand w) (val : Val) :
    (encodings (.regular .W64 w (op.op dst src)) val).isEmpty =
      !((Instr.regular .W64 w (op.op dst src)).inScope && (Instr.regular .W64 w (op.op dst src)).isEncodable val) := by
  rw [encodings_isEmpty, rows_bt, inScope_bt, isEncodable_bt]
  rcases src with (s | m) | c
  · show _ = !((dst.inScope && (RegOrMem.reg s).inScope) &&
        (w != .W8 && dst.ok val && rexOk w (s.needsRex || dst.needsRex) (s.isHigh || dst.isHigh)))
    by_cases hb : w = .W8
    · subst hb; simp [btRows, show (Width.W8 == Width.W8) = true from rfl, bne]
    · have hb' : (w == .W8) = false := by cases w <;> first | rfl | exact absurd rfl hb
      simp only [btRows, hb', ite_false, Bool.false_eq_true, bne, Bool.not_false, Bool.true_and,
        RegOrMem.inScope, Bool.and_true, List.any_cons, List.any_nil, Bool.or_false, rr_rows_encodable,
        Bool.and_assoc]
  · show _ = !((dst.inScope && (RegOrMem.mem (w := w) m).inScope) && false)
    simp [btRows]
  · show _ = !((dst.inScope && true) &&
        (w != .W8 && dst.ok val && rexOk w dst.needsRex dst.isHigh && imm8Ok val c))
    have h2 : ∀ (f : FormName) (bs : List UInt8), ((row w f [.ofRm dst, .imm bs]).encode val false).isSome =
        (dst.inScope && dst.ok val && rexOk w dst.needsRex dst.isHigh) := by
      intro f bs
      rw [row_encode_isSome _ _ _ _ (by simp [Place.disjoint, Place.usesR, Place.usesB]), rexInfo_ofRm_imm]
      simp only [rexOk]
      cases dst.inScope <;> cases dst.ok val <;> cases dst.isHigh <;> cases dst.needsRex <;> cases w <;> rfl
    by_cases hb : w = .W8
    · subst hb; simp [btRows, show (Width.W8 == Width.W8) = true from rfl, bne]
    · have hb' : (w == .W8) = false := by cases w <;> first | rfl | exact absurd rfl hb
      simp only [btRows, hb', ite_false, Bool.false_eq_true, bne, Bool.not_false, Bool.true_and,
        Bool.and_true, imm8Ok]
      generalize hc : val c = v
      by_cases hv : -128 ≤ v.toInt ∧ v.toInt < 256
      · simp only [hv, and_self, ite_true, decide_true, List.any_cons, List.any_nil, Bool.or_false, h2,
          Bool.and_true, Bool.and_assoc]
      · simp only [hv, ite_false, decide_false, List.any_nil, Bool.and_false]

theorem btc_encodable (w : Width) (dst : Dst w) (src : Operand w) (val : Val) :
    (encodings (.regular .W64 w (.btc dst src)) val).isEmpty =
      !((Instr.regular .W64 w (.btc dst src)).inScope && (Instr.regular .W64 w (.btc dst src)).isEncodable val) :=
  bt_encodable .btc w dst src val

theorem rows_xchg (w : Width) (dst : Dst w) (src : Reg w) (val : Val) :
    rows (.regular .W64 w (.xchg dst src)) val = xchgRows w dst src := rfl

theorem inScope_xchg (w : Width) (dst : Dst w) (src : Reg w) :
    (Instr.regular .W64 w (.xchg dst src)).inScope = !isMem dst := rfl

theorem isEncodable_xchg (w : Width) (dst : Dst w) (src : Reg w) (val : Val) :
    (Instr.regular .W64 w (.xchg dst src)).isEncodable val =
      (dst.ok val && rexOk w (src.needsRex || dst.needsRex) (src.isHigh || dst.isHigh)) := rfl

theorem xchg_encodable (w : Width) (dst : Dst w) (src : Reg w) (val : Val) :
    (encodings (.regular .W64 w (.xchg dst src)) val).isEmpty =
      !((Instr.regular .W64 w (.xchg dst src)).inScope && (Instr.regular .W64 w (.xchg dst src)).isEncodable val) := by
  rw [encodings_isEmpty, rows_xchg, inScope_xchg, isEncodable_xchg]
  rcases dst with d | m
  · show (!(xchgRows w (.reg d) src).any _) =
        !(true && (true && rexOk w (src.needsRex || d.needsRex) (src.isHigh || d.isHigh)))
    by_cases hb : w = .W8
    · subst hb
      simp only [xchgRows, show (Width.W8 == Width.W8) = true from rfl, ite_true, List.any_cons, List.any_nil,
        Bool.or_false, rr_rows_encodable, Bool.true_and]
      rfl
    · have hb' : (w == .W8) = false := by cases w <;> first | rfl | exact absurd rfl hb
      have hs : src.isHigh = false := RegOrMem.isHigh_ne8 (.reg src) hb
      have hd : d.isHigh = false := RegOrMem.isHigh_ne8 (.reg d) hb
      have hok : rexOk w (src.needsRex || d.needsRex) (src.isHigh || d.isHigh) = true := by
        simp [rexOk, hs, hd]
      have hop : ∀ r : Reg w, ((row w .XCHG_GPRv_OrAX_0 [.ofOpReg r]).encode val false).isSome = true := by
        intro r
        have hr : r.isHigh = false := RegOrMem.isHigh_ne8 (.reg r) hb
        rw [row_encode_isSome _ _ _ _ (by simp), rexInfo_opReg]
        simp [rexInfo, List.foldlM, hr]
      have hrr : ((row w .XCHG_GPRv_GPRv [.ofReg src, .ofRm (.reg d)]).encode val false).isSome = true := by
        rw [rr_rows_encodable]
        exact hok
      rw [hok]
      simp only [xchgRows, hb', ite_false, Bool.false_eq_true]
      split
      · cases w
        · exact absurd rfl hb
        · rw [List.any_cons, formRow_encode_isSome _ _ _ _ _ List.Pairwise.nil]; rfl
        · simp [hrr]
        · rw [List.any_cons, row0_encode_isSome _ _ _ List.Pairwise.nil]; rfl
      · split
        · simp [hop]
        · split
          · simp [hop]
          · simp [hrr]
  · rfl

/-- `rows32` of no rows: an instruction at a 32-bit address size whose rows at 64 bits are none. -/
theorem rows32_nil (m : Option AddrExpr) : rows32 m [] = [] := by
  unfold rows32; split <;> rfl

/-- `encodings_isEmpty_iff` for an instruction `i` at a 32-bit address size whose rows are those of
`i64` with a `67` (`rows32`), given it for `i64`: `i` is in scope where its memory operand `m` is in
scope at 32 bits, and encodable where `i64` is. -/

theorem encodings32_isEmpty (i i64 : Instr) (m : Option AddrExpr) (val : Val)
    (hrows : rows i val = rows32 m (rows i64 val)) (hscope : i.inScope = memInScope32 m)
    (henc : i.isEncodable val = i64.isEncodable val) (hsc : memInScope32 m = true → i64.inScope = true)
    (h64 : (encodings i64 val).isEmpty = !(i64.inScope && i64.isEncodable val)) :
    (encodings i val).isEmpty = !(i.inScope && i.isEncodable val) := by
  rw [encodings_isEmpty, hrows, hscope, henc]
  unfold rows32
  cases h : memInScope32 m
  · rfl
  · simp only [ite_true, List.any_map, Function.comp_def, Row.encode_withAsz_isSome]
    rw [← encodings_isEmpty, h64, hsc h]

/-- `encodings_isEmpty_iff` for a two-operand ALU operation at a 32-bit address size. -/
theorem alu32_encodable (w : Width) (mk : Dst w → Operand w → Operation w) (op : AluOp) (hop : AluInstr w mk op)
    (h32 : AluInstr32 w mk) (dst : Dst w) (src : Operand w) (val : Val) :
    (encodings (.regular .W32 w (mk dst src)) val).isEmpty =
      !((Instr.regular .W32 w (mk dst src)).inScope && (Instr.regular .W32 w (mk dst src)).isEncodable val) :=
  encodings32_isEmpty _ _ _ val (h32 dst src val).1 (h32 dst src val).2.1 (h32 dst src val).2.2
    (fun h => by rw [(hop dst src val).2.1]; exact inScope_of_memOf32 dst src h) (alu_encodable w mk op hop dst src val)

/-- A packed shift `vpsll`/`vpsrl` whose memory operand is in scope at a 32-bit address size is in
scope at 64 bits. -/
theorem inScope_of_vshiftMem32 {w} (dst : AvxDst w) (src : AvxRegOrMem w) (c : AvxShiftCount)
    (h : memInScope32 (vshiftMem? dst src c) = true) : (c.inScope && dst.inScope && src.inScope) = true := by
  rcases c with r | v
  · rcases dst with d | md <;> rcases src with s | ms <;> try exact absurd h Bool.false_ne_true
    rcases r with x | m
    · exact absurd h Bool.false_ne_true
    · simp only [vshiftMem?, AvxRegOrMem.mem?, memInScope32, Option.any_some] at h
      simp [AvxShiftCount.inScope, AvxRegOrMem.inScope, AddrExpr.inScope_of_inScope32 _ h]
  · have := inScope_of_avxMem32 dst src h
    simpa [AvxShiftCount.inScope] using this

/-- A legacy packed shift `psll`/`psrl` whose memory operand is in scope at a 32-bit address size is
in scope at 64 bits. -/
theorem inScope_of_psShiftMem32 {w} (dst : AvxDst w) (c : AvxShiftCount)
    (h : memInScope32 (psShiftMem? dst c) = true) : (c.inScope && dst.inScope) = true := by
  rcases dst with d | md
  · rcases c with (x | m) | v
    · exact absurd h Bool.false_ne_true
    · simp only [psShiftMem?, AvxShiftCount.mem?, AvxRegOrMem.mem?, memInScope32, Option.any_some] at h
      simp [AvxShiftCount.inScope, AvxRegOrMem.inScope, AddrExpr.inScope_of_inScope32 _ h]
    · exact absurd h Bool.false_ne_true
  · exact absurd h Bool.false_ne_true

/-- The encoder produces an encoding of `i` exactly when `i` is in scope and an assembler accepts
it. -/
theorem encodings_isEmpty_iff (i : Instr) (val : Val) :
    (encodings i val).isEmpty = !(i.inScope && i.isEncodable val) := by
  rcases i with ⟨aw, w, op⟩ | ⟨aw, w, op⟩
  · cases aw
    case W32 =>
      cases op
      case movs rep | stos rep =>
        rw [encodings_isEmpty]
        cases rep <;> cases w <;> rfl
      case jrcxz => exact jrcxz32_encodable _ _ _
      case loop => exact loop32_encodable _ _ _ _
      case inc d =>
        exact encodings32_isEmpty _ (.regular .W64 w (.inc d)) d.mem? val rfl rfl rfl (inScope_of_memInScope32 d)
          (un_encodable .inc _ _ _ _ (fun _ => rfl) rfl rfl)
      case dec d =>
        exact encodings32_isEmpty _ (.regular .W64 w (.dec d)) d.mem? val rfl rfl rfl (inScope_of_memInScope32 d)
          (un_encodable .dec _ _ _ _ (fun _ => rfl) rfl rfl)
      case neg d =>
        exact encodings32_isEmpty _ (.regular .W64 w (.neg d)) d.mem? val rfl rfl rfl (inScope_of_memInScope32 d)
          (un_encodable .neg _ _ _ _ (fun _ => rfl) rfl rfl)
      case not d =>
        exact encodings32_isEmpty _ (.regular .W64 w (.not d)) d.mem? val rfl rfl rfl (inScope_of_memInScope32 d)
          (un_encodable .not _ _ _ _ (fun _ => rfl) rfl rfl)
      case mov dst src =>
        exact encodings32_isEmpty _ (.regular .W64 w (.mov dst src)) (memOf? dst src) val rfl rfl
          (by cases src <;> rfl) (fun h => by rw [inScope_mov]; exact inScope_of_memOf32 dst src h)
          (mov_encodable _ _ _ _)
      case movbe dst src =>
        cases w
        case W8 =>
          rw [encodings_isEmpty]
          show (!(rows32 (movbeMem? dst src) []).any _) = _
          unfold rows32; split <;> rfl
        all_goals
          exact encodings32_isEmpty _ (.regular .W64 _ (.movbe dst src)) (movbeMem? dst src) val rfl rfl rfl
            (inScope_of_movbeMem dst src rfl) (movbe_encodable _ _ _ _)
      case movsx w' dst src =>
        exact encodings32_isEmpty _ (.regular .W64 w (.movsx dst src)) (movxMem? dst src) val rfl rfl rfl
          (inScope_of_movxMem dst src)
          (movx_encodable true _ w' _ _ _ _ (fun _ => rfl) rfl (by cases w <;> cases w' <;> rfl))
      case movzx w' dst src =>
        exact encodings32_isEmpty _ (.regular .W64 w (.movzx dst src)) (movxMem? dst src) val rfl rfl rfl
          (inScope_of_movxMem dst src)
          (movx_encodable false _ w' _ _ _ _ (fun _ => rfl) rfl (by cases w <;> cases w' <;> rfl))
      case lea dst m =>
        exact encodings32_isEmpty _ (.regular .W64 w (.lea dst m)) (some m) val rfl rfl rfl
          (inScope_of_memInScope32 (.mem (w := w) m)) (lea_encodable _ _ _ _)
      case cmovcc cc dst src =>
        exact encodings32_isEmpty _ (.regular .W64 w (.cmovcc cc dst src)) src.mem? val rfl rfl rfl
          (inScope_of_memInScope32 src) (cmov_encodable _ _ _ _ _)
      case setcc cc dst =>
        exact encodings32_isEmpty _ (.regular .W64 w (.setcc cc dst)) dst.mem? val rfl rfl rfl
          (inScope_of_memInScope32 dst) (set_encodable _ _ _ _)
      case mul src =>
        exact encodings32_isEmpty _ (.regular .W64 w (.mul src)) src.mem? val rfl rfl rfl
          (inScope_of_memInScope32 src) (mul_encodable _ _ _)
      case imul1 src =>
        exact encodings32_isEmpty _ (.regular .W64 w (.imul1 src)) src.mem? val rfl rfl rfl
          (inScope_of_memInScope32 src) (imul1_encodable _ _ _)
      case div src =>
        exact encodings32_isEmpty _ (.regular .W64 w (.div src)) src.mem? val rfl rfl rfl
          (inScope_of_memInScope32 src) (div_encodable _ _ _)
      case idiv src =>
        exact encodings32_isEmpty _ (.regular .W64 w (.idiv src)) src.mem? val rfl rfl rfl
          (inScope_of_memInScope32 src) (idiv_encodable _ _ _)
      case adcx d src =>
        exact encodings32_isEmpty _ (.regular .W64 w (.adcx d src)) src.mem? val rfl rfl rfl
          (inScope_of_memInScope32 src) (adx_encodable false _ _ _ _ _ (fun _ => rfl) rfl rfl)
      case adox d src =>
        exact encodings32_isEmpty _ (.regular .W64 w (.adox d src)) src.mem? val rfl rfl rfl
          (inScope_of_memInScope32 src) (adx_encodable true _ _ _ _ _ (fun _ => rfl) rfl rfl)
      case push s =>
        exact encodings32_isEmpty _ (.regular .W64 w (.push s)) s.mem? val rfl rfl (by cases s <;> rfl)
          (fun h => by rcases s with o | c; exact inScope_of_memInScope32 o h; rfl) (push_encodable _ _ _)
      case pop d =>
        exact encodings32_isEmpty _ (.regular .W64 w (.pop d)) d.mem? val rfl rfl rfl (inScope_of_memInScope32 d)
          (pop_encodable _ _ _)
      case jmp t =>
        exact encodings32_isEmpty _ (.regular .W64 w (.jmp t)) t.mem? val rfl rfl rfl
          (fun h => by rcases t with c | r | m; rfl; rfl; exact inScope_of_memInScope32 (.mem m : RegOrMem .W64) h)
          (branch_encodable _ false _ _ _ rfl rfl rfl)
      case call t =>
        exact encodings32_isEmpty _ (.regular .W64 w (.call t)) t.mem? val rfl rfl rfl
          (fun h => by rcases t with c | r | m; rfl; rfl; exact inScope_of_memInScope32 (.mem m : RegOrMem .W64) h)
          (branch_encodable _ true _ _ _ rfl rfl rfl)
      case add => exact alu32_encodable _ _ _ (AluInstr.add _) (AluInstr32.add _) _ _ _
      case sub => exact alu32_encodable _ _ _ (AluInstr.sub _) (AluInstr32.sub _) _ _ _
      case adc => exact alu32_encodable _ _ _ (AluInstr.adc _) (AluInstr32.adc _) _ _ _
      case sbb => exact alu32_encodable _ _ _ (AluInstr.sbb _) (AluInstr32.sbb _) _ _ _
      case and => exact alu32_encodable _ _ _ (AluInstr.and _) (AluInstr32.and _) _ _ _
      case or => exact alu32_encodable _ _ _ (AluInstr.or _) (AluInstr32.or _) _ _ _
      case xor => exact alu32_encodable _ _ _ (AluInstr.xor _) (AluInstr32.xor _) _ _ _
      case cmp => exact alu32_encodable _ _ _ (AluInstr.cmp _) (AluInstr32.cmp _) _ _ _
      case test a b =>
        exact encodings32_isEmpty _ _ _ val ((AluInstr32.test w) a b val).1 ((AluInstr32.test w) a b val).2.1
          ((AluInstr32.test w) a b val).2.2 (fun h => by rw [inScope_test]; exact inScope_of_memOf32 a b h)
          (test_encodable w a b val)
      case imul dst src1 src2 =>
        exact encodings32_isEmpty _ (.regular .W64 w (.imul dst src1 src2)) (memOf? src1 src2) val rfl rfl
          (by rw [isEncodable_imul32, isEncodable_imul]) (inScope_of_memOf32 src1 src2) (imul_encodable _ _ _ _ _)
      case shl dst c =>
        exact encodings32_isEmpty _ (.regular .W64 w (.shl dst c)) dst.mem? val rfl rfl rfl (inScope_of_memInScope32 dst)
          (shift_encodable .shl _ _ _ _ _ (fun _ => rfl) rfl rfl)
      case shr dst c =>
        exact encodings32_isEmpty _ (.regular .W64 w (.shr dst c)) dst.mem? val rfl rfl rfl (inScope_of_memInScope32 dst)
          (shift_encodable .shr _ _ _ _ _ (fun _ => rfl) rfl rfl)
      case sar dst c =>
        exact encodings32_isEmpty _ (.regular .W64 w (.sar dst c)) dst.mem? val rfl rfl rfl (inScope_of_memInScope32 dst)
          (shift_encodable .sar _ _ _ _ _ (fun _ => rfl) rfl rfl)
      case rol dst c =>
        exact encodings32_isEmpty _ (.regular .W64 w (.rol dst c)) dst.mem? val rfl rfl rfl (inScope_of_memInScope32 dst)
          (shift_encodable .rol _ _ _ _ _ (fun _ => rfl) rfl rfl)
      case ror dst c =>
        exact encodings32_isEmpty _ (.regular .W64 w (.ror dst c)) dst.mem? val rfl rfl rfl (inScope_of_memInScope32 dst)
          (shift_encodable .ror _ _ _ _ _ (fun _ => rfl) rfl rfl)
      case rcl dst c =>
        exact encodings32_isEmpty _ (.regular .W64 w (.rcl dst c)) dst.mem? val rfl rfl rfl (inScope_of_memInScope32 dst)
          (shift_encodable .rcl _ _ _ _ _ (fun _ => rfl) rfl rfl)
      case rcr dst c =>
        exact encodings32_isEmpty _ (.regular .W64 w (.rcr dst c)) dst.mem? val rfl rfl rfl (inScope_of_memInScope32 dst)
          (shift_encodable .rcr _ _ _ _ _ (fun _ => rfl) rfl rfl)
      case shld dst src c =>
        exact encodings32_isEmpty _ (.regular .W64 w (.shld dst src c)) dst.mem? val rfl rfl rfl
          (inScope_of_memInScope32 dst) (shld_encodable _ _ _ _ _)
      case shrd dst src c =>
        exact encodings32_isEmpty _ (.regular .W64 w (.shrd dst src c)) dst.mem? val rfl rfl rfl
          (inScope_of_memInScope32 dst) (shrd_encodable _ _ _ _ _)
      case mulx hi lo src =>
        exact encodings32_isEmpty _ (.regular .W64 w (.mulx hi lo src)) src.mem? val rfl rfl rfl
          (inScope_of_memInScope32 src) (mulx_encodable _ _ _ _ _)
      case tzcnt d src =>
        exact encodings32_isEmpty _ (.regular .W64 w (.tzcnt d src)) src.mem? val rfl rfl rfl
          (inScope_of_memInScope32 src) (cnt_encodable .tzcnt _ _ _ _ _ (fun _ => rfl) rfl rfl)
      case lzcnt d src =>
        exact encodings32_isEmpty _ (.regular .W64 w (.lzcnt d src)) src.mem? val rfl rfl rfl
          (inScope_of_memInScope32 src) (cnt_encodable .lzcnt _ _ _ _ _ (fun _ => rfl) rfl rfl)
      case popcnt d src =>
        exact encodings32_isEmpty _ (.regular .W64 w (.popcnt d src)) src.mem? val rfl rfl rfl
          (inScope_of_memInScope32 src) (cnt_encodable .popcnt _ _ _ _ _ (fun _ => rfl) rfl rfl)
      case bsr d src =>
        exact encodings32_isEmpty _ (.regular .W64 w (.bsr d src)) src.mem? val rfl rfl rfl
          (inScope_of_memInScope32 src) (cnt_encodable .bsr _ _ _ _ _ (fun _ => rfl) rfl rfl)
      case bsf d src =>
        exact encodings32_isEmpty _ (.regular .W64 w (.bsf d src)) src.mem? val rfl rfl rfl
          (inScope_of_memInScope32 src) (cnt_encodable .bsf _ _ _ _ _ (fun _ => rfl) rfl rfl)
      case bt dst src =>
        exact encodings32_isEmpty _ (.regular .W64 w (.bt dst src)) (memOf? dst src) val rfl rfl
          (by rcases src with (s | m) | c <;> rfl) (inScope_of_memOf32 dst src) (bt_encodable .bt _ _ _ _)
      case bts dst src =>
        exact encodings32_isEmpty _ (.regular .W64 w (.bts dst src)) (memOf? dst src) val rfl rfl
          (by rcases src with (s | m) | c <;> rfl) (inScope_of_memOf32 dst src) (bt_encodable .bts _ _ _ _)
      case btr dst src =>
        exact encodings32_isEmpty _ (.regular .W64 w (.btr dst src)) (memOf? dst src) val rfl rfl
          (by rcases src with (s | m) | c <;> rfl) (inScope_of_memOf32 dst src) (bt_encodable .btr _ _ _ _)
      case btc dst src =>
        exact encodings32_isEmpty _ (.regular .W64 w (.btc dst src)) (memOf? dst src) val rfl rfl
          (by rcases src with (s | m) | c <;> rfl) (inScope_of_memOf32 dst src) (btc_encodable _ _ _ _)
      case rorx d src c =>
        exact encodings32_isEmpty _ (.regular .W64 w (.rorx d src c)) src.mem? val rfl rfl rfl
          (inScope_of_memInScope32 src) (rorx_encodable _ _ _ _ _)
      case shlx d src cnt =>
        exact encodings32_isEmpty _ (.regular .W64 w (.shlx d src cnt)) src.mem? val rfl rfl rfl
          (inScope_of_memInScope32 src) (shiftx_encodable .shlx _ _ _ _ _ _ (.inl ⟨rfl, rfl⟩))
      case shrx d src cnt =>
        exact encodings32_isEmpty _ (.regular .W64 w (.shrx d src cnt)) src.mem? val rfl rfl rfl
          (inScope_of_memInScope32 src) (shiftx_encodable .shrx _ _ _ _ _ _ (.inr (.inl ⟨rfl, rfl⟩)))
      case sarx d src cnt =>
        exact encodings32_isEmpty _ (.regular .W64 w (.sarx d src cnt)) src.mem? val rfl rfl rfl
          (inScope_of_memInScope32 src) (shiftx_encodable .sarx _ _ _ _ _ _ (.inr (.inr ⟨rfl, rfl⟩)))
      case andn d v src =>
        exact encodings32_isEmpty _ (.regular .W64 w (.andn d v src)) src.mem? val rfl rfl rfl
          (inScope_of_memInScope32 src) (bmi3_encodable .andn _ _ _ _ _ _ rfl rfl rfl)
      case bextr d src v =>
        exact encodings32_isEmpty _ (.regular .W64 w (.bextr d src v)) src.mem? val rfl rfl rfl
          (inScope_of_memInScope32 src) (bmi3_encodable .bextr _ _ _ _ _ _ rfl rfl rfl)
      case bzhi d src v =>
        exact encodings32_isEmpty _ (.regular .W64 w (.bzhi d src v)) src.mem? val rfl rfl rfl
          (inScope_of_memInScope32 src) (bmi3_encodable .bzhi _ _ _ _ _ _ rfl rfl rfl)
      case pdep d v src =>
        exact encodings32_isEmpty _ (.regular .W64 w (.pdep d v src)) src.mem? val rfl rfl rfl
          (inScope_of_memInScope32 src) (bmi3_encodable .pdep _ _ _ _ _ _ rfl rfl rfl)
      case pext d v src =>
        exact encodings32_isEmpty _ (.regular .W64 w (.pext d v src)) src.mem? val rfl rfl rfl
          (inScope_of_memInScope32 src) (bmi3_encodable .pext _ _ _ _ _ _ rfl rfl rfl)
      case blsi d src =>
        exact encodings32_isEmpty _ (.regular .W64 w (.blsi d src)) src.mem? val rfl rfl rfl
          (inScope_of_memInScope32 src) (bls_encodable .blsi _ _ _ _ _ rfl rfl rfl)
      case blsmsk d src =>
        exact encodings32_isEmpty _ (.regular .W64 w (.blsmsk d src)) src.mem? val rfl rfl rfl
          (inScope_of_memInScope32 src) (bls_encodable .blsmsk _ _ _ _ _ rfl rfl rfl)
      case blsr d src =>
        exact encodings32_isEmpty _ (.regular .W64 w (.blsr d src)) src.mem? val rfl rfl rfl
          (inScope_of_memInScope32 src) (bls_encodable .blsr _ _ _ _ _ rfl rfl rfl)
      all_goals rfl
    all_goals try rfl
    cases op
    case add => exact alu_encodable _ _ _ (AluInstr.add _) _ _ _
    case sub => exact alu_encodable _ _ _ (AluInstr.sub _) _ _ _
    case adc => exact alu_encodable _ _ _ (AluInstr.adc _) _ _ _
    case sbb => exact alu_encodable _ _ _ (AluInstr.sbb _) _ _ _
    case and => exact alu_encodable _ _ _ (AluInstr.and _) _ _ _
    case or => exact alu_encodable _ _ _ (AluInstr.or _) _ _ _
    case xor => exact alu_encodable _ _ _ (AluInstr.xor _) _ _ _
    case cmp => exact alu_encodable _ _ _ (AluInstr.cmp _) _ _ _
    case mul => exact mul_encodable _ _ _
    case imul1 => exact imul1_encodable _ _ _
    case div => exact div_encodable _ _ _
    case idiv => exact idiv_encodable _ _ _
    case adcx => exact adx_encodable false _ _ _ _ _ (fun _ => rfl) rfl rfl
    case adox => exact adx_encodable true _ _ _ _ _ (fun _ => rfl) rfl rfl
    case mulx => exact mulx_encodable _ _ _ _ _
    case rorx => exact rorx_encodable _ _ _ _ _
    case shlx => exact shiftx_encodable .shlx _ _ _ _ _ _ (.inl ⟨rfl, rfl⟩)
    case shrx => exact shiftx_encodable .shrx _ _ _ _ _ _ (.inr (.inl ⟨rfl, rfl⟩))
    case sarx => exact shiftx_encodable .sarx _ _ _ _ _ _ (.inr (.inr ⟨rfl, rfl⟩))
    case andn => exact bmi3_encodable .andn _ _ _ _ _ _ rfl rfl rfl
    case bextr => exact bmi3_encodable .bextr _ _ _ _ _ _ rfl rfl rfl
    case bzhi => exact bmi3_encodable .bzhi _ _ _ _ _ _ rfl rfl rfl
    case pdep => exact bmi3_encodable .pdep _ _ _ _ _ _ rfl rfl rfl
    case pext => exact bmi3_encodable .pext _ _ _ _ _ _ rfl rfl rfl
    case blsi => exact bls_encodable .blsi _ _ _ _ _ rfl rfl rfl
    case blsmsk => exact bls_encodable .blsmsk _ _ _ _ _ rfl rfl rfl
    case blsr => exact bls_encodable .blsr _ _ _ _ _ rfl rfl rfl
    case imul => exact imul_encodable _ _ _ _ _
    case inc => exact un_encodable .inc _ _ _ _ (fun _ => rfl) rfl rfl
    case dec => exact un_encodable .dec _ _ _ _ (fun _ => rfl) rfl rfl
    case neg => exact un_encodable .neg _ _ _ _ (fun _ => rfl) rfl rfl
    case not => exact un_encodable .not _ _ _ _ (fun _ => rfl) rfl rfl
    case test => exact test_encodable _ _ _ _
    case shld => exact shld_encodable _ _ _ _ _
    case shrd => exact shrd_encodable _ _ _ _ _
    case shl => exact shift_encodable .shl _ _ _ _ _ (fun _ => rfl) rfl rfl
    case shr => exact shift_encodable .shr _ _ _ _ _ (fun _ => rfl) rfl rfl
    case sar => exact shift_encodable .sar _ _ _ _ _ (fun _ => rfl) rfl rfl
    case rol => exact shift_encodable .rol _ _ _ _ _ (fun _ => rfl) rfl rfl
    case ror => exact shift_encodable .ror _ _ _ _ _ (fun _ => rfl) rfl rfl
    case rcl => exact shift_encodable .rcl _ _ _ _ _ (fun _ => rfl) rfl rfl
    case rcr => exact shift_encodable .rcr _ _ _ _ _ (fun _ => rfl) rfl rfl
    case jcc => exact jcc_encodable _ _ _ _
    case jrcxz => exact jrcxz_encodable _ _ _
    case loop => exact loop_encodable _ _ _ _
    case mov => exact mov_encodable _ _ _ _
    case movbe => exact movbe_encodable _ _ _ _
    case movsx w' _ _ => exact movx_encodable true _ w' _ _ _ _ (fun _ => rfl) rfl (by cases w <;> cases w' <;> rfl)
    case movzx w' _ _ => exact movx_encodable false _ w' _ _ _ _ (fun _ => rfl) rfl (by cases w <;> cases w' <;> rfl)
    case lea => exact lea_encodable _ _ _ _
    case cmovcc => exact cmov_encodable _ _ _ _ _
    case setcc => exact set_encodable _ _ _ _
    case bswap => exact bswap_encodable _ _ _
    case tzcnt => exact cnt_encodable .tzcnt _ _ _ _ _ (fun _ => rfl) rfl rfl
    case lzcnt => exact cnt_encodable .lzcnt _ _ _ _ _ (fun _ => rfl) rfl rfl
    case popcnt => exact cnt_encodable .popcnt _ _ _ _ _ (fun _ => rfl) rfl rfl
    case bsr => exact cnt_encodable .bsr _ _ _ _ _ (fun _ => rfl) rfl rfl
    case bsf => exact cnt_encodable .bsf _ _ _ _ _ (fun _ => rfl) rfl rfl
    case bt => exact bt_encodable .bt _ _ _ _
    case bts => exact bt_encodable .bts _ _ _ _
    case btr => exact bt_encodable .btr _ _ _ _
    case btc => exact btc_encodable _ _ _ _
    case xchg => exact xchg_encodable _ _ _ _
    case push => exact push_encodable _ _ _
    case pop => exact pop_encodable _ _ _
    case jmp => exact branch_encodable _ false _ _ _ rfl rfl rfl
    case call => exact branch_encodable _ true _ _ _ rfl rfl rfl
    case ret =>
      rw [encodings_isEmpty, show rows (.regular .W64 w .ret) val = [row64 .W64 .RET_NEAR []] from rfl]
      simp only [List.any_cons, List.any_nil, Bool.or_false]
      rw [row64_encode_isSome _ _ _ _ (by simp)]; rfl
    case cld => exact flag_encodable _ _ (.inl rfl) _
    case std => exact flag_encodable _ _ (.inr (.inl rfl)) _
    case nop => exact flag_encodable _ _ (.inr (.inr rfl)) _
    case cbw | cwd =>
      rw [encodings_isEmpty]
      cases w <;> rfl
    case movs rep | stos rep =>
      rw [encodings_isEmpty]
      cases rep <;> cases w <;> rfl
    all_goals rfl
  · cases aw
    case W64 =>
      cases op
      case padd n dst src =>
        cases n
        case W32 => exact paddd_encodable _ _ _ _
        case W8 =>
          exact ps_encodable _ _ w dst src val (.avx .W64 w (.padd .W8 dst src)) rfl
            (by rcases w with _ | _ | _ <;> rcases dst with (d | d | d) | md <;> rfl)
        case W16 =>
          exact ps_encodable _ _ w dst src val (.avx .W64 w (.padd .W16 dst src)) rfl
            (by rcases w with _ | _ | _ <;> rcases dst with (d | d | d) | md <;> rfl)
        case W64 =>
          exact ps_encodable _ _ w dst src val (.avx .W64 w (.padd .W64 dst src)) rfl
            (by rcases w with _ | _ | _ <;> rcases dst with (d | d | d) | md <;> rfl)
      case pand dst src =>
        exact ps_encodable _ _ w dst src val (.avx .W64 w (.pand dst src)) rfl
          (by rcases w with _ | _ | _ <;> rcases dst with (d | d | d) | md <;> rfl)
      case pandn dst src =>
        exact ps_encodable _ _ w dst src val (.avx .W64 w (.pandn dst src)) rfl
          (by rcases w with _ | _ | _ <;> rcases dst with (d | d | d) | md <;> rfl)
      case por dst src =>
        exact ps_encodable _ _ w dst src val (.avx .W64 w (.por dst src)) rfl
          (by rcases w with _ | _ | _ <;> rcases dst with (d | d | d) | md <;> rfl)
      case pxor dst src =>
        exact ps_encodable _ _ w dst src val (.avx .W64 w (.pxor dst src)) rfl
          (by rcases w with _ | _ | _ <;> rcases dst with (d | d | d) | md <;> rfl)
      case vpand dst a b => exact vex3_encodable _ Vex3Forms.vpand_ok w dst a b val _ rfl rfl (by cases w <;> rfl)
      case vpandn dst a b => exact vex3_encodable _ Vex3Forms.vpandn_ok w dst a b val _ rfl rfl (by cases w <;> rfl)
      case vpor dst a b => exact vex3_encodable _ Vex3Forms.vpor_ok w dst a b val _ rfl rfl (by cases w <;> rfl)
      case vpxor dst a b => exact vex3_encodable _ Vex3Forms.vpxor_ok w dst a b val _ rfl rfl (by cases w <;> rfl)
      case movdqa => exact sseMov_encodable _ _ _ _
      case movups => exact movups_encodable _ _ _ _
      case movaps => exact movaps_encodable _ _ _ _
      case movdqu => exact movdqu_encodable _ _ _ _
      case vmovdqu => exact vmovdqu_encodable _ _ _ _
      case vmovups => exact vmovups_encodable _ _ _ _
      case vmovaps => exact vmovaps_encodable _ _ _ _
      case vmovdqa => exact vmovdqa_encodable _ _ _ _
      case vmovIn => exact vmovIn_encodable _ _ _ _ _
      case vmovOut => exact vmovOut_encodable _ _ _ _ _
      case movToAvx => exact movToAvx_encodable _ _ _ _ _
      case movFromAvx => exact movFromAvx_encodable _ _ _ _ _
      case pcmpeq n dst src =>
        cases n <;>
        exact ps_encodable _ _ w dst src val (.avx .W64 w (.pcmpeq _ dst src)) rfl
          (by rcases w with _ | _ | _ <;> rcases dst with (d | d | d) | md <;> rfl)
      case vpcmpeq n dst a b =>
        exact vex3_encodable _ (Vex3Forms.vpcmpeq_ok n) w dst a b val _ rfl rfl (by cases w <;> rfl)
      case vmovq => exact vmovq_encodable _ _ _ _
      case vpadd n _ _ _ => exact vpadd_encodable n _ _ _ _ _
      case vpsrl n _ _ c => exact vpsrl_encodable _ _ _ _ _ _
      case vpsll n _ _ c => exact vpsll_encodable _ _ _ _ _ _
      case psll => exact psll_encodable _ _ _ _ _
      case psrl => exact psrl_encodable _ _ _ _ _
      case vzeroupper => exact vzeroupper_encodable _ _
      case addps => exact addps_encodable _ _ _ _
      case subps => exact subps_encodable _ _ _ _
      case pshufb => exact pshufb_encodable _ _ _ _
      case sha256msg1 => exact sha256msg1_encodable _ _ _ _
      case sha256msg2 => exact sha256msg2_encodable _ _ _ _
      case sha256rnds2 => exact sha256rnds2_encodable _ _ _ _
      case vmovdqu32 => exact vmovdqu32_encodable _ _ _ _
      case vmovdqa32 => exact vmovdqa32_encodable _ _ _ _
      case vpternlog n _ _ _ _ =>
        cases n
        case W32 => exact vpternlog_encodable _ (.inl rfl) _ _ _ _ _ _
        case W64 => exact vpternlog_encodable _ (.inr rfl) _ _ _ _ _ _
        all_goals rfl
      case vpshufb => exact vpshufb_encodable _ _ _ _ _
      case vshufps => exact vshufps_encodable _ _ _ _ _ _
      case vpermi2 n _ _ _ =>
        cases n
        case W8 => exact vpermi2b_encodable _ _ _ _ _
        case W16 => exact vpermi2w_encodable _ _ _ _ _
        case W32 => exact vpermi2d_encodable _ _ _ _ _
        case W64 => exact vpermi2q_encodable _ _ _ _ _
      case vperm => exact vperm_encodable _ _ _ _ _ _
      case vpunpckl => exact vpunpckl_encodable _ _ _ _ _ _
      case vpunpckh => exact vpunpckh_encodable _ _ _ _ _ _
      case vperm2i128 => cases w <;> first | exact vperm2i128_encodable _ _ _ _ _ | rfl
      case punpckl => exact punpckl_encodable _ _ _ _ _
      case punpckh => exact punpckh_encodable _ _ _ _ _
      case vinserti64x4 => exact vinserti64x4_encodable _ _ _ _ _ _
      case vpror n _ _ _ =>
        cases n <;> first | exact vprord_encodable _ _ _ _ _ | exact vprorq_encodable _ _ _ _ _ | rfl
      case palignr dst src c | pblendw dst src c | pshufd dst src c | pclmulqdq dst src c =>
        exact sseImm_encodable _ _ w dst src c val _ rfl (by cases w <;> first | rfl | exact Bool.and_false _)
      case vpclmulqdq => exact vpclmulqdq_encodable _ _ _ _ _ _
      all_goals rfl
    case W32 =>
      cases op
      case padd n dst src =>
        cases n
        case W32 =>
          exact encodings32_isEmpty _ (.avx .W64 w (.padd .W32 dst src)) (avxMem? dst src) val rfl rfl
            (by cases w <;> rcases dst with (_ | _ | _) | _ <;> rcases src with (_ | _ | _) | _ <;> rfl)
            (inScope_of_avxMem32 dst src) (paddd_encodable _ _ _ _)
        case W8 =>
          exact encodings32_isEmpty _ (.avx .W64 w (.padd .W8 dst src)) (avxMem? dst src) val rfl rfl
            (by cases w <;> rcases dst with (_ | _ | _) | _ <;> rcases src with (_ | _ | _) | _ <;> rfl)
            (inScope_of_avxMem32 dst src)
            (ps_encodable _ _ w dst src val _ rfl
              (by rcases w with _ | _ | _ <;> rcases dst with (d | d | d) | md <;> rfl))
        case W16 =>
          exact encodings32_isEmpty _ (.avx .W64 w (.padd .W16 dst src)) (avxMem? dst src) val rfl rfl
            (by cases w <;> rcases dst with (_ | _ | _) | _ <;> rcases src with (_ | _ | _) | _ <;> rfl)
            (inScope_of_avxMem32 dst src)
            (ps_encodable _ _ w dst src val _ rfl
              (by rcases w with _ | _ | _ <;> rcases dst with (d | d | d) | md <;> rfl))
        case W64 =>
          exact encodings32_isEmpty _ (.avx .W64 w (.padd .W64 dst src)) (avxMem? dst src) val rfl rfl
            (by cases w <;> rcases dst with (_ | _ | _) | _ <;> rcases src with (_ | _ | _) | _ <;> rfl)
            (inScope_of_avxMem32 dst src)
            (ps_encodable _ _ w dst src val _ rfl
              (by rcases w with _ | _ | _ <;> rcases dst with (d | d | d) | md <;> rfl))
      case pand dst src =>
        exact encodings32_isEmpty _ (.avx .W64 w (.pand dst src)) (avxMem? dst src) val rfl rfl
          (by cases w <;> rcases dst with (_ | _ | _) | _ <;> rcases src with (_ | _ | _) | _ <;> rfl)
          (inScope_of_avxMem32 dst src)
          (ps_encodable _ _ w dst src val _ rfl
            (by rcases w with _ | _ | _ <;> rcases dst with (d | d | d) | md <;> rfl))
      case pandn dst src =>
        exact encodings32_isEmpty _ (.avx .W64 w (.pandn dst src)) (avxMem? dst src) val rfl rfl
          (by cases w <;> rcases dst with (_ | _ | _) | _ <;> rcases src with (_ | _ | _) | _ <;> rfl)
          (inScope_of_avxMem32 dst src)
          (ps_encodable _ _ w dst src val _ rfl
            (by rcases w with _ | _ | _ <;> rcases dst with (d | d | d) | md <;> rfl))
      case por dst src =>
        exact encodings32_isEmpty _ (.avx .W64 w (.por dst src)) (avxMem? dst src) val rfl rfl
          (by cases w <;> rcases dst with (_ | _ | _) | _ <;> rcases src with (_ | _ | _) | _ <;> rfl)
          (inScope_of_avxMem32 dst src)
          (ps_encodable _ _ w dst src val _ rfl
            (by rcases w with _ | _ | _ <;> rcases dst with (d | d | d) | md <;> rfl))
      case pxor dst src =>
        exact encodings32_isEmpty _ (.avx .W64 w (.pxor dst src)) (avxMem? dst src) val rfl rfl
          (by cases w <;> rcases dst with (_ | _ | _) | _ <;> rcases src with (_ | _ | _) | _ <;> rfl)
          (inScope_of_avxMem32 dst src)
          (ps_encodable _ _ w dst src val _ rfl
            (by rcases w with _ | _ | _ <;> rcases dst with (d | d | d) | md <;> rfl))
      case movdqa dst src =>
        exact encodings32_isEmpty _ (.avx .W64 w (.movdqa dst src)) (avxMem? dst src) val rfl rfl
          (by cases w <;> rfl) (inScope_of_avxMem32 dst src) (sseMov_encodable _ _ _ _)
      case movups dst src =>
        exact encodings32_isEmpty _ (.avx .W64 w (.movups dst src)) (avxMem? dst src) val rfl rfl
          (by cases w <;> rfl) (inScope_of_avxMem32 dst src) (movups_encodable _ _ _ _)
      case movaps dst src =>
        exact encodings32_isEmpty _ (.avx .W64 w (.movaps dst src)) (avxMem? dst src) val rfl rfl
          (by cases w <;> rfl) (inScope_of_avxMem32 dst src) (movaps_encodable _ _ _ _)
      case movdqu dst src =>
        exact encodings32_isEmpty _ (.avx .W64 w (.movdqu dst src)) (avxMem? dst src) val rfl rfl
          (by cases w <;> rfl) (inScope_of_avxMem32 dst src) (movdqu_encodable _ _ _ _)
      case vmovups dst src =>
        exact encodings32_isEmpty _ (.avx .W64 w (.vmovups dst src)) (avxMem? dst src) val rfl rfl
          (by cases w <;> rcases dst with (_ | _ | _) | _ <;> rcases src with (_ | _ | _) | _ <;> rfl)
          (inScope_of_avxMem32 dst src) (vmovups_encodable _ _ _ _)
      case vmovaps dst src =>
        exact encodings32_isEmpty _ (.avx .W64 w (.vmovaps dst src)) (avxMem? dst src) val rfl rfl
          (by cases w <;> rcases dst with (_ | _ | _) | _ <;> rcases src with (_ | _ | _) | _ <;> rfl)
          (inScope_of_avxMem32 dst src) (vmovaps_encodable _ _ _ _)
      case vmovdqa dst src =>
        exact encodings32_isEmpty _ (.avx .W64 w (.vmovdqa dst src)) (avxMem? dst src) val rfl rfl
          (by cases w <;> rcases dst with (_ | _ | _) | _ <;> rcases src with (_ | _ | _) | _ <;> rfl)
          (inScope_of_avxMem32 dst src) (vmovdqa_encodable _ _ _ _)
      case vmovdqu32 dst src =>
        exact encodings32_isEmpty _ (.avx .W64 w (.vmovdqu32 dst src)) (avxMem? dst src) val rfl rfl
          (by cases w <;> rcases dst with (_ | _ | _) | _ <;> rcases src with (_ | _ | _) | _ <;> rfl)
          (inScope_of_avxMem32 dst src) (vmovdqu32_encodable _ _ _ _)
      case vmovdqa32 dst src =>
        exact encodings32_isEmpty _ (.avx .W64 w (.vmovdqa32 dst src)) (avxMem? dst src) val rfl rfl
          (by cases w <;> rcases dst with (_ | _ | _) | _ <;> rcases src with (_ | _ | _) | _ <;> rfl)
          (inScope_of_avxMem32 dst src) (vmovdqa32_encodable _ _ _ _)
      case addps dst src =>
        exact encodings32_isEmpty _ (.avx .W64 w (.addps dst src)) (avxMem? dst src) val rfl rfl
          (by cases w <;> rcases dst with (_ | _ | _) | _ <;> rcases src with (_ | _ | _) | _ <;> rfl)
          (inScope_of_avxMem32 dst src) (addps_encodable _ _ _ _)
      case subps dst src =>
        exact encodings32_isEmpty _ (.avx .W64 w (.subps dst src)) (avxMem? dst src) val rfl rfl
          (by cases w <;> rcases dst with (_ | _ | _) | _ <;> rcases src with (_ | _ | _) | _ <;> rfl)
          (inScope_of_avxMem32 dst src) (subps_encodable _ _ _ _)
      case sha256msg1 dst src =>
        cases w
        case W128 =>
          exact encodings32_isEmpty _ (.avx .W64 .W128 (.sha256msg1 dst src)) (avxMem? dst src) val rfl rfl
            (by rcases dst with (_ | _ | _) | _ <;> rcases src with (_ | _ | _) | _ <;> rfl)
            (inScope_of_avxMem32 dst src) (sha256msg1_encodable _ _ _ _)
        all_goals exact encodings_nil _ _ rfl (by rcases dst with (_ | _ | _) | _ <;> rfl)
      case sha256msg2 dst src =>
        cases w
        case W128 =>
          exact encodings32_isEmpty _ (.avx .W64 .W128 (.sha256msg2 dst src)) (avxMem? dst src) val rfl rfl
            (by rcases dst with (_ | _ | _) | _ <;> rcases src with (_ | _ | _) | _ <;> rfl)
            (inScope_of_avxMem32 dst src) (sha256msg2_encodable _ _ _ _)
        all_goals exact encodings_nil _ _ rfl (by rcases dst with (_ | _ | _) | _ <;> rfl)
      case sha256rnds2 dst src =>
        cases w
        case W128 =>
          exact encodings32_isEmpty _ (.avx .W64 .W128 (.sha256rnds2 dst src)) (avxMem? dst src) val rfl rfl
            (by rcases dst with (_ | _ | _) | _ <;> rcases src with (_ | _ | _) | _ <;> rfl)
            (inScope_of_avxMem32 dst src) (sha256rnds2_encodable _ _ _ _)
        all_goals exact encodings_nil _ _ rfl (by rcases dst with (_ | _ | _) | _ <;> rfl)
      case vmovdqu dst src =>
        exact encodings32_isEmpty _ (.avx .W64 w (.vmovdqu dst src)) (avxMem? dst src) val rfl rfl
          (by cases w <;> rcases dst with (_ | _ | _) | _ <;> rcases src with (_ | _ | _) | _ <;> rfl)
          (inScope_of_avxMem32 dst src) (vmovdqu_encodable _ _ _ _)
      case pshufb dst src =>
        exact encodings32_isEmpty _ (.avx .W64 w (.pshufb dst src)) (avxMem? dst src) val rfl rfl
          (by cases w <;> rcases dst with (_ | _ | _) | _ <;> rcases src with (_ | _ | _) | _ <;> rfl)
          (inScope_of_avxMem32 dst src) (pshufb_encodable _ _ _ _)
      case palignr dst src c =>
        exact encodings32_isEmpty _ (.avx .W64 w (.palignr dst src c)) (avxMem? dst src) val rfl rfl (by cases w <;> rfl)
          (inScope_of_avxMem32 dst src)
          (sseImm_encodable _ _ w dst src c val _ rfl (by cases w <;> first | rfl | exact Bool.and_false _))
      case pblendw dst src c =>
        exact encodings32_isEmpty _ (.avx .W64 w (.pblendw dst src c)) (avxMem? dst src) val rfl rfl (by cases w <;> rfl)
          (inScope_of_avxMem32 dst src)
          (sseImm_encodable _ _ w dst src c val _ rfl (by cases w <;> first | rfl | exact Bool.and_false _))
      case pshufd dst src c =>
        exact encodings32_isEmpty _ (.avx .W64 w (.pshufd dst src c)) (avxMem? dst src) val rfl rfl (by cases w <;> rfl)
          (inScope_of_avxMem32 dst src)
          (sseImm_encodable _ _ w dst src c val _ rfl (by cases w <;> first | rfl | exact Bool.and_false _))
      case pclmulqdq dst src c =>
        exact encodings32_isEmpty _ (.avx .W64 w (.pclmulqdq dst src c)) (avxMem? dst src) val rfl rfl
          (by cases w <;> rfl) (inScope_of_avxMem32 dst src)
          (sseImm_encodable _ _ w dst src c val _ rfl (by cases w <;> first | rfl | exact Bool.and_false _))
      case vpclmulqdq dst a b c =>
        exact encodings32_isEmpty _ (.avx .W64 w (.vpclmulqdq dst a b c)) (avxMem3? dst a b) val rfl rfl
          (by cases w <;> rfl) (inScope_of_avxMem3 dst a b) (vpclmulqdq_encodable _ _ _ _ _ _)
      case vpadd n dst a b =>
        exact encodings32_isEmpty _ (.avx .W64 w (.vpadd n dst a b)) (avxMem3? dst a b) val rfl rfl
          (by cases w <;> rfl) (inScope_of_avxMem3 dst a b) (vpadd_encodable _ _ _ _ _ _)
      case vpand dst a b =>
        exact encodings32_isEmpty _ (.avx .W64 w (.vpand dst a b)) (avxMem3? dst a b) val rfl rfl
          (by cases w <;> rfl) (inScope_of_avxMem3 dst a b)
          (vex3_encodable _ Vex3Forms.vpand_ok w dst a b val _ rfl rfl (by cases w <;> rfl))
      case vpandn dst a b =>
        exact encodings32_isEmpty _ (.avx .W64 w (.vpandn dst a b)) (avxMem3? dst a b) val rfl rfl
          (by cases w <;> rfl) (inScope_of_avxMem3 dst a b)
          (vex3_encodable _ Vex3Forms.vpandn_ok w dst a b val _ rfl rfl (by cases w <;> rfl))
      case vpor dst a b =>
        exact encodings32_isEmpty _ (.avx .W64 w (.vpor dst a b)) (avxMem3? dst a b) val rfl rfl
          (by cases w <;> rfl) (inScope_of_avxMem3 dst a b)
          (vex3_encodable _ Vex3Forms.vpor_ok w dst a b val _ rfl rfl (by cases w <;> rfl))
      case vpxor dst a b =>
        exact encodings32_isEmpty _ (.avx .W64 w (.vpxor dst a b)) (avxMem3? dst a b) val rfl rfl
          (by cases w <;> rfl) (inScope_of_avxMem3 dst a b)
          (vex3_encodable _ Vex3Forms.vpxor_ok w dst a b val _ rfl rfl (by cases w <;> rfl))
      case vpternlog n dst a b c =>
        cases n
        case W32 =>
          exact encodings32_isEmpty _ (.avx .W64 w (.vpternlog .W32 dst a b c)) (avxMem3? dst a b) val rfl rfl
            (by cases w <;> rfl) (inScope_of_avxMem3 dst a b) (vpternlog_encodable _ (.inl rfl) _ _ _ _ _ _)
        case W64 =>
          exact encodings32_isEmpty _ (.avx .W64 w (.vpternlog .W64 dst a b c)) (avxMem3? dst a b) val rfl rfl
            (by cases w <;> rfl) (inScope_of_avxMem3 dst a b) (vpternlog_encodable _ (.inr rfl) _ _ _ _ _ _)
        all_goals exact encodings_nil _ _ (rows32_nil _) (by cases w <;> rfl)
      case vpshufb dst a b =>
        exact encodings32_isEmpty _ (.avx .W64 w (.vpshufb dst a b)) (avxMem3? dst a b) val rfl rfl
          (by cases w <;> rfl) (inScope_of_avxMem3 dst a b) (vpshufb_encodable _ _ _ _ _)
      case vshufps dst a b c =>
        exact encodings32_isEmpty _ (.avx .W64 w (.vshufps dst a b c)) (avxMem3? dst a b) val rfl rfl
          (by cases w <;> rfl) (inScope_of_avxMem3 dst a b) (vshufps_encodable _ _ _ _ _ _)
      case vpermi2 n dst a b =>
        cases n
        case W64 =>
          exact encodings32_isEmpty _ (.avx .W64 w (.vpermi2 .W64 dst a b)) (avxMem3? dst a b) val rfl rfl
            (by cases w <;> rfl) (inScope_of_avxMem3 dst a b) (vpermi2q_encodable _ _ _ _ _)
        case W32 =>
          exact encodings32_isEmpty _ (.avx .W64 w (.vpermi2 .W32 dst a b)) (avxMem3? dst a b) val rfl rfl
            (by cases w <;> rfl) (inScope_of_avxMem3 dst a b) (vpermi2d_encodable _ _ _ _ _)
        case W16 =>
          exact encodings32_isEmpty _ (.avx .W64 w (.vpermi2 .W16 dst a b)) (avxMem3? dst a b) val rfl rfl
            (by cases w <;> rfl) (inScope_of_avxMem3 dst a b) (vpermi2w_encodable _ _ _ _ _)
        case W8 =>
          exact encodings32_isEmpty _ (.avx .W64 w (.vpermi2 .W8 dst a b)) (avxMem3? dst a b) val rfl rfl
            (by cases w <;> rfl) (inScope_of_avxMem3 dst a b) (vpermi2b_encodable _ _ _ _ _)
      case vperm n dst a b =>
        have hs : (Instr.avx .W32 w (.vperm n dst a b)).inScope =
            (permWidth n w && memInScope32 (avxMem3? dst a b)) := rfl
        cases hp : permWidth n w
        · rw [encodings_isEmpty, hs, hp, show rows (.avx .W32 w (.vperm n dst a b)) val =
            rows32 (avxMem3? dst a b) (vpermRows n w dst a b) from rfl, vpermRows, hp]
          simp [rows32_nil]
        · exact encodings32_isEmpty _ (.avx .W64 w (.vperm n dst a b)) (avxMem3? dst a b) val rfl
            (by rw [hs, hp, Bool.true_and]) (by cases w <;> rfl)
            (fun h => by
              show (permWidth n w && dst.inScope && a.inScope && b.inScope) = true
              rw [hp, Bool.true_and]; exact inScope_of_avxMem3 dst a b h)
            (vperm_encodable _ _ _ _ _ _)
      case vpunpckl n dst a b =>
        exact encodings32_isEmpty _ (.avx .W64 w (.vpunpckl n dst a b)) (avxMem3? dst a b) val rfl rfl
          (by cases w <;> rfl) (inScope_of_avxMem3 dst a b) (vpunpckl_encodable _ _ _ _ _ _)
      case vpunpckh n dst a b =>
        exact encodings32_isEmpty _ (.avx .W64 w (.vpunpckh n dst a b)) (avxMem3? dst a b) val rfl rfl
          (by cases w <;> rfl) (inScope_of_avxMem3 dst a b) (vpunpckh_encodable _ _ _ _ _ _)
      case vperm2i128 dst a b c =>
        cases w
        case W256 =>
          exact encodings32_isEmpty _ (.avx .W64 .W256 (.vperm2i128 dst a b c)) (avxMem3? dst a b) val rfl rfl
            rfl (inScope_of_avxMem3 dst a b) (vperm2i128_encodable _ _ _ _ _)
        all_goals rfl
      case punpckl n dst src =>
        exact encodings32_isEmpty _ (.avx .W64 w (.punpckl n dst src)) (avxMem? dst src) val rfl rfl
          (by cases w <;> rcases dst with (_ | _ | _) | _ <;> rfl) (inScope_of_avxMem32 dst src)
          (punpckl_encodable _ _ _ _ _)
      case punpckh n dst src =>
        exact encodings32_isEmpty _ (.avx .W64 w (.punpckh n dst src)) (avxMem? dst src) val rfl rfl
          (by cases w <;> rcases dst with (_ | _ | _) | _ <;> rfl) (inScope_of_avxMem32 dst src)
          (punpckh_encodable _ _ _ _ _)
      case vinserti64x4 dst a b c =>
        exact encodings32_isEmpty _ (.avx .W64 w (.vinserti64x4 dst a b c)) (avxMemIns? dst a b) val rfl rfl
          (by cases w <;> rfl) (inScope_of_avxMemIns dst a b) (vinserti64x4_encodable _ _ _ _ _ _)
      case vpror n dst src c =>
        cases n
        case W32 =>
          exact encodings32_isEmpty _ (.avx .W64 w (.vpror .W32 dst src c)) (avxMem? dst src) val rfl rfl
            (by cases w <;> rfl) (inScope_of_avxMem32 dst src) (vprord_encodable _ _ _ _ _)
        case W64 =>
          exact encodings32_isEmpty _ (.avx .W64 w (.vpror .W64 dst src c)) (avxMem? dst src) val rfl rfl
            (by cases w <;> rfl) (inScope_of_avxMem32 dst src) (vprorq_encodable _ _ _ _ _)
        all_goals exact encodings_nil _ _ (rows32_nil _) (by cases w <;> rcases dst with (_ | _ | _) | _ <;> rfl)
      case vpsrl n dst src c =>
        cases hn : shiftLane n
        · cases n <;> first | exact encodings_nil_scope _ _ (rows32_nil _) rfl | simp [shiftLane] at hn
        · exact encodings32_isEmpty (.avx .W32 w (.vpsrl n dst src c)) (.avx .W64 w (.vpsrl n dst src c)) (vshiftMem? dst src c) val rfl
            (by show (shiftLane n && _) = _; rw [hn]; rfl) (by cases w <;> rfl)
            (fun h => by show (shiftLane n && _ && _ && _) = true; rw [hn]; exact inScope_of_vshiftMem32 dst src c h)
            (vpsrl_encodable _ _ _ _ _ _)
      case vpsll n dst src c =>
        cases hn : shiftLane n
        · cases n <;> first | exact encodings_nil_scope _ _ (rows32_nil _) rfl | simp [shiftLane] at hn
        · exact encodings32_isEmpty (.avx .W32 w (.vpsll n dst src c)) (.avx .W64 w (.vpsll n dst src c)) (vshiftMem? dst src c) val rfl
            (by show (shiftLane n && _) = _; rw [hn]; rfl) (by cases w <;> rfl)
            (fun h => by show (shiftLane n && _ && _ && _) = true; rw [hn]; exact inScope_of_vshiftMem32 dst src c h)
            (vpsll_encodable _ _ _ _ _ _)
      case psll n dst c =>
        cases hn : shiftLane n
        · cases n <;> first | exact encodings_nil_scope _ _ (rows32_nil _) rfl | simp [shiftLane] at hn
        · exact encodings32_isEmpty (.avx .W32 w (.psll n dst c)) (.avx .W64 w (.psll n dst c)) (psShiftMem? dst c) val rfl
            (by show (shiftLane n && _) = _; rw [hn]; rfl) (by cases w <;> rfl)
            (fun h => by show (shiftLane n && _ && _) = true; rw [hn]; exact inScope_of_psShiftMem32 dst c h)
            (psll_encodable _ _ _ _ _)
      case psrl n dst c =>
        cases hn : shiftLane n
        · cases n <;> first | exact encodings_nil_scope _ _ (rows32_nil _) rfl | simp [shiftLane] at hn
        · exact encodings32_isEmpty (.avx .W32 w (.psrl n dst c)) (.avx .W64 w (.psrl n dst c)) (psShiftMem? dst c) val rfl
            (by show (shiftLane n && _) = _; rw [hn]; rfl) (by cases w <;> rfl)
            (fun h => by show (shiftLane n && _ && _) = true; rw [hn]; exact inScope_of_psShiftMem32 dst c h)
            (psrl_encodable _ _ _ _ _)
      case vmovIn n d src =>
        exact encodings32_isEmpty _ (.avx .W64 w (.vmovIn n d src)) src.mem? val rfl rfl (by cases w <;> rfl)
          (inScope_of_memInScope32 src) (vmovIn_encodable _ _ _ _ _)
      case vmovOut n dst s =>
        exact encodings32_isEmpty _ (.avx .W64 w (.vmovOut n dst s)) dst.mem? val rfl rfl (by cases w <;> rfl)
          (inScope_of_memInScope32 dst) (vmovOut_encodable _ _ _ _ _)
      case movToAvx n d src =>
        exact encodings32_isEmpty _ (.avx .W64 w (.movToAvx n d src)) src.mem? val rfl rfl (by cases w <;> rfl)
          (inScope_of_memInScope32 src) (movToAvx_encodable _ _ _ _ _)
      case movFromAvx n dst s =>
        exact encodings32_isEmpty _ (.avx .W64 w (.movFromAvx n dst s)) dst.mem? val rfl rfl (by cases w <;> rfl)
          (inScope_of_memInScope32 dst) (movFromAvx_encodable _ _ _ _ _)
      case pcmpeq n dst src =>
        cases n
        case W8 =>
          exact encodings32_isEmpty _ (.avx .W64 w (.pcmpeq .W8 dst src)) (avxMem? dst src) val rfl rfl
            (by cases w <;> rcases dst with (_ | _ | _) | _ <;> rcases src with (_ | _ | _) | _ <;> rfl)
            (inScope_of_avxMem32 dst src)
            (ps_encodable _ _ w dst src val _ rfl
              (by rcases w with _ | _ | _ <;> rcases dst with (d | d | d) | md <;> rfl))
        case W16 =>
          exact encodings32_isEmpty _ (.avx .W64 w (.pcmpeq .W16 dst src)) (avxMem? dst src) val rfl rfl
            (by cases w <;> rcases dst with (_ | _ | _) | _ <;> rcases src with (_ | _ | _) | _ <;> rfl)
            (inScope_of_avxMem32 dst src)
            (ps_encodable _ _ w dst src val _ rfl
              (by rcases w with _ | _ | _ <;> rcases dst with (d | d | d) | md <;> rfl))
        case W32 =>
          exact encodings32_isEmpty _ (.avx .W64 w (.pcmpeq .W32 dst src)) (avxMem? dst src) val rfl rfl
            (by cases w <;> rcases dst with (_ | _ | _) | _ <;> rcases src with (_ | _ | _) | _ <;> rfl)
            (inScope_of_avxMem32 dst src)
            (ps_encodable _ _ w dst src val _ rfl
              (by rcases w with _ | _ | _ <;> rcases dst with (d | d | d) | md <;> rfl))
        case W64 =>
          exact encodings32_isEmpty _ (.avx .W64 w (.pcmpeq .W64 dst src)) (avxMem? dst src) val rfl rfl
            (by cases w <;> rcases dst with (_ | _ | _) | _ <;> rcases src with (_ | _ | _) | _ <;> rfl)
            (inScope_of_avxMem32 dst src)
            (ps_encodable _ _ w dst src val _ rfl
              (by rcases w with _ | _ | _ <;> rcases dst with (d | d | d) | md <;> rfl))
      case vpcmpeq n dst a b =>
        exact encodings32_isEmpty _ (.avx .W64 w (.vpcmpeq n dst a b)) (avxMem3? dst a b) val rfl rfl
          (by cases w <;> rfl) (inScope_of_avxMem3 dst a b)
          (vex3_encodable _ (Vex3Forms.vpcmpeq_ok n) w dst a b val _ rfl rfl (by cases w <;> rfl))
      all_goals rfl
    all_goals rfl

theorem encodings_ne_nil_iff (i : Instr) (val : Val) :
    encodings i val ≠ [] ↔ (i.inScope && i.isEncodable val) = true := by
  have := encodings_isEmpty_iff i val
  rw [← List.isEmpty_eq_false_iff]
  rw [this]; simp

end KrakenSDM.Spec
