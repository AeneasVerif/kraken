module

public import KrakenSDM.Proofs.Add
public import KrakenSDM.Proofs.Encodable

/-!
# The proved theorems are not vacuous

`Placeable i` (in `Statement.lean`) for each instruction with a `MatchesSDM` theorem, and for
`jcc`, whose constant depends on the instruction's length.
-/

@[expose] public section

namespace KrakenSDM.Spec

theorem encode_of_mem {i : Instr} {val : Val} {e : Enc} (h : e ∈ encodings i val) :
    ∃ choice, encode i choice val = some e := by
  obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem h
  exact ⟨k, by simp [encode, Nat.mod_eq_of_lt hk, List.getElem?_eq_getElem hk]⟩

/-- A place that names no memory operand puts the same bytes whatever the constants' values. -/
def Place.noMem : Place → Bool
  | .rmMem _ | .rmMemN _ _ => false
  | _ => true

theorem Place.apply_noMem (v v' : Val) (wide : Bool) (f : Fields) (p : Place) (h : p.noMem = true) :
    p.apply v wide f = p.apply v' wide f := by
  cases p <;> simp_all [Place.noMem, Place.apply]

theorem foldlM_apply_noMem (v v' : Val) (wide : Bool) (ps : List Place) (h : ps.all Place.noMem = true) :
    ∀ b : Fields, ps.foldlM (Place.apply v wide) b = ps.foldlM (Place.apply v' wide) b := by
  induction ps with
  -- Not `rfl`: the kernel would unfold `Place.apply` before `List.foldlM`.
  | nil => intro b; simp only [List.foldlM_nil]
  | cons q qs ih =>
    intro b
    simp only [List.all_cons, Bool.and_eq_true] at h
    simp only [List.foldlM_cons, Place.apply_noMem v v' wide b q h.1]
    congr 1
    funext f
    exact ih h.2 f

/-- A row whose places name no memory operand has the same encodings whatever the values. -/
theorem Row.encodings_noMem (v v' : Val) (r : Row) (h : r.places.all Place.noMem = true) :
    Row.encodings v r = Row.encodings v' r := by
  unfold Row.encodings Row.encode
  rw [foldlM_apply_noMem v v' false r.places h r.base, foldlM_apply_noMem v v' true r.places h r.base]

theorem flatMap_encodings_noMem (v v' : Val) (rs : List Row) (h : ∀ r ∈ rs, r.places.all Place.noMem = true) :
    rs.flatMap (Row.encodings v) = rs.flatMap (Row.encodings v') := by
  induction rs with
  | nil => simp only [List.flatMap_nil]
  | cons r rs ih =>
    simp only [List.flatMap_cons, Row.encodings_noMem v v' r (h r (List.mem_cons_self ..)),
      ih fun r' hr' => h r' (List.mem_cons_of_mem _ hr')]

theorem FormName.digits_noMem (f : FormName) : f.digits.all Place.noMem = true := by
  unfold FormName.digits; split <;> rfl

theorem formRow_noMem (f : FormName) (osz rexW : Bool) (ps : List Place) (h : ps.all Place.noMem = true) :
    (formRow f osz rexW ps).places.all Place.noMem = true := by
  simp only [formRow, List.all_append, FormName.digits_noMem, h, Bool.and_self]

@[simp] theorem formRow_places_noMem (f : FormName) (osz rexW : Bool) (ps : List Place) :
    (formRow f osz rexW ps).places.all Place.noMem = ps.all Place.noMem := by
  simp only [formRow, List.all_append, FormName.digits_noMem, Bool.true_and]

@[simp] theorem Row.withRep_places (r : Row) (rep : RepPrefix) : (r.withRep rep).places = r.places := rfl

section
variable (n mod rm : Nat) (a b : Bool) (bs : List UInt8)
@[simp] theorem Place.noMem_reg : (Place.reg n a b).noMem = true := rfl
@[simp] theorem Place.noMem_rmReg : (Place.rmReg n a b).noMem = true := rfl
@[simp] theorem Place.noMem_opReg : (Place.opReg n a b).noMem = true := rfl
@[simp] theorem Place.noMem_digit : (Place.digit n).noMem = true := rfl
@[simp] theorem Place.noMem_imm : (Place.imm bs).noMem = true := rfl
@[simp] theorem Place.noMem_rmBytes : (Place.rmBytes mod rm bs).noMem = true := rfl
end

@[simp] theorem vexRow_places_noMem (f : FormName) (v : Nat) (ps : List Place) :
    (vexRow f v ps).places.all Place.noMem = ps.all Place.noMem := by
  simp only [vexRow, List.all_append, FormName.digits_noMem, Bool.true_and]

@[simp] theorem evexRow_places_noMem (f : FormName) (v : Nat) (ps : List Place) :
    (evexRow f v ps).places.all Place.noMem = ps.all Place.noMem := by
  simp only [evexRow, List.all_append, FormName.digits_noMem, Bool.true_and]

@[simp] theorem Row.withPre_places (r : Row) (osz2 : Bool) (seg : Option SegPrefix) :
    (r.withPre osz2 seg).places = r.places := rfl

@[simp] theorem Place.noMem_ofOpReg {w} (r : Reg w) : (Place.ofOpReg r).noMem = true := by
  unfold Place.ofOpReg; rfl

@[simp] theorem Place.noMem_ofReg {w} (r : Reg w) : (Place.ofReg r).noMem = true := by
  unfold Place.ofReg; split; rfl

@[simp] theorem Place.noMem_ofRm_reg {w} (r : Reg w) : (Place.ofRm (.reg r)).noMem = true := by
  simp only [Place.ofRm]; rfl

/-- An instruction whose encodings do not depend on where it is, or on the labels (its constants,
if any, are literals), is placeable. -/
theorem placeable_of_fixed (i : Instr) (v₀ : Val)
    (h : ∀ (_ : Labels) (p : Std.Rco Int64), encodings i (·.interp! p) = encodings i v₀) : Placeable i := by
  refine ⟨((encodings i v₀).head?.map (·.bytes.length)).getD 0, ?_⟩
  intro _ lower hp
  have hne := (encodings_ne_nil_iff i _).mpr hp
  rw [h] at hne
  obtain ⟨e, es, he⟩ := List.exists_cons_of_ne_nil hne
  obtain ⟨c, hc⟩ := encode_of_mem (show e ∈ encodings i v₀ by simp [he])
  refine ⟨c, e, ?_, by simp [he]⟩
  simp only [encode] at hc ⊢
  rw [h]; exact hc

/-- `placeable_of_fixed` for an instruction whose rows do not depend on the values and name no
memory operand. -/
theorem placeable_of_noMem (i : Instr) (rs : List Row) (hrows : ∀ val, rows i val = rs)
    (h : ∀ r ∈ rs, r.places.all Place.noMem = true) : Placeable i :=
  placeable_of_fixed i (fun _ => 0) fun _ p => by
    simp only [encodings, hrows]; exact flatMap_encodings_noMem _ _ rs h

/-- Proves `∀ r ∈ rs, r.places.all Place.noMem = true` for rows whose operands are registers and
immediates, unfolding the given row functions. -/
syntax "rows_noMem" (" [" Lean.Parser.Tactic.simpLemma,* "]")? : tactic
macro_rules
  | `(tactic| rows_noMem) => `(tactic| rows_noMem [])
  | `(tactic| rows_noMem [$ls,*]) =>
    `(tactic| (intro r hr
               try simp (config := {decide := true}) [$ls,*] at hr
               repeat' (first | (subst hr) | (rcases hr with hr | hr))
               all_goals simp only [row0, row64, row, formRow_places_noMem, Row.withPre_places, List.all_cons,
                 List.all_nil, Place.noMem_ofReg, Place.noMem_ofRm_reg, Place.noMem_ofOpReg, Bool.and_true,
                 Row.withRep_places, Place.noMem_reg, Place.noMem_rmReg, Place.noMem_opReg, Place.noMem_digit,
                 Place.noMem_imm, Place.noMem_rmBytes, Bool.and_self, vexRow_places_noMem,
                 evexRow_places_noMem]))

/-- The value of literals. -/
def literals : Val | .int64 x => x | _ => 0

/-- Values that fit everything: each constant is 0. -/
def zeros : Val := fun _ => 0

/-- Two places that differ at most in the values of their immediate bytes. -/
def Place.Like (p q : Place) : Prop := p = q ∨ ∃ a b, p = .imm a ∧ q = .imm b ∧ a.length = b.length

/-- Two lists of places, pairwise `Place.Like`. -/
inductive Places.Like : List Place → List Place → Prop
  | nil : Places.Like [] []
  | cons {p q ps qs} : p.Like q → Places.Like ps qs → Places.Like (p :: ps) (q :: qs)

theorem Places.Like.refl : ∀ ps : List Place, Places.Like ps ps
  | [] => .nil
  | _ :: ps => .cons (.inl rfl) (Places.Like.refl ps)

theorem Places.Like.append_left {ps qs : List Place} (h : Places.Like ps qs) :
    ∀ as : List Place, Places.Like (as ++ ps) (as ++ qs)
  | [] => h
  | _ :: as => .cons (.inl rfl) (h.append_left as)

/-- Two sets of fields that differ at most in the values of their SIB/displacement and immediate bytes. -/
structure Fields.Like (f g : Fields) : Prop where
  eq : { f with tail := [], imm := [] } = { g with tail := [], imm := [] }
  tail : f.tail.length = g.tail.length
  imm : f.imm.length = g.imm.length

/-- Two rows that differ at most in the values of their immediate bytes. -/
structure Row.Like (r s : Row) : Prop where
  base : r.base = s.base
  form : r.form = s.form
  operandSize : r.operandSize = s.operandSize
  places : Places.Like r.places s.places

/-- With a 32-bit displacement, a memory operand's fields do not depend on the displacement's value. -/
theorem memFields_zeros (val : Val) (m : AddrExpr) (md rm b x : Nat) (t : List UInt8)
    (h : memFields val true m = some (md, rm, b, x, t)) :
    ∃ t', memFields zeros true m = some (md, rm, b, x, t') ∧ t'.length = t.length := by
  obtain ⟨base, idx, disp⟩ := m
  simp only [memFields] at h ⊢
  generalize hv : val disp = d at h
  by_cases hf : fitsSigned 32 d.toInt = true <;> simp [hf, guard, failure] at h
  have hz : fitsSigned 32 (0 : Int64).toInt = true := by decide
  have hz' : fitsSigned 32 0 = true := by decide
  rcases base with _ | bb | _
  · rcases idx with _ | ⟨i, sc⟩
    · simp only [noBaseFields, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := h
      simp [zeros, hz', guard, noBaseFields, leBytes]
    · simp only [noBaseFields] at h
      split at h
      · cases h
      · rename_i hi
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := h
        simp [zeros, hz', guard, noBaseFields, hi, leBytes]
  · rcases idx with _ | ⟨i, sc⟩
    · by_cases h4 : bb.num % 8 = 4 <;>
        simp [h4, dispFields] at h <;> obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := h <;>
        simp [zeros, hz', guard, h4, dispFields, leBytes]
    · by_cases hi : (i != Reg64.rsp) = true
      · simp [hi, dispFields] at h
        obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := h
        simp [zeros, hz', guard, hi, dispFields, leBytes]
      · simp [hi] at h
  · rcases idx with _ | _ <;> simp at h
    obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := h
    simp [zeros, hz', guard, leBytes]

/-- `memFields_zeros` for EVEX's compressed displacement: with a 32-bit displacement it is the
same as `memFields`. -/
theorem memFieldsN_zeros (val : Val) (n : Nat) (m : AddrExpr) (md rm b x : Nat) (t : List UInt8)
    (h : memFieldsN val true n m = some (md, rm, b, x, t)) :
    ∃ t', memFieldsN zeros true n m = some (md, rm, b, x, t') ∧ t'.length = t.length := by
  rw [memFieldsN_true] at h ⊢
  exact memFields_zeros val m md rm b x t h

theorem Fields.Like.fields {f g : Fields} (h : f.Like g) :
    f.osz = g.osz ∧ f.rexW = g.rexW ∧ f.rexR = g.rexR ∧ f.rexX = g.rexX ∧ f.rexB = g.rexB ∧
      f.needRex = g.needRex ∧ f.noRex = g.noRex ∧ f.opcode = g.opcode ∧ f.modrm = g.modrm := by
  have e := h.eq
  cases f; cases g
  simp only [Fields.mk.injEq] at e
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, -, -, -⟩ := e
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩

/-- Fields that are alike have the same legacy prefixes. -/
theorem Fields.Like.pre {f g : Fields} (h : f.Like g) :
    f.osz2 = g.osz2 ∧ f.seg = g.seg ∧ f.asz = g.asz ∧ f.rep = g.rep ∧ f.vex = g.vex ∧ f.evex = g.evex := by
  have e := h.eq
  cases f; cases g
  simp only [Fields.mk.injEq] at e
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, h10, h11, h12, h13, h14, h15⟩ := e
  exact ⟨h10, h11, h12, h13, h14, h15⟩

theorem Place.apply_like (val : Val) (p q : Place) (hpq : p.Like q) (f g : Fields) (hfg : f.Like g) (f' : Fields)
    (h : p.apply val true f = some f') : ∃ g', q.apply zeros true g = some g' ∧ f'.Like g' := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := hfg.fields
  obtain ⟨h10, h11, h12, h13, h14, h15⟩ := hfg.pre
  have ht := hfg.tail; have hi := hfg.imm
  cases f; cases g
  simp only at h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 ht hi
  subst h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15
  rcases hpq with rfl | ⟨a, b, rfl, rfl, hab⟩
  · cases p with
    | rmMem m =>
      simp only [Place.apply, Option.bind_eq_bind] at h
      cases hm : memFields val true m with
      | none => simp [hm] at h
      | some v =>
      obtain ⟨md, rm, b, x, t⟩ := v
      obtain ⟨t', hm', hlen⟩ := memFields_zeros val m md rm b x t hm
      simp only [hm, Option.bind_some] at h
      cases h
      simp only [Place.apply, hm', Option.bind_eq_bind, Option.bind_some]
      exact ⟨_, rfl, rfl, hlen.symm, hi⟩
    | rmMemN m k =>
      simp only [Place.apply, Option.bind_eq_bind] at h
      cases hm : memFieldsN val true k m with
      | none => simp [hm] at h
      | some v =>
      obtain ⟨md, rm, b, x, t⟩ := v
      obtain ⟨t', hm', hlen⟩ := memFieldsN_zeros val k m md rm b x t hm
      simp only [hm, Option.bind_some] at h
      cases h
      simp only [Place.apply, hm', Option.bind_eq_bind, Option.bind_some]
      exact ⟨_, rfl, rfl, hlen.symm, hi⟩
    | _ =>
      simp only [Place.apply, Option.some.injEq] at h
      subst h
      first | exact ⟨_, rfl, rfl, ht, hi⟩ | exact ⟨_, rfl, rfl, ht, rfl⟩ | exact ⟨_, rfl, rfl, rfl, hi⟩
  · simp only [Place.apply, Option.some.injEq] at h
    subst h
    exact ⟨_, rfl, rfl, ht, hab⟩

theorem foldl_like (val : Val) (ps qs : List Place) (hpq : Places.Like ps qs) (f g : Fields)
    (hfg : f.Like g) (f' : Fields) (h : ps.foldlM (Place.apply val true) f = some f') :
    ∃ g', qs.foldlM (Place.apply zeros true) g = some g' ∧ f'.Like g' := by
  induction hpq generalizing f g with
  | nil => cases h; exact ⟨g, rfl, hfg⟩
  | @cons p q ps qs hpq _ ih =>
    rw [List.foldlM_cons] at h
    cases ha : p.apply val true f with
    | none => simp [ha] at h
    | some f₁ =>
    rw [ha] at h
    obtain ⟨g₁, hg₁, hl⟩ := Place.apply_like val p q hpq f g hfg f₁ ha
    obtain ⟨g', hg', hl'⟩ := ih f₁ g₁ hl h
    exact ⟨g', by rw [List.foldlM_cons, hg₁]; exact hg', hl'⟩

theorem finish_like (f g : Fields) (hfg : f.Like g) (form : FormName) (n : Int) (e : Enc)
    (h : f.finish form n = some e) : ∃ e', g.finish form n = some e' ∧ e'.bytes.length = e.bytes.length := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := hfg.fields
  have ht := hfg.tail; have hi := hfg.imm
  have hr : f.rex? = g.rex? := by simp only [Fields.rex?, h2, h3, h4, h5, h6, h7]
  simp only [Fields.finish, hr] at h ⊢
  cases hx : g.rex? with
  | none => simp [hx] at h
  | some x =>
    simp only [hx] at h ⊢
    cases h
    refine ⟨_, rfl, ?_⟩
    obtain ⟨h10, h11, h12, h13, h14, h15⟩ := hfg.pre
    have hp : f.pre = g.pre := by simp only [Fields.pre, h1, h10, h11, h12, h13]
    have hvb : ∀ v, f.vexBytes v = g.vexBytes v := fun v => by simp only [Fields.vexBytes, h2, h3, h4, h5]
    have heb : ∀ v, f.evexBytes v = g.evexBytes v := fun v => by simp only [Fields.evexBytes, h2, h3, h4, h5]
    have hab : f.aszBytes = g.aszBytes := by simp only [Fields.aszBytes, h12]
    rw [h14, h15]
    cases g.vex <;> cases g.evex <;> simp [hp, hvb, heb, hab, h8, h9, ht, hi]

theorem Row.encode_like (val : Val) (r s : Row) (hrs : r.Like s) (e : Enc) (h : r.encode val true = some e) :
    ∃ e', s.encode zeros true = some e' ∧ e'.bytes.length = e.bytes.length := by
  simp only [Row.encode, Option.bind_eq_bind] at h ⊢
  cases hf : r.places.foldlM (Place.apply val true) r.base with
  | none => simp [hf] at h
  | some f =>
  simp only [hf, Option.bind_some] at h
  obtain ⟨g, hg, hl⟩ := foldl_like val r.places s.places hrs.places r.base s.base (by rw [hrs.base]; exact ⟨rfl, rfl, rfl⟩) f hf
  rw [hg, Option.bind_some, ← hrs.form, ← hrs.operandSize]
  exact finish_like f g hl _ _ e h

/-- The encoding of row `r` with a 32-bit displacement (`wide`) is one of `i`'s. -/
theorem mem_encodings_of_row (i : Instr) (val : Val) (r : Row) (hr : r ∈ rows i val) (e : Enc)
    (he : r.encode val true = some e) : ∃ e' ∈ encodings i val, e'.bytes = e.bytes := by
  have hsub : ∀ x ∈ r.encodings val, x ∈ encodings i val := by
    intro x hx; simp only [encodings, List.mem_flatMap]; exact ⟨r, hr, hx⟩
  unfold Row.encodings at hsub
  rw [he] at hsub
  cases hfa : r.encode val false with
  | none => rw [hfa] at hsub; exact ⟨e, hsub e (by simp), rfl⟩
  | some a =>
    rw [hfa] at hsub
    by_cases hab : a.bytes = e.bytes
    · exact ⟨a, hsub a (by simp only [hab, beq_self_eq_true, ite_true]; simp), hab⟩
    · exact ⟨e, hsub e (by simp [hab]), rfl⟩

/-- An instruction is placeable if, whenever it is encodable, one of its rows encodes and is like
`r₀`: its encoding with a 32-bit displacement then has the length of `r₀`'s, whatever the values
of its constants (labels included). -/
theorem placeable_of_row (i : Instr) (r₀ : Row)
    (h : ∀ val : Val, (i.inScope && i.isEncodable val) = true →
      ∃ r ∈ rows i val, r.Like r₀ ∧ (r.encode val false).isSome) : Placeable i := by
  refine ⟨((r₀.encode zeros true).map (·.bytes.length)).getD 0, ?_⟩
  intro _ lower hp
  obtain ⟨r, hr, hlike, hs⟩ := h _ hp
  rw [← Row.encode_isSome_wide] at hs
  obtain ⟨e, he⟩ := Option.isSome_iff_exists.mp hs
  obtain ⟨e₀, he₀, hlen⟩ := Row.encode_like _ r r₀ hlike e he
  obtain ⟨e', hmem, hb⟩ := mem_encodings_of_row i _ r hr e he
  obtain ⟨c, hc⟩ := encode_of_mem hmem
  refine ⟨c, e', hc, ?_⟩
  rw [he₀, hb, ← hlen]; rfl

/-- Some row of an encodable instruction encodes. -/
theorem exists_row (i : Instr) (val : Val) (h : (i.inScope && i.isEncodable val) = true) :
    ∃ r ∈ rows i val, (r.encode val false).isSome := by
  obtain ⟨e, he⟩ := List.exists_mem_of_ne_nil _ ((encodings_ne_nil_iff i val).mpr h)
  obtain ⟨r, hr, wide, hw⟩ := mem_encodings he
  refine ⟨r, hr, ?_⟩
  cases wide
  · rw [hw]; rfl
  · rw [← Row.encode_isSome_wide, hw]; rfl

/-- An instruction with one row, which does not depend on the values of its constants, is placeable. -/
theorem placeable_of_one_row (i : Instr) (r₀ : Row) (hrows : ∀ val, rows i val = [r₀]) : Placeable i :=
  placeable_of_row i r₀ fun val hp => by
    obtain ⟨r, hr, hs⟩ := exists_row i val hp
    rw [hrows, List.mem_singleton] at hr
    subst hr
    exact ⟨r, by rw [hrows]; simp, ⟨rfl, rfl, rfl, Places.Like.refl _⟩, hs⟩

/-- `placeable_of_row` at a 32-bit address size: an instruction `i` whose rows are those of `i64`
with a `67` (`rows32`), its memory operand in scope there, is placeable if `i64`'s rows satisfy
`placeable_of_row`'s hypothesis. -/
theorem placeable_of_rows32 (i i64 : Instr) (m : Option AddrExpr) (r₀ : Row)
    (hrows : ∀ val, rows i val = rows32 m (rows i64 val)) (hm : memInScope32 m = true)
    (henc : ∀ val, i.isEncodable val = i64.isEncodable val) (hsc : i64.inScope = true)
    (h : ∀ val : Val, (i64.inScope && i64.isEncodable val) = true →
      ∃ r ∈ rows i64 val, r.Like r₀ ∧ (r.encode val false).isSome) : Placeable i :=
  placeable_of_row i (r₀.withAsz true) fun val hp => by
    have hp' : (i64.inScope && i64.isEncodable val) = true := by
      rw [hsc, ← henc, Bool.true_and]; simp only [Bool.and_eq_true] at hp; exact hp.2
    obtain ⟨r, hr, hl, hs⟩ := h val hp'
    refine ⟨r.withAsz true, ?_, ⟨by simp only [Row.withAsz, hl.base], hl.form, hl.operandSize, hl.places⟩,
      by rw [Row.encode_withAsz_isSome]; exact hs⟩
    rw [hrows]; unfold rows32; simp only [hm, ↓reduceIte]; exact List.mem_map_of_mem hr

/-- `placeable_of_one_row` at a 32-bit address size: the one row at 64 bits, with a `67`. -/
theorem placeable_of_rows32_one (i : Instr) (m : Option AddrExpr) (r₀ : Row) (hrows : ∀ val, rows i val = rows32 m [r₀])
    (hm : memInScope32 m = true) : Placeable i :=
  placeable_of_one_row i (r₀.withAsz true) fun val => by rw [hrows]; unfold rows32; simp only [hm, ↓reduceIte]; rfl

/-! ## No encoding -/

/-- `Placeable` holds vacuously for an instruction with no rows: it is never encodable. -/
theorem placeable_of_no_rows (i : Instr) (hrows : ∀ val, rows i val = []) : Placeable i := by
  refine ⟨0, fun _ lower hp => ?_⟩
  obtain ⟨e, he⟩ := List.exists_mem_of_ne_nil _ ((encodings_ne_nil_iff i _).mpr hp)
  obtain ⟨r, hr, -⟩ := mem_encodings he
  rw [hrows] at hr; simp at hr

/-- An instruction the encoder never encodes, under any valuation of its constants, has
`MatchesSDM` and `Placeable` vacuously: both only speak about encodings. -/
theorem matches_of_no_encoding (i : Instr) (h : ∀ val, (i.inScope && i.isEncodable val) = false) :
    MatchesSDM i ∧ Placeable i := by
  have hnone : ∀ choice val, encode i choice val = none := by
    intro choice val
    have he := encodings_isEmpty_iff i val
    rw [h val, Bool.not_false, List.isEmpty_iff] at he
    simp [encode, he]
  refine ⟨fun _ _ => ⟨?_, fun _ => ?_⟩, ⟨0, fun _ _ hs => ?_⟩⟩
  · intro _ _ choice _ he; rw [hnone] at he; cases he
  · intro _ _ choice _ he; rw [hnone] at he; cases he
  · rw [h] at hs; cases hs

/-- In particular, an instruction with no rows under any valuation has `MatchesSDM` and `Placeable`
vacuously. -/
theorem matches_of_no_rows (i : Instr) (hrows : ∀ val, rows i val = []) : MatchesSDM i ∧ Placeable i :=
  matches_of_no_encoding i fun val => by
    have he := encodings_isEmpty_iff i val
    rw [encodings, hrows, List.flatMap_nil, List.isEmpty_nil] at he
    exact (Bool.not_eq_true' _).mp he.symm

/-- `Row.Like` survives an address-size prefix. -/
theorem Row.Like.withAsz {r s : Row} (h : r.Like s) (a : Bool) : (r.withAsz a).Like (s.withAsz a) :=
  ⟨by simp only [Row.withAsz, h.base], h.form, h.operandSize, h.places⟩

/-- An instruction whose rows are those of `i64` with a `67` (`rows32 m`), in scope where its memory
operand `m` is (`memInScope32`) and encodable where `i64` is, is placeable if, whenever `i64` is
encodable, one of `i64`'s rows encodes and is like `r₀` (as `placeable_of_row` asks of `i64`). -/
theorem placeable_of_row32 (i i64 : Instr) (m : Option AddrExpr) (r₀ : Row)
    (hrows : ∀ val, rows i val = rows32 m (rows i64 val)) (hscope : i.inScope = memInScope32 m)
    (henc : ∀ val, i.isEncodable val = i64.isEncodable val) (hsc : memInScope32 m = true → i64.inScope = true)
    (h : ∀ val : Val, (i64.inScope && i64.isEncodable val) = true →
      ∃ r ∈ rows i64 val, r.Like r₀ ∧ (r.encode val false).isSome) : Placeable i := by
  refine placeable_of_row i (r₀.withAsz true) fun val hp => ?_
  rw [hscope, henc, Bool.and_eq_true] at hp
  obtain ⟨r, hr, hl, hs⟩ := h val (by rw [hsc hp.1, hp.2]; rfl)
  refine ⟨r.withAsz true, ?_, hl.withAsz true, by rw [Row.encode_withAsz_isSome]; exact hs⟩
  rw [hrows]; unfold rows32; rw [if_pos hp.1]; exact List.mem_map_of_mem hr

/-- In particular, an instruction outside `Instr.inScope` has `MatchesSDM` and `Placeable`
vacuously. -/
theorem matches_of_not_inScope (i : Instr) (h : i.inScope = false) : MatchesSDM i ∧ Placeable i :=
  matches_of_no_encoding i fun _ => by rw [h, Bool.false_and]

theorem alu_mr_placeable (A : Alu) (w : Width) (m : AddrExpr) (s : Reg w) :
    Placeable (.regular .W64 w (A.kop (.mem m) (.regOrMem (.reg s)))) :=
  placeable_of_one_row _ _ fun val => ((A.encoder w) (.mem m) (.regOrMem (.reg s)) val).1

theorem alu_rm_placeable (A : Alu) (w : Width) (d : Reg w) (m : AddrExpr) :
    Placeable (.regular .W64 w (A.kop (.reg d) (.regOrMem (.mem m)))) :=
  placeable_of_one_row _ _ fun val => ((A.encoder w) (.reg d) (.regOrMem (.mem m)) val).1

theorem alu32_mr_placeable (A : Alu) (w : Width) (m : AddrExpr) (s : Reg w) (hm : m.inScope32 = true) :
    Placeable (.regular .W32 w (A.kop (.mem m) (.regOrMem (.reg s)))) :=
  placeable_of_rows32_one _ (some m) _ (fun val => by
    rw [((A.encoder32 w) (.mem m) (.regOrMem (.reg s)) val).1, ((A.encoder w) (.mem m) (.regOrMem (.reg s)) val).1]
    rfl) hm

theorem alu32_rm_placeable (A : Alu) (w : Width) (d : Reg w) (m : AddrExpr) (hm : m.inScope32 = true) :
    Placeable (.regular .W32 w (A.kop (.reg d) (.regOrMem (.mem m)))) :=
  placeable_of_rows32_one _ (some m) _ (fun val => by
    rw [((A.encoder32 w) (.reg d) (.regOrMem (.mem m)) val).1, ((A.encoder w) (.reg d) (.regOrMem (.mem m)) val).1]
    rfl) hm

theorem alu_rr_placeable (A : Alu) (w : Width) (d s : Reg w) :
    Placeable (.regular .W64 w (A.kop (.reg d) (.regOrMem (.reg s)))) :=
  placeable_of_fixed _ literals fun _ p => by
    simp only [encodings, ((A.encoder _) _ _ _).1, aluRows]
    apply flatMap_encodings_noMem
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, row, formRow,
      List.all_append, FormName.digits_noMem, List.all_cons, List.all_nil, Place.noMem_ofReg, Place.noMem_ofRm_reg,
      Bool.and_true, and_self]

/-- `jcc` to any label is placeable with its `rel32` form, 6 bytes: wherever the label is within
32 bits of the end of a 6-byte instruction. -/
theorem jcc_placeable (w : Width) (cc : CondCode) (l : Label) : Placeable (.regular .W64 w (.jcc cc l)) := by
  refine ⟨6, ?_⟩
  intro _ lower hp
  generalize hv : (fun c : ConstExpr => c.interp! ⟨lower, lower + Int64.ofNat 6⟩) = val at hp ⊢
  rw [inScope_jcc, isEncodable_jcc, Bool.true_and] at hp
  generalize hr : val (relTo l) = rel at hp
  let r : Row := row0 cc.jccForm32 [.imm (leBytes 4 (rel.toInt % 2 ^ 32).toNat)]
  have hrow : r ∈ rows (.regular .W64 w (.jcc cc l)) val := by
    rw [rows_jcc]; simp [jccRows, hr, hp, r]
  obtain ⟨e, he, he', hlen⟩ :
      ∃ e, r.encode val false = some e ∧ r.encode val true = some e ∧ e.bytes.length = 6 := by
    have henc : cc.jccForm32.encoding =
        { mandatoryPrefix := none, map := .Map_Legacy_1, opcode := 0x80 + cc.nibble, plusR := false,
          modrm := none, memory := false, operandSize := some 64, default64 := false } := by
      cases cc <;> rfl
    cases cc <;>
      exact ⟨_, rfl, rfl, by simp [r, leBytes, row0, formRow, FormName.opcodeBytes, FormName.digits,
        FormEncoding.sizeFor, henc, escOf]⟩
  have hmem : e ∈ encodings (.regular .W64 w (.jcc cc l)) val := by
    simp only [encodings, List.mem_flatMap]
    exact ⟨r, hrow, by simp [Row.encodings, he, he']⟩
  obtain ⟨c, hc⟩ := encode_of_mem hmem
  exact ⟨c, e, hc, hlen⟩

end KrakenSDM.Spec
