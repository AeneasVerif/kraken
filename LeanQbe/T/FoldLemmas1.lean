module

public import LeanQbe.T.FoldLemmas0
import LeanQbe.T.OpsLemmas
import LeanQbe.T.PassEnvKit
import LeanQbe.T.FoldSimpKit

/-!
# Correctness of `fold` — Part 1 (`simpProv?`, `foldRewrite`, and `foldEmitCore` WP)

Provenance elimination (`OpRel.simpProv?_sound`), output rewrite (`OpRel.foldRewrite_wp`),
and 2-result carry/borrow/wide-multiply idiom promotion (`OpRel.foldEmitCore_wp`) WP soundness.
-/

set_option autoImplicit false

public section

namespace LeanQbe.T

/-! ## Provenance elimination (`Op.simpProv?`) and rewrite soundness (`Op.foldEmitCore`) -/

private theorem simpProv_inv_sound {G : Ctx (FVal Val) Val} {ρ : FEnv} {b : Nat} (hG : FGood ρ b G)
    {t : Ty} (k : InvKind) (hok : invOpOk k t) {a₁ : Arg (FVal Val) t} {a₂ : Arg Val t}
    (ha : ArgRel G t a₁ a₂) {iv : UnInv Val t} (hinv : a₁.finv = some iv)
    (hk : (iv.kind == k) = true) {P : Tup Val [t] → Prop} (hw : P (invOpVal k t a₂.val, ())) :
    ∃ xs, P xs ∧ FGood ρ b (Tup.zip (⟨iv.src, iv.srcKey, .none, none, .none⟩, ()) xs ++ G) := by
  have hgood := ha.finv_good hG; rw [hinv] at hgood
  obtain ⟨_, hv, hsk, hflt⟩ := hgood
  have hv' : invOpVal k t a₂.val = iv.src.val := by
    rw [hv, eq_of_beq hk]; exact invOpVal_invol k t hok iv.src.val
  exact ⟨(invOpVal k t a₂.val, ()), hw,
    hG.cons ⟨hv'.symm, hv' ▸ hsk, hflt, ExtDefGood.none, trivial, IdiomDefGood.none⟩⟩

private theorem simpProvCarryCmp_sound {G : Ctx (FVal Val) Val} {ρ : FEnv} {b : Nat}
    (hG : FGood ρ b G) (o : CmpOp) (n : Nat)
    {a₁ b₁ : Arg (FVal Val) (.bits n)} {a₂ b₂ : Arg Val (.bits n)}
    (ha : ArgRel G (.bits n) a₁ a₂) (hb : ArgRel G (.bits n) b₁ b₂)
    {fv : FVal Val .bool} (hp : simpProvCarryCmp? o n a₁ b₁ = some fv) :
    FValGood ρ b fv (o.evalBits a₂.val b₂.val) := by
  dsimp only [simpProvCarryCmp?] at hp
  cases o with
  | ult =>
    have hai : BitsIdiomGood ρ b a₁.fidiom a₂.val := ha.fidiom_good hG
    generalize a₁.fidiom = fa at hai hp
    cases fa with
    | addcSum x y xk yk cout coutk =>
      dsimp only [BitsIdiomGood] at hai; dsimp only at hp
      rcases hai with ⟨hva, hcout, hxk, hyk, hck⟩
      cases hcond : (b₁.fkey == xk || b₁.fkey == yk) <;> simp only [hcond] at hp <;> cases hp
      have hbk := hb.argKeyGood hG
      have hb_eq := hb.fout_val hG
      have hev : (a₂.val.ult b₂.val) = cout.val := by
        rcases Bool.or_eq_true_iff.mp hcond with hbx | hby
        · have hbx' : b₂.val = x.val := hb_eq.symm.trans (hbk.eq_of_beq hxk hbx)
          rw [hva, hbx', ult_add_left_eq_carry, hcout]
        · have hby' : b₂.val = y.val := hb_eq.symm.trans (hbk.eq_of_beq hyk hby)
          rw [hva, hby', ult_add_right_eq_carry, hcout]
      exact ⟨hev.symm, hck.1.trans hev.symm, hck.2, ExtDefGood.none, trivial,
        ⟨hev.trans hcout, hxk, hyk⟩⟩
    | _ => cases hp
  | ugt =>
    have hbi : BitsIdiomGood ρ b b₁.fidiom b₂.val := hb.fidiom_good hG
    generalize b₁.fidiom = fb at hbi hp
    cases fb with
    | addcSum x y xk yk cout coutk =>
      dsimp only [BitsIdiomGood] at hbi; dsimp only at hp
      rcases hbi with ⟨hvb, hcout, hxk, hyk, hck⟩
      cases hcond : (a₁.fkey == xk || a₁.fkey == yk) <;> simp only [hcond] at hp <;> cases hp
      have hak := ha.argKeyGood hG
      have ha_eq := ha.fout_val hG
      have hugt : CmpOp.ugt.evalBits a₂.val b₂.val = b₂.val.ult a₂.val := rfl
      have hev : CmpOp.ugt.evalBits a₂.val b₂.val = cout.val := by
        rw [hugt]
        rcases Bool.or_eq_true_iff.mp hcond with hax | hay
        · have hax' : a₂.val = x.val := ha_eq.symm.trans (hak.eq_of_beq hxk hax)
          rw [hvb, hax', ult_add_left_eq_carry, hcout]
        · have hay' : a₂.val = y.val := ha_eq.symm.trans (hak.eq_of_beq hyk hay)
          rw [hvb, hay', ult_add_right_eq_carry, hcout]
      exact ⟨hev.symm, hck.1.trans hev.symm, hck.2, ExtDefGood.none, trivial,
        ⟨hev.trans hcout, hxk, hyk⟩⟩
    | _ => cases hp
  | eq =>
    dsimp only at hp
    split at hp
    · next hpos =>
      split at hp
      · next hbz =>
        have hb0 : b₂.val = 0#n := hb.fout_imm?_val hG (eq_of_beq hbz)
        have hai : BitsIdiomGood ρ b a₁.fidiom a₂.val := ha.fidiom_good hG
        generalize a₁.fidiom = fa at hai hp
        cases fa with
        | addcSum x y xk yk cout coutk =>
          dsimp only [BitsIdiomGood] at hai; dsimp only at hp
          rcases hai with ⟨hva, hcout, hxk, hyk, hck⟩
          cases h1 : (yk == .imm 1#n || xk == .imm 1#n) <;> simp only [h1] at hp <;> cases hp
          have hev : CmpOp.eq.evalBits a₂.val b₂.val = cout.val := by
            change (a₂.val == b₂.val) = cout.val
            rw [hva, hb0, hcout]
            rcases Bool.or_eq_true_iff.mp h1 with hy1 | hx1
            · have hyval : y.val = 1#n := hyk.1.symm.trans (by rw [eq_of_beq hy1]; rfl)
              rw [hyval, beq_add_one_zero_eq_carry hpos]
            · have hxval : x.val = 1#n := hxk.1.symm.trans (by rw [eq_of_beq hx1]; rfl)
              rw [hxval, BitVec.add_comm, beq_add_one_zero_eq_carry hpos, Nat.add_comm]
          exact ⟨hev.symm, hck.1.trans hev.symm, hck.2, ExtDefGood.none, trivial,
            ⟨hev.trans hcout, hxk, hyk⟩⟩
        | _ => cases hp
      · split at hp
        · next haz =>
          have ha0 : a₂.val = 0#n := ha.fout_imm?_val hG (eq_of_beq haz)
          have hbi : BitsIdiomGood ρ b b₁.fidiom b₂.val := hb.fidiom_good hG
          generalize b₁.fidiom = fb at hbi hp
          cases fb with
          | addcSum x y xk yk cout coutk =>
            dsimp only [BitsIdiomGood] at hbi; dsimp only at hp
            rcases hbi with ⟨hvb, hcout, hxk, hyk, hck⟩
            cases h1 : (yk == .imm 1#n || xk == .imm 1#n) <;> simp only [h1] at hp <;> cases hp
            have hev : CmpOp.eq.evalBits a₂.val b₂.val = cout.val := by
              change (a₂.val == b₂.val) = cout.val
              rw [ha0, hvb, Bool.beq_comm, show ((x.val + y.val) == 0#n) = _ from rfl]
              rw [hcout]
              rcases Bool.or_eq_true_iff.mp h1 with hy1 | hx1
              · have hyval : y.val = 1#n := hyk.1.symm.trans (by rw [eq_of_beq hy1]; rfl)
                rw [hyval, beq_add_one_zero_eq_carry hpos]
              · have hxval : x.val = 1#n := hxk.1.symm.trans (by rw [eq_of_beq hx1]; rfl)
                rw [hxval, BitVec.add_comm, beq_add_one_zero_eq_carry hpos, Nat.add_comm]
            exact ⟨hev.symm, hck.1.trans hev.symm, hck.2, ExtDefGood.none, trivial,
              ⟨hev.trans hcout, hxk, hyk⟩⟩
          | _ => cases hp
        · cases hp
    · cases hp
  | _ => cases hp

private theorem simpProvBoolOr_sound {G : Ctx (FVal Val) Val} {ρ : FEnv} {b : Nat}
    (hG : FGood ρ b G) {a₁ b₁ : Arg (FVal Val) .bool} {a₂ b₂ : Arg Val .bool}
    (ha : ArgRel G .bool a₁ a₂) (hb : ArgRel G .bool b₁ b₂)
    {fv : FVal Val .bool} (hp : simpProvBoolOr? a₁ b₁ = some fv) :
    FValGood ρ b fv (a₂.val || b₂.val) := by
  have dir : ∀ {x₁ y₁ : Arg (FVal Val) .bool} {x₂ y₂ : Arg Val .bool}
      (hx : ArgRel G .bool x₁ x₂) (hy : ArgRel G .bool y₁ y₂)
      {c1Key cout coutKey}, y₁.fidiom = .chainFlag2 c1Key cout coutKey →
      (x₁.fkey == c1Key) = true →
      FValGood ρ b ⟨cout, coutKey, .none, none, .none⟩ (x₂.val || y₂.val) := by
    intro x₁ y₁ x₂ y₂ hx hy c1Key cout coutKey hyi hxeq
    have hyg : BoolIdiomGood ρ b y₁.fidiom y₂.val := hy.fidiom_good hG
    rw [hyi] at hyg
    rcases hyg with ⟨hor, _, hck⟩
    have hxv : x₂.val = c1Key.fev ρ := (hx.fkey_ev hG).symm.trans (by rw [eq_of_beq hxeq])
    have hev : (x₂.val || y₂.val) = cout.val := by rw [hxv]; exact hor
    exact ⟨hev.symm, hck.1.trans hev.symm, hck.2, ExtDefGood.none, trivial, IdiomDefGood.none⟩
  dsimp only [simpProvBoolOr?] at hp
  cases hfb : b₁.fidiom with
  | chainFlag2 c1Key cout coutKey =>
    (try rw [hfb] at hp); dsimp only at hp
    split at hp
    · next haeq => cases hp; exact dir ha hb hfb haeq
    · cases hfa : a₁.fidiom <;> (try rw [hfa] at hp)<;> try cases hp
      dsimp only at hp; split at hp <;> cases hp
      next hbeq => rw [Bool.or_comm]; exact dir hb ha hfa hbeq
  | _ =>
    (try rw [hfb] at hp); dsimp only at hp
    cases hfa : a₁.fidiom <;> (try rw [hfa] at hp)<;> try cases hp
    dsimp only at hp; split at hp <;> cases hp
    next hbeq => rw [Bool.or_comm]; exact dir hb ha hfa hbeq

private theorem asSelectConst_good {ρ : FEnv} {b n : Nat} {idm : BitsIdiom Val n} {v : BitVec n}
    (h : BitsIdiomGood ρ b idm v) {cond : Arg Val .bool} {condk : FKey .bool}
    {k1 k2 : BitVec n} (hm : asSelectConst? idm = some (cond, condk, k1, k2)) :
    v = (if cond.val then k1 else k2) ∧ ArgKeyGood ρ b cond condk := by
  cases idm with
  | selectConst c ck t f => cases hm; exact h
  | ofBoolVal _ c ck =>
    cases hm; rcases h with ⟨_, hv, hck⟩
    exact ⟨hv.trans (by cases cond.val <;> rfl), hck⟩
  | _ => cases hm

private theorem simpProvSelectCmpOne_sound {G : Ctx (FVal Val) Val} {ρ : FEnv} {b n : Nat}
    (hG : FGood ρ b G) (o : CmpOp) {a₁ : Arg (FVal Val) (.bits n)} {a₂ : Arg Val (.bits n)}
    (ha : ArgRel G (.bits n) a₁ a₂) (k3 : BitVec n) {fv : FVal Val .bool}
    (hp : simpProvSelectCmpOne? o a₁ k3 = some fv) :
    FValGood ρ b fv (o.evalBits a₂.val k3) := by
  dsimp only [simpProvSelectCmpOne?] at hp
  cases hm : asSelectConst? a₁.fidiom with
  | none => rw [hm] at hp; cases hp
  | some p =>
    rcases p with ⟨cond, condk, k1, k2⟩
    rw [hm] at hp; dsimp only at hp
    obtain ⟨hva, hck⟩ := asSelectConst_good (ha.fidiom_good hG) hm
    have heval : o.evalBits a₂.val k3 =
        if cond.val then o.evalBits k1 k3 else o.evalBits k2 k3 := by
      rw [hva]; cases cond.val <;> rfl
    rw [heval]
    cases hbt : o.evalBits k1 k3 <;> cases hbf : o.evalBits k2 k3 <;>
      simp only [hbt, hbf, beq_self_eq_true, ↓reduceIte, Bool.false_eq_true] at hp ⊢
    · cases hp
      have hc : (if cond.val then false else false) = false := by cases cond.val <;> rfl
      rw [hc]; exact ⟨rfl, rfl, trivial, ExtDefGood.none, trivial, IdiomDefGood.none⟩
    · cases hp
    · cases hp
      have hc : (if cond.val then true else false) = cond.val := by cases cond.val <;> rfl
      rw [hc]; exact ⟨rfl, hck.1, hck.2, ExtDefGood.none, trivial, IdiomDefGood.none⟩
    · cases hp
      have hc : (if cond.val then true else true) = true := by cases cond.val <;> rfl
      rw [hc]; exact ⟨rfl, rfl, trivial, ExtDefGood.none, trivial, IdiomDefGood.none⟩

private theorem simpProvSelectCmp_sound {G : Ctx (FVal Val) Val} {ρ : FEnv} {b : Nat}
    (hG : FGood ρ b G) (o : CmpOp) (n : Nat)
    {a₁ b₁ : Arg (FVal Val) (.bits n)} {a₂ b₂ : Arg Val (.bits n)}
    (ha : ArgRel G (.bits n) a₁ a₂) (hb : ArgRel G (.bits n) b₁ b₂)
    {fv : FVal Val .bool} (hp : simpProvSelectCmp? o n a₁ b₁ = some fv) :
    FValGood ρ b fv (o.evalBits a₂.val b₂.val) := by
  dsimp only [simpProvSelectCmp?] at hp
  cases hbi : b₁.fout.imm? with
  | some k3 =>
    rw [hbi] at hp; rw [hb.fout_imm?_val hG hbi]
    exact simpProvSelectCmpOne_sound hG o ha k3 hp
  | none =>
    rw [hbi] at hp
    cases hai : a₁.fout.imm? with
    | some k3 =>
      rw [hai] at hp; rw [ha.fout_imm?_val hG hai, ← CmpOp.swap_evalBits]
      exact simpProvSelectCmpOne_sound hG o.swap hb k3 hp
    | none => rw [hai] at hp; cases hp

private theorem selectConstNegOne_sound {G : Ctx (FVal Val) Val} {ρ : FEnv} {b n : Nat}
    (hG : FGood ρ b G) (o : CmpOp) {a₁ : Arg (FVal Val) (.bits n)} {a₂ : Arg Val (.bits n)}
    (ha : ArgRel G (.bits n) a₁ a₂) (k3 : BitVec n)
    {cond : Arg Val .bool} {condk : FKey .bool}
    (hp : selectConstNegOne? o a₁ k3 = some (cond, condk)) :
    o.evalBits a₂.val k3 = !cond.val ∧ ArgKeyGood ρ b cond condk := by
  dsimp only [selectConstNegOne?] at hp
  cases hm : asSelectConst? a₁.fidiom with
  | none => rw [hm] at hp; cases hp
  | some p =>
    rcases p with ⟨c, ck, k1, k2⟩
    rw [hm] at hp; dsimp only at hp
    obtain ⟨hva, hck⟩ := asSelectConst_good (ha.fidiom_good hG) hm
    split at hp
    · next hft =>
      cases hp
      obtain ⟨ht, hf⟩ := Bool.and_eq_true_iff.mp hft
      have ht' : o.evalBits k1 k3 = false := by simpa using ht
      refine ⟨?_, hck⟩
      rw [hva]; cases cond.val <;> simp [ht', hf]
    · cases hp

private theorem selectConstNeg_sound {G : Ctx (FVal Val) Val} {ρ : FEnv} {b : Nat}
    (hG : FGood ρ b G) (o : CmpOp) (n : Nat)
    {a₁ b₁ : Arg (FVal Val) (.bits n)} {a₂ b₂ : Arg Val (.bits n)}
    (ha : ArgRel G (.bits n) a₁ a₂) (hb : ArgRel G (.bits n) b₁ b₂)
    {cond : Arg Val .bool} {condk : FKey .bool}
    (hp : selectConstNeg? o n a₁ b₁ = some (cond, condk)) :
    o.evalBits a₂.val b₂.val = !cond.val ∧ ArgKeyGood ρ b cond condk := by
  dsimp only [selectConstNeg?] at hp
  cases hbi : b₁.fout.imm? with
  | some k3 =>
    rw [hbi] at hp; rw [hb.fout_imm?_val hG hbi]
    exact selectConstNegOne_sound hG o ha k3 hp
  | none =>
    rw [hbi] at hp
    cases hai : a₁.fout.imm? with
    | some k3 =>
      rw [hai] at hp; rw [ha.fout_imm?_val hG hai, ← CmpOp.swap_evalBits]
      exact selectConstNegOne_sound hG o.swap hb k3 hp
    | none => rw [hai] at hp; cases hp

private theorem selectBitsIdiom_good {G : Ctx (FVal Val) Val} {ρ : FEnv} {b n : Nat}
    (hG : FGood ρ b G) {c₁ : Arg (FVal Val) .bool} {c₂ : Arg Val .bool}
    {a₁ b₁ : Arg (FVal Val) (.bits n)} {a₂ b₂ : Arg Val (.bits n)}
    (hc : ArgRel G .bool c₁ c₂) (ha : ArgRel G (.bits n) a₁ a₂)
    (hb : ArgRel G (.bits n) b₁ b₂) :
    BitsIdiomGood ρ b (selectBitsIdiom n c₁ a₁ b₁) (if c₂.val then a₂.val else b₂.val) := by
  dsimp only [selectBitsIdiom]
  have hsc : BitsIdiomGood ρ b
      (match a₁.fout.imm?, b₁.fout.imm? with
        | some k1, some k2 => .selectConst c₁.fout c₁.fkey k1 k2
        | _, _ => .none) (if c₂.val then a₂.val else b₂.val) := by
    cases hai : a₁.fout.imm? with
    | none => trivial
    | some k1 =>
      cases hbi : b₁.fout.imm? with
      | none => trivial
      | some k2 =>
        exact ⟨by rw [hc.fout_val hG, ha.fout_imm?_val hG hai, hb.fout_imm?_val hG hbi],
          hc.argKeyGood hG⟩
  by_cases hpos : 0 < n
  · simp only [hpos, ↓reduceDIte]
    split
    · next h10 =>
      obtain ⟨ha1, hb0⟩ := Bool.and_eq_true_iff.mp h10
      refine ⟨hpos, ?_, hc.argKeyGood hG⟩
      rw [hc.fout_val hG, ha.fout_imm?_val hG (eq_of_beq ha1),
        hb.fout_imm?_val hG (eq_of_beq hb0)]
      cases c₂.val <;> rfl
    · exact hsc
  · simp only [hpos, ↓reduceDIte]; exact hsc

theorem OpRel.simpProv?_sound {G : Ctx (FVal Val) Val} {ρ : (t : Ty) → Nat → Val t} {b : Nat}
    (hG : FGood ρ b G) {sig ts : List Ty} {code : OpCode sig ts}
    {args₁ : Tup (Arg (FVal Val)) sig} {args₂ : Tup (Arg Val) sig}
    (hargs : TRel (ArgRel G) args₁ args₂) {res : Tup (FVal Val) ts}
    (hprov : ({ code := code, args := args₁ } : Op (FVal Val) ts).simpProv? = some res)
    {P : Tup Val ts → Prop} (hw : code.wp (vals args₂) P) :
    ∃ xs, P xs ∧ FGood ρ b (Tup.zip res xs ++ G) := by
  cases code with
  | not _ =>
    rcases args₁ with ⟨a₁, ⟨⟩⟩; rcases args₂ with ⟨a₂, ⟨⟩⟩; rcases hargs with _ | ⟨ha, _⟩
    dsimp only [Op.simpProv?] at hprov
    cases hf : a₁.finv with
    | none => simp [hf] at hprov
    | some iv =>
      simp only [hf] at hprov; split at hprov
      · next hk =>
        cases hprov
        exact simpProv_inv_sound hG .not_ trivial ha hf hk
          (by dsimp only [invOpVal, vals] at hw ⊢; simpa [OpCode.wp_not] using hw)
      · cases hprov
  | bswap _ =>
    rcases args₁ with ⟨a₁, ⟨⟩⟩; rcases args₂ with ⟨a₂, ⟨⟩⟩; rcases hargs with _ | ⟨ha, _⟩
    dsimp only [Op.simpProv?] at hprov; split at hprov
    · next hok =>
      cases hf : a₁.finv with
      | none => simp [hf] at hprov
      | some iv =>
        simp only [hf] at hprov; split at hprov
        · next hk =>
          cases hprov
          exact simpProv_inv_sound hG .bswap hok ha hf hk
            (by dsimp only [invOpVal, vals] at hw ⊢; simpa [OpCode.wp_bswap, hok] using hw)
        · cases hprov
    · cases hprov
  | rbit _ =>
    rcases args₁ with ⟨a₁, ⟨⟩⟩; rcases args₂ with ⟨a₂, ⟨⟩⟩; rcases hargs with _ | ⟨ha, _⟩
    dsimp only [Op.simpProv?] at hprov
    cases hf : a₁.finv with
    | none => simp [hf] at hprov
    | some iv =>
      simp only [hf] at hprov; split at hprov
      · next hk =>
        cases hprov
        exact simpProv_inv_sound hG .rbit trivial ha hf hk
          (by dsimp only [invOpVal, vals] at hw ⊢; simpa [OpCode.wp_rbit] using hw)
      · cases hprov
  | trunc m n =>
    rcases args₁ with ⟨a₁, ⟨⟩⟩; rcases args₂ with ⟨a₂, ⟨⟩⟩; rcases hargs with _ | ⟨ha, _⟩
    dsimp only [Op.simpProv?] at hprov
    cases hf : a₁.fext with
    | none => simp [hf] at hprov
    | some e =>
      have hgood := ha.fext_good hG; rw [hf] at hgood
      have hgood' : BitsExtGood ρ b e a₂.val := hgood
      have hev := BitsExtGood.eval_eq hgood'
      rcases e with ⟨ek, em, hpos, hlt, esrc, eskey⟩
      simp only [hf] at hprov; split at hprov
      · rename_i hm; subst hm; cases hprov
        obtain ⟨_, hsk, hflt⟩ := hgood'
        have hv' : a₂.val.setWidth em = esrc.val := by
          rw [hev, ek.setWidth_eval_mid (Nat.le_refl _) (Nat.le_of_lt hlt)]
          cases ek <;> simp [ExtKind.eval_sext, ExtKind.eval_zext, BitVec.setWidth_eq]
        exact ⟨(a₂.val.setWidth em, ()), by simpa [OpCode.wp_trunc, vals] using hw,
          hG.cons ⟨hv'.symm, hv' ▸ hsk, hflt, ExtDefGood.none, trivial, IdiomDefGood.none⟩⟩
      · cases hprov
  | cmp o t m h =>
    subst h
    cases t with
    | bits n =>
      rcases args₁ with ⟨a₁, b₁, ⟨⟩⟩; rcases args₂ with ⟨a₂, b₂, ⟨⟩⟩
      rcases hargs with _ | ⟨ha, _ | ⟨hb, _⟩⟩
      dsimp only [Op.simpProv?] at hprov
      simp only [OpCode.wp_cmp, liftCmp, vals, cast_eq] at hw
      cases hc : simpProvCarryCmp? o n a₁ b₁ with
      | some fv =>
        rw [hc] at hprov; cases hprov
        exact ⟨(o.evalBits a₂.val b₂.val, ()), hw,
          hG.cons (simpProvCarryCmp_sound hG o n ha hb hc)⟩
      | none =>
        rw [hc] at hprov; simp only [Option.map_eq_some_iff] at hprov
        rcases hprov with ⟨fv, hfv, rfl⟩
        exact ⟨(o.evalBits a₂.val b₂.val, ()), hw,
          hG.cons (simpProvSelectCmp_sound hG o n ha hb hfv)⟩
    | _ => cases hprov
  | or t =>
    cases t with
    | bool =>
      rcases args₁ with ⟨a₁, b₁, ⟨⟩⟩; rcases args₂ with ⟨a₂, b₂, ⟨⟩⟩
      rcases hargs with _ | ⟨ha, _ | ⟨hb, _⟩⟩
      dsimp only [Op.simpProv?] at hprov
      simp only [Option.map_eq_some_iff] at hprov
      rcases hprov with ⟨fv, hfv, rfl⟩
      simp only [OpCode.wp_or, lift2, vals] at hw
      exact ⟨(a₂.val || b₂.val, ()), hw, hG.cons (simpProvBoolOr_sound hG ha hb hfv)⟩
    | _ => cases hprov
  | _ => cases hprov

/-! ## `Op.foldWrap` idiom-provenance soundness helpers -/

private theorem zextIdiom_good {G : Ctx (FVal Val) Val} {ρ : FEnv} {b : Nat} (hG : FGood ρ b G)
    {m n : Nat} {a₁ : Arg (FVal Val) (.bits m)} {a₂ : Arg Val (.bits m)}
    (ha : ArgRel G (.bits m) a₁ a₂) :
    BitsIdiomGood ρ b (zextIdiom m n a₁) (a₂.val.setWidth n) := by
  by_cases hmn : m = 32 ∧ n = 64
  · obtain ⟨rfl, rfl⟩ := hmn
    delta zextIdiom zextIdiom.match_4; dsimp only
    have hai : BitsIdiomGood ρ b a₁.fidiom a₂.val := ha.fidiom_good hG
    generalize a₁.fidiom = fa at hai ⊢
    cases fa with
    | trunc64 src srck =>
      rcases hai with ⟨hva, hsrc⟩
      exact ⟨by rw [hva, setWidth_32_64_eq_mask32], hsrc⟩
    | _ => exact True.intro
  · have hz : zextIdiom m n a₁ = .none := by
      delta zextIdiom zextIdiom.match_4
      by_cases hm : m = 32
      · subst hm; rw [dite_eq_left_of_eq_true (eq_true rfl)]
        exact dite_eq_right_of_eq_false (eq_false fun hn => hmn ⟨rfl, hn⟩)
      · exact dite_eq_right_of_eq_false (eq_false hm)
    rw [hz]; trivial

private theorem truncIdiom_good {G : Ctx (FVal Val) Val} {ρ : FEnv} {b : Nat} (hG : FGood ρ b G)
    {m n : Nat} {a₁ : Arg (FVal Val) (.bits m)} {a₂ : Arg Val (.bits m)}
    (ha : ArgRel G (.bits m) a₁ a₂) :
    BitsIdiomGood ρ b (truncIdiom m n a₁) (a₂.val.setWidth n) := by
  by_cases hmn : m = 64 ∧ n = 32
  · obtain ⟨rfl, rfl⟩ := hmn
    exact ⟨by rw [ha.fout_val hG], ha.argKeyGood hG⟩
  · have ht : truncIdiom m n a₁ = .none := by
      delta truncIdiom truncIdiom.match_1
      by_cases hm : m = 64
      · subst hm; rw [dite_eq_left_of_eq_true (eq_true rfl)]
        exact dite_eq_right_of_eq_false (eq_false fun hn => hmn ⟨rfl, hn⟩)
      · exact dite_eq_right_of_eq_false (eq_false hm)
    rw [ht]; trivial

private theorem and64MaskIdiom_good {G : Ctx (FVal Val) Val} {ρ : FEnv} {b : Nat} (hG : FGood ρ b G)
    {x₁ : Arg (FVal Val) i64} {x₂ : Arg Val i64} (hx : ArgRel G i64 x₁ x₂) :
    BitsIdiomGood ρ b (and64MaskIdiom x₁) (x₂.val &&& mask32_64) := by
  dsimp only [and64MaskIdiom]
  have hxi : BitsIdiomGood ρ b x₁.fidiom x₂.val := hx.fidiom_good hG
  generalize x₁.fidiom = fx at hxi ⊢
  cases fx with
  | mulSame32 isHi u w uk wk =>
    cases isHi
    · rcases hxi with ⟨hv, hu, hw⟩; exact ⟨by rw [hv], hu, hw⟩
    · exact ⟨by dsimp only [half32Val]; rw [hx.fout_val hG], hx.argKeyGood hG⟩
  | mulLoHi32 u w uk wk =>
    rcases hxi with ⟨hv, hu, hw⟩
    dsimp only; split
    · exact ⟨by dsimp only [midPartVal, crossLoVal]; simp [hv], hu, hw⟩
    · exact ⟨by dsimp only [midPartVal, crossLoVal]; simp [hv], hw, hu⟩
  | _ => exact ⟨by dsimp only [half32Val]; rw [hx.fout_val hG], hx.argKeyGood hG⟩

private theorem and64Idiom_good {G : Ctx (FVal Val) Val} {ρ : FEnv} {b : Nat} (hG : FGood ρ b G)
    {a₁ b₁ : Arg (FVal Val) i64} {a₂ b₂ : Arg Val i64}
    (ha : ArgRel G i64 a₁ a₂) (hb : ArgRel G i64 b₁ b₂) :
    BitsIdiomGood ρ b (and64Idiom a₁ b₁) (a₂.val &&& b₂.val) := by
  dsimp only [and64Idiom]
  split
  · next hbm =>
    rw [hb.fout_imm?_val hG (eq_of_beq hbm)]
    exact and64MaskIdiom_good hG ha
  · split
    · next ham =>
      rw [ha.fout_imm?_val hG (eq_of_beq ham), BitVec.and_comm]
      exact and64MaskIdiom_good hG hb
    · trivial

private theorem lshr64Idiom_good {G : Ctx (FVal Val) Val} {ρ : FEnv} {b : Nat} (hG : FGood ρ b G)
    {a₁ b₁ : Arg (FVal Val) i64} {a₂ b₂ : Arg Val i64}
    (ha : ArgRel G i64 a₁ a₂) (hb : ArgRel G i64 b₁ b₂) :
    BitsIdiomGood ρ b (lshr64Idiom a₁ b₁) (a₂.val >>> (b₂.val.toNat % 64)) := by
  dsimp only [lshr64Idiom]
  split
  · next hb32 =>
    have hbval : b₂.val.toNat % 64 = 32 := by
      rw [hb.fout_imm?_val hG (eq_of_beq hb32)]; rfl
    rw [hbval]
    have hai : BitsIdiomGood ρ b a₁.fidiom a₂.val := ha.fidiom_good hG
    generalize a₁.fidiom = fa at hai ⊢
    cases fa with
    | mulSame32 isHi u w uk wk =>
      cases isHi
      · rcases hai with ⟨hv, hu, hw⟩
        exact ⟨by dsimp only [midPartVal, p00HiVal]; simp [hv], hu, hw⟩
      · exact ⟨by dsimp only [half32Val]; rw [ha.fout_val hG], ha.argKeyGood hG⟩
    | mulLoHi32 u w uk wk =>
      rcases hai with ⟨hv, hu, hw⟩
      dsimp only; split
      · exact ⟨by dsimp only [hiPartVal, crossHiVal]; simp [hv], hu, hw⟩
      · exact ⟨by dsimp only [hiPartVal, crossHiVal]; simp [hv], hw, hu⟩
    | midPart m0 m1 m2 u w uk wk =>
      cases m0 <;> cases m1 <;> cases m2 <;>
        try exact ⟨by dsimp only [half32Val]; rw [ha.fout_val hG], ha.argKeyGood hG⟩
      rcases hai with ⟨hv, hu, hw⟩
      exact ⟨by dsimp only [hiPartVal, mid32Val]; simp [hv], hu, hw⟩
    | _ => exact ⟨by dsimp only [half32Val]; rw [ha.fout_val hG], ha.argKeyGood hG⟩
  · trivial

private theorem shl32CoreIdiom_good {G : Ctx (FVal Val) Val} {ρ : FEnv} {b : Nat} (hG : FGood ρ b G)
    {a₁ : Arg (FVal Val) i64} {a₂ : Arg Val i64} (ha : ArgRel G i64 a₁ a₂) :
    BitsIdiomGood ρ b (shl32CoreIdiom a₁) (a₂.val <<< 32) := by
  dsimp only [shl32CoreIdiom]
  have hai : BitsIdiomGood ρ b a₁.fidiom a₂.val := ha.fidiom_good hG
  generalize a₁.fidiom = fa at hai ⊢
  cases fa with
  | midPart m0 m1 m2 u w uk wk =>
    cases m0 <;> cases m1 <;> cases m2 <;> try exact True.intro
    · dsimp only [BitsIdiomGood] at hai ⊢
      rcases hai with ⟨hv, hu, hw⟩
      exact ⟨by rw [hv, midPart_false_true_true_shl32], hu, hw⟩
    · dsimp only [BitsIdiomGood] at hai ⊢
      rcases hai with ⟨hv, hu, hw⟩
      exact ⟨by dsimp only [mid32Val]; rw [hv], hu, hw⟩
  | crossSum32 u w uk wk =>
    dsimp only [BitsIdiomGood] at hai ⊢
    rcases hai with ⟨hv, hu, hw⟩
    exact ⟨by rw [hv], hu, hw⟩
  | _ => exact True.intro

private theorem shl64Idiom_good {G : Ctx (FVal Val) Val} {ρ : FEnv} {b : Nat} (hG : FGood ρ b G)
    {a₁ b₁ : Arg (FVal Val) i64} {a₂ b₂ : Arg Val i64}
    (ha : ArgRel G i64 a₁ a₂) (hb : ArgRel G i64 b₁ b₂) :
    BitsIdiomGood ρ b (shl64Idiom a₁ b₁) (a₂.val <<< (b₂.val.toNat % 64)) := by
  dsimp only [shl64Idiom]; split
  · next hb32 =>
    have hbval : b₂.val.toNat % 64 = 32 := by
      rw [hb.fout_imm?_val hG (eq_of_beq hb32)]; rfl
    rw [hbval]; exact shl32CoreIdiom_good hG ha
  · trivial

private theorem mul64Idiom_good {G : Ctx (FVal Val) Val} {ρ : FEnv} {b : Nat} (hG : FGood ρ b G)
    {a₁ b₁ : Arg (FVal Val) i64} {a₂ b₂ : Arg Val i64}
    (ha : ArgRel G i64 a₁ a₂) (hb : ArgRel G i64 b₁ b₂) :
    BitsIdiomGood ρ b (mul64Idiom a₁ b₁) (a₂.val * b₂.val) := by
  dsimp only [mul64Idiom]
  split
  · next hb32 =>
    rw [hb.fout_imm?_val hG (eq_of_beq hb32), mul_twoPow32_eq_shl32]
    exact shl32CoreIdiom_good hG ha
  · split
    · next ha32 =>
      rw [ha.fout_imm?_val hG (eq_of_beq ha32), BitVec.mul_comm, mul_twoPow32_eq_shl32]
      exact shl32CoreIdiom_good hG hb
    · have hai : BitsIdiomGood ρ b a₁.fidiom a₂.val := ha.fidiom_good hG
      have hbi : BitsIdiomGood ρ b b₁.fidiom b₂.val := hb.fidiom_good hG
      generalize a₁.fidiom = fa at hai ⊢; generalize b₁.fidiom = fb at hbi ⊢
      cases fa with
      | half32 hiA u uk =>
        rcases hai with ⟨hva, hu⟩
        cases hiA
        · cases fb with
          | half32 hiB w wk =>
            rcases hbi with ⟨hvb, hw⟩
            cases hiB <;> dsimp only [canonPair64]
            · split
              · exact ⟨by rw [hva, hvb], hu, hw⟩
              · exact ⟨by rw [hva, hvb, BitVec.mul_comm], hw, hu⟩
            · exact ⟨by rw [hva, hvb], hu, hw⟩
          | _ => exact True.intro
        · cases fb with
          | half32 hiB w wk =>
            rcases hbi with ⟨hvb, hw⟩
            cases hiB <;> dsimp only [canonPair64]
            · exact ⟨by rw [hva, hvb, BitVec.mul_comm], hw, hu⟩
            · split
              · exact ⟨by rw [hva, hvb], hu, hw⟩
              · exact ⟨by rw [hva, hvb, BitVec.mul_comm], hw, hu⟩
          | _ => exact True.intro
      | _ => exact True.intro

private theorem disjoint_ite_add {x y : Bool} (h : (!(x && y)) = true) (A : BitVec 64) :
    (if x then A else 0#64) + (if y then A else 0#64) = (if (x || y) then A else 0#64) := by
  cases x <;> cases y <;> simp_all

private theorem combineCrossBits_sum_eq {sameOps m1 m2 n1 n2 r1 r2 : Bool}
    (hc : combineCrossBits? sameOps m1 m2 n1 n2 = some (r1, r2))
    (X Y : BitVec 64) (hsame : sameOps = true → X = Y) :
    ((if m1 then X else 0#64) + (if m2 then Y else 0#64)) +
      ((if n1 then X else 0#64) + (if n2 then Y else 0#64)) =
    (if r1 then X else 0#64) + (if r2 then Y else 0#64) := by
  dsimp only [combineCrossBits?] at hc
  split at hc
  · next hdisj =>
    cases hc
    obtain ⟨hd1, hd2⟩ := Bool.and_eq_true_iff.mp hdisj
    calc ((if m1 then X else 0#64) + (if m2 then Y else 0#64)) +
          ((if n1 then X else 0#64) + (if n2 then Y else 0#64))
        = ((if m1 then X else 0#64) + (if n1 then X else 0#64)) +
          ((if m2 then Y else 0#64) + (if n2 then Y else 0#64)) := by ac_rfl
      _ = (if (m1 || n1) then X else 0#64) + (if (m2 || n2) then Y else 0#64) := by
          rw [disjoint_ite_add hd1, disjoint_ite_add hd2]
  · split at hc <;> cases hc
    next hsq =>
      simp only [Bool.and_eq_true, Bool.not_eq_true'] at hsq
      rcases hsq with ⟨⟨⟨⟨hs, hm1⟩, hm2⟩, hn1⟩, hn2⟩
      subst hm1; subst hm2; subst hn1; subst hn2
      simp only [↓reduceIte, Bool.false_eq_true, BitVec.add_zero, hsame hs]

private theorem asHiPart_good {ρ : FEnv} {b : Nat} {idm : BitsIdiom Val 64} {v : BitVec 64}
    (h : BitsIdiomGood ρ b idm v)
    {h0 h1 h2 h3 : Bool} {u w : Arg Val i64} {uk wk : FKey i64}
    (has : asHiPart? idm = some (h0, h1, h2, h3, u, w, uk, wk)) :
    v = hiPartVal h0 h1 h2 h3 u.val w.val ∧ ArgKeyGood ρ b u uk ∧ ArgKeyGood ρ b w wk := by
  dsimp only [asHiPart?] at has
  cases idm with
  | mulSame32 isHi x y xk yk =>
    cases isHi <;> cases has
    rcases h with ⟨hv, hx, hy⟩
    exact ⟨by dsimp only [hiPartVal]; simp [hv], hx, hy⟩
  | hiPart _ _ _ _ _ _ _ _ => cases has; exact h
  | _ => cases has

private theorem add64MulIdiom_good {G : Ctx (FVal Val) Val} {ρ : FEnv} {b : Nat} (hG : FGood ρ b G)
    {a₁ b₁ : Arg (FVal Val) i64} {a₂ b₂ : Arg Val i64}
    (ha : ArgRel G i64 a₁ a₂) (hb : ArgRel G i64 b₁ b₂)
    {idm : BitsIdiom Val 64} (hm : add64MulIdiom? a₁ b₁ = some idm) :
    BitsIdiomGood ρ b idm (a₂.val + b₂.val) := by
  dsimp only [add64MulIdiom?] at hm
  have hai : BitsIdiomGood ρ b a₁.fidiom a₂.val := ha.fidiom_good hG
  have hbi : BitsIdiomGood ρ b b₁.fidiom b₂.val := hb.fidiom_good hG
  cases hpa : asHiPart? a₁.fidiom with
  | some pa =>
    rcases pa with ⟨h0, h1, h2, h3, u, w, uk, wk⟩
    rw [hpa] at hm
    cases hpb : asHiPart? b₁.fidiom with
    | some pb =>
      rcases pb with ⟨k0, k1, k2, k3, u', w', uk', wk'⟩
      rw [hpb] at hm; dsimp only at hm
      obtain ⟨hva, hu, hw⟩ := asHiPart_good hai hpa
      obtain ⟨hvb, hu', hw'⟩ := asHiPart_good hbi hpb
      split at hm <;> try cases hm
      next hcond =>
        simp only [Bool.and_eq_true] at hcond
        rcases hcond with ⟨⟨⟨huk, hwk⟩, hd0⟩, hd3⟩
        have hueq : u'.val = u.val :=
          hu'.eq_of_beq hu (by rw [eq_of_beq huk]; exact beq_self_eq_true _)
        have hweq : w'.val = w.val :=
          hw'.eq_of_beq hw (by rw [eq_of_beq hwk]; exact beq_self_eq_true _)
        cases hcb : combineCrossBits? (uk == wk) h1 h2 k1 k2 with
        | none => rw [hcb] at hm; cases hm
        | some rr =>
          rcases rr with ⟨r1, r2⟩; rw [hcb] at hm; cases hm
          refine ⟨?_, hu, hw⟩
          rw [hva, hvb, hueq, hweq]
          dsimp only [hiPartVal]
          have hcross :=
            combineCrossBits_sum_eq hcb (crossHiVal u.val w.val) (crossHiVal w.val u.val)
            (fun hsame => by rw [hu.eq_of_beq hw hsame])
          have hs0 := disjoint_ite_add hd0 (half32Val true u.val * half32Val true w.val)
          have hs3 := disjoint_ite_add hd3 (mid32Val u.val w.val >>> 32)
          calc ((if h0 then half32Val true u.val * half32Val true w.val else 0#64) +
                (if h1 then crossHiVal u.val w.val else 0#64) +
                (if h2 then crossHiVal w.val u.val else 0#64) +
                (if h3 then mid32Val u.val w.val >>> 32 else 0#64)) +
               ((if k0 then half32Val true u.val * half32Val true w.val else 0#64) +
                (if k1 then crossHiVal u.val w.val else 0#64) +
                (if k2 then crossHiVal w.val u.val else 0#64) +
                (if k3 then mid32Val u.val w.val >>> 32 else 0#64))
              = ((if h0 then half32Val true u.val * half32Val true w.val else 0#64) +
                 (if k0 then half32Val true u.val * half32Val true w.val else 0#64)) +
                (((if h1 then crossHiVal u.val w.val else 0#64) +
                  (if h2 then crossHiVal w.val u.val else 0#64)) +
                 ((if k1 then crossHiVal u.val w.val else 0#64) +
                  (if k2 then crossHiVal w.val u.val else 0#64))) +
                ((if h3 then mid32Val u.val w.val >>> 32 else 0#64) +
                 (if k3 then mid32Val u.val w.val >>> 32 else 0#64)) := by ac_rfl
            _ = _ := by rw [hs0, hcross, hs3]; ac_rfl
    | none =>
      rw [hpb] at hm; dsimp only at hm
      generalize a₁.fidiom = fa at hai hpa hm; generalize b₁.fidiom = fb at hbi hpb hm
      cases fa with
      | midPart m0 m1 m2 u w uk wk => cases hpa
      | mulLoHi32 u w uk wk => cases hpa
      | _ => cases hm
  | none =>
    rw [hpa] at hm; dsimp only at hm
    generalize a₁.fidiom = fa at hai hm; generalize b₁.fidiom = fb at hbi hm
    cases fa with
    | mulLoHi32 u w uk wk =>
      cases fb with
      | mulLoHi32 w' u' wk' uk' =>
        dsimp only [canonPair64] at hm
        split at hm
        · next hcond =>
          obtain ⟨huk, hwk⟩ := Bool.and_eq_true_iff.mp hcond
          rcases hai with ⟨hva, hu, hw⟩; rcases hbi with ⟨hvb, hw', hu'⟩
          have hueq : u'.val = u.val :=
            hu'.eq_of_beq hu (by rw [eq_of_beq huk]; exact beq_self_eq_true _)
          have hweq : w'.val = w.val :=
            hw'.eq_of_beq hw (by rw [eq_of_beq hwk]; exact beq_self_eq_true _)
          split at hm <;> cases hm
          · exact ⟨by rw [hva, hvb, hueq, hweq], hu, hw⟩
          · exact ⟨by rw [hva, hvb, hueq, hweq, BitVec.add_comm], hw, hu⟩
        · cases hm
      | _ => cases hm
    | midPart m0 m1 m2 u w uk wk =>
      cases fb with
      | midPart n0 n1 n2 u' w' uk' wk' =>
          dsimp only at hm; split at hm <;> try cases hm
          next hcond =>
            simp only [Bool.and_eq_true] at hcond
            rcases hcond with ⟨⟨huk, hwk⟩, hd0⟩
            rcases hai with ⟨hva, hu, hw⟩; rcases hbi with ⟨hvb, hu', hw'⟩
            have hueq : u'.val = u.val :=
              hu'.eq_of_beq hu (by rw [eq_of_beq huk]; exact beq_self_eq_true _)
            have hweq : w'.val = w.val :=
              hw'.eq_of_beq hw (by rw [eq_of_beq hwk]; exact beq_self_eq_true _)
            cases hcb : combineCrossBits? (uk == wk) m1 m2 n1 n2 with
            | none => rw [hcb] at hm; cases hm
            | some rr =>
              rcases rr with ⟨r1, r2⟩; rw [hcb] at hm; cases hm
              refine ⟨?_, hu, hw⟩
              rw [hva, hvb, hueq, hweq]; dsimp only [midPartVal]
              have hcross :=
                combineCrossBits_sum_eq hcb (crossLoVal u.val w.val) (crossLoVal w.val u.val)
                (fun hsame => by rw [hu.eq_of_beq hw hsame])
              have hs0 := disjoint_ite_add hd0 (p00HiVal u.val w.val)
              calc ((if m0 then p00HiVal u.val w.val else 0#64) +
                    (if m1 then crossLoVal u.val w.val else 0#64) +
                    (if m2 then crossLoVal w.val u.val else 0#64)) +
                   ((if n0 then p00HiVal u.val w.val else 0#64) +
                    (if n1 then crossLoVal u.val w.val else 0#64) +
                    (if n2 then crossLoVal w.val u.val else 0#64))
                  = ((if m0 then p00HiVal u.val w.val else 0#64) +
                     (if n0 then p00HiVal u.val w.val else 0#64)) +
                    (((if m1 then crossLoVal u.val w.val else 0#64) +
                      (if m2 then crossLoVal w.val u.val else 0#64)) +
                     ((if n1 then crossLoVal u.val w.val else 0#64) +
                      (if n2 then crossLoVal w.val u.val else 0#64))) := by ac_rfl
                _ = _ := by rw [hs0, hcross]; ac_rfl
      | _ => cases hm
    | _ => cases hm

private theorem addCarryBaseIdiom_good {G : Ctx (FVal Val) Val} {ρ : FEnv} {b : Nat}
    (hG : FGood ρ b G) {n : Nat} {a₁ b₁ : Arg (FVal Val) (.bits n)}
    {a₂ b₂ : Arg Val (.bits n)} (ha : ArgRel G (.bits n) a₁ a₂) (hb : ArgRel G (.bits n) b₁ b₂) :
    BitsIdiomGood ρ b (addCarryBaseIdiom n a₁ b₁) (a₂.val + b₂.val) := by
  dsimp only [addCarryBaseIdiom]
  have hbi : BitsIdiomGood ρ b b₁.fidiom b₂.val := hb.fidiom_good hG
  have hai : BitsIdiomGood ρ b a₁.fidiom a₂.val := ha.fidiom_good hG
  generalize b₁.fidiom = fb at hbi ⊢
  cases fb with
  | ofBoolVal hpos cin cink =>
    rcases hbi with ⟨_, hvb, hcin⟩
    exact ⟨hpos, by rw [ha.fout_val hG, hvb], ha.argKeyGood hG, hcin⟩
  | _ =>
    generalize a₁.fidiom = fa at hai ⊢
    cases fa with
    | ofBoolVal hpos cin cink =>
      rcases hai with ⟨_, hva, hcin⟩
      exact ⟨hpos, by rw [hva, hb.fout_val hG, BitVec.add_comm], hb.argKeyGood hG, hcin⟩
    | _ => exact ⟨by rw [ha.fout_val hG, hb.fout_val hG], ha.argKeyGood hG, hb.argKeyGood hG⟩

private theorem andBitsIdiom_good {G : Ctx (FVal Val) Val} {ρ : FEnv} {b : Nat} (hG : FGood ρ b G)
    {n : Nat} {a₁ b₁ : Arg (FVal Val) (.bits n)} {a₂ b₂ : Arg Val (.bits n)}
    (ha : ArgRel G (.bits n) a₁ a₂) (hb : ArgRel G (.bits n) b₁ b₂) :
    BitsIdiomGood ρ b (andBitsIdiom n a₁ b₁) (a₂.val &&& b₂.val) := by
  by_cases hn : n = 64
  · subst hn; exact and64Idiom_good hG ha hb
  · have h0 : andBitsIdiom n a₁ b₁ = .none := by
      delta andBitsIdiom andBitsIdiom.match_1
      exact dite_eq_right_of_eq_false (eq_false hn)
    rw [h0]; exact True.intro

private theorem lshrBitsIdiom_good {G : Ctx (FVal Val) Val} {ρ : FEnv} {b : Nat} (hG : FGood ρ b G)
    {n : Nat} {a₁ b₁ : Arg (FVal Val) (.bits n)} {a₂ b₂ : Arg Val (.bits n)}
    (ha : ArgRel G (.bits n) a₁ a₂) (hb : ArgRel G (.bits n) b₁ b₂) :
    BitsIdiomGood ρ b (lshrBitsIdiom n a₁ b₁) (a₂.val >>> (b₂.val.toNat % n)) := by
  by_cases hn : n = 64
  · subst hn; exact lshr64Idiom_good hG ha hb
  · have h0 : lshrBitsIdiom n a₁ b₁ = .none := by
      delta lshrBitsIdiom andBitsIdiom.match_1
      exact dite_eq_right_of_eq_false (eq_false hn)
    rw [h0]; exact True.intro

private theorem shlBitsIdiom_good {G : Ctx (FVal Val) Val} {ρ : FEnv} {b : Nat} (hG : FGood ρ b G)
    {n : Nat} {a₁ b₁ : Arg (FVal Val) (.bits n)} {a₂ b₂ : Arg Val (.bits n)}
    (ha : ArgRel G (.bits n) a₁ a₂) (hb : ArgRel G (.bits n) b₁ b₂) :
    BitsIdiomGood ρ b (shlBitsIdiom n a₁ b₁) (a₂.val <<< (b₂.val.toNat % n)) := by
  by_cases hn : n = 64
  · subst hn; exact shl64Idiom_good hG ha hb
  · have h0 : shlBitsIdiom n a₁ b₁ = .none := by
      delta shlBitsIdiom andBitsIdiom.match_1
      exact dite_eq_right_of_eq_false (eq_false hn)
    rw [h0]; exact True.intro

private theorem mulBitsIdiom_good {G : Ctx (FVal Val) Val} {ρ : FEnv} {b : Nat} (hG : FGood ρ b G)
    {n : Nat} {a₁ b₁ : Arg (FVal Val) (.bits n)} {a₂ b₂ : Arg Val (.bits n)}
    (ha : ArgRel G (.bits n) a₁ a₂) (hb : ArgRel G (.bits n) b₁ b₂) :
    BitsIdiomGood ρ b (mulBitsIdiom n a₁ b₁) (a₂.val * b₂.val) := by
  by_cases hn : n = 64
  · subst hn; exact mul64Idiom_good hG ha hb
  · have h0 : mulBitsIdiom n a₁ b₁ = .none := by
      delta mulBitsIdiom andBitsIdiom.match_1
      exact dite_eq_right_of_eq_false (eq_false hn)
    rw [h0]; exact True.intro

private theorem addBitsIdiom_good {G : Ctx (FVal Val) Val} {ρ : FEnv} {b : Nat} (hG : FGood ρ b G)
    {n : Nat} {a₁ b₁ : Arg (FVal Val) (.bits n)} {a₂ b₂ : Arg Val (.bits n)}
    (ha : ArgRel G (.bits n) a₁ a₂) (hb : ArgRel G (.bits n) b₁ b₂) :
    BitsIdiomGood ρ b (addBitsIdiom n a₁ b₁) (a₂.val + b₂.val) := by
  by_cases hn : n = 64
  · subst hn; delta addBitsIdiom andBitsIdiom.match_1; dsimp only
    cases hm : add64MulIdiom? a₁ b₁ with
    | some idm => exact add64MulIdiom_good hG ha hb hm
    | none => exact addCarryBaseIdiom_good hG ha hb
  · have h0 : addBitsIdiom n a₁ b₁ = addCarryBaseIdiom n a₁ b₁ := by
      delta addBitsIdiom andBitsIdiom.match_1
      exact dite_eq_right_of_eq_false (eq_false hn)
    rw [h0]; exact addCarryBaseIdiom_good hG ha hb

private theorem subBitsIdiom_good {G : Ctx (FVal Val) Val} {ρ : FEnv} {b : Nat} (hG : FGood ρ b G)
    {n : Nat} {a₁ b₁ : Arg (FVal Val) (.bits n)} {a₂ b₂ : Arg Val (.bits n)}
    (ha : ArgRel G (.bits n) a₁ a₂) (hb : ArgRel G (.bits n) b₁ b₂) :
    BitsIdiomGood ρ b (subBitsIdiom n a₁ b₁) (a₂.val - b₂.val) := by
  dsimp only [subBitsIdiom]
  have hbi : BitsIdiomGood ρ b b₁.fidiom b₂.val := hb.fidiom_good hG
  generalize b₁.fidiom = fb at hbi ⊢
  cases fb with
  | ofBoolVal hpos bin bink =>
    rcases hbi with ⟨_, hvb, hbin⟩
    exact ⟨hpos, by rw [ha.fout_val hG, hvb], ha.argKeyGood hG, hbin⟩
  | _ => exact ⟨by rw [ha.fout_val hG, hb.fout_val hG], ha.argKeyGood hG, hb.argKeyGood hG⟩

private theorem asSubPair_good {ρ : FEnv} {b n : Nat} {idm : BitsIdiom Val n} {v : BitVec n}
    (h : BitsIdiomGood ρ b idm v)
    {x y : Arg Val (.bits n)} {xk yk : FKey (.bits n)}
    (has : asSubPair? idm = some (x, y, xk, yk)) :
    v = x.val - y.val ∧ ArgKeyGood ρ b x xk ∧ ArgKeyGood ρ b y yk := by
  dsimp only [asSubPair?] at has
  cases idm <;> try cases has
  · exact h
  · exact ⟨h.1, h.2.2.1, h.2.2.2.1⟩

private theorem cmpBitsBoolIdiom_good {G : Ctx (FVal Val) Val} {ρ : FEnv} {b : Nat}
    (hG : FGood ρ b G) (o : CmpOp) (n : Nat)
    {a₁ b₁ : Arg (FVal Val) (.bits n)} {a₂ b₂ : Arg Val (.bits n)}
    (ha : ArgRel G (.bits n) a₁ a₂) (hb : ArgRel G (.bits n) b₁ b₂) :
    BoolIdiomGood ρ b (cmpBitsBoolIdiom o n a₁ b₁) (o.evalBits a₂.val b₂.val) := by
  have hult_dec : ∀ (u v : BitVec n), CmpOp.ult.evalBits u v = decide (u.toNat < v.toNat) := by
    intro u v; change u.ult v = _; rw [Bool.eq_iff_iff, BitVec.ult_iff_toNat_lt, decide_eq_true_eq]
  have hugt_dec : ∀ (u v : BitVec n), CmpOp.ugt.evalBits u v = decide (v.toNat < u.toNat) := by
    intro u v; exact hult_dec v u
  dsimp only [cmpBitsBoolIdiom]
  cases o with
  | ult =>
    dsimp only
    have hbor1 : BoolIdiomGood ρ b (.borrow1 n a₁.fout b₁.fout a₁.fkey b₁.fkey)
        (CmpOp.ult.evalBits a₂.val b₂.val) :=
      ⟨by rw [hult_dec, ha.fout_val hG, hb.fout_val hG], ha.argKeyGood hG, hb.argKeyGood hG⟩
    have hai : BitsIdiomGood ρ b a₁.fidiom a₂.val := ha.fidiom_good hG
    have hbi : BitsIdiomGood ρ b b₁.fidiom b₂.val := hb.fidiom_good hG
    generalize a₁.fidiom = fa at hai ⊢
    cases fa with
    | addcChain s1Key c1Key cout coutk =>
      dsimp only; split
      · next hbeq =>
        rcases hai with ⟨s1, cin, hn, hva, hs1, _, hc1, hc1lt, hcout⟩
        have hbval : b₂.val = s1 :=
          (hb.fkey_ev hG).symm.trans ((congrArg (FKey.fev ρ) (eq_of_beq hbeq)).trans hs1)
        have hev : CmpOp.ult.evalBits a₂.val b₂.val = decide (2 ^ n ≤ s1.toNat + cin.toNat) := by
          change a₂.val.ult b₂.val = _; rw [hva, hbval, ult_add_ofBool_eq hn]
        exact ⟨by rw [hev]; exact hc1, hc1lt, hcout⟩
      · exact hbor1
    | subPlain x y xk yk =>
      dsimp only [asSubPair?]
      generalize b₁.fidiom = fb at hbi ⊢
      cases fb with
      | ofBoolVal hpos bin bink =>
        rcases hai with ⟨hva, hx, hy⟩; rcases hbi with ⟨_, hvb, hbin⟩
        exact ⟨by change a₂.val.ult b₂.val = _; rw [hva, hvb, ult_sub_ofBool_eq hpos],
          hx, hy, hbin⟩
      | _ => exact hbor1
    | subbDiff x y xk yk _ _ =>
      dsimp only [asSubPair?]
      generalize b₁.fidiom = fb at hbi ⊢
      cases fb with
      | ofBoolVal hpos bin bink =>
        rcases hai with ⟨hva, _, hx, hy, _⟩; rcases hbi with ⟨_, hvb, hbin⟩
        exact ⟨by change a₂.val.ult b₂.val = _; rw [hva, hvb, ult_sub_ofBool_eq hpos],
          hx, hy, hbin⟩
      | _ => exact hbor1
    | _ => exact hbor1
  | ugt =>
    dsimp only
    have hbor1 : BoolIdiomGood ρ b (.borrow1 n b₁.fout a₁.fout b₁.fkey a₁.fkey)
        (CmpOp.ugt.evalBits a₂.val b₂.val) :=
      ⟨by rw [hugt_dec, ha.fout_val hG, hb.fout_val hG], hb.argKeyGood hG, ha.argKeyGood hG⟩
    have hai : BitsIdiomGood ρ b a₁.fidiom a₂.val := ha.fidiom_good hG
    have hbi : BitsIdiomGood ρ b b₁.fidiom b₂.val := hb.fidiom_good hG
    generalize b₁.fidiom = fb at hbi ⊢
    cases fb with
    | addcChain s1Key c1Key cout coutk =>
      dsimp only; split
      · next haeq =>
        rcases hbi with ⟨s1, cin, hn, hvb, hs1, _, hc1, hc1lt, hcout⟩
        have haval : a₂.val = s1 :=
          (ha.fkey_ev hG).symm.trans ((congrArg (FKey.fev ρ) (eq_of_beq haeq)).trans hs1)
        have hev : CmpOp.ugt.evalBits a₂.val b₂.val = decide (2 ^ n ≤ s1.toNat + cin.toNat) := by
          change b₂.val.ult a₂.val = _; rw [hvb, haval, ult_add_ofBool_eq hn]
        exact ⟨by rw [hev]; exact hc1, hc1lt, hcout⟩
      · exact hbor1
    | subPlain x y xk yk =>
      dsimp only [asSubPair?]
      generalize a₁.fidiom = fa at hai ⊢
      cases fa with
      | ofBoolVal hpos bin bink =>
        rcases hbi with ⟨hvb, hx, hy⟩; rcases hai with ⟨_, hva, hbin⟩
        exact ⟨by change b₂.val.ult a₂.val = _; rw [hvb, hva, ult_sub_ofBool_eq hpos],
          hx, hy, hbin⟩
      | _ => exact hbor1
    | subbDiff x y xk yk _ _ =>
      dsimp only [asSubPair?]
      generalize a₁.fidiom = fa at hai ⊢
      cases fa with
      | ofBoolVal hpos bin bink =>
        rcases hbi with ⟨hvb, _, hx, hy, _⟩; rcases hai with ⟨_, hva, hbin⟩
        exact ⟨by change b₂.val.ult a₂.val = _; rw [hvb, hva, ult_sub_ofBool_eq hpos],
          hx, hy, hbin⟩
      | _ => exact hbor1
    | _ => dsimp only [asSubPair?]; cases a₁.fidiom <;> exact hbor1
  | _ => exact True.intro

private theorem extTarget_good {G : Ctx (FVal Val) Val} {ρ : FEnv} {b : Nat} (hG : FGood ρ b G)
    (k : ExtKind) {m n : Nat} {a₁ : Arg (FVal Val) (.bits m)} {a₂ : Arg Val (.bits m)}
    (ha : ArgRel G (.bits m) a₁ a₂) {tg : BitsExt Val n} (htg : extTarget (n := n) k a₁ = some tg) :
    tg.kind = k ∧ tg.srcKey.fev ρ = tg.src.val ∧ tg.srcKey.FLt b ∧
    k.eval n tg.src.val = k.eval n a₂.val := by
  dsimp only [extTarget] at htg
  split at htg
  · next hm =>
    cases hf : a₁.fext with
    | none =>
      rw [hf] at htg; dsimp only at htg; split at htg <;> cases htg
      exact ⟨rfl, (ha.fkey_ev hG).trans (ha.fout_val hG).symm, ha.fkey_FLt hG,
        congrArg (k.eval n) (ha.fout_val hG)⟩
    | some e =>
      have hgood := ha.fext_good hG; rw [hf] at hgood
      have hgood' : BitsExtGood ρ b e a₂.val := hgood
      have hev := BitsExtGood.eval_eq hgood'
      rw [hf] at htg; dsimp only at htg; split at htg
      · next heq =>
        cases htg; have hk : e.kind = k := eq_of_beq heq
        obtain ⟨_, hsk, hflt⟩ := hgood'
        refine ⟨rfl, hsk, hflt, ?_⟩
        rw [hev, hk, k.eval_eval_le e.hpos (Nat.le_of_lt e.hlt) (Nat.le_of_lt hm)]
      · split at htg <;> cases htg
        exact ⟨rfl, (ha.fkey_ev hG).trans (ha.fout_val hG).symm, ha.fkey_FLt hG,
          congrArg (k.eval n) (ha.fout_val hG)⟩
  · cases htg

private theorem foldRewrite_ext_wp {G : Ctx (FVal Val) Val} {ρ : FEnv} {b : Nat} (hG : FGood ρ b G)
    (k : ExtKind) {m n : Nat} {a₁ : Arg (FVal Val) (.bits m)} {a₂ : Arg Val (.bits m)}
    (ha : ArgRel G (.bits m) a₁ a₂) {P : Tup Val [.bits n] → Prop}
    (hw : P (k.eval n a₂.val, ())) :
    let op₁ : Op (FVal Val) [.bits n] := ⟨k.toOpCode m n, (a₁, ())⟩
    op₁.foldRewrite.wp fun xs =>
      P xs ∧ FGood (fupdTup ρ b xs) (b + 1) (Tup.zip (op₁.foldWrap b xs) xs ++ G) := by
  cases k
  · cases htg : extTarget (n := n) .sext a₁ with
    | none =>
      dsimp only [ExtKind.toOpCode, Op.foldRewrite, Op.foldWrap]; rw [htg]
      exact Op.wp_mono (fun xs hxs => ⟨hxs, hG.freshFVals xs⟩) (by
        dsimp only [Op.wp, op1, vals]; simp only [OpCode.wp_sext, ha.fout_val hG]
        simpa [ExtKind.eval_sext] using hw)
    | some tg =>
      obtain ⟨hk, hsk, hflt, hev⟩ := extTarget_good hG .sext ha htg
      dsimp only [ExtKind.toOpCode, Op.foldRewrite, Op.foldWrap]; rw [htg]
      rcases tg with ⟨tk, tm, thpos, thlt, tsrc, tsk⟩; dsimp only at hk; subst hk
      dsimp only [Op.wp, op1, vals]; simp only [OpCode.wp_sext]
      simp only [ExtKind.eval_sext] at hev hw
      exact ⟨hev ▸ hw, by
        simpa [IdiomDef.none, ExtKind.eval_sext, Tup.zip, List.cons_append, List.nil_append] using
          hG.cons_ext .sext thpos thlt (idm := .none) hsk hflt trivial⟩
  · cases htg : extTarget (n := n) .zext a₁ with
    | none =>
      dsimp only [ExtKind.toOpCode, Op.foldRewrite, Op.foldWrap]; rw [htg]
      exact Op.wp_mono (fun xs hxs => ⟨hxs, hG.freshFVals xs⟩) (by
        dsimp only [Op.wp, op1, vals]; simp only [OpCode.wp_zext, ha.fout_val hG]
        simpa [ExtKind.eval_zext] using hw)
    | some tg =>
      obtain ⟨hk, hsk, hflt, hev⟩ := extTarget_good hG .zext ha htg
      have hzid : BitsIdiomGood ρ b (zextIdiom m n a₁) (ExtKind.eval .zext n tg.src.val) := by
        rw [hev]; simpa [ExtKind.eval_zext] using zextIdiom_good hG (n := n) ha
      dsimp only [ExtKind.toOpCode, Op.foldRewrite, Op.foldWrap]; rw [htg]
      rcases tg with ⟨tk, tm, thpos, thlt, tsrc, tsk⟩; dsimp only at hk; subst hk
      dsimp only [Op.wp, op1, vals]; simp only [OpCode.wp_zext]
      simp only [ExtKind.eval_zext] at hev hw
      exact ⟨hev ▸ hw, by
        simpa [IdiomDef.none, ExtKind.eval_zext, Tup.zip, List.cons_append, List.nil_append] using
          hG.cons_ext .zext thpos thlt hsk hflt hzid⟩

private theorem foldRewrite_inv_wp {G : Ctx (FVal Val) Val} {ρ : FEnv} {b : Nat} (hG : FGood ρ b G)
    {t : Ty} (k : InvKind) (hok : invOpOk k t) {a₁ : Arg (FVal Val) t} {a₂ : Arg Val t}
    (ha : ArgRel G t a₁ a₂) {P : Tup Val [t] → Prop} (hw : P (invOpVal k t a₂.val, ())) :
    P (invOpVal k t a₁.fout.val, ()) ∧
    FGood (fupdTup ρ b (ts := [t]) (invOpVal k t a₁.fout.val, ())) (b + 1)
      (⟨t, ⟨.var (invOpVal k t a₁.fout.val), .var b, .none, some ⟨k, a₁.fout, a₁.fkey⟩, .none⟩,
        invOpVal k t a₁.fout.val⟩ :: G) :=
  ⟨by rw [ha.fout_val hG]; exact hw,
    hG.cons_inv k hok rfl ((ha.fkey_ev hG).trans (ha.fout_val hG).symm) (ha.fkey_FLt hG)⟩

theorem OpRel.foldRewrite_wp {G : Ctx (FVal Val) Val} {ρ : (t : Ty) → Nat → Val t} {b : Nat}
    (hG : FGood ρ b G) {sig ts : List Ty} {code : OpCode sig ts}
    {args₁ : Tup (Arg (FVal Val)) sig} {args₂ : Tup (Arg Val) sig}
    (hargs : TRel (ArgRel G) args₁ args₂) {P : Tup Val ts → Prop} (hw : code.wp (vals args₂) P) :
    let op₁ : Op (FVal Val) ts := ⟨code, args₁⟩
    op₁.foldRewrite.wp fun xs =>
      P xs ∧ FGood (fupdTup ρ b xs) (b + ts.length) (Tup.zip (op₁.foldWrap b xs) xs ++ G) := by
  have hdef : ∀ (op' : Op Val ts), op'.wp P →
      op'.wp fun xs =>
        P xs ∧ FGood (fupdTup ρ b xs) (b + ts.length) (Tup.zip (freshFVals ts xs b) xs ++ G) :=
    fun _ hwp => Op.wp_mono (fun xs hxs => ⟨hxs, hG.freshFVals xs⟩) hwp
  have hidm1 : ∀ {t : Ty} {P' : Tup Val [t] → Prop}
      (op' : Op Val [t]) (v : Val t) (idm : IdiomDef Val t),
      op'.wp (fun xs => xs = (v, ())) → P' (v, ()) → IdiomDefGood ρ b idm v →
      op'.wp fun xs =>
        P' xs ∧ FGood (fupdTup ρ b xs) (b + 1)
          (Tup.zip (⟨.var xs.1, .var b, .none, none, idm⟩, ()) xs ++ G) := by
    intro t P' op' v idm hop hPv hidm
    exact Op.wp_mono (fun xs hxs => by subst hxs; exact ⟨hPv, hG.cons_idiom hidm⟩) hop
  cases code with
  | cmp o t _ h =>
    subst h; rcases args₁ with ⟨a₁, b₁, ⟨⟩⟩; rcases args₂ with ⟨a₂, b₂, ⟨⟩⟩
    rcases hargs with _ | ⟨ha, _ | ⟨hb, _⟩⟩
    cases t with
    | bits n =>
      dsimp only [Op.foldRewrite, Op.foldWrap]
      simp only [OpCode.wp_cmp, liftCmp, vals, cast_eq] at hw
      cases hneg : selectConstNeg? o n a₁ b₁ with
      | some p =>
        rcases p with ⟨cond, condk⟩
        obtain ⟨heval, hck⟩ := selectConstNeg_sound hG o n ha hb hneg
        dsimp only [Op.wp, op1, OpCode.wp_not, lift1, vals]
        exact ⟨heval ▸ hw, hG.cons_inv .not_ trivial rfl hck.1 hck.2⟩
      | none =>
        obtain ⟨hev, _, _, _⟩ := narrowCmp_sound hG o ha hb
        refine hidm1 (t := .bool) _ (o.evalBits a₂.val b₂.val)
          (cmpBitsBoolIdiom o n a₁ b₁) ?_ hw
          (cmpBitsBoolIdiom_good hG o n ha hb)
        cases himm : (narrowCmp o n a₁ b₁).rhs.imm? with
        | some c =>
          simp only [Op.wp, op2, OpCode.wp_cmp, liftCmp, vals, Arg.val_imm, cast_eq,
            normBitsCmpImm_eval]
          rw [← imm?_eq_some_val himm, hev]
        | none =>
          simp only [Op.wp, op2, OpCode.wp_cmp, liftCmp, vals, cast_eq, hev]
    | float _ =>
      dsimp only [Op.foldWrap]; refine hdef _ ?_
      dsimp only [Op.foldRewrite]
      simp only [Ty.hasFloat, Bool.not_true, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
      simpa only [Op.wp, op2, vals, ha.fout_val hG, hb.fout_val hG] using hw
    | bool | pair _ _ =>
      dsimp only [Op.foldWrap]; refine hdef _ ?_
      dsimp only [Op.foldRewrite]; split
      · simpa only [Op.wp, op2, OpCode.wp_cmp, vals, cast_eq, ha.fout_val hG, hb.fout_val hG,
          liftCmp_swap] using hw
      · simpa only [Op.wp, op2, vals, ha.fout_val hG, hb.fout_val hG] using hw
  | select t =>
    cases t with
    | bool =>
      rcases args₁ with ⟨c₁, a₁, b₁, ⟨⟩⟩; rcases args₂ with ⟨c₂, a₂, b₂, ⟨⟩⟩
      rcases hargs with _ | ⟨hc, _ | ⟨ha, _ | ⟨hb, _⟩⟩⟩; dsimp only [Op.foldRewrite, Op.foldWrap]
      split
      · next hft =>
        simp only [Bool.and_eq_true, beq_iff_eq] at hft
        simp only [Op.wp, op1, OpCode.wp_not, OpCode.wp_select, vals,
          ha.fout_imm?_val hG hft.1, hb.fout_imm?_val hG hft.2] at hw ⊢
        have hnot : (if c₂.val then false else true) = invOpVal .not_ .bool c₂.val := by
          cases c₂.val <;> rfl
        exact foldRewrite_inv_wp hG .not_ trivial hc (hnot ▸ hw)
      · split
        · next htr =>
          have hav := ha.fout_imm?_val hG (eq_of_beq htr); refine hdef _ ?_
          cases hcv : c₂.val <;> simp [Op.wp, op2, OpCode.wp_or, OpCode.wp_select, vals,
            hc.fout_val hG, hav, hb.fout_val hG, lift2, hcv] at hw ⊢ <;> exact hw
        · split
          · next hfl =>
            have hbv := hb.fout_imm?_val hG (eq_of_beq hfl); refine hdef _ ?_
            cases hcv : c₂.val <;> simp [Op.wp, op2, OpCode.wp_and, OpCode.wp_select, vals,
              hc.fout_val hG, ha.fout_val hG, hbv, lift2, hcv] at hw ⊢ <;> exact hw
          · refine hdef _ ?_
            simpa [Op.wp, op3, OpCode.wp_select, vals, hc.fout_val hG, ha.fout_val hG,
              hb.fout_val hG] using hw
    | bits n =>
      rcases args₁ with ⟨c₁, a₁, b₁, ⟨⟩⟩; rcases args₂ with ⟨c₂, a₂, b₂, ⟨⟩⟩
      rcases hargs with _ | ⟨hc, _ | ⟨ha, _ | ⟨hb, _⟩⟩⟩
      dsimp only [Op.foldRewrite, Op.foldWrap]
      refine hidm1 (t := .bits n) _ (if c₂.val then a₂.val else b₂.val)
        (selectBitsIdiom n c₁ a₁ b₁) ?_ (by simpa [OpCode.wp_select, vals] using hw)
        (selectBitsIdiom_good hG hc ha hb)
      split
      · next h10 =>
        have h10' : (0 < n ∧ a₁.fout.imm? = some 1#n) ∧ b₁.fout.imm? = some 0#n := by
          simpa [Bool.and_eq_true] using h10
        simp only [Op.wp, op1, OpCode.wp_ofBool, vals, hc.fout_val hG,
          ha.fout_imm?_val hG h10'.1.2, hb.fout_imm?_val hG h10'.2]
        cases c₂.val <;> rfl
      · simp [Op.wp, op3, OpCode.wp_select, vals, hc.fout_val hG, ha.fout_val hG, hb.fout_val hG]
    | _ => exact hdef _ (Op.rewrite_wp _ _ ((OpRel.mk _ hargs).fout_wp hG hw))
  | ofBool n =>
    rcases args₁ with ⟨c₁, ⟨⟩⟩; rcases args₂ with ⟨c₂, ⟨⟩⟩; rcases hargs with _ | ⟨hc, _⟩
    dsimp only [Op.foldRewrite, Op.rewrite, Op.foldWrap]
    by_cases hpos : 0 < n
    · simp only [hpos, ↓reduceDIte]
      exact hidm1 (t := .bits n) _ (BitVec.ofNat n c₂.val.toNat)
        (BitsIdiom.ofBoolVal hpos c₁.fout c₁.fkey)
        (by simp [Op.wp, OpCode.wp_ofBool, tupMapArg, vals, hc.fout_val hG])
        (by simpa [OpCode.wp_ofBool, vals] using hw)
        ⟨hpos, by rw [hc.fout_val hG], hc.argKeyGood hG⟩
    · simp only [hpos, ↓reduceDIte]
      exact hdef _ (Op.rewrite_wp _ _ ((OpRel.mk _ (.cons hc .nil)).fout_wp hG hw))
  | and t =>
    rcases args₁ with ⟨a₁, b₁, ⟨⟩⟩; rcases args₂ with ⟨a₂, b₂, ⟨⟩⟩
    rcases hargs with _ | ⟨ha, _ | ⟨hb, _⟩⟩
    cases t with
    | bits n =>
      dsimp only [Op.foldWrap]
      exact hidm1 (t := .bits n) _ (a₂.val &&& b₂.val) (andBitsIdiom n a₁ b₁)
        (by
          dsimp only [Op.foldRewrite, Op.rewrite, Op.wp, tupMapArg, vals]
          simp only [OpCode.wp_and, lift2, ha.fout_val hG, hb.fout_val hG])
        (by simpa [OpCode.wp_and, lift2, vals] using hw)
        (andBitsIdiom_good hG ha hb)
    | _ => exact hdef _ (Op.rewrite_wp _ _ ((OpRel.mk _ (.cons ha (.cons hb .nil))).fout_wp hG hw))
  | lshr t =>
    rcases args₁ with ⟨a₁, b₁, ⟨⟩⟩; rcases args₂ with ⟨a₂, b₂, ⟨⟩⟩
    rcases hargs with _ | ⟨ha, _ | ⟨hb, _⟩⟩
    cases t with
    | bits n =>
      dsimp only [Op.foldWrap]
      exact hidm1 (t := .bits n) _ (a₂.val >>> (b₂.val.toNat % n)) (lshrBitsIdiom n a₁ b₁)
        (by
          dsimp only [Op.foldRewrite, Op.rewrite, Op.wp, tupMapArg, vals]
          simp only [OpCode.wp_lshr, lift2, ha.fout_val hG, hb.fout_val hG])
        (by simpa [OpCode.wp_lshr, lift2, vals] using hw)
        (lshrBitsIdiom_good hG ha hb)
    | _ => exact hdef _ (Op.rewrite_wp _ _ ((OpRel.mk _ (.cons ha (.cons hb .nil))).fout_wp hG hw))
  | shl t =>
    rcases args₁ with ⟨a₁, b₁, ⟨⟩⟩; rcases args₂ with ⟨a₂, b₂, ⟨⟩⟩
    rcases hargs with _ | ⟨ha, _ | ⟨hb, _⟩⟩
    cases t with
    | bits n =>
      dsimp only [Op.foldWrap]
      exact hidm1 (t := .bits n) _ (a₂.val <<< (b₂.val.toNat % n)) (shlBitsIdiom n a₁ b₁)
        (by
          dsimp only [Op.foldRewrite, Op.rewrite, Op.wp, tupMapArg, vals]
          simp only [OpCode.wp_shl, lift2, ha.fout_val hG, hb.fout_val hG])
        (by simpa [OpCode.wp_shl, lift2, vals] using hw)
        (shlBitsIdiom_good hG ha hb)
    | _ => exact hdef _ (Op.rewrite_wp _ _ ((OpRel.mk _ (.cons ha (.cons hb .nil))).fout_wp hG hw))
  | mul t =>
    rcases args₁ with ⟨a₁, b₁, ⟨⟩⟩; rcases args₂ with ⟨a₂, b₂, ⟨⟩⟩
    rcases hargs with _ | ⟨ha, _ | ⟨hb, _⟩⟩
    cases t with
    | bits n =>
      dsimp only [Op.foldWrap, Op.foldRewrite]
      refine hidm1 (t := .bits n) _ (a₂.val * b₂.val) (mulBitsIdiom n a₁ b₁) ?_
        (by simpa [OpCode.wp_mul, lift2, vals] using hw)
        (mulBitsIdiom_good hG ha hb)
      exact Op.rewrite_wp _ _ ((OpRel.mk (.mul (.bits n)) (.cons ha (.cons hb .nil))).fout_wp hG
        (by
          dsimp only [Op.wp, vals]
          simp only [OpCode.wp_mul, lift2]))
    | _ => exact hdef _ (Op.rewrite_wp _ _ ((OpRel.mk _ (.cons ha (.cons hb .nil))).fout_wp hG hw))
  | add t =>
    rcases args₁ with ⟨a₁, b₁, ⟨⟩⟩; rcases args₂ with ⟨a₂, b₂, ⟨⟩⟩
    rcases hargs with _ | ⟨ha, _ | ⟨hb, _⟩⟩
    cases t with
    | bits n =>
      dsimp only [Op.foldWrap]
      exact hidm1 (t := .bits n) _ (a₂.val + b₂.val) (addBitsIdiom n a₁ b₁)
        (by
          dsimp only [Op.foldRewrite, Op.rewrite, Op.wp, tupMapArg, vals]
          simp only [OpCode.wp_add, lift2, ha.fout_val hG, hb.fout_val hG])
        (by simpa [OpCode.wp_add, lift2, vals] using hw)
        (addBitsIdiom_good hG ha hb)
    | _ => exact hdef _ (Op.rewrite_wp _ _ ((OpRel.mk _ (.cons ha (.cons hb .nil))).fout_wp hG hw))
  | sub t =>
    rcases args₁ with ⟨a₁, b₁, ⟨⟩⟩; rcases args₂ with ⟨a₂, b₂, ⟨⟩⟩
    rcases hargs with _ | ⟨ha, _ | ⟨hb, _⟩⟩
    cases t with
    | bits n =>
      dsimp only [Op.foldWrap]
      exact hidm1 (t := .bits n) _ (a₂.val - b₂.val) (subBitsIdiom n a₁ b₁)
        (by
          dsimp only [Op.foldRewrite, Op.rewrite, Op.wp, tupMapArg, vals]
          simp only [OpCode.wp_sub, lift2, ha.fout_val hG, hb.fout_val hG])
        (by simpa [OpCode.wp_sub, lift2, vals] using hw)
        (subBitsIdiom_good hG ha hb)
    | _ => exact hdef _ (Op.rewrite_wp _ _ ((OpRel.mk _ (.cons ha (.cons hb .nil))).fout_wp hG hw))
  | sext m n =>
    rcases args₁ with ⟨a₁, ⟨⟩⟩; rcases args₂ with ⟨a₂, ⟨⟩⟩; rcases hargs with _ | ⟨ha, _⟩
    exact foldRewrite_ext_wp hG .sext ha
      (by simpa [OpCode.wp_sext, ExtKind.eval_sext, vals] using hw)
  | zext m n =>
    rcases args₁ with ⟨a₁, ⟨⟩⟩; rcases args₂ with ⟨a₂, ⟨⟩⟩; rcases hargs with _ | ⟨ha, _⟩
    exact foldRewrite_ext_wp hG .zext ha
      (by simpa [OpCode.wp_zext, ExtKind.eval_zext, vals] using hw)
  | trunc m n =>
    rcases args₁ with ⟨a₁, ⟨⟩⟩; rcases args₂ with ⟨a₂, ⟨⟩⟩; rcases hargs with _ | ⟨ha, _⟩
    dsimp only [Op.foldRewrite, Op.foldWrap]
    cases htg : truncTarget? m n a₁ with
    | none =>
      dsimp only [OpCode.wp_trunc, vals] at hw
      exact hidm1 (t := .bits n) _ (a₂.val.setWidth n) (truncIdiom m n a₁)
        (by simp [Op.wp, op1, OpCode.wp_trunc, vals, ha.fout_val hG])
        hw (truncIdiom_good hG ha)
    | some _ =>
      dsimp only [truncTarget?] at htg; split at htg
      · next hnm =>
        cases hf : a₁.fext with
        | none => simp [hf] at htg
        | some e =>
          have hgood := ha.fext_good hG; rw [hf] at hgood
          have hgood' : BitsExtGood ρ b e a₂.val := hgood
          have hev := BitsExtGood.eval_eq hgood'
          obtain ⟨_, hsk, hflt⟩ := hgood'; rw [hf] at htg; dsimp only at htg
          split at htg
          · next hle =>
            cases htg; dsimp only [Op.wp, op1, OpCode.wp_trunc, vals] at hw ⊢
            have hsw : e.src.val.setWidth n = a₂.val.setWidth n := by
              rw [hev]; exact (e.kind.setWidth_eval_narrow hle (Nat.le_of_lt e.hlt) e.src.val).symm
            exact ⟨hsw ▸ hw, hG.freshFVals _⟩
          · next hnle =>
            cases htg; have hlt : e.m < n := Nat.lt_of_not_ge hnle
            have hsw : e.kind.eval n e.src.val = a₂.val.setWidth n := by
              rw [hev]
              exact (e.kind.setWidth_eval_mid (Nat.le_of_lt hlt) (Nat.le_of_lt hnm) e.src.val).symm
            rcases e with ⟨ek, em, hpos, hlt0, esrc, eskey⟩
            cases ek <;> dsimp only [ExtKind.toOpCode, Op.wp, op1, vals] <;>
              simp only [OpCode.wp_trunc, OpCode.wp_sext, OpCode.wp_zext] at hw ⊢
            · simp only [ExtKind.eval_sext] at hsw
              exact ⟨hsw ▸ hw, by
                simpa [IdiomDef.none, ExtKind.eval_sext, Tup.zip, List.cons_append,
                  List.nil_append] using
                  hG.cons_ext .sext hpos hlt (idm := .none) hsk hflt trivial⟩
            · simp only [ExtKind.eval_zext] at hsw
              exact ⟨hsw ▸ hw, by
                simpa [IdiomDef.none, ExtKind.eval_zext, Tup.zip, List.cons_append,
                  List.nil_append] using
                  hG.cons_ext .zext hpos hlt (idm := .none) hsk hflt trivial⟩
      · cases htg
  | not _ =>
    rcases args₁ with ⟨a₁, ⟨⟩⟩; rcases args₂ with ⟨a₂, ⟨⟩⟩; rcases hargs with _ | ⟨ha, _⟩
    dsimp only [Op.foldRewrite, Op.rewrite, Op.foldWrap, Op.wp, tupMapArg, vals]
    exact foldRewrite_inv_wp hG .not_ trivial ha
      (by dsimp only [invOpVal, vals] at hw ⊢; simpa [OpCode.wp_not] using hw)
  | bswap t =>
    rcases args₁ with ⟨a₁, ⟨⟩⟩; rcases args₂ with ⟨a₂, ⟨⟩⟩; rcases hargs with _ | ⟨ha, _⟩
    dsimp only [Op.foldRewrite, Op.rewrite, Op.foldWrap, Op.wp, tupMapArg, vals]
    simp only [OpCode.wp_bswap] at hw ⊢
    by_cases hok : t.bswapOk = true
    · simp only [hok]
      exact foldRewrite_inv_wp hG .bswap hok ha (by dsimp only [invOpVal, vals] at hw ⊢; exact hw)
    · simp only [hok]
      exact ⟨by simpa [vals, ha.fout_val hG] using hw, hG.freshFVals _⟩
  | rbit _ =>
    rcases args₁ with ⟨a₁, ⟨⟩⟩; rcases args₂ with ⟨a₂, ⟨⟩⟩; rcases hargs with _ | ⟨ha, _⟩
    dsimp only [Op.foldRewrite, Op.rewrite, Op.foldWrap, Op.wp, tupMapArg, vals]
    exact foldRewrite_inv_wp hG .rbit trivial ha
      (by dsimp only [invOpVal, vals] at hw ⊢; simpa [OpCode.wp_rbit] using hw)
  | _ => all_goals exact hdef _ (Op.rewrite_wp _ _ ((OpRel.mk _ hargs).fout_wp hG hw))

/-! ## Soundness of 2-result idiom promotions (`Op.idiomEmit?` and `Op.foldEmitCore`) -/

theorem FGood.cons_two_first {ρ : FEnv} {b : Nat} {G : Ctx (FVal Val) Val}
    (hG : FGood ρ b G) (t₀ t₁ : Ty) (v₀ : Val t₀) (v₁ : Val t₁) {v : Val t₀}
    (hv : v₀ = v) {idm : IdiomDef Val t₀}
    (hidm : IdiomDefGood (fupdTup ρ b (ts := [t₀, t₁]) (v₀, v₁, ())) (b + 2) idm v) :
    FGood (fupdTup ρ b (ts := [t₀, t₁]) (v₀, v₁, ())) (b + [t₀, t₁].length)
      (Tup.zip (as := [t₀]) (⟨.var v₀, .var b, .none, none, idm⟩, ()) (v, ()) ++ G) := by
  dsimp only [Tup.zip, List.cons_append, List.nil_append, List.length]
  refine (hG.upd_all (ts := [t₀, t₁]) (v₀, v₁, ())).cons
    ⟨hv, ?_, Nat.lt_succ_of_lt (Nat.lt_succ_self b), ExtDefGood.none, trivial, hidm⟩
  dsimp only [FKey.fev]
  change (fupdTup (fupd ρ b v₀) (b + 1) (ts := [t₁]) (v₁, ())) t₀ b = v
  rw [fupdTup_lt (fupd ρ b v₀) (ts := [t₁]) (v₁, ()) (Nat.lt_succ_self b), fupd_eq, hv]

theorem FGood.cons_two_second {ρ : FEnv} {b : Nat} {G : Ctx (FVal Val) Val}
    (hG : FGood ρ b G) (t₀ t₁ : Ty) (v₀ : Val t₀) (v₁ : Val t₁) {v : Val t₁}
    (hv : v₁ = v) {idm : IdiomDef Val t₁}
    (hidm : IdiomDefGood (fupdTup ρ b (ts := [t₀, t₁]) (v₀, v₁, ())) (b + 2) idm v) :
    FGood (fupdTup ρ b (ts := [t₀, t₁]) (v₀, v₁, ())) (b + [t₀, t₁].length)
      (Tup.zip (as := [t₁]) (⟨.var v₁, .var (b + 1), .none, none, idm⟩, ()) (v, ()) ++ G) := by
  dsimp only [Tup.zip, List.cons_append, List.nil_append, List.length]
  refine (hG.upd_all (ts := [t₀, t₁]) (v₀, v₁, ())).cons
    ⟨hv, ?_, Nat.lt_succ_self (b + 1), ExtDefGood.none, trivial, hidm⟩
  dsimp only [FKey.fev, fupdTup]
  rw [fupd_eq, hv]

private theorem argKeyGood_two_second {ρ : FEnv} {b : Nat} (t₀ t₁ : Ty)
    (v₀ : Val t₀) (v₁ : Val t₁) :
    ArgKeyGood (fupdTup ρ b (ts := [t₀, t₁]) (v₀, v₁, ())) (b + 2) (.var v₁) (.var (b + 1)) :=
  ⟨by dsimp only [FKey.fev, fupdTup, Arg.val]; rw [fupd_eq], Nat.lt_succ_self (b + 1)⟩

private theorem matchMul128LoOr_sound {G : Ctx (FVal Val) Val} {ρ : FEnv} {b : Nat}
    (hG : FGood ρ b G) {a₁ b₁ : Arg (FVal Val) i64} {a₂ b₂ : Arg Val i64}
    (ha : ArgRel G i64 a₁ a₂) (hb : ArgRel G i64 b₁ b₂)
    {u w : Arg Val i64} (hm : matchMul128LoOr? a₁ b₁ = some (u, w)) :
    u.val * w.val = a₂.val ||| b₂.val ∧
    u.val * w.val = a₂.val + b₂.val := by
  dsimp only [matchMul128LoOr?] at hm
  have hai : BitsIdiomGood ρ b a₁.fidiom a₂.val := ha.fidiom_good hG
  have hbi : BitsIdiomGood ρ b b₁.fidiom b₂.val := hb.fidiom_good hG
  generalize a₁.fidiom = fa at hai hm; generalize b₁.fidiom = fb at hbi hm
  cases fa with
  | p00Lo32 u0 w0 uk wk =>
    cases fb with
    | midShl32 u' w' uk' wk' =>
      dsimp only at hm; split at hm <;> cases hm
      next hcond =>
        obtain ⟨huk, hwk⟩ := Bool.and_eq_true_iff.mp hcond
        rcases hai with ⟨hva, hu, hw⟩; rcases hbi with ⟨hvb, hu', hw'⟩
        have hueq : u'.val = u.val :=
          hu'.eq_of_beq hu (by rw [eq_of_beq huk]; exact beq_self_eq_true _)
        have hweq : w'.val = w.val :=
          hw'.eq_of_beq hw (by rw [eq_of_beq hwk]; exact beq_self_eq_true _)
        rw [hva, hvb, hueq, hweq]
        exact ⟨(mul128_lo_or_eq u.val w.val).symm, (mul128_lo_add_eq u.val w.val).symm⟩
    | _ => cases hm
  | midShl32 u0 w0 uk wk =>
    cases fb with
    | p00Lo32 u' w' uk' wk' =>
      dsimp only at hm; split at hm <;> cases hm
      next hcond =>
        obtain ⟨huk, hwk⟩ := Bool.and_eq_true_iff.mp hcond
        rcases hai with ⟨hva, hu, hw⟩; rcases hbi with ⟨hvb, hu', hw'⟩
        have hueq : u'.val = u.val :=
          hu'.eq_of_beq hu (by rw [eq_of_beq huk]; exact beq_self_eq_true _)
        have hweq : w'.val = w.val :=
          hw'.eq_of_beq hw (by rw [eq_of_beq hwk]; exact beq_self_eq_true _)
        rw [hva, hvb, hueq, hweq, BitVec.or_comm, BitVec.add_comm]
        exact ⟨(mul128_lo_or_eq u.val w.val).symm, (mul128_lo_add_eq u.val w.val).symm⟩
    | _ => cases hm
  | _ => cases hm

private theorem matchMul128Add_sound {G : Ctx (FVal Val) Val} {ρ : FEnv} {b : Nat}
    (hG : FGood ρ b G) {a₁ b₁ : Arg (FVal Val) i64} {a₂ b₂ : Arg Val i64}
    (ha : ArgRel G i64 a₁ a₂) (hb : ArgRel G i64 b₁ b₂)
    {isHi : Bool} {u w : Arg Val i64} (hm : matchMul128Add? a₁ b₁ = some (isHi, u, w)) :
    if isHi then BitVec.ofNat 64 (u.val.toNat * w.val.toNat / 2 ^ 64) = a₂.val + b₂.val
    else u.val * w.val = a₂.val + b₂.val := by
  dsimp only [matchMul128Add?] at hm
  cases hlo : matchMul128LoOr? a₁ b₁ with
  | some uw =>
    rw [hlo] at hm; rcases uw with ⟨u', w'⟩; cases hm
    exact (matchMul128LoOr_sound hG ha hb hlo).2
  | none =>
    rw [hlo] at hm; dsimp only at hm
    have hai : BitsIdiomGood ρ b a₁.fidiom a₂.val := ha.fidiom_good hG
    have hbi : BitsIdiomGood ρ b b₁.fidiom b₂.val := hb.fidiom_good hG
    cases hpa : asHiPart? a₁.fidiom with
    | none =>
      generalize a₁.fidiom = fa at hai hpa hm; generalize b₁.fidiom = fb at hbi hm
      cases fa with
      | mulSame32 isH u0 w0 uk wk =>
        cases isH
        · cases fb with
          | crossShl32 u' w' uk' wk' =>
            dsimp only at hm; split at hm <;> cases hm
            next hcond =>
              obtain ⟨huk, hwk⟩ := Bool.and_eq_true_iff.mp hcond
              rcases hai with ⟨hva, hu, hw⟩; rcases hbi with ⟨hvb, hu', hw'⟩
              have hueq : u'.val = u.val :=
                hu'.eq_of_beq hu (by rw [eq_of_beq huk]; exact beq_self_eq_true _)
              have hweq : w'.val = w.val :=
                hw'.eq_of_beq hw (by rw [eq_of_beq hwk]; exact beq_self_eq_true _)
              simp only [Bool.false_eq_true, ↓reduceIte]
              rw [hva, hvb, hueq, hweq, mul128_lo_cross_eq]
          | _ => dsimp only [asHiPart?] at hm; cases hm
        · cases hpa
      | crossShl32 u0 w0 uk wk =>
        cases fb with
        | mulSame32 isH u' w' uk' wk' =>
          cases isH
          · dsimp only at hm; split at hm <;> cases hm
            next hcond =>
              obtain ⟨huk, hwk⟩ := Bool.and_eq_true_iff.mp hcond
              rcases hai with ⟨hva, hu, hw⟩; rcases hbi with ⟨hvb, hu', hw'⟩
              have hueq : u'.val = u.val :=
                hu'.eq_of_beq hu (by rw [eq_of_beq huk]; exact beq_self_eq_true _)
              have hweq : w'.val = w.val :=
                hw'.eq_of_beq hw (by rw [eq_of_beq hwk]; exact beq_self_eq_true _)
              simp only [Bool.false_eq_true, ↓reduceIte]
              rw [hva, hvb, hueq, hweq, BitVec.add_comm, mul128_lo_cross_eq]
          · dsimp only [asHiPart?] at hm; cases hm
        | _ => dsimp only [asHiPart?] at hm; cases hm
      | hiPart _ _ _ _ _ _ _ _ => cases hpa
      | _ => dsimp only [asHiPart?] at hm; cases hm
    | some pa =>
      rcases pa with ⟨h0, h1, h2, h3, u0, w0, uk, wk⟩
      cases hpb : asHiPart? b₁.fidiom with
      | none =>
        generalize hfa : a₁.fidiom = fa at hpa hm
        cases fa with
        | mulSame32 isH _ _ _ _ =>
          cases isH
          · cases hpa
          · dsimp only at hm; rw [← hfa] at hpa hm; rw [hpa, hpb] at hm; cases hm
        | hiPart _ _ _ _ _ _ _ _ =>
          dsimp only at hm; rw [← hfa] at hpa hm; rw [hpa, hpb] at hm; cases hm
        | _ => cases hpa
      | some pb =>
        rcases pb with ⟨k0, k1, k2, k3, u', w', uk', wk'⟩
        have hred :
            (if uk == uk' && wk == wk' && !(h0 && k0) && !(h3 && k3) then
              match combineCrossBits? (uk == wk) h1 h2 k1 k2 with
              | some (r1, r2) =>
                if (h0 || k0) && r1 && r2 && (h3 || k3) then some (true, u0, w0) else none
              | none => none
            else none) = some (isHi, u, w) := by
          generalize hfa : a₁.fidiom = fa at hpa hm
          cases fa with
          | mulSame32 isH _ _ _ _ =>
            cases isH
            · cases hpa
            · dsimp only at hm; rw [← hfa] at hpa hm; rw [hpa, hpb] at hm; exact hm
          | hiPart _ _ _ _ _ _ _ _ =>
            dsimp only at hm; rw [← hfa] at hpa hm; rw [hpa, hpb] at hm; exact hm
          | _ => cases hpa
        split at hred <;> try cases hred
        cases hcb : combineCrossBits? (uk == wk) h1 h2 k1 k2 with
        | none => rw [hcb] at hred; cases hred
        | some rr =>
          rcases rr with ⟨r1, r2⟩; rw [hcb] at hred; dsimp only at hred
          split at hred <;> cases hred
          next hall =>
            simp only [Bool.and_eq_true] at hall
            rcases hall with ⟨⟨⟨hr0, hr1⟩, hr2⟩, hr3⟩
            have hadm : add64MulIdiom? a₁ b₁ = some (.hiPart true true true true u w uk wk) := by
              dsimp only [add64MulIdiom?]; rw [hpa, hpb]; dsimp only
              split
              · rw [hcb, hr0, hr1, hr2, hr3]
              · next hno => exact False.elim (hno (by simp_all))
            obtain ⟨hsum, _, _⟩ := add64MulIdiom_good hG ha hb hadm
            simp only [↓reduceIte]; rw [hsum, mul128_hi_eq]

private theorem matchAddcIn_sound {G : Ctx (FVal Val) Val} {ρ : FEnv} {b : Nat}
    (hG : FGood ρ b G) (n : Nat) {a₁ b₁ : Arg (FVal Val) (.bits n)}
    {a₂ b₂ : Arg Val (.bits n)} (ha : ArgRel G (.bits n) a₁ a₂) (hb : ArgRel G (.bits n) b₁ b₂)
    {m : AddcInMatch Val n} :
    matchAddcIn? n a₁ b₁ = some m →
    match m with
    | .plain x y cin => x.val + y.val + BitVec.ofNat n cin.val.toNat = a₂.val + b₂.val
    | .chain x y cin s1Key c1Key =>
      0 < n ∧ x.val + y.val + BitVec.ofNat n cin.val.toNat = a₂.val + b₂.val ∧
      s1Key.fev ρ = x.val + y.val ∧ s1Key.FLt b ∧
      (c1Key.fev ρ || decide (2 ^ n ≤ (x.val + y.val).toNat + cin.val.toNat)) =
        decide (2 ^ n ≤ x.val.toNat + y.val.toNat + cin.val.toNat) ∧ c1Key.FLt b := by
  intro hm
  dsimp only [matchAddcIn?] at hm
  have hai : BitsIdiomGood ρ b a₁.fidiom a₂.val := ha.fidiom_good hG
  have hbi : BitsIdiomGood ρ b b₁.fidiom b₂.val := hb.fidiom_good hG
  have hak := ha.fkey_ev hG; have hahlt := ha.fkey_FLt hG; have haval := ha.fout_val hG
  have hbk := hb.fkey_ev hG; have hbhlt := hb.fkey_FLt hG; have hbval := hb.fout_val hG
  generalize a₁.fidiom = fa at hai hm; generalize b₁.fidiom = fb at hbi hm
  cases fa with
  | addcSum x y _ _ cout c1Key =>
    cases fb with
    | ofBoolVal hpos cin _ =>
      cases hm
      rcases hai with ⟨hva, hcout, _, _, hc1⟩; rcases hbi with ⟨_, hvb, _⟩
      refine ⟨hpos, by rw [hva, hvb], hak.trans hva, hahlt, ?_, hc1.2⟩
      rw [hc1.1, hcout, addc_chain_carry_eq]
    | addOfBool _ x' _ cin' _ =>
      cases hm; dsimp only; rcases hbi with ⟨_, hvb, _, _⟩; rw [haval, hvb]; ac_rfl
    | _ => cases hm
  | addPlain x y _ _ =>
    cases fb with
    | ofBoolVal _ cin _ =>
      cases hm; rcases hai with ⟨hva, _, _⟩; rcases hbi with ⟨_, hvb, _⟩; rw [hva, hvb]
    | addOfBool _ x' _ cin' _ =>
      cases hm; dsimp only; rcases hbi with ⟨_, hvb, _, _⟩; rw [haval, hvb]; ac_rfl
    | _ => cases hm
  | ofBoolVal hpos cin _ =>
    cases fb with
    | addcSum x y _ _ cout c1Key =>
      cases hm
      rcases hai with ⟨_, hva, _⟩; rcases hbi with ⟨hvb, hcout, _, _, hc1⟩
      refine ⟨hpos, by rw [hva, hvb, BitVec.add_comm (BitVec.ofNat n cin.val.toNat)],
        hbk.trans hvb, hbhlt, ?_, hc1.2⟩
      rw [hc1.1, hcout, addc_chain_carry_eq]
    | addPlain x y _ _ =>
      cases hm; rcases hai with ⟨_, hva, _⟩; rcases hbi with ⟨hvb, _, _⟩
      rw [hva, hvb, BitVec.add_comm (BitVec.ofNat n cin.val.toNat)]
    | addOfBool _ x' _ cin' _ =>
      cases hm; dsimp only; rcases hbi with ⟨_, hvb, _, _⟩; rw [haval, hvb]; ac_rfl
    | _ => cases hm
  | addOfBool _ x _ cin _ =>
    cases hm; dsimp only; rcases hai with ⟨_, hva, _, _⟩; rw [hva, hbval]; ac_rfl
  | _ =>
    cases fb with
    | addOfBool _ x' _ cin' _ =>
      cases hm; dsimp only; rcases hbi with ⟨_, hvb, _, _⟩; rw [haval, hvb]; ac_rfl
    | _ => cases hm

private theorem matchSubbIn_sound {G : Ctx (FVal Val) Val} {ρ : FEnv} {b : Nat}
    (hG : FGood ρ b G) (n : Nat) {a₁ b₁ : Arg (FVal Val) (.bits n)}
    {a₂ b₂ : Arg Val (.bits n)} (ha : ArgRel G (.bits n) a₁ a₂) (hb : ArgRel G (.bits n) b₁ b₂)
    {x y : Arg Val (.bits n)} {bin : Arg Val .bool}
    (hm : matchSubbIn? n a₁ b₁ = some (x, y, bin)) :
    x.val - y.val - BitVec.ofNat n bin.val.toNat = a₂.val - b₂.val := by
  dsimp only [matchSubbIn?] at hm
  have hai : BitsIdiomGood ρ b a₁.fidiom a₂.val := ha.fidiom_good hG
  have hbi : BitsIdiomGood ρ b b₁.fidiom b₂.val := hb.fidiom_good hG
  generalize a₁.fidiom = fa at hai hm
  cases fa with
  | subPlain x0 y0 _ _ =>
    dsimp only [asSubPair?] at hm
    generalize b₁.fidiom = fb at hbi hm
    cases fb with
    | ofBoolVal _ _ _ =>
      cases hm; rcases hai with ⟨hva, _, _⟩; rcases hbi with ⟨_, hvb, _⟩; rw [hva, hvb]
    | _ => cases hm
  | subbDiff x0 y0 _ _ _ _ =>
    dsimp only [asSubPair?] at hm
    generalize b₁.fidiom = fb at hbi hm
    cases fb with
    | ofBoolVal _ _ _ =>
      cases hm; rcases hai with ⟨hva, _, _, _, _⟩; rcases hbi with ⟨_, hvb, _⟩; rw [hva, hvb]
    | _ => cases hm
  | subOfBool _ x0 _ _ _ =>
    dsimp only [asSubPair?] at hm; cases hm
    rcases hai with ⟨_, hva, _, _⟩
    rw [hva, hb.fout_val hG, BitVec.sub_eq_add_neg, BitVec.sub_eq_add_neg,
      BitVec.sub_eq_add_neg, BitVec.sub_eq_add_neg]; ac_rfl
  | _ => cases hm

private theorem matchBoolOrSubbDir_sound {G : Ctx (FVal Val) Val} {ρ : FEnv} {b : Nat}
    (hG : FGood ρ b G) {a₁ b₁ : Arg (FVal Val) .bool} {a₂ b₂ : Arg Val .bool}
    (ha : ArgRel G .bool a₁ a₂) (hb : ArgRel G .bool b₁ b₂)
    {m : BoolOrSubbMatch Val} :
    matchBoolOrSubbDir? a₁ b₁ = some m →
    match m with
    | .mk _n x y bin =>
      decide (x.val.toNat < y.val.toNat + bin.val.toNat) = (a₂.val || b₂.val) := by
  intro hm
  dsimp only [matchBoolOrSubbDir?] at hm
  have hai : BoolIdiomGood ρ b a₁.fidiom a₂.val := ha.fidiom_good hG
  have hbi : BoolIdiomGood ρ b b₁.fidiom b₂.val := hb.fidiom_good hG
  generalize a₁.fidiom = fa at hai hm; generalize b₁.fidiom = fb at hbi hm
  cases fa with
  | borrow1 n x y xk yk =>
    cases fb with
    | borrow2 n' x' y' xk' yk' bin bink =>
      dsimp only at hm; split at hm <;> try cases hm
      next hnn =>
        subst hnn; dsimp only at hm; split at hm <;> cases hm
        next hcond =>
          simp only [Bool.and_eq_true] at hcond
          rcases hcond with ⟨⟨_, hxk⟩, hyk⟩
          rcases hai with ⟨hva, hx, hy⟩; rcases hbi with ⟨hvb, hx', hy', _⟩
          have hxeq : x'.val = x.val :=
            hx'.eq_of_beq hx (by rw [eq_of_beq hxk]; exact beq_self_eq_true _)
          have hyeq : y'.val = y.val :=
            hy'.eq_of_beq hy (by rw [eq_of_beq hyk]; exact beq_self_eq_true _)
          rw [hva, hvb, hxeq, hyeq, subb_chain_borrow_eq]
    | _ => cases hm
  | _ => cases hm

private theorem matchBoolOrSubb_sound {G : Ctx (FVal Val) Val} {ρ : FEnv} {b : Nat}
    (hG : FGood ρ b G) {a₁ b₁ : Arg (FVal Val) .bool} {a₂ b₂ : Arg Val .bool}
    (ha : ArgRel G .bool a₁ a₂) (hb : ArgRel G .bool b₁ b₂)
    {m : BoolOrSubbMatch Val} (hm : matchBoolOrSubb? a₁ b₁ = some m) :
    match m with
    | .mk _n x y bin =>
      decide (x.val.toNat < y.val.toNat + bin.val.toNat) = (a₂.val || b₂.val) := by
  dsimp only [matchBoolOrSubb?] at hm
  cases hd : matchBoolOrSubbDir? a₁ b₁ with
  | some m' => rw [hd] at hm; cases hm; exact matchBoolOrSubbDir_sound hG ha hb hd
  | none =>
    rw [hd] at hm
    have hrev := matchBoolOrSubbDir_sound hG hb ha hm
    cases m; rw [Bool.or_comm]; exact hrev

private theorem idiomEmit?_wp {G : Ctx (FVal Val) Val} {ρ : FEnv} {b : Nat}
    (hG : FGood ρ b G) {sig ts : List Ty} {code : OpCode sig ts}
    {args₁ : Tup (Arg (FVal Val)) sig} {args₂ : Tup (Arg Val) sig}
    (hargs : TRel (ArgRel G) args₁ args₂) (want2 : Bool)
    {step : FoldEmit Val ts}
    (hidm : ({ code := code, args := args₁ } : Op (FVal Val) ts).idiomEmit? b want2 = some step)
    {P : Tup Val ts → Prop} (hw : code.wp (vals args₂) P) :
    step.op.wp fun xs =>
      ∃ ys, P ys ∧ FGood (fupdTup ρ b xs) (b + step.ts'.length)
        (Tup.zip (step.wrap xs) ys ++ G) := by
  cases code with
  | or t =>
    cases t with
    | bits w =>
      rcases args₁ with ⟨a₁, b₁, ⟨⟩⟩; rcases args₂ with ⟨a₂, b₂, ⟨⟩⟩
      rcases hargs with _ | ⟨ha, _ | ⟨hb, _⟩⟩
      dsimp only [Op.idiomEmit?] at hidm
      by_cases hw64 : w = 64
      · subst hw64; delta matchMul128LoOrStep? andBitsIdiom.match_1 at hidm; dsimp only at hidm
        cases hm : matchMul128LoOr? a₁ b₁ with
        | none => rw [hm] at hidm; cases hidm
        | some uw =>
          rcases uw with ⟨u, w⟩; rw [hm] at hidm; cases hidm
          have hlo := (matchMul128LoOr_sound hG ha hb hm).1
          simp only [OpCode.wp_or, lift2, vals] at hw
          dsimp only [Op.wp, op2, vals]; simp only [OpCode.wp_umulw]
          exact ⟨(a₂.val ||| b₂.val, ()), hw,
            FGood.cons_two_first hG i64 i64 (u.val * w.val)
              (BitVec.ofNat 64 (u.val.toNat * w.val.toNat / 2 ^ 64)) hlo
              (idm := IdiomDef.none) trivial⟩
      · have h0 : matchMul128LoOrStep? b w a₁ b₁ = none := by
          delta matchMul128LoOrStep? andBitsIdiom.match_1
          exact dite_eq_right_of_eq_false (eq_false hw64)
        rw [h0] at hidm; cases hidm
    | bool =>
      rcases args₁ with ⟨a₁, b₁, ⟨⟩⟩; rcases args₂ with ⟨a₂, b₂, ⟨⟩⟩
      rcases hargs with _ | ⟨ha, _ | ⟨hb, _⟩⟩
      dsimp only [Op.idiomEmit?] at hidm
      cases hm : matchBoolOrSubb? a₁ b₁ with
      | none => rw [hm] at hidm; cases hidm
      | some m =>
        rw [hm] at hidm
        have hbor := matchBoolOrSubb_sound hG ha hb hm
        rcases m with ⟨n, x, y, bin⟩; cases hidm
        simp only [OpCode.wp_or, lift2, vals] at hw
        dsimp only [Op.wp, op3, vals]; simp only [OpCode.wp_subb]
        exact ⟨(a₂.val || b₂.val, ()), hw,
          FGood.cons_two_second hG (.bits n) .bool
            (x.val - y.val - BitVec.ofNat n bin.val.toNat)
            (decide (x.val.toNat < y.val.toNat + bin.val.toNat)) hbor
            (idm := IdiomDef.none) trivial⟩
    | _ => cases hidm
  | add t =>
    cases t with
    | bits n =>
      rcases args₁ with ⟨a₁, b₁, ⟨⟩⟩; rcases args₂ with ⟨a₂, b₂, ⟨⟩⟩
      rcases hargs with _ | ⟨ha, _ | ⟨hb, _⟩⟩
      dsimp only [Op.idiomEmit?] at hidm
      simp only [OpCode.wp_add, lift2, vals] at hw
      cases hms : matchMul128AddStep? b n a₁ b₁ with
      | some step' =>
        rw [hms] at hidm; cases hidm
        by_cases hn64 : n = 64
        · subst hn64
          delta matchMul128AddStep? andBitsIdiom.match_1 at hms; dsimp only at hms
          cases hm : matchMul128Add? a₁ b₁ with
          | none => rw [hm] at hms; cases hms
          | some r =>
            rcases r with ⟨isHi, u, w⟩; rw [hm] at hms
            have hsnd := matchMul128Add_sound hG ha hb hm
            cases isHi <;> simp only [Bool.false_eq_true, ↓reduceIte] at hsnd <;> cases hms <;>
              (dsimp only [Op.wp, op2, vals]; simp only [OpCode.wp_umulw])
            · exact ⟨(a₂.val + b₂.val, ()), hw,
                FGood.cons_two_first hG i64 i64 (u.val * w.val)
                  (BitVec.ofNat 64 (u.val.toNat * w.val.toNat / 2 ^ 64)) hsnd (idm := IdiomDef.none)
                  trivial⟩
            · exact ⟨(a₂.val + b₂.val, ()), hw,
                FGood.cons_two_second hG i64 i64 (u.val * w.val)
                  (BitVec.ofNat 64 (u.val.toNat * w.val.toNat / 2 ^ 64)) hsnd (idm := IdiomDef.none)
                  trivial⟩
        · have h0 : matchMul128AddStep? b n a₁ b₁ = none := by
            delta matchMul128AddStep? andBitsIdiom.match_1
            exact dite_eq_right_of_eq_false (eq_false hn64)
          rw [h0] at hms; cases hms
      | none =>
        rw [hms] at hidm; dsimp only at hidm
        split at hidm <;> try cases hidm
        cases hac : matchAddcIn? n a₁ b₁ with
        | some m =>
          rw [hac] at hidm
          have hsnd := matchAddcIn_sound hG n ha hb hac
          cases m with
          | plain x y cin =>
            cases hidm
            dsimp only [Op.wp, op3, vals]; simp only [OpCode.wp_addc]
            exact ⟨(a₂.val + b₂.val, ()), hw,
              FGood.cons_two_first hG (.bits n) .bool
                (x.val + y.val + BitVec.ofNat n cin.val.toNat)
                (decide (2 ^ n ≤ x.val.toNat + y.val.toNat + cin.val.toNat)) hsnd
                (idm := IdiomDef.none) trivial⟩
          | chain x y cin s1Key c1Key =>
            cases hidm
            rcases hsnd with ⟨hn, hsum, hs1, hs1lt, hc1, hc1lt⟩
            dsimp only [Op.wp, op3, vals]; simp only [OpCode.wp_addc]
            let v₀ := x.val + y.val + BitVec.ofNat n cin.val.toNat
            let v₁ := decide (2 ^ n ≤ x.val.toNat + y.val.toNat + cin.val.toNat)
            refine ⟨(a₂.val + b₂.val, ()), hw,
              FGood.cons_two_first hG (.bits n) .bool v₀ v₁ hsum ?_⟩
            exact ⟨x.val + y.val, cin.val, hn, hsum.symm,
              (FKey.fev_fupdTup (ts := [.bits n, .bool]) (v₀, v₁, ()) hs1lt).trans hs1,
              hs1lt.add,
              by rw [FKey.fev_fupdTup (ts := [.bits n, .bool]) (v₀, v₁, ()) hc1lt]; exact hc1,
              hc1lt.add, argKeyGood_two_second (.bits n) .bool v₀ v₁⟩
        | none =>
          rw [hac] at hidm; dsimp only at hidm; split at hidm <;> cases hidm
          dsimp only [Op.wp, op3, vals]; simp only [OpCode.wp_addc, Arg.val_imm, Bool.toNat_false]
          have hsum : a₁.fout.val + b₁.fout.val + BitVec.ofNat n 0 = a₂.val + b₂.val := by
            rw [ha.fout_val hG, hb.fout_val hG]; simp
          let v₀ := a₁.fout.val + b₁.fout.val + BitVec.ofNat n 0
          let v₁ := decide (2 ^ n ≤ a₁.fout.val.toNat + b₁.fout.val.toNat + 0)
          refine ⟨(a₂.val + b₂.val, ()), hw, FGood.cons_two_first hG (.bits n) .bool v₀ v₁ hsum ?_⟩
          exact ⟨by rw [ha.fout_val hG, hb.fout_val hG],
            by simp,
            (ha.argKeyGood hG).upd_all (ts := [.bits n, .bool]) (v₀, v₁, ()),
            (hb.argKeyGood hG).upd_all (ts := [.bits n, .bool]) (v₀, v₁, ()),
            argKeyGood_two_second (.bits n) .bool v₀ v₁⟩
    | _ => cases hidm
  | sub t =>
    cases t with
    | bits n =>
      rcases args₁ with ⟨a₁, b₁, ⟨⟩⟩; rcases args₂ with ⟨a₂, b₂, ⟨⟩⟩
      rcases hargs with _ | ⟨ha, _ | ⟨hb, _⟩⟩
      dsimp only [Op.idiomEmit?] at hidm
      simp only [OpCode.wp_sub, lift2, vals] at hw
      split at hidm <;> try cases hidm
      cases hsb : matchSubbIn? n a₁ b₁ with
      | some m =>
        rcases m with ⟨x, y, bin⟩; rw [hsb] at hidm; cases hidm
        have hsnd := matchSubbIn_sound hG n ha hb hsb
        dsimp only [Op.wp, op3, vals]; simp only [OpCode.wp_subb]
        exact ⟨(a₂.val - b₂.val, ()), hw,
          FGood.cons_two_first hG (.bits n) .bool
            (x.val - y.val - BitVec.ofNat n bin.val.toNat)
            (decide (x.val.toNat < y.val.toNat + bin.val.toNat)) hsnd
            (idm := IdiomDef.none) trivial⟩
      | none =>
        rw [hsb] at hidm; dsimp only at hidm; split at hidm <;> cases hidm
        dsimp only [Op.wp, op3, vals]; simp only [OpCode.wp_subb, Arg.val_imm, Bool.toNat_false]
        have hdiff : a₁.fout.val - b₁.fout.val - BitVec.ofNat n 0 = a₂.val - b₂.val := by
          rw [ha.fout_val hG, hb.fout_val hG]; simp
        let v₀ := a₁.fout.val - b₁.fout.val - BitVec.ofNat n 0
        let v₁ := decide (a₁.fout.val.toNat < b₁.fout.val.toNat + 0)
        refine ⟨(a₂.val - b₂.val, ()), hw, FGood.cons_two_first hG (.bits n) .bool v₀ v₁ hdiff ?_⟩
        exact ⟨by rw [ha.fout_val hG, hb.fout_val hG],
          by simp,
          (ha.argKeyGood hG).upd_all (ts := [.bits n, .bool]) (v₀, v₁, ()),
          (hb.argKeyGood hG).upd_all (ts := [.bits n, .bool]) (v₀, v₁, ()),
          argKeyGood_two_second (.bits n) .bool v₀ v₁⟩
    | _ => cases hidm
  | cmp o t m h =>
    subst h
    cases t with
    | bits n =>
      rcases args₁ with ⟨a₁, b₁, ⟨⟩⟩; rcases args₂ with ⟨a₂, b₂, ⟨⟩⟩
      rcases hargs with _ | ⟨ha, _ | ⟨hb, _⟩⟩
      dsimp only [Op.idiomEmit?] at hidm
      simp only [OpCode.wp_cmp, liftCmp, vals, cast_eq] at hw
      split at hidm <;> try cases hidm
      cases o <;> try cases hidm
      · dsimp only [Op.wp, op3, vals]; simp only [OpCode.wp_subb, Arg.val_imm, Bool.toNat_false]
        have hbor : decide (a₁.fout.val.toNat < b₁.fout.val.toNat + 0) =
            CmpOp.ult.evalBits a₂.val b₂.val := by
          change _ = a₂.val.ult b₂.val
          rw [ha.fout_val hG, hb.fout_val hG, Nat.add_zero,
            Bool.eq_iff_iff, decide_eq_true_eq, BitVec.ult_iff_toNat_lt]
        let v₀ := a₁.fout.val - b₁.fout.val - BitVec.ofNat n 0
        let v₁ := decide (a₁.fout.val.toNat < b₁.fout.val.toNat + 0)
        refine ⟨(CmpOp.ult.evalBits a₂.val b₂.val, ()), hw,
          FGood.cons_two_second hG (.bits n) .bool v₀ v₁ hbor ?_⟩
        exact (cmpBitsBoolIdiom_good hG .ult n ha hb).upd_all (ts := [.bits n, .bool]) (v₀, v₁, ())
      · dsimp only [Op.wp, op3, vals]; simp only [OpCode.wp_subb, Arg.val_imm, Bool.toNat_false]
        have hbor : decide (b₁.fout.val.toNat < a₁.fout.val.toNat + 0) =
            CmpOp.ugt.evalBits a₂.val b₂.val := by
          change _ = b₂.val.ult a₂.val
          rw [ha.fout_val hG, hb.fout_val hG, Nat.add_zero,
            Bool.eq_iff_iff, decide_eq_true_eq, BitVec.ult_iff_toNat_lt]
        let v₀ := b₁.fout.val - a₁.fout.val - BitVec.ofNat n 0
        let v₁ := decide (b₁.fout.val.toNat < a₁.fout.val.toNat + 0)
        refine ⟨(CmpOp.ugt.evalBits a₂.val b₂.val, ()), hw,
          FGood.cons_two_second hG (.bits n) .bool v₀ v₁ hbor ?_⟩
        exact (cmpBitsBoolIdiom_good hG .ugt n ha hb).upd_all (ts := [.bits n, .bool]) (v₀, v₁, ())
    | _ => cases hidm
  | _ => cases hidm

theorem OpRel.foldEmitCore_wp {G : Ctx (FVal Val) Val} {ρ : FEnv} {b : Nat}
    (hG : FGood ρ b G) {sig ts : List Ty} {code : OpCode sig ts}
    {args₁ : Tup (Arg (FVal Val)) sig} {args₂ : Tup (Arg Val) sig}
    (hargs : TRel (ArgRel G) args₁ args₂) (want2 : Bool)
    {P : Tup Val ts → Prop} (hw : code.wp (vals args₂) P) :
    let step := ({ code := code, args := args₁ } : Op (FVal Val) ts).foldEmitCore b want2
    step.op.wp fun xs =>
      ∃ ys, P ys ∧ FGood (fupdTup ρ b xs) (b + step.ts'.length)
        (Tup.zip (step.wrap xs) ys ++ G) := by
  dsimp only [Op.foldEmitCore]
  cases hidm : ({ code := code, args := args₁ } : Op (FVal Val) ts).idiomEmit? b want2 with
  | some step => exact idiomEmit?_wp hG hargs want2 hidm hw
  | none =>
    dsimp only
    exact Op.wp_mono (fun xs ⟨hxs, hfg⟩ => ⟨xs, hxs, hfg⟩)
      (OpRel.foldRewrite_wp hG hargs hw)

end LeanQbe.T
