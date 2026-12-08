module

public import AnnealQbe.OpProofs
public import AnnealQbe.CompileV1
public import LeanQbe.T.WP
meta import LeanQbe.T.Native.Std3Guard

/-!
# Expression & Rvalue Soundness (`AnnealQbe.CompileV1EvalSound`)

Proves that `evalConstAVal`, `evalOperandAVal`, and `compileRvalueV1` faithfully refine
Anneal's `evalConstLit`, `evalOperandToSlot`, `evalPrimitiveOperand`, and `evalRvalue`
in `LeanQbe.T.wp` across all supported scalar, boolean, `char`, `Ordering`, fieldless-enum,
and `(T, bool)` overflow-pair operations (`<= std3`).
-/

set_option autoImplicit false

namespace AnnealQbe

open Trusted.MirAst Trusted.MirSemantics LeanQbe.T

/-! ## 1. Type & Enum Equality Helpers -/

private theorem natListBeq_implies_eq :
    ∀ {xs ys : List Nat}, natListBeq xs ys = true → xs = ys
  | [], [], _ => rfl
  | _ :: _, [], h => by cases h
  | [], _ :: _, h => by cases h
  | x :: xs, y :: ys, h => by
    simp only [natListBeq, Bool.and_eq_true, Nat.beq_eq] at h
    rw [h.1, natListBeq_implies_eq h.2]

private theorem enumTagRepr_beq_implies_eq {a b : EnumTagRepr}
    (h : EnumTagRepr.beq a b = true) : a = b := by
  cases a <;> cases b <;>
    simp [EnumTagRepr.beq, ← intWidthEq_eq_beq, intWidthEq_iff] at h
  · rfl
  · rcases h with ⟨rfl, rfl⟩; rfl

public theorem enumTy_beq_implies_eq {a b : EnumTy} (h : EnumTy.beq a b = true) : a = b := by
  cases a; cases b
  unfold EnumTy.beq at h
  simp only [Bool.and_eq_true, Nat.beq_eq, ← intWidthEq_eq_beq, intWidthEq_iff, beq_iff_eq] at h
  have htr := enumTagRepr_beq_implies_eq h.1.2
  have hds := natListBeq_implies_eq h.2
  cases h.1.1.1.1; cases h.1.1.1.2; cases h.1.1.2; cases htr; cases hds; rfl

public theorem aty_eq_of_mirTy_beq {x y : ATy} (hx : x.wf) (hy : y.wf)
    (h : MirTy.beq x.toMirTy y.toMirTy = true) : x = y := by
  cases x <;> cases y <;> simp [ATy.toMirTy, MirTy.beq] at h
  case unit.unit | bool.bool | char.char | ordering.ordering => rfl
  case int.int =>
    rcases hx with ⟨hx1, _⟩; rcases hy with ⟨hy1, _⟩
    simp only [← intWidthEq_eq_beq, intWidthEq_iff] at h
    rcases h with ⟨rfl, rfl⟩
    have : _ = _ := hx1.symm.trans hy1
    subst this; rfl
  case enumZst.enumZst =>
    rcases hx with ⟨hx1, _, _, hxds, _⟩; rcases hy with ⟨hy1, _, _, hyds, _⟩
    have he := enumTy_beq_implies_eq h
    subst he
    have hdn : _ = _ := hx1.symm.trans hy1
    subst hdn
    rw [hxds] at hyds; cases hyds; rfl
  case enumZst.enumScalar =>
    rcases hx with ⟨_, _, hxtr, _, _⟩; rcases hy with ⟨_, _, ⟨tw, ts, hytr⟩, _⟩
    have he := enumTy_beq_implies_eq h
    rw [he] at hxtr; rw [hxtr] at hytr; cases hytr
  case enumScalar.enumZst =>
    rcases hx with ⟨_, _, ⟨tw, ts, hxtr⟩, _⟩; rcases hy with ⟨_, _, hytr, _, _⟩
    have he := enumTy_beq_implies_eq h
    rw [he] at hxtr; rw [hxtr] at hytr; cases hytr
  case enumScalar.enumScalar =>
    rcases hx with ⟨hx1, _, _, _⟩; rcases hy with ⟨hy1, _, _, _⟩
    have he := enumTy_beq_implies_eq h
    subst he
    have hdn : _ = _ := hx1.symm.trans hy1
    subst hdn; rfl
  case ovPair.ovPair =>
    rcases hx with ⟨hx1, _⟩; rcases hy with ⟨hy1, _⟩
    simp only [MirTy.beqList, MirTy.beq, ← intWidthEq_eq_beq, Bool.and_eq_true,
      intWidthEq_iff, beq_iff_eq] at h
    rcases h with ⟨⟨rfl, rfl⟩, _⟩
    have : _ = _ := hx1.symm.trans hy1
    subst this; rfl
  case sliceRef.sliceRef =>
    rcases hx with ⟨hx1, _⟩; rcases hy with ⟨hy1, _⟩
    simp only [← mutEq_eq_beq, ← intWidthEq_eq_beq, mutEq_iff, intWidthEq_iff] at h
    rcases h with ⟨rfl, rfl, rfl⟩
    have : _ = _ := hx1.symm.trans hy1
    subst this; rfl

public theorem aty_ofMirTy_toMirTy {a a' : ATy} (ha : a.wf) (h : ATy.ofMirTy a.toMirTy = some a') :
    a' = a := by
  have ⟨htm, hwf⟩ := ATy.ofMirTy_sound h
  have hbeq : MirTy.beq a'.toMirTy a.toMirTy = true := by
    rw [htm]
    cases a <;> simp [ATy.toMirTy, MirTy.beq, MirTy.beqList, ← intWidthEq_eq_beq,
      ← mutEq_eq_beq, intWidthEq_iff, mutEq_iff]
    all_goals
      unfold EnumTy.beq
      have hnl : ∀ xs : List Nat, natListBeq xs xs = true := by
        intro xs; induction xs with | nil => rfl | cons x xs ih => simp [natListBeq, ih]
      have htr : ∀ t : EnumTagRepr, EnumTagRepr.beq t t = true := by
        intro t; cases t <;> simp [EnumTagRepr.beq, ← intWidthEq_eq_beq, intWidthEq_iff]
      simp [← intWidthEq_eq_beq, intWidthEq_iff, htr, hnl]
  exact aty_eq_of_mirTy_beq hwf ha hbeq

/-! ## 2. Constant & Operand Soundness -/

private theorem findDiscrVariantAux_sound :
    ∀ (idx : Nat) (discrBits : BitVec 128) (ds : List Nat) (v : Nat),
      findDiscrVariantAux idx discrBits ds = some v →
      ∃ d, Trusted.MirSemantics.getElem? ds (v - idx) = some d ∧
        BitVec.ofNat 128 d = discrBits ∧ listContainsNat d ds = true ∧ idx ≤ v
  | _, _, [], _, h => by cases h
  | idx, db, d :: ds, v, h => by
    unfold findDiscrVariantAux at h
    by_cases heq : (BitVec.ofNat 128 d == db) = true
    · simp only [heq, ↓reduceIte, Option.some.injEq] at h
      subst h
      refine ⟨d, ?_, beq_iff_eq.mp heq, ?_, Nat.le_refl _⟩
      · simp [Nat.sub_self, Trusted.MirSemantics.getElem?]
      · simp [listContainsNat]
    · simp only [heq, Bool.false_eq_true, ↓reduceIte] at h
      obtain ⟨d', hget, hbits, hmem, hle⟩ := findDiscrVariantAux_sound (idx + 1) db ds v h
      refine ⟨d', ?_, hbits, ?_, by omega⟩
      · have hsub : v - idx = (v - (idx + 1)) + 1 := by omega
        rw [hsub]
        exact hget
      · simp [listContainsNat, hmem]

private theorem tagBitsToDiscrBits_eq {tagW discrW : IntWidth} {tn dn : Nat}
    (htn : tagW.bitWidth = tn) (hdn : discrW.bitWidth = dn)
    (ht64 : tn ≤ 64) (htpos : 0 < tn) (hd64 : dn ≤ 64) (hdpos : 0 < dn)
    (tagS : Bool) (bits : BitVec 128) :
    (tagBitsToDiscrBits tagW tagS discrW bits).toNat = tagToDiscrNat tn tagS dn bits := by
  unfold tagBitsToDiscrBits tagToDiscrNat
  cases tagS with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    rw [truncateBits_toNat hdn hd64 hdpos, truncateBits_toNat htn ht64 htpos]
  | true =>
    simp only [↓reduceIte]
    rw [truncateBits_toNat hdn hd64 hdpos, bvOfInt_eq_ofInt,
      signExtendBits_eq_toInt htn ht64 htpos]
    have hse := signExtend_cast_equiv hd64 (BitVec.ofNat tn bits.toNat)
    have htn2 := congrArg BitVec.toNat hse
    rw [BitVec.toNat_ofNat, Nat.mod_mod] at htn2
    exact htn2

private theorem char_toNat_ofNat {n : Nat} (h : n.isValidChar) :
    (Char.ofNat n).toNat = n := by
  unfold Char.ofNat Char.ofNatAux Char.toNat
  rw [dite_eq_left h]
  rfl

/-- If Anneal's `evalConstLit` succeeds on a supported V1 constant, `evalConstAVal` returns the
matching typed immediate satisfying `AValRelV1`. -/
public theorem evalConstAVal_sound {c : ConstOperand} {v : MVal} {a : ATy}
    (haty : ATy.ofMirTy c.ty = some a) (_hv1 : a.isV1 = true)
    (heval : evalConstLit c.ty c.lit = .ok v) :
    ∃ av : AVal QVal a, evalConstAVal c = some ⟨a, av⟩ ∧ AValRelV1 a v av := by
  rcases c with ⟨ty, lit⟩
  have ⟨htm, hwf⟩ := ATy.ofMirTy_sound haty
  cases ty <;> cases lit <;> try (simp [evalConstLit] at heval; done)
  case unit.zeroSized =>
    simp only [ATy.ofMirTy, Option.some.injEq] at haty; subst haty
    simp only [evalConstLit, Except.ok.injEq] at heval; subst heval
    exact ⟨.unit, rfl, rfl⟩
  case bool.scalar bits =>
    simp only [ATy.ofMirTy, Option.some.injEq] at haty; subst haty
    unfold evalConstLit at heval
    by_cases htr : (truncateBits .i8 bits != bits) = true
    · simp [htr] at heval
    · have heq : truncateBits .i8 bits = bits := by
        cases h0 : (truncateBits .i8 bits == bits)
        · exfalso; exact htr (by simp [bne, h0])
        · exact beq_iff_eq.mp h0
      have hlt256 : bits.toNat < 256 := by
        have h := congrArg BitVec.toNat heq
        rw [truncateBits_toNat (n := 8) rfl (by omega) (by omega)] at h
        rw [← h]; exact Nat.mod_lt _ (by omega)
      simp only [htr, Bool.false_eq_true, ↓reduceIte] at heval
      rw [heq] at heval
      have hv8 : (UInt8.ofNat bits.toNat).toNat = bits.toNat := by
        simp [UInt8.ofNat, UInt8.toNat, Nat.mod_eq_of_lt hlt256]
      by_cases hb0 : bits.toNat = 0
      · have hu0 : (UInt8.ofNat bits.toNat == 0) = true := by rw [hb0]; rfl
        simp only [hu0, ↓reduceIte, Except.ok.injEq] at heval; subst heval
        refine ⟨.bool (.imm false), ?_, rfl⟩
        unfold evalConstAVal; simp [hb0]
      · have hu0 : (UInt8.ofNat bits.toNat == 0) = false := by
          cases h : (UInt8.ofNat bits.toNat == 0)
          · rfl
          · exfalso
            have h1 := congrArg UInt8.toNat (beq_iff_eq.mp h)
            have h0 : (0 : UInt8).toNat = 0 := rfl
            omega
        simp only [hu0, Bool.false_eq_true, ↓reduceIte] at heval
        by_cases hb1 : bits.toNat = 1
        · have hu1 : (UInt8.ofNat bits.toNat == 1) = true := by rw [hb1]; rfl
          simp only [hu1, ↓reduceIte, Except.ok.injEq] at heval; subst heval
          refine ⟨.bool (.imm true), ?_, rfl⟩
          unfold evalConstAVal; simp [hb1]
        · have hu1 : (UInt8.ofNat bits.toNat == 1) = false := by
            cases h : (UInt8.ofNat bits.toNat == 1)
            · rfl
            · exfalso
              have h1 := congrArg UInt8.toNat (beq_iff_eq.mp h)
              have h2 : (1 : UInt8).toNat = 1 := rfl
              omega
          simp [hu1] at heval
  case int.scalar w s bits =>
    simp only [ATy.ofMirTy, Option.map_eq_some_iff] at haty
    rcases haty with ⟨n, hw, rfl⟩
    have ⟨hn, hcases⟩ := wBits_eq_bitWidth hw
    have h64 : n ≤ 64 := by omega
    have hpos : 0 < n := by omega
    unfold evalConstLit at heval
    by_cases htr : (truncateBits w bits != bits) = true
    · simp [htr] at heval
    · have heq : truncateBits w bits = bits := by
        cases h0 : (truncateBits w bits == bits)
        · exfalso; exact htr (by simp [bne, h0])
        · exact beq_iff_eq.mp h0
      have hlt : bits.toNat < 2 ^ n := by
        have h := congrArg BitVec.toNat heq
        rw [truncateBits_toNat hn h64 hpos] at h
        rw [← h]; exact Nat.mod_lt _ (Nat.pow_pos (by omega))
      simp only [htr, Bool.false_eq_true, ↓reduceIte, Except.ok.injEq] at heval
      subst heval
      refine ⟨.int (.imm (BitVec.ofNat n bits.toNat)), ?_, ?_⟩
      · unfold evalConstAVal; simp [hw, hlt]
      · refine ⟨⟨w, s, truncateBits w bits⟩, rfl, rfl, rfl, ?_, ?_⟩
        · unfold ScalarVal.wf; rw [heq, heq]; simp
        · rw [heq]; rfl
  case char.scalar bits =>
    simp only [ATy.ofMirTy, Option.some.injEq] at haty; subst haty
    unfold evalConstLit at heval
    by_cases htr : (truncateBits .i32 bits != bits) = true
    · simp [htr] at heval
    · have heq : truncateBits .i32 bits = bits := by
        cases h0 : (truncateBits .i32 bits == bits)
        · exfalso; exact htr (by simp [bne, h0])
        · exact beq_iff_eq.mp h0
      have hlt : bits.toNat < 2 ^ 32 := by
        have h := congrArg BitVec.toNat heq
        rw [truncateBits_toNat (n := 32) rfl (by omega) (by omega)] at h
        rw [← h]; exact Nat.mod_lt _ (by omega)
      simp only [htr, Bool.false_eq_true, ↓reduceIte] at heval
      cases hu : isUnicodeScalar bits.toNat with
      | false => simp [hu] at heval
      | true =>
        simp only [hu, ↓reduceIte, Except.ok.injEq] at heval; subst heval
        have huc : isUnicodeScalarC bits.toNat = true := by rw [isUnicodeScalarC_eq, hu]
        refine ⟨.char (.imm (BitVec.ofNat 32 bits.toNat)), ?_, ?_⟩
        · unfold evalConstAVal; simp [hlt, huc]
        · refine ⟨Char.ofNat bits.toNat, rfl, ?_⟩
          have hval : bits.toNat.isValidChar := by
            unfold Nat.isValidChar
            unfold isUnicodeScalar at hu
            simp only [Bool.and_eq_true, Bool.not_eq_true', Bool.and_eq_false_iff,
              Nat.ble_eq] at hu
            rcases hu with ⟨h1, h2 | h2⟩
            · left
              have : ¬(0xd800 ≤ bits.toNat) := by
                intro hge; have := Nat.ble_eq.mpr hge; rw [this] at h2; cases h2
              omega
            · right
              have : ¬(bits.toNat ≤ 0xdfff) := by
                intro hle; have := Nat.ble_eq.mpr hle; rw [this] at h2; cases h2
              omega
          dsimp only [AVal.eval, AVal.toTup, vals, Arg.val]
          rw [char_toNat_ofNat hval]
  case ordering.scalar bits =>
    simp only [ATy.ofMirTy, Option.some.injEq] at haty; subst haty
    unfold evalConstLit at heval
    by_cases htr : (truncateBits .i8 bits != bits) = true
    · simp [htr] at heval
    · simp only [htr, Bool.false_eq_true, ↓reduceIte] at heval
      cases ho : orderingOfTagBits bits.toNat with
      | none => simp [ho] at heval
      | some ord =>
        simp only [ho, Except.ok.injEq] at heval; subst heval
        have hbits : bits.toNat = orderingTagBits ord ∧
            (bits.toNat = 255 ∨ bits.toNat = 0 ∨ bits.toNat = 1) := by
          unfold orderingOfTagBits at ho
          split at ho
          · rename_i h255; cases ho; exact ⟨Nat.beq_eq.mp h255, Or.inl (Nat.beq_eq.mp h255)⟩
          · split at ho
            · rename_i h0; cases ho; exact ⟨Nat.beq_eq.mp h0, Or.inr (Or.inl (Nat.beq_eq.mp h0))⟩
            · split at ho
              · rename_i h1; cases ho; exact ⟨Nat.beq_eq.mp h1, Or.inr (Or.inr (Nat.beq_eq.mp h1))⟩
              · cases ho
        refine ⟨.ordering (.imm (BitVec.ofNat 8 bits.toNat)), ?_, ?_⟩
        · unfold evalConstAVal
          rcases hbits.2 with h255 | h0 | h1
          · simp [h255]
          · simp [h0]
          · simp [h1]
        · exact ⟨ord, rfl, by rw [hbits.1]; rfl⟩
  case enum.zeroSized ety =>
    unfold evalConstLit at heval
    cases hz : isZstEnumTy ety with
    | false => simp [hz] at heval
    | true =>
      simp only [hz, ↓reduceIte, Except.ok.injEq] at heval; subst heval
      have htr : ety.tagRepr = .zeroSized := by
        unfold isZstEnumTy at hz; cases h0 : ety.tagRepr <;> simp [h0] at hz ⊢
      cases a with
      | enumZst ety' dn d0 =>
        cases htm
        refine ⟨.enumZst, ?_, rfl⟩
        unfold evalConstAVal; dsimp only at haty ⊢; rw [haty]
      | enumScalar _ _ =>
        cases htm
        rcases hwf with ⟨_, _, ⟨_, _, hsc⟩, _⟩
        rw [htr] at hsc; cases hsc
      | _ => cases htm
  case enum.scalar ety bits =>
    unfold evalConstLit at heval
    cases htr : ety.tagRepr with
    | zeroSized => simp [htr] at heval
    | scalar tagW tagS =>
      simp only [htr] at heval
      by_cases hbad : (!enumAdmitted ety || (truncateBits tagW bits != bits)) = true
      · simp [hbad] at heval
      · simp only [hbad, Bool.false_eq_true, ↓reduceIte] at heval
        cases hfind : findDiscrVariant? (tagBitsToDiscrBits tagW tagS ety.discrWidth bits)
            ety.discriminants with
        | none => simp [hfind] at heval
        | some idx =>
          simp only [hfind, Except.ok.injEq] at heval; subst heval
          cases a with
          | enumZst _ _ _ =>
            cases htm
            rcases hwf with ⟨_, _, hz, _, _⟩
            rw [htr] at hz; cases hz
          | enumScalar ety' dn =>
            cases htm
            rcases hwf with ⟨hdn, hdcases, _, hfit⟩
            have htn? : ∃ tn, wBits tagW = some tn := by
              dsimp only at haty
              unfold ATy.ofMirTy ATy.checkEnumC at haty
              cases hw1 : wBits ety.discrWidth with
              | none => simp [hw1] at haty
              | some _ =>
                simp only [hw1] at haty
                cases hz : isZstEnumTy ety with
                | true =>
                  unfold isZstEnumTy at hz; rw [htr] at hz; cases hz
                | false =>
                  simp only [htr] at haty
                  cases hw2 : wBits tagW with
                  | none => simp [hw2] at haty
                  | some tn => exact ⟨tn, rfl⟩
            rcases htn? with ⟨tn, htw⟩
            have ⟨htn, htcases⟩ := wBits_eq_bitWidth htw
            have htrEq : truncateBits tagW bits = bits := by
              cases h0 : (truncateBits tagW bits == bits)
              · exfalso; apply hbad; simp [bne, h0]
              · exact beq_iff_eq.mp h0
            have hlt : bits.toNat < 2 ^ tn := by
              have h := congrArg BitVec.toNat htrEq
              rw [truncateBits_toNat htn (by omega) (by omega)] at h
              rw [← h]; exact Nat.mod_lt _ (Nat.pow_pos (by omega))
            obtain ⟨d, hget, hdbits, hmem, _⟩ :=
              findDiscrVariantAux_sound 0 _ ety.discriminants idx hfind
            have hsub0 : idx - 0 = idx := Nat.sub_zero idx
            rw [hsub0] at hget
            have hdlt : d < 2 ^ dn := by
              have hmemList : d ∈ ety.discriminants := by
                have go : ∀ (xs : List Nat) (i : Nat),
                    Trusted.MirSemantics.getElem? xs i = some d → d ∈ xs := by
                  intro xs; induction xs with
                  | nil => intro i h; cases h
                  | cons x xs ih =>
                    intro i h; cases i with
                    | zero => cases h; exact List.mem_cons_self ..
                    | succ k => exact List.mem_cons_of_mem _ (ih k h)
                exact go ety.discriminants idx hget
              exact decide_eq_true_iff.mp ((List.all_eq_true.mp hfit) d hmemList)
            have hdeq : d = tagToDiscrNat tn tagS dn bits := by
              have h1 := congrArg BitVec.toNat hdbits
              rw [BitVec.toNat_ofNat,
                Nat.mod_eq_of_lt
                  (Nat.lt_of_lt_of_le hdlt (Nat.pow_le_pow_right (by omega) (by omega))),
                tagBitsToDiscrBits_eq htn hdn (by omega) (by omega) (by omega) (by omega)] at h1
              exact h1
            refine ⟨.enumScalar (.imm (BitVec.ofNat dn (tagToDiscrNat tn tagS dn bits))), ?_, ?_⟩
            · unfold evalConstAVal
              dsimp only at haty ⊢
              rw [haty, htr]; dsimp only
              rw [htw]; dsimp only
              simp [hlt, ← hdeq, hmem]
            · exact ⟨idx, d, rfl, hget, by rw [← hdeq]; rfl⟩
          | _ => cases htm

/-- Helper relating `locals.map ATy.toMirTy` and `AEnv.get?`. -/
public theorem locals_getElem?_toMirTy :
    ∀ {locals : List ATy} {env : AEnv QVal locals} {idx : Nat} {ty : MirTy},
      Trusted.MirSemantics.getElem? (locals.map ATy.toMirTy) idx = some ty →
      ∃ a av, AEnv.get? env idx = some ⟨a, av⟩ ∧ a.toMirTy = ty
  | [], (), _, _, h => by cases h
  | a :: _, (av, _), 0, _, h => by
    simp only [List.map_cons, Trusted.MirSemantics.getElem?, Option.some.injEq] at h
    exact ⟨a, av, rfl, h⟩
  | _ :: _, (_, rest), n + 1, _, h => locals_getElem?_toMirTy (env := rest) h

/-- Soundness of `evalOperandAVal` against Anneal's `evalOperandToSlot` (preserving `EnvRelV1`
on `.move` deinitialization as well as `.copy` and `.constant`). -/
public theorem evalOperandAVal_sound {locals : List ATy} (hwfLocs : ∀ a, a ∈ locals → a.wf)
    {slots slots' : List LocalSlot} {mem mem' : MemoryState}
    {env : AEnv QVal locals} (henv : EnvRelV1 locals slots env)
    {tyOk : MirTy → Bool} {opnd : Operand} (hsupp : opndSupportedV1 opnd = true)
    {ty : MirTy} {v : MVal}
    (heval : evalOperandToSlot (locals.map ATy.toMirTy) slots mem tyOk opnd =
      .ok (ty, some v, slots', mem')) :
    ∃ a av, a.wf ∧ a.toMirTy = ty ∧
      evalOperandAVal env opnd = some ⟨a, av⟩ ∧
      AValRelV1 a v av ∧ EnvRelV1 locals slots' env ∧ mem' = mem := by
  have hgetWf : ∀ (idx : Nat) (a : ATy) (av : AVal QVal a),
      AEnv.get? env idx = some ⟨a, av⟩ → a.wf := by
    have go : ∀ (ls : List ATy) (e : AEnv QVal ls), (∀ x, x ∈ ls → x.wf) →
        ∀ i a av, AEnv.get? e i = some ⟨a, av⟩ → a.wf := by
      intro ls; induction ls with
      | nil => intro () _ i a av h; cases h
      | cons hd tl ih =>
        intro (x, xs) hwf i a av h
        cases i with
        | zero => cases h; exact hwf hd (List.mem_cons_self ..)
        | succ k => exact ih xs (fun y hy => hwf y (List.mem_cons_of_mem _ hy)) k a av h
    exact go locals env hwfLocs
  cases opnd with
  | copy p =>
    dsimp only [evalOperandToSlot] at heval
    cases hty : Trusted.MirSemantics.getElem? (locals.map ATy.toMirTy) p.localId with
    | none => simp [hty] at heval
    | some lty =>
      obtain ⟨a, av, hget, htm⟩ := locals_getElem?_toMirTy (env := env) hty
      obtain ⟨sl, hsl, hrel⟩ := envRelV1_get? locals slots env p.localId henv hget
      rw [hty, hsl] at heval
      cases sl with
      | dead => simp at heval
      | immediate o =>
        cases o with
        | none =>
          dsimp only at heval
          split at heval <;> simp at heval
        | some v0 =>
          dsimp only at heval
          by_cases hp : p.projection.isEmpty = true
          · simp only [hp, Bool.not_true, Bool.false_eq_true, ↓reduceIte, Except.ok.injEq,
              Prod.mk.injEq, Option.some.injEq] at heval
            rcases heval with ⟨rfl, rfl, rfl, rfl⟩
            refine ⟨a, av, hgetWf p.localId a av hget, htm, ?_, hrel, henv, rfl⟩
            simp [evalOperandAVal, hp, hget]
          · simp only [hp, Bool.not_false, ↓reduceIte] at heval; cases heval
      | indirect _ | partialTuple _ | movedEnumDiscr _ => exact False.elim hrel
  | move p =>
    dsimp only [evalOperandToSlot] at heval
    cases hty : Trusted.MirSemantics.getElem? (locals.map ATy.toMirTy) p.localId with
    | none => simp [hty] at heval
    | some lty =>
      obtain ⟨a, av, hget, htm⟩ := locals_getElem?_toMirTy (env := env) hty
      obtain ⟨sl, hsl, hrel⟩ := envRelV1_get? locals slots env p.localId henv hget
      rw [hty, hsl] at heval
      cases sl with
      | dead => simp at heval
      | immediate o =>
        cases o with
        | none =>
          dsimp only at heval
          split at heval
          · cases heval
          · cases hset : Trusted.MirSemantics.setElem? slots p.localId (liveUninitSlot lty) <;>
              simp [hset] at heval
        | some v0 =>
          dsimp only at heval
          by_cases hp : p.projection.isEmpty = true
          · simp only [hp, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at heval
            cases hset : Trusted.MirSemantics.setElem? slots p.localId (liveUninitSlot lty) with
            | none => simp [hset] at heval
            | some sls' =>
              simp only [hset, Except.ok.injEq, Prod.mk.injEq, Option.some.injEq] at heval
              rcases heval with ⟨rfl, rfl, rfl, rfl⟩
              have hawf := hgetWf p.localId a av hget
              refine ⟨a, av, hawf, htm, ?_, hrel, ?_, rfl⟩
              · simp [evalOperandAVal, hp, hget]
              · refine envRelV1_deinit_slot locals slots sls' env p.localId henv hset ?_
                intro a' av' hget'
                rw [hget] at hget'; cases hget'
                rw [← htm]
                exact slotRelV1_liveUninit a hawf av
          · simp only [hp, Bool.not_false, ↓reduceIte] at heval; cases heval
      | indirect _ | partialTuple _ | movedEnumDiscr _ => exact False.elim hrel
  | constant c =>
    dsimp only [opndSupportedV1] at hsupp
    cases haty : ATy.ofMirTy c.ty with
    | none => rw [haty] at hsupp; cases hsupp
    | some a =>
      rw [haty] at hsupp
      dsimp only [evalOperandToSlot] at heval
      cases hc : evalConstLit c.ty c.lit with
      | error _ => rw [hc] at heval; cases heval
      | ok v0 =>
        rw [hc] at heval
        simp only [Except.ok.injEq, Prod.mk.injEq, Option.some.injEq] at heval
        rcases heval with ⟨rfl, rfl, rfl, rfl⟩
        obtain ⟨av, hevC, hrel⟩ := evalConstAVal_sound haty hsupp hc
        have ⟨htm, hawf⟩ := ATy.ofMirTy_sound haty
        exact ⟨a, av, hawf, htm, hevC, hrel, henv, rfl⟩

/-- Soundness of `evalOperandAVal` against `evalPrimitiveOperand`. -/
public theorem evalPrimitiveOperand_sound {locals : List ATy} (hwfLocs : ∀ a, a ∈ locals → a.wf)
    {slots slots' : List LocalSlot} {mem mem' : MemoryState}
    {env : AEnv QVal locals} (henv : EnvRelV1 locals slots env)
    {opnd : Operand} (hsupp : opndSupportedV1 opnd = true) {v : MVal}
    (heval : evalPrimitiveOperand (locals.map ATy.toMirTy) slots mem opnd =
      .ok (v, slots', mem')) :
    ∃ a av, a.wf ∧ evalOperandAVal env opnd = some ⟨a, av⟩ ∧
      AValRelV1 a v av ∧ EnvRelV1 locals slots' env ∧ mem' = mem := by
  unfold evalPrimitiveOperand at heval
  cases hs : evalOperandToSlot (locals.map ATy.toMirTy) slots mem isPrimitiveReadableTy opnd with
  | error _ => rw [hs] at heval; cases heval
  | ok tup =>
    rcases tup with ⟨ty, optV, sls1, mem1⟩
    rw [hs] at heval
    dsimp only at heval
    split at heval
    · cases heval
    · cases optV with
      | none => cases heval
      | some v0 =>
        simp only [Except.ok.injEq, Prod.mk.injEq] at heval
        rcases heval with ⟨rfl, rfl, rfl⟩
        obtain ⟨a, av, hawf, _, hev, hrel, henv', hmem⟩ :=
          evalOperandAVal_sound hwfLocs henv hsupp hs
        exact ⟨a, av, hawf, hev, hrel, henv', hmem⟩

/-! ## 3. Operator WP Lemmas -/

private theorem emitCmpOrdering_wp {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {n : Nat} {signed : Bool} {a b : Arg QVal (.bits n)} {k : Arg QVal i8 → Expr QVal Cont rs}
    (hk : ∀ r : Arg QVal i8,
      r.val = BitVec.ofNat 8 (orderingTagBits (cmpOrderingOfInt
        (if signed then a.val.toInt else (a.val.toNat : Int))
        (if signed then b.val.toInt else (b.val.toNat : Int)))) →
      wp Γ Q X (k r) m) :
    wp Γ Q X (emitCmpOrdering n signed a b k) m := by
  unfold emitCmpOrdering letOp2 letOp3 wp Op.wp OpCode.wp vals
  apply hk
  cases a with
  | var av | imm av =>
    cases b with
    | var bv | imm bv =>
      all_goals
        dsimp only [Arg.val, cmpOrderingOfInt, orderingTagBits, Ty.hasFloat, Bool.false_eq_true,
          ↓reduceIte, liftCmp]
        cases signed with
        | false =>
          dsimp only [Bool.false_eq_true, ↓reduceIte, CmpOp.evalBits]
          simp only [BitVec.ult_eq_decide]
          by_cases hlt : av.toNat < bv.toNat
          · have h1 : (av.toNat : Int) < (bv.toNat : Int) := by omega
            simp [hlt, h1]
          · by_cases heq : av.toNat = bv.toNat
            · have h1 : ¬((av.toNat : Int) < (bv.toNat : Int)) := by omega
              have h2 : (av.toNat : Int) = (bv.toNat : Int) := by omega
              have hgt : ¬(bv.toNat < av.toNat) := by omega
              simp [hlt, hgt, h2]
            · have hgt : bv.toNat < av.toNat := by omega
              have h1 : ¬((av.toNat : Int) < (bv.toNat : Int)) := by omega
              have h2 : ¬((av.toNat : Int) = (bv.toNat : Int)) := by omega
              simp [hlt, hgt, h1, h2]
        | true =>
          dsimp only [↓reduceIte, CmpOp.evalBits]
          simp only [BitVec.slt_eq_decide]
          by_cases hlt : av.toInt < bv.toInt
          · simp [hlt]
          · by_cases heq : av.toInt = bv.toInt
            · simp [heq]
            · have hgt : bv.toInt < av.toInt := by omega
              simp [hlt, hgt, heq]

private theorem char_ofNat_toNat_le_255 {b : Nat} (hle : b ≤ 255) :
    (Char.ofNat b).toNat = b :=
  char_toNat_ofNat (by unfold Nat.isValidChar; omega)

private theorem emitIntCast_wp {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {srcTy dstTy : ATy} (hswf : srcTy.wf) (hdwf : dstTy.wf)
    {av : AVal QVal srcTy} {v res : MVal}
    (hv : AValRelV1 srcTy v av)
    (hcast : evalIntToIntCast v dstTy.toMirTy = .ok res)
    {k : AVal QVal dstTy → Expr QVal Cont rs}
    (hk : ∀ av', AValRelV1 dstTy res av' → wp Γ Q X (k av') m) :
    wp Γ Q X (emitIntCast av dstTy k) m := by
  have htruncWf : ∀ (w : IntWidth) (s : Bool) (n : Nat) (x : BitVec 128),
      w.bitWidth = n → n ≤ 64 → 0 < n →
      ScalarVal.wf ⟨w, s, truncateBits w x⟩ = true := fun w s n x hn h64 hpos => by
    unfold ScalarVal.wf
    apply beq_iff_eq.mpr
    apply BitVec.eq_of_toNat_eq
    rw [truncateBits_toNat hn h64 hpos, truncateBits_toNat hn h64 hpos, Nat.mod_mod]
  unfold emitIntCast
  cases av with
  | bool bv =>
    dsimp only [AValRelV1, ValRelV1, AVal.eval, AVal.toTup, vals] at hv
    subst hv
    cases dstTy with
    | int wd sd nd =>
      rcases hdwf with ⟨hnd, hdcases⟩
      dsimp only [ATy.toMirTy, evalIntToIntCast, intLikeBits] at hcast
      simp only [Except.ok.injEq] at hcast; subst hcast
      unfold letOp1 wp Op.wp OpCode.wp vals
      apply hk
      refine ⟨⟨wd, sd, truncateBits wd (BitVec.ofNat 128 (if bv.val then 1 else 0))⟩,
        rfl, rfl, rfl, htruncWf wd sd nd _ hnd (by omega) (by omega), ?_⟩
      dsimp only [AVal.eval, AVal.toTup, vals]
      apply BitVec.eq_of_toNat_eq
      change (BitVec.ofNat nd (Bool.toNat bv.val)).toNat = _
      rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, truncateBits_toNat hnd (by omega) (by omega),
        BitVec.toNat_ofNat]
      cases hb : bv.val <;> simp
    | char =>
      dsimp only [ATy.toMirTy, evalIntToIntCast, intLikeBits] at hcast
      have hle : (if bv.val then 1 else 0) ≤ 255 := by cases hb : bv.val <;> simp
      have hble : Nat.ble (if bv.val then 1 else 0) 255 = true := Nat.ble_eq.mpr hle
      simp only [hble, ↓reduceIte, Except.ok.injEq] at hcast; subst hcast
      unfold letOp1 wp Op.wp OpCode.wp vals
      apply hk
      refine ⟨Char.ofNat (if bv.val then 1 else 0), rfl, ?_⟩
      change BitVec.ofNat 32 (Bool.toNat bv.val) = _
      rw [char_ofNat_toNat_le_255 hle]
      cases hb : bv.val <;> simp
    | _ => simp [ATy.toMirTy, evalIntToIntCast, intLikeBits] at hcast
  | int iv =>
    rename_i ws ss ns
    rcases hswf with ⟨hns, hscases⟩
    have hs64 : ns ≤ 64 := by omega
    have hspos : 0 < ns := by omega
    dsimp only [AValRelV1, ValRelV1, AVal.eval, AVal.toTup, vals] at hv
    rcases hv with ⟨sv, rfl, rfl, rfl, hsvwf, hiv⟩
    change iv.val = BitVec.ofNat ns sv.bits.toNat at hiv
    have hltSv : sv.bits.toNat < 2 ^ ns := scalarVal_wf_toNat_lt hns hs64 hspos hsvwf
    have htrSv : sv.bits.toNat = iv.val.toNat := by
      rw [hiv, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hltSv]
    have hlike : intLikeBits (.scalar sv) =
        some (if sv.signed then (BitVec.ofInt 128 iv.val.toInt).toNat else iv.val.toNat) := by
      dsimp only [intLikeBits]
      cases hs : sv.signed with
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte, truncateBits_toNat hns hs64 hspos, hiv,
          BitVec.toNat_ofNat]
      | true =>
        simp only [↓reduceIte, bvOfInt_eq_ofInt, decodeScalar_signed hns hs64 hspos hs, ← hiv]
    cases dstTy with
    | int wd sd nd =>
      rcases hdwf with ⟨hnd, hdcases⟩
      have hd64 : nd ≤ 64 := by omega
      have hdpos : 0 < nd := by omega
      dsimp only [ATy.toMirTy, evalIntToIntCast] at hcast
      rw [hlike] at hcast
      simp only [Except.ok.injEq] at hcast; subst hcast
      have hresEq : ∀ (r : Arg QVal (.bits nd)),
          r.val = (if sv.signed then iv.val.signExtend nd else iv.val.setWidth nd) →
          AValRelV1 (.int wd sd nd)
            (.scalar ⟨wd, sd, truncateBits wd (BitVec.ofNat 128
              (if sv.signed then (BitVec.ofInt 128 iv.val.toInt).toNat else iv.val.toNat))⟩)
            (.int r) := by
        intro r hr
        refine ⟨_, rfl, rfl, rfl, htruncWf wd sd nd _ hnd hd64 hdpos, ?_⟩
        dsimp only [AVal.eval, AVal.toTup, vals]
        rw [hr, truncateBits_toNat hnd hd64 hdpos, BitVec.toNat_ofNat]
        cases sv.signed with
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte]
          apply BitVec.eq_of_toNat_eq
          have h128 : 2 ^ ns ≤ 2 ^ 128 := Nat.pow_le_pow_right (by omega) (by omega)
          rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat, Nat.mod_mod,
            Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le iv.val.isLt h128)]
        | true =>
          simp only [↓reduceIte]
          rw [Nat.mod_eq_of_lt (BitVec.isLt _)]
          exact (signExtend_cast_equiv hd64 iv.val).symm
      by_cases heq : ns = nd
      · subst heq
        simp only [↓reduceDIte]
        apply hk
        exact hresEq iv (by cases sv.signed <;> simp)
      · simp only [heq, ↓reduceDIte]
        by_cases hlt : ns < nd
        · simp only [hlt, ↓reduceIte]
          cases hs' : sv.signed with
          | false =>
            unfold letOp1 wp Op.wp OpCode.wp vals
            refine ⟨by omega, hk _ (hresEq _ (by rw [hs']; rfl))⟩
          | true =>
            unfold letOp1 wp Op.wp OpCode.wp vals
            refine ⟨by omega, hk _ (hresEq _ (by rw [hs']; rfl))⟩
        · simp only [hlt, ↓reduceIte]
          unfold letOp1 wp Op.wp OpCode.wp vals
          refine ⟨by omega, hk _ (hresEq _ (by
            cases hs' : sv.signed
            · simp [Arg.val]
            · simp only [↓reduceIte, Arg.val]
              exact (BitVec.signExtend_eq_setWidth_of_le iv.val (by omega)).symm))⟩
    | char =>
      dsimp only [ATy.toMirTy, evalIntToIntCast] at hcast
      rw [hlike] at hcast
      dsimp only at hcast
      by_cases hleB : Nat.ble
          (if sv.signed then (BitVec.ofInt 128 iv.val.toInt).toNat else iv.val.toNat) 255 = true
      · rw [ite_eq_left hleB] at hcast
        simp only [Except.ok.injEq] at hcast; subst hcast
        have hle : (if sv.signed then (BitVec.ofInt 128 iv.val.toInt).toNat else iv.val.toNat) ≤
            255 := Nat.ble_eq.mp hleB
        have hbitsEq : iv.val.toNat =
            (if sv.signed then (BitVec.ofInt 128 iv.val.toInt).toNat else iv.val.toNat) := by
          cases hs' : sv.signed with
          | false => rfl
          | true =>
            rw [hs'] at hle
            simp only [↓reduceIte] at hle ⊢
            have hse := trunc_signed_cast_equiv (m := ns) (n := ns) hs64 (Nat.le_refl _) iv.val
            have htn := congrArg BitVec.toNat hse
            have h256 : 256 ≤ 2 ^ ns := by
              rcases hscases with rfl | rfl | rfl | rfl <;> decide
            have hltNs : (BitVec.ofInt 128 iv.val.toInt).toNat < 2 ^ ns :=
              Nat.lt_of_le_of_lt hle (by omega)
            rw [BitVec.toNat_ofNat, BitVec.toNat_setWidth, Nat.mod_eq_of_lt iv.val.isLt,
              Nat.mod_mod, Nat.mod_eq_of_lt hltNs] at htn
            exact htn.symm
        have hmk : ∀ (r : Arg QVal i32), r.val = iv.val.setWidth 32 →
            AValRelV1 .char (.char (Char.ofNat
              (if sv.signed then (BitVec.ofInt 128 iv.val.toInt).toNat else iv.val.toNat)))
              (.char r) := by
          intro r hr
          refine ⟨_, rfl, ?_⟩
          change r.val = _
          rw [hr, char_ofNat_toNat_le_255 hle, ← hbitsEq]
          apply BitVec.eq_of_toNat_eq
          rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
        by_cases heq : ns = 32
        · subst heq; simp only [↓reduceDIte]; apply hk; exact hmk iv (by simp)
        · simp only [heq, ↓reduceDIte]
          by_cases hlt : ns < 32
          · simp only [hlt, ↓reduceIte]
            unfold letOp1 wp Op.wp OpCode.wp vals
            exact ⟨by omega, hk _ (hmk _ rfl)⟩
          · simp only [hlt, ↓reduceIte]
            unfold letOp1 wp Op.wp OpCode.wp vals
            exact ⟨by omega, hk _ (hmk _ rfl)⟩
      · rw [ite_eq_right hleB] at hcast; cases hcast
    | _ =>
      dsimp only [ATy.toMirTy, evalIntToIntCast] at hcast
      rw [hlike] at hcast
      simp at hcast
  | char cv =>
    dsimp only [AValRelV1, ValRelV1, AVal.eval, AVal.toTup, vals] at hv
    rcases hv with ⟨c, rfl, hcv⟩
    have hcLt : c.toNat < 2 ^ 32 := by
      have hv' := c.valid; change c.val.toNat < 2 ^ 32; unfold Nat.isValidChar at hv'; omega
    have hcvNat : cv.val.toNat = c.toNat := by
      rw [hcv, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hcLt]
    cases dstTy with
    | int wd sd nd =>
      rcases hdwf with ⟨hnd, hdcases⟩
      have hd64 : nd ≤ 64 := by omega
      have hdpos : 0 < nd := by omega
      dsimp only [ATy.toMirTy, evalIntToIntCast, intLikeBits] at hcast
      simp only [Except.ok.injEq] at hcast; subst hcast
      have hmk : ∀ (r : Arg QVal (.bits nd)), r.val = cv.val.setWidth nd →
          AValRelV1 (.int wd sd nd)
            (.scalar ⟨wd, sd, truncateBits wd (BitVec.ofNat 128 c.toNat)⟩) (.int r) := by
        intro r hr
        refine ⟨_, rfl, rfl, rfl, htruncWf wd sd nd _ hnd hd64 hdpos, ?_⟩
        dsimp only [AVal.eval, AVal.toTup, vals]
        rw [hr, truncateBits_toNat hnd hd64 hdpos, BitVec.toNat_ofNat]
        apply BitVec.eq_of_toNat_eq
        have h128 : 2 ^ 32 ≤ 2 ^ 128 := by decide
        rw [BitVec.toNat_setWidth, hcvNat, BitVec.toNat_ofNat, Nat.mod_mod,
          Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le hcLt h128)]
      by_cases heq : 32 = nd
      · subst heq; simp only [↓reduceDIte]; apply hk; exact hmk cv (by simp)
      · simp only [heq, ↓reduceDIte]
        by_cases hlt : 32 < nd
        · simp only [hlt, ↓reduceIte]
          unfold letOp1 wp Op.wp OpCode.wp vals
          exact ⟨by omega, hk _ (hmk _ rfl)⟩
        · simp only [hlt, ↓reduceIte]
          unfold letOp1 wp Op.wp OpCode.wp vals
          exact ⟨by omega, hk _ (hmk _ rfl)⟩
    | char =>
      dsimp only [ATy.toMirTy, evalIntToIntCast, intLikeBits] at hcast
      cases hleB : Nat.ble c.toNat 255 with
      | false => simp [hleB] at hcast
      | true =>
        simp only [hleB, ↓reduceIte, Except.ok.injEq] at hcast; subst hcast
        apply hk
        refine ⟨Char.ofNat c.toNat, rfl, ?_⟩
        change cv.val = BitVec.ofNat 32 (Char.ofNat c.toNat).toNat
        rw [char_ofNat_toNat_le_255 (Nat.ble_eq.mp hleB), hcv]
    | _ => simp [ATy.toMirTy, evalIntToIntCast, intLikeBits] at hcast
  | unit =>
    dsimp only [AValRelV1, ValRelV1, AVal.eval, AVal.toTup, vals] at hv
    subst hv; simp [evalIntToIntCast, intLikeBits] at hcast
  | ordering _ =>
    dsimp only [AValRelV1, ValRelV1, AVal.eval, AVal.toTup, vals] at hv
    rcases hv with ⟨_, rfl, _⟩; simp [evalIntToIntCast, intLikeBits] at hcast
  | enumZst =>
    dsimp only [AValRelV1, ValRelV1, AVal.eval, AVal.toTup, vals] at hv
    subst hv; simp [evalIntToIntCast, intLikeBits] at hcast
  | enumScalar _ =>
    dsimp only [AValRelV1, ValRelV1, AVal.eval, AVal.toTup, vals] at hv
    rcases hv with ⟨_, _, rfl, _, _⟩; simp [evalIntToIntCast, intLikeBits] at hcast
  | ovPair _ _ =>
    dsimp only [AValRelV1, ValRelV1, AVal.eval, AVal.toTup, vals] at hv
    rcases hv with ⟨_, rfl, _, _, _, _⟩; simp [evalIntToIntCast, intLikeBits] at hcast
  | sliceRef _ _ =>
    exact False.elim hv

private theorem bv_ofInt_bmod {n : Nat} (z : Int) :
    BitVec.ofInt n (z.bmod (2 ^ n)) = BitVec.ofInt n z := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ofInt, BitVec.toNat_ofInt, Int.bmod_emod]

private theorem evalArithOp_int_bounds {n : Nat} (h64 : n ≤ 64) (hpos : 0 < n) (s : Bool)
    (a b : BitVec n) :
    let l : Int := if s then a.toInt else (a.toNat : Int)
    let r : Int := if s then b.toInt else (b.toNat : Int)
    (s = false →
      0 ≤ l + r ∧ l + r < (2 ^ 128 : Int) ∧
      0 ≤ l * r ∧ l * r < (2 ^ 128 : Int)) ∧
    (s = true →
      -(2 ^ 127 : Int) ≤ l + r ∧ l + r < (2 ^ 127 : Int) ∧
      -(2 ^ 127 : Int) ≤ l - r ∧ l - r < (2 ^ 127 : Int) ∧
      -(2 ^ 127 : Int) ≤ l * r ∧ l * r < (2 ^ 127 : Int)) := by
  have hpow64 : 2 ^ n ≤ 2 ^ 64 := Nat.pow_le_pow_right (by omega) h64
  have hpow63 : 2 ^ (n - 1) ≤ 2 ^ 63 := Nat.pow_le_pow_right (by omega) (by omega)
  constructor
  · intro hs; subst hs
    simp only [Bool.false_eq_true, ↓reduceIte]
    have ha : a.toNat < 2 ^ 64 := Nat.lt_of_lt_of_le a.isLt hpow64
    have hb : b.toNat < 2 ^ 64 := Nat.lt_of_lt_of_le b.isLt hpow64
    have hmul : a.toNat * b.toNat < 2 ^ 64 * 2 ^ 64 := Nat.mul_lt_mul'' ha hb
    have h2 : (2 ^ 64 * 2 ^ 64 : Nat) = 2 ^ 128 := by decide
    have h2_128 : (2 ^ 128 : Int) = ((2 ^ 128 : Nat) : Int) := (Int.natCast_pow 2 128).symm
    have hm2 : ((a.toNat * b.toNat : Nat) : Int) < (2 ^ 128 : Int) := by
      rw [h2_128]; omega
    refine ⟨by omega, by omega, by rw [← Int.natCast_mul]; omega, ?_⟩
    rw [← Int.natCast_mul]; exact hm2
  · intro hs; subst hs
    simp only [↓reduceIte]
    have ha1 : -(2 ^ (n - 1) : Int) ≤ a.toInt := BitVec.le_toInt a
    have ha2 : a.toInt < (2 ^ (n - 1) : Int) := BitVec.toInt_lt
    have hb1 : -(2 ^ (n - 1) : Int) ≤ b.toInt := BitVec.le_toInt b
    have hb2 : b.toInt < (2 ^ (n - 1) : Int) := BitVec.toInt_lt
    have hM : (2 ^ (n - 1) : Int) ≤ (2 ^ 63 : Int) := by
      have h1 : (2 ^ (n - 1) : Int) = ((2 ^ (n - 1) : Nat) : Int) :=
        (Int.natCast_pow 2 (n - 1)).symm
      have h2 : (2 ^ 63 : Int) = ((2 ^ 63 : Nat) : Int) := (Int.natCast_pow 2 63).symm
      omega
    have habsA : a.toInt.natAbs ≤ 2 ^ 63 := by
      have : (2 ^ 63 : Int) = ((2 ^ 63 : Nat) : Int) := (Int.natCast_pow 2 63).symm
      omega
    have habsB : b.toInt.natAbs ≤ 2 ^ 63 := by
      have : (2 ^ 63 : Int) = ((2 ^ 63 : Nat) : Int) := (Int.natCast_pow 2 63).symm
      omega
    have hmulAbs : (a.toInt * b.toInt).natAbs ≤ 2 ^ 63 * 2 ^ 63 := by
      rw [Int.natAbs_mul]; exact Nat.mul_le_mul habsA habsB
    have h126 : (2 ^ 63 * 2 ^ 63 : Nat) < 2 ^ 127 := by decide
    have h127 : ((2 ^ 127 : Nat) : Int) = (2 ^ 127 : Int) := Int.natCast_pow 2 127
    refine ⟨by omega, by omega, by omega, by omega, ?_, ?_⟩ <;> omega

private theorem evalArithOp_sound_res {op : BinOp} {w : IntWidth} {s : Bool} {n : Nat}
    {a b : BitVec n} {res : MVal} (hn : w.bitWidth = n) (h64 : n ≤ 64) (hpos : 0 < n)
    (heval : evalArithOp op w s (if s then a.toInt else (a.toNat : Int))
      (if s then b.toInt else (b.toNat : Int)) = .ok res) :
    match op with
    | .add | .addUnchecked =>
      ∃ sv, res = .scalar sv ∧ sv.width = w ∧ sv.signed = s ∧ sv.wf = true ∧
        a + b = BitVec.ofNat n sv.bits.toNat
    | .sub | .subUnchecked =>
      ∃ sv, res = .scalar sv ∧ sv.width = w ∧ sv.signed = s ∧ sv.wf = true ∧
        a - b = BitVec.ofNat n sv.bits.toNat
    | .mul | .mulUnchecked =>
      ∃ sv, res = .scalar sv ∧ sv.width = w ∧ sv.signed = s ∧ sv.wf = true ∧
        a * b = BitVec.ofNat n sv.bits.toNat
    | .div =>
      (if s then sdivDefined a b = true else b ≠ 0#n) ∧
      ∃ sv, res = .scalar sv ∧ sv.width = w ∧ sv.signed = s ∧ sv.wf = true ∧
        (if s then a.sdiv b else a / b) = BitVec.ofNat n sv.bits.toNat
    | .rem =>
      (if s then sdivDefined a b = true else b ≠ 0#n) ∧
      ∃ sv, res = .scalar sv ∧ sv.width = w ∧ sv.signed = s ∧ sv.wf = true ∧
        (if s then a.srem b else a % b) = BitVec.ofNat n sv.bits.toNat
    | .addWithOverflow =>
      ∃ sv ov, res = .tuple [.scalar sv, .bool ov] ∧ sv.width = w ∧ sv.signed = s ∧
        sv.wf = true ∧ a + b = BitVec.ofNat n sv.bits.toNat ∧
        ov = (if s then ((a ^^^ (a + b)) &&& (b ^^^ (a + b))).slt 0#n
              else decide (2 ^ n ≤ a.toNat + b.toNat))
    | .subWithOverflow =>
      ∃ sv ov, res = .tuple [.scalar sv, .bool ov] ∧ sv.width = w ∧ sv.signed = s ∧
        sv.wf = true ∧ a - b = BitVec.ofNat n sv.bits.toNat ∧
        ov = (if s then ((a ^^^ b) &&& (a ^^^ (a - b))).slt 0#n
              else decide (a.toNat < b.toNat))
    | .mulWithOverflow =>
      ∃ sv ov, res = .tuple [.scalar sv, .bool ov] ∧ sv.width = w ∧ sv.signed = s ∧
        sv.wf = true ∧ a * b = BitVec.ofNat n sv.bits.toNat ∧
        ov = (if s then decide ((BitVec.ofInt (n + n) (a.toInt * b.toInt)).extractLsb' n n ≠
                (a * b).sshiftRight (n - 1))
              else decide (BitVec.ofNat n (a.toNat * b.toNat / 2 ^ n) ≠ 0#n))
    | _ => False := by
  have ⟨huB, hsB⟩ := evalArithOp_int_bounds h64 hpos s a b
  unfold evalArithOp at heval
  cases op <;> simp only [BinOp.isUnchecked, BinOp.isOverflowing, Bool.false_eq_true, ↓reduceIte,
    Bool.false_and, Bool.and_false, Bool.true_and, Bool.and_true] at heval ⊢
  case add =>
    cases htr : truncateScalar w s _ with
    | error _ => rw [htr] at heval; cases heval
    | ok p =>
      rcases p with ⟨sv, lossy⟩
      rw [htr] at heval; simp only [Except.ok.injEq] at heval; subst heval
      have ⟨hw, hs, hwf, hbits, _, _⟩ := truncateScalar_ok_spec hn h64 hpos htr
      refine ⟨sv, rfl, hw, hs, hwf, ?_⟩
      rw [hbits]; cases s with
      | false => exact (ofInt_add_nat a b).symm
      | true => exact (ofInt_add_int a b).symm
  case addUnchecked =>
    cases htr : truncateScalar w s _ with
    | error _ => rw [htr] at heval; cases heval
    | ok p =>
      rcases p with ⟨sv, lossy⟩
      rw [htr] at heval; dsimp only at heval
      have heqOk : Val.scalar sv = res := by
        cases hcond : ((if s then decide ((if s then a.toInt else ↑a.toNat) +
            (if s then b.toInt else ↑b.toNat) < -2 ^ 127) ||
            decide ((if s then a.toInt else ↑a.toNat) + (if s then b.toInt else ↑b.toNat) ≥ 2 ^ 127)
          else decide ((if s then a.toInt else ↑a.toNat) + (if s then b.toInt else ↑b.toNat) < 0) ||
            decide ((if s then a.toInt else ↑a.toNat) +
              (if s then b.toInt else ↑b.toNat) ≥ 2 ^ 128)) ||
            lossy)
        · rw [hcond] at heval; simp only [Bool.false_eq_true, ↓reduceIte, Except.ok.injEq] at heval
          exact heval
        · rw [hcond] at heval; simp only [↓reduceIte] at heval; cases heval
      subst heqOk
      have ⟨hw, hs, hwf, hbits, _, _⟩ := truncateScalar_ok_spec hn h64 hpos htr
      refine ⟨sv, rfl, hw, hs, hwf, ?_⟩
      rw [hbits]; cases s with
      | false => exact (ofInt_add_nat a b).symm
      | true => exact (ofInt_add_int a b).symm
  case sub =>
    cases htr : truncateScalar w s _ with
    | error _ => rw [htr] at heval; cases heval
    | ok p =>
      rcases p with ⟨sv, lossy⟩
      rw [htr] at heval; simp only [Except.ok.injEq] at heval; subst heval
      have ⟨hw, hs, hwf, hbits, _, _⟩ := truncateScalar_ok_spec hn h64 hpos htr
      refine ⟨sv, rfl, hw, hs, hwf, ?_⟩
      rw [hbits]; cases s with
      | false => exact (ofInt_sub_nat a b).symm
      | true => exact (ofInt_sub_int a b).symm
  case subUnchecked =>
    cases htr : truncateScalar w s _ with
    | error _ => rw [htr] at heval; cases heval
    | ok p =>
      rcases p with ⟨sv, lossy⟩
      rw [htr] at heval; dsimp only at heval
      have heqOk : Val.scalar sv = res := by
        cases hcond : ((if s then decide ((if s then a.toInt else ↑a.toNat) -
            (if s then b.toInt else ↑b.toNat) < -2 ^ 127) ||
            decide ((if s then a.toInt else ↑a.toNat) - (if s then b.toInt else ↑b.toNat) ≥ 2 ^ 127)
          else decide ((if s then a.toInt else ↑a.toNat) - (if s then b.toInt else ↑b.toNat) < 0) ||
            decide ((if s then a.toInt else ↑a.toNat) -
              (if s then b.toInt else ↑b.toNat) ≥ 2 ^ 128)) ||
            lossy)
        · rw [hcond] at heval; simp only [Bool.false_eq_true, ↓reduceIte, Except.ok.injEq] at heval
          exact heval
        · rw [hcond] at heval; simp only [↓reduceIte] at heval; cases heval
      subst heqOk
      have ⟨hw, hs, hwf, hbits, _, _⟩ := truncateScalar_ok_spec hn h64 hpos htr
      refine ⟨sv, rfl, hw, hs, hwf, ?_⟩
      rw [hbits]; cases s with
      | false => exact (ofInt_sub_nat a b).symm
      | true => exact (ofInt_sub_int a b).symm
  case mul =>
    cases htr : truncateScalar w s _ with
    | error _ => rw [htr] at heval; cases heval
    | ok p =>
      rcases p with ⟨sv, lossy⟩
      rw [htr] at heval; simp only [Except.ok.injEq] at heval; subst heval
      have ⟨hw, hs, hwf, hbits, _, _⟩ := truncateScalar_ok_spec hn h64 hpos htr
      refine ⟨sv, rfl, hw, hs, hwf, ?_⟩
      rw [hbits]; cases s with
      | false => exact (ofInt_mul_nat a b).symm
      | true => exact (ofInt_mul_int a b).symm
  case mulUnchecked =>
    cases htr : truncateScalar w s _ with
    | error _ => rw [htr] at heval; cases heval
    | ok p =>
      rcases p with ⟨sv, lossy⟩
      rw [htr] at heval; dsimp only at heval
      have heqOk : Val.scalar sv = res := by
        cases hcond : ((if s then decide ((if s then a.toInt else ↑a.toNat) *
            (if s then b.toInt else ↑b.toNat) < -2 ^ 127) ||
            decide ((if s then a.toInt else ↑a.toNat) * (if s then b.toInt else ↑b.toNat) ≥ 2 ^ 127)
          else decide ((if s then a.toInt else ↑a.toNat) * (if s then b.toInt else ↑b.toNat) < 0) ||
            decide ((if s then a.toInt else ↑a.toNat) *
              (if s then b.toInt else ↑b.toNat) ≥ 2 ^ 128)) ||
            lossy)
        · rw [hcond] at heval; simp only [Bool.false_eq_true, ↓reduceIte, Except.ok.injEq] at heval
          exact heval
        · rw [hcond] at heval; simp only [↓reduceIte] at heval; cases heval
      subst heqOk
      have ⟨hw, hs, hwf, hbits, _, _⟩ := truncateScalar_ok_spec hn h64 hpos htr
      refine ⟨sv, rfl, hw, hs, hwf, ?_⟩
      rw [hbits]; cases s with
      | false => exact (ofInt_mul_nat a b).symm
      | true => exact (ofInt_mul_int a b).symm
  case div =>
    by_cases hr0 : ((if s then b.toInt else (b.toNat : Int)) == 0) = true
    · simp [hr0] at heval
    · simp only [hr0, Bool.false_eq_true, ↓reduceIte] at heval
      by_cases hmin : (s && ((if s then a.toInt else (a.toNat : Int)) == signedMinInt w &&
          (if s then b.toInt else (b.toNat : Int)) == Neg.neg 1)) = true
      · simp [hmin] at heval
      · simp only [hmin, Bool.false_eq_true, ↓reduceIte] at heval
        cases htr : truncateScalar w s _ with
        | error _ => rw [htr] at heval; cases heval
        | ok p =>
          rcases p with ⟨sv, lossy⟩
          rw [htr] at heval
          simp only [Except.ok.injEq] at heval; subst heval
          have ⟨hw, hs, hwf, hbits, _, _⟩ := truncateScalar_ok_spec hn h64 hpos htr
          cases s with
          | false =>
            simp only [Bool.false_eq_true, ↓reduceIte] at hr0 hbits ⊢
            have hbne : b ≠ 0#n := by
              intro h; subst h; exact hr0 (by simp)
            refine ⟨hbne, sv, rfl, hw, hs, hwf, ?_⟩
            rw [hbits, intTdiv_eq_tdiv]
            apply BitVec.eq_of_toNat_eq
            rw [BitVec.toNat_udiv, BitVec.toNat_ofInt]
            have htd : (a.toNat : Int).tdiv (b.toNat : Int) =
                ((a.toNat / b.toNat : Nat) : Int) := by
              rfl
            rw [htd, ← Int.natCast_emod, Int.toNat_natCast,
              Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.div_le_self _ _) a.isLt)]
          | true =>
            simp only [↓reduceIte, Bool.true_and] at hr0 hmin hbits ⊢
            have hb0 : b.toInt ≠ 0 := fun h => hr0 (beq_iff_eq.mpr h)
            have hnm : ¬(a.toInt = -(2 ^ (n - 1) : Int) ∧ b.toInt = -1) := by
              intro ⟨h1, h2⟩; apply hmin
              rw [signedMinInt_eq hn]; simp [h1, h2]
            refine ⟨sdivDefined_of_no_fault hpos a b hb0 hnm, sv, rfl, hw, hs, hwf, ?_⟩
            rw [hbits, intTdiv_eq_tdiv, ← @BitVec.ofInt_toInt n (a.sdiv b), BitVec.toInt_sdiv,
              bv_ofInt_bmod]
  case rem =>
    by_cases hr0 : ((if s then b.toInt else (b.toNat : Int)) == 0) = true
    · simp [hr0] at heval
    · simp only [hr0, Bool.false_eq_true, ↓reduceIte] at heval
      by_cases hmin : (s && ((if s then a.toInt else (a.toNat : Int)) == signedMinInt w &&
          (if s then b.toInt else (b.toNat : Int)) == Neg.neg 1)) = true
      · simp [hmin] at heval
      · simp only [hmin, Bool.false_eq_true, ↓reduceIte] at heval
        cases htr : truncateScalar w s _ with
        | error _ => rw [htr] at heval; cases heval
        | ok p =>
          rcases p with ⟨sv, lossy⟩
          rw [htr] at heval
          simp only [Except.ok.injEq] at heval; subst heval
          have ⟨hw, hs, hwf, hbits, _, _⟩ := truncateScalar_ok_spec hn h64 hpos htr
          cases s with
          | false =>
            simp only [Bool.false_eq_true, ↓reduceIte] at hr0 hbits ⊢
            have hbne : b ≠ 0#n := by
              intro h; subst h; exact hr0 (by simp)
            refine ⟨hbne, sv, rfl, hw, hs, hwf, ?_⟩
            rw [hbits, intTmod_eq_tmod]
            apply BitVec.eq_of_toNat_eq
            rw [BitVec.toNat_umod, BitVec.toNat_ofInt]
            have htm : (a.toNat : Int).tmod (b.toNat : Int) =
                ((a.toNat % b.toNat : Nat) : Int) := by
              rfl
            rw [htm, ← Int.natCast_emod, Int.toNat_natCast,
              Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.mod_le _ _) a.isLt)]
          | true =>
            simp only [↓reduceIte, Bool.true_and] at hr0 hmin hbits ⊢
            have hb0 : b.toInt ≠ 0 := fun h => hr0 (beq_iff_eq.mpr h)
            have hnm : ¬(a.toInt = -(2 ^ (n - 1) : Int) ∧ b.toInt = -1) := by
              intro ⟨h1, h2⟩; apply hmin
              rw [signedMinInt_eq hn]; simp [h1, h2]
            refine ⟨sdivDefined_of_no_fault hpos a b hb0 hnm, sv, rfl, hw, hs, hwf, ?_⟩
            rw [hbits, intTmod_eq_tmod, ← @BitVec.ofInt_toInt n (a.srem b), BitVec.toInt_srem]
  case addWithOverflow =>
    cases htr : truncateScalar w s _ with
    | error _ => rw [htr] at heval; cases heval
    | ok p =>
      rcases p with ⟨sv, lossy⟩
      rw [htr] at heval
      simp only [Except.ok.injEq] at heval; subst heval
      have ⟨hw, hs, hwf, hbits, hlu, hls⟩ := truncateScalar_ok_spec hn h64 hpos htr
      cases s with
      | false =>
        have ⟨hlo, hhi, _, _⟩ := huB rfl
        have hlu' := hlu rfl
        simp only [Bool.false_eq_true, ↓reduceIte] at hlo hhi hbits hlu' ⊢
        have hho : (decide ((a.toNat : Int) + (b.toNat : Int) < 0) ||
            decide ((a.toNat : Int) + (b.toNat : Int) ≥ (2 ^ 128 : Int))) = false := by
          rw [decide_eq_false (by omega), decide_eq_false (by omega)]; rfl
        refine ⟨sv, _, rfl, hw, hs, hwf, (ofInt_add_nat a b).symm.trans hbits.symm, ?_⟩
        rw [hho, Bool.false_or, hlu' hlo hhi]
        have h2n : (2 ^ n : Int) = ((2 ^ n : Nat) : Int) := (Int.natCast_pow 2 n).symm
        have h1 : ((a.toNat : Int) + (b.toNat : Int) < 0 ∨
            (2 ^ n : Int) ≤ (a.toNat : Int) + (b.toNat : Int)) ↔ 2 ^ n ≤ a.toNat + b.toNat := by
          rw [h2n]; omega
        by_cases hc : 2 ^ n ≤ a.toNat + b.toNat
        · simp [hc, h1.mpr hc]
        · simp [hc, show ¬((a.toNat : Int) + (b.toNat : Int) < 0 ∨
            (2 ^ n : Int) ≤ (a.toNat : Int) + (b.toNat : Int)) by intro hx; exact hc (h1.mp hx)]
      | true =>
        have ⟨hlo, hhi, _, _, _, _⟩ := hsB rfl
        have hls' := hls rfl
        simp only [↓reduceIte] at hlo hhi hbits hls' ⊢
        have hho : (decide (a.toInt + b.toInt < -(2 ^ 127 : Int)) ||
            decide (a.toInt + b.toInt ≥ (2 ^ 127 : Int))) = false := by
          rw [decide_eq_false (by omega), decide_eq_false (by omega)]; rfl
        refine ⟨sv, _, rfl, hw, hs, hwf, (ofInt_add_int a b).symm.trans hbits.symm, ?_⟩
        rw [hho, Bool.false_or, hls' hlo hhi, signed_add_overflow_iff hpos]
  case subWithOverflow =>
    cases htr : truncateScalar w s _ with
    | error _ => rw [htr] at heval; cases heval
    | ok p =>
      rcases p with ⟨sv, lossy⟩
      rw [htr] at heval
      simp only [Except.ok.injEq] at heval; subst heval
      have ⟨hw, hs, hwf, hbits, hlu, hls⟩ := truncateScalar_ok_spec hn h64 hpos htr
      cases s with
      | false =>
        have hlu' := hlu rfl
        simp only [Bool.false_eq_true, ↓reduceIte] at hbits hlu' ⊢
        refine ⟨sv, _, rfl, hw, hs, hwf, (ofInt_sub_nat a b).symm.trans hbits.symm, ?_⟩
        have ha := a.isLt; have hb := b.isLt
        have h2 : 2 ^ n ≤ 2 ^ 128 := Nat.pow_le_pow_right (by omega) (by omega)
        by_cases hlt : a.toNat < b.toNat
        · have hneg : (a.toNat : Int) - (b.toNat : Int) < 0 := by omega
          simp [hlt, hneg]
        · have hge : 0 ≤ (a.toNat : Int) - (b.toNat : Int) := by omega
          have h2_128 : (2 ^ 128 : Int) = ((2 ^ 128 : Nat) : Int) := (Int.natCast_pow 2 128).symm
          have h2n : (2 ^ n : Int) = ((2 ^ n : Nat) : Int) := (Int.natCast_pow 2 n).symm
          have hhi : (a.toNat : Int) - (b.toNat : Int) < (2 ^ 128 : Int) := by rw [h2_128]; omega
          have hltN : (a.toNat : Int) - (b.toNat : Int) < (2 ^ n : Int) := by rw [h2n]; omega
          have hho : (decide ((a.toNat : Int) - (b.toNat : Int) < 0) ||
              decide ((a.toNat : Int) - (b.toNat : Int) ≥ (2 ^ 128 : Int))) = false := by
            rw [decide_eq_false (by omega), decide_eq_false (by omega)]; rfl
          rw [hho, Bool.false_or, hlu' hge hhi]
          rw [decide_eq_false hlt, decide_eq_false (by omega)]
      | true =>
        have ⟨_, _, hlo, hhi, _, _⟩ := hsB rfl
        have hls' := hls rfl
        simp only [↓reduceIte] at hlo hhi hbits hls' ⊢
        have hho : (decide (a.toInt - b.toInt < -(2 ^ 127 : Int)) ||
            decide (a.toInt - b.toInt ≥ (2 ^ 127 : Int))) = false := by
          rw [decide_eq_false (by omega), decide_eq_false (by omega)]; rfl
        refine ⟨sv, _, rfl, hw, hs, hwf, (ofInt_sub_int a b).symm.trans hbits.symm, ?_⟩
        rw [hho, Bool.false_or, hls' hlo hhi, signed_sub_overflow_iff hpos]
  case mulWithOverflow =>
    cases htr : truncateScalar w s _ with
    | error _ => rw [htr] at heval; cases heval
    | ok p =>
      rcases p with ⟨sv, lossy⟩
      rw [htr] at heval
      simp only [Except.ok.injEq] at heval; subst heval
      have ⟨hw, hs, hwf, hbits, hlu, hls⟩ := truncateScalar_ok_spec hn h64 hpos htr
      cases s with
      | false =>
        have ⟨_, _, hlo, hhi⟩ := huB rfl
        have hlu' := hlu rfl
        simp only [Bool.false_eq_true, ↓reduceIte] at hlo hhi hbits hlu' ⊢
        have hho : (decide ((a.toNat : Int) * (b.toNat : Int) < 0) ||
            decide ((a.toNat : Int) * (b.toNat : Int) ≥ (2 ^ 128 : Int))) = false := by
          rw [decide_eq_false (by omega), decide_eq_false (by omega)]; rfl
        refine ⟨sv, _, rfl, hw, hs, hwf, (ofInt_mul_nat a b).symm.trans hbits.symm, ?_⟩
        rw [hho, Bool.false_or, hlu' hlo hhi, umulw_hi_ne_zero_iff]
      | true =>
        have ⟨_, _, _, _, hlo, hhi⟩ := hsB rfl
        have hls' := hls rfl
        simp only [↓reduceIte] at hlo hhi hbits hls' ⊢
        have hho : (decide (a.toInt * b.toInt < -(2 ^ 127 : Int)) ||
            decide (a.toInt * b.toInt ≥ (2 ^ 127 : Int))) = false := by
          rw [decide_eq_false (by omega), decide_eq_false (by omega)]; rfl
        refine ⟨sv, _, rfl, hw, hs, hwf, (ofInt_mul_int a b).symm.trans hbits.symm, ?_⟩
        rw [hho, Bool.false_or, hls' hlo hhi, signed_mul_overflow_iff hpos]
  all_goals simp at heval

private theorem emitIntBinOp_wp {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {op : BinOp} {w : IntWidth} {s : Bool} {n : Nat}
    (hn : w.bitWidth = n) (hnc : n = 8 ∨ n = 16 ∨ n = 32 ∨ n = 64)
    (hns : op.isShift = false)
    {a b : Arg QVal (.bits n)} {sl sr : ScalarVal}
    (hlw : sl.width = w) (hls : sl.signed = s) (_hlwf : sl.wf = true)
    (hla : a.val = BitVec.ofNat n sl.bits.toNat)
    (hrw : sr.width = w) (hrs : sr.signed = s) (_hrwf : sr.wf = true)
    (hrb : b.val = BitVec.ofNat n sr.bits.toNat)
    {dstTy : ATy} (hdwf : dstTy.wf) {res : MVal}
    (heval : evalBinOp op (.scalar sl) (.scalar sr) = .ok res)
    (hchk : checkVal res dstTy.toMirTy = true)
    {k : AVal QVal dstTy → Expr QVal Cont rs}
    (hk : ∀ av', AValRelV1 dstTy res av' → wp Γ Q X (k av') m) :
    wp Γ Q X (emitIntBinOp op w s n a b dstTy k) m := by
  have h64 : n ≤ 64 := by omega
  have hpos : 0 < n := by omega
  have hdecL : decodeScalar sl = if s then a.val.toInt else (a.val.toNat : Int) := by
    cases hs : s with
    | false =>
      rw [decodeScalar_unsigned (hlw ▸ hn) h64 hpos (hls.trans hs), ← hla]; rfl
    | true =>
      rw [decodeScalar_signed (hlw ▸ hn) h64 hpos (hls.trans hs), ← hla]; rfl
  have hdecR : decodeScalar sr = if s then b.val.toInt else (b.val.toNat : Int) := by
    cases hs : s with
    | false =>
      rw [decodeScalar_unsigned (hrw ▸ hn) h64 hpos (hrs.trans hs), ← hrb]; rfl
    | true =>
      rw [decodeScalar_signed (hrw ▸ hn) h64 hpos (hrs.trans hs), ← hrb]; rfl
  dsimp only [evalBinOp] at heval
  rw [hns, hlw, hls, hrw, hrs, ← intWidthEq_eq_beq, intWidthEq_iff.mpr rfl] at heval
  simp only [beq_self_eq_true, Bool.and_self, Bool.not_true, Bool.false_eq_true,
    ↓reduceIte] at heval
  rw [hdecL, hdecR] at heval
  have hdstInt : ∀ {sv : ScalarVal}, res = .scalar sv → sv.width = w → sv.signed = s →
      sv.wf = true → dstTy = .int w s n := by
    intro sv hr hsw hss hswf
    subst hr
    unfold checkVal Val.ty? at hchk
    simp only [hswf, ↓reduceIte, hsw, hss] at hchk
    exact (aty_eq_of_mirTy_beq (x := .int w s n) ⟨hn, hnc⟩ hdwf hchk).symm
  have hdstOv : ∀ {sv : ScalarVal} {ov : Bool}, res = .tuple [.scalar sv, .bool ov] →
      sv.width = w → sv.signed = s → sv.wf = true → dstTy = .ovPair w s n := by
    intro sv ov hr hsw hss hswf
    subst hr
    unfold checkVal Val.ty? at hchk
    simp only [hswf, ↓reduceIte, hsw, hss] at hchk
    exact (aty_eq_of_mirTy_beq (x := .ovPair w s n) ⟨hn, hnc⟩ hdwf hchk).symm
  have hdstBool : ∀ {bv : Bool}, res = .bool bv → dstTy = .bool := by
    intro bv hr; subst hr
    unfold checkVal Val.ty? at hchk
    exact (aty_eq_of_mirTy_beq (x := .bool) trivial hdwf hchk).symm
  have hdstOrd : ∀ {o : OrderingVal}, res = .ordering o → dstTy = .ordering := by
    intro o hr; subst hr
    unfold checkVal Val.ty? at hchk
    exact (aty_eq_of_mirTy_beq (x := .ordering) trivial hdwf hchk).symm
  cases op with
  | add | addUnchecked | sub | subUnchecked | mul | mulUnchecked =>
    have har := evalArithOp_sound_res hn h64 hpos heval
    rcases har with ⟨sv, hr, hsw, hss, hswf, hbits⟩
    have hd := hdstInt hr hsw hss hswf
    subst hd; subst hr
    dsimp only [emitIntBinOp]
    have hcond : (intWidthEq w w && (s == s) && (n == n)) = true := by
      simp [intWidthEq_iff]
    rw [dite_eq_left hcond]
    unfold letOp2 wp Op.wp OpCode.wp vals
    exact hk _ ⟨sv, rfl, hsw, hss, hswf, hbits⟩
  | div | rem =>
    have har := evalArithOp_sound_res hn h64 hpos heval
    rcases har with ⟨hdef, sv, hr, hsw, hss, hswf, hbits⟩
    have hd := hdstInt hr hsw hss hswf
    subst hd; subst hr
    dsimp only [emitIntBinOp]
    have hcond : (intWidthEq w w && (s == s) && (n == n)) = true := by
      simp [intWidthEq_iff]
    rw [dite_eq_left hcond]
    cases s with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at hdef hbits ⊢
      unfold letOp2 wp Op.wp OpCode.wp vals
      exact ⟨hdef, hk _ ⟨sv, rfl, hsw, hss, hswf, hbits⟩⟩
    | true =>
      simp only [↓reduceIte] at hdef hbits ⊢
      unfold letOp2 wp Op.wp OpCode.wp vals
      exact ⟨hdef, hk _ ⟨sv, rfl, hsw, hss, hswf, hbits⟩⟩
  | bitAnd | bitOr | bitXor =>
    simp only [Except.ok.injEq] at heval
    have hbwf : ∀ x : BitVec 128, ScalarVal.wf ⟨w, s, truncateBits w x⟩ = true := fun x => by
      unfold ScalarVal.wf
      apply beq_iff_eq.mpr
      apply BitVec.eq_of_toNat_eq
      rw [truncateBits_toNat hn h64 hpos, truncateBits_toNat hn h64 hpos, Nat.mod_mod]
    have hd := hdstInt heval.symm rfl rfl (hbwf _)
    subst hd
    dsimp only [emitIntBinOp]
    have hcond : (intWidthEq w w && (s == s) && (n == n)) = true := by
      simp [intWidthEq_iff]
    rw [dite_eq_left hcond]
    dsimp only [letOp2, wp, Op.wp, OpCode.wp, op2, vals, lift2]
    apply hk
    refine ⟨_, heval.symm, rfl, rfl, hbwf _, ?_⟩
    dsimp only [AVal.eval, AVal.toTup, vals]
    rw [truncateBits_toNat hn h64 hpos, hla, hrb, truncateBits_eq_ofNat hn h64 hpos,
      truncateBits_eq_ofNat hn h64 hpos]
    first
      | (change BitVec.ofNat n sl.bits.toNat &&& BitVec.ofNat n sr.bits.toNat = _
         rw [← bvAnd_ofNat h64 sl.bits sr.bits]
         apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_ofNat])
      | (change BitVec.ofNat n sl.bits.toNat ||| BitVec.ofNat n sr.bits.toNat = _
         rw [← bvOr_ofNat h64 sl.bits sr.bits]
         apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_ofNat])
      | (change BitVec.ofNat n sl.bits.toNat ^^^ BitVec.ofNat n sr.bits.toNat = _
         rw [← bvXor_ofNat h64 sl.bits sr.bits]
         apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_ofNat])
  | eq | ne | lt | le | gt | ge =>
    simp only [Except.ok.injEq] at heval
    have hd := hdstBool heval.symm
    subst hd
    cases a with
    | var av | imm av =>
      cases b with
      | var bv | imm bv =>
        all_goals
          dsimp only [emitIntBinOp, letOp2, wp, Op.wp, OpCode.wp, op2, vals, Ty.hasFloat,
            Bool.false_eq_true, ↓reduceIte, liftCmp, Arg.val]
          apply hk
          dsimp only [AValRelV1, ValRelV1, AVal.eval, AVal.toTup, vals, Arg.val] at heval ⊢
          rw [← heval]
          congr 1
          cases s with
          | false =>
            dsimp only [Bool.false_eq_true, ↓reduceIte, CmpOp.evalBits]
            try simp only [BitVec.ult_eq_decide, BitVec.ule_eq_decide]
            first
              | (by_cases h : av = bv
                 · subst h; simp
                 · have hn' : av.toNat ≠ bv.toNat := fun h' => h (BitVec.eq_of_toNat_eq h')
                   have hneI : ¬((av.toNat : Int) = (bv.toNat : Int)) := by omega
                   simp [h, hneI])
              | (by_cases h : av.toNat < bv.toNat <;>
                  simp [h, show ((av.toNat : Int) < (bv.toNat : Int)) ↔ av.toNat < bv.toNat
                    by omega])
              | (by_cases h : av.toNat ≤ bv.toNat <;>
                  simp [h, show ((av.toNat : Int) ≤ (bv.toNat : Int)) ↔ av.toNat ≤ bv.toNat
                    by omega])
              | (by_cases h : bv.toNat < av.toNat <;>
                  simp [h, show ((av.toNat : Int) > (bv.toNat : Int)) ↔ bv.toNat < av.toNat
                    by omega])
              | (by_cases h : bv.toNat ≤ av.toNat <;>
                  simp [h, show ((av.toNat : Int) ≥ (bv.toNat : Int)) ↔ bv.toNat ≤ av.toNat
                    by omega])
          | true =>
            dsimp only [↓reduceIte, CmpOp.evalBits]
            try simp only [BitVec.slt_eq_decide, BitVec.sle_eq_decide]
            first
              | (by_cases h : av = bv
                 · subst h; simp
                 · have hn' : av.toInt ≠ bv.toInt := fun h' => h (BitVec.eq_of_toInt_eq h')
                   simp [h, hn'])
              | simp
              | (by_cases h : bv.toInt < av.toInt <;>
                  simp [h, show (av.toInt > bv.toInt) ↔ bv.toInt < av.toInt by omega])
              | (by_cases h : bv.toInt ≤ av.toInt <;>
                  simp [h, show (av.toInt ≥ bv.toInt) ↔ bv.toInt ≤ av.toInt by omega])
  | cmp =>
    simp only [Except.ok.injEq] at heval
    have hd := hdstOrd heval.symm
    subst hd
    dsimp only [emitIntBinOp]
    refine emitCmpOrdering_wp fun r hr => hk (.ordering r) ⟨_, heval.symm, hr⟩
  | addWithOverflow =>
    have har := evalArithOp_sound_res hn h64 hpos heval
    rcases har with ⟨sv, ov, hr, hsw, hss, hswf, hbits, hov⟩
    have hd := hdstOv hr hsw hss hswf
    subst hd; subst hr
    dsimp only [emitIntBinOp]
    have hcond : (intWidthEq w w && (s == s) && (n == n)) = true := by simp [intWidthEq_iff]
    rw [dite_eq_left hcond]
    dsimp only [emitAddOv]
    cases s with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at hov ⊢
      dsimp only [letOp3_2, wp, Op.wp, OpCode.wp, op3, vals, Bool.toNat_false, Nat.add_zero]
      have h0 : a.val + b.val + BitVec.ofNat n 0 = a.val + b.val := by simp
      apply hk
      refine ⟨sv, ?_, hsw, hss, hswf, ?_⟩
      · rw [hov]; rfl
      · change a.val + b.val + BitVec.ofNat n 0 = _; rw [h0]; exact hbits
    | true =>
      simp only [↓reduceIte] at hov ⊢
      dsimp only [letOp2, wp, Op.wp, OpCode.wp, op2, vals, lift2, liftCmp, CmpOp.evalBits]
      apply hk
      refine ⟨sv, ?_, hsw, hss, hswf, ?_⟩
      · rw [hov]; rfl
      · exact hbits
  | subWithOverflow =>
    have har := evalArithOp_sound_res hn h64 hpos heval
    rcases har with ⟨sv, ov, hr, hsw, hss, hswf, hbits, hov⟩
    have hd := hdstOv hr hsw hss hswf
    subst hd; subst hr
    dsimp only [emitIntBinOp]
    have hcond : (intWidthEq w w && (s == s) && (n == n)) = true := by simp [intWidthEq_iff]
    rw [dite_eq_left hcond]
    dsimp only [emitSubOv]
    cases s with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at hov ⊢
      dsimp only [letOp3_2, wp, Op.wp, OpCode.wp, op3, vals, Bool.toNat_false, Nat.add_zero]
      have h0 : a.val - b.val - BitVec.ofNat n 0 = a.val - b.val := by simp
      apply hk
      refine ⟨sv, ?_, hsw, hss, hswf, ?_⟩
      · rw [hov]; rfl
      · change a.val - b.val - BitVec.ofNat n 0 = _; rw [h0]; exact hbits
    | true =>
      simp only [↓reduceIte] at hov ⊢
      dsimp only [letOp2, wp, Op.wp, OpCode.wp, op2, vals, lift2, liftCmp, CmpOp.evalBits]
      apply hk
      refine ⟨sv, ?_, hsw, hss, hswf, ?_⟩
      · rw [hov]; rfl
      · exact hbits
  | mulWithOverflow =>
    have har := evalArithOp_sound_res hn h64 hpos heval
    rcases har with ⟨sv, ov, hr, hsw, hss, hswf, hbits, hov⟩
    have hd := hdstOv hr hsw hss hswf
    subst hd; subst hr
    dsimp only [emitIntBinOp]
    have hcond : (intWidthEq w w && (s == s) && (n == n)) = true := by simp [intWidthEq_iff]
    rw [dite_eq_left hcond]
    dsimp only [emitMulOv]
    cases s with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at hov ⊢
      dsimp only [letOp2_2, letOp2, wp, Op.wp, OpCode.wp, op2, vals, liftCmp, CmpOp.evalBits]
      apply hk
      refine ⟨sv, ?_, hsw, hss, hswf, ?_⟩
      · rw [hov]; rfl
      · exact hbits
    | true =>
      simp only [↓reduceIte] at hov ⊢
      dsimp only [letOp2_2, letOp2, wp, Op.wp, OpCode.wp, op2, vals, lift2, liftCmp, CmpOp.evalBits]
      have hsh : (BitVec.ofNat n (n - 1)).toNat % n = n - 1 := by
        have hlt : n - 1 < 2 ^ n := by rcases hnc with rfl | rfl | rfl | rfl <;> decide
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt, Nat.mod_eq_of_lt (by omega)]
      apply hk
      refine ⟨sv, ?_, hsw, hss, hswf, ?_⟩
      · congr 1; congr 1; congr 1; congr 1
        change ov = decide (BitVec.extractLsb' n n (BitVec.ofInt (n + n)
          (a.val.toInt * b.val.toInt)) ≠
            (a.val * b.val).sshiftRight ((BitVec.ofNat n (n - 1)).toNat % n))
        rw [hsh, hov]
      · exact hbits
  | shl | shlUnchecked | shr | shrUnchecked => simp [BinOp.isShift] at hns
  | offset => simp at heval

private theorem emitShiftBinOp_wp {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {op : BinOp} {wl wr : IntWidth} {sl : Bool} {nl nr : Nat}
    (hnl : wl.bitWidth = nl) (hnlc : nl = 8 ∨ nl = 16 ∨ nl = 32 ∨ nl = 64)
    (hnr : wr.bitWidth = nr) (hnrc : nr = 8 ∨ nr = 16 ∨ nr = 32 ∨ nr = 64)
    (his : op = .shl ∨ op = .shlUnchecked ∨ op = .shr ∨ op = .shrUnchecked)
    {a : Arg QVal (.bits nl)} {b : Arg QVal (.bits nr)} {svl svr : ScalarVal}
    (hlw : svl.width = wl) (hls : svl.signed = sl)
    (hla : a.val = BitVec.ofNat nl svl.bits.toNat)
    (hrw : svr.width = wr) (hrb : b.val = BitVec.ofNat nr svr.bits.toNat)
    {dstTy : ATy} (hdwf : dstTy.wf) {res : MVal}
    (heval : evalBinOp op (.scalar svl) (.scalar svr) = .ok res)
    (hchk : checkVal res dstTy.toMirTy = true)
    {k : AVal QVal dstTy → Expr QVal Cont rs}
    (hk : ∀ av', AValRelV1 dstTy res av' → wp Γ Q X (k av') m) :
    wp Γ Q X (emitShiftBinOp op wl sl nl nr a b dstTy k) m := by
  have h64l : nl ≤ 64 := by omega
  have hposl : 0 < nl := by omega
  have hsh : op.isShift = true := by rcases his with rfl | rfl | rfl | rfl <;> rfl
  dsimp only [evalBinOp] at heval
  rw [hsh, hlw, hls] at heval
  simp only [↓reduceIte] at heval
  dsimp only [evalShiftOp] at heval
  rw [hnl] at heval
  cases htr : truncateScalar wl sl _ with
  | error _ => rw [htr] at heval; cases heval
  | ok p =>
    rcases p with ⟨sv, lossy⟩
    rw [htr] at heval; dsimp only at heval
    split at heval
    · cases heval
    · simp only [Except.ok.injEq] at heval; subst heval
      have ⟨hsw, hss, hswf, hbits, _, _⟩ := truncateScalar_ok_spec hnl h64l hposl htr
      have hdst : dstTy = .int wl sl nl := by
        unfold checkVal Val.ty? at hchk
        simp only [hswf, ↓reduceIte, hsw, hss] at hchk
        exact (aty_eq_of_mirTy_beq (x := .int wl sl nl) ⟨hnl, hnlc⟩ hdwf hchk).symm
      subst hdst
      dsimp only [emitShiftBinOp]
      have hcond : (intWidthEq wl wl && (sl == sl) && (nl == nl)) = true := by simp [intWidthEq_iff]
      rw [dite_eq_left hcond]
      have hamt : (intEmod (decodeScalar svr) (Int.ofNat nl)).toNat =
          (b.val.setWidth nl).toNat % nl := by
        rw [hrb]; exact shift_amount_equiv hnr hnlc hnrc svr hrw
      have hdecL : decodeScalar svl = if sl then a.val.toInt else (a.val.toNat : Int) := by
        cases hss' : sl with
        | false => rw [decodeScalar_unsigned (hlw ▸ hnl) h64l hposl (hls.trans hss'), ← hla]; rfl
        | true => rw [decodeScalar_signed (hlw ▸ hnl) h64l hposl (hls.trans hss'), ← hla]; rfl
      have hbody : ∀ (amt : Arg QVal (.bits nl)), amt.val = b.val.setWidth nl →
          wp Γ Q X (letOp2 (match op with
            | .shl | .shlUnchecked => .shl (.bits nl)
            | _ => if sl then .ashr (.bits nl) else .lshr (.bits nl)) a amt
            fun r => k (.int r)) m := by
        intro amt hamtVal
        rcases his with rfl | rfl | rfl | rfl
        · dsimp only [letOp2, wp, Op.wp, OpCode.wp, op2, vals, lift2]
          apply hk
          refine ⟨sv, rfl, hsw, hss, hswf, ?_⟩
          change a.val <<< (amt.val.toNat % nl) = _
          rw [hbits, hamtVal, ← hamt, hdecL, ofInt_intShiftLeft]
        · dsimp only [letOp2, wp, Op.wp, OpCode.wp, op2, vals, lift2]
          apply hk
          refine ⟨sv, rfl, hsw, hss, hswf, ?_⟩
          change a.val <<< (amt.val.toNat % nl) = _
          rw [hbits, hamtVal, ← hamt, hdecL, ofInt_intShiftLeft]
        · cases sl with
          | false =>
            simp only [Bool.false_eq_true, ↓reduceIte] at hdecL hbits ⊢
            dsimp only [letOp2, wp, Op.wp, OpCode.wp, op2, vals, lift2]
            apply hk
            refine ⟨sv, rfl, hsw, hss, hswf, ?_⟩
            change a.val >>> (amt.val.toNat % nl) = _
            rw [hbits, hamtVal, ← hamt, hdecL, ofInt_intShiftRight_unsigned]
          | true =>
            simp only [↓reduceIte] at hdecL hbits ⊢
            dsimp only [letOp2, wp, Op.wp, OpCode.wp, op2, vals, lift2]
            apply hk
            refine ⟨sv, rfl, hsw, hss, hswf, ?_⟩
            change a.val.sshiftRight (amt.val.toNat % nl) = _
            rw [hbits, hamtVal, ← hamt, hdecL, ofInt_intShiftRight_signed]
        · cases sl with
          | false =>
            simp only [Bool.false_eq_true, ↓reduceIte] at hdecL hbits ⊢
            dsimp only [letOp2, wp, Op.wp, OpCode.wp, op2, vals, lift2]
            apply hk
            refine ⟨sv, rfl, hsw, hss, hswf, ?_⟩
            change a.val >>> (amt.val.toNat % nl) = _
            rw [hbits, hamtVal, ← hamt, hdecL, ofInt_intShiftRight_unsigned]
          | true =>
            simp only [↓reduceIte] at hdecL hbits ⊢
            dsimp only [letOp2, wp, Op.wp, OpCode.wp, op2, vals, lift2]
            apply hk
            refine ⟨sv, rfl, hsw, hss, hswf, ?_⟩
            change a.val.sshiftRight (amt.val.toNat % nl) = _
            rw [hbits, hamtVal, ← hamt, hdecL, ofInt_intShiftRight_signed]
      unfold coerceShiftAmt
      by_cases heq : nr = nl
      · subst heq; simp only [↓reduceDIte]; exact hbody b (by simp)
      · simp only [heq, ↓reduceDIte]
        by_cases hlt : nr < nl
        · simp only [hlt, ↓reduceIte]
          unfold letOp1 wp Op.wp OpCode.wp vals
          exact ⟨by omega, hbody _ rfl⟩
        · simp only [hlt, ↓reduceIte]
          unfold letOp1 wp Op.wp OpCode.wp vals
          exact ⟨by omega, hbody _ rfl⟩

/-- Predicate characterizing Profile v1 supported `Rvalue`s. -/
public abbrev rvalueSupportedV1 (rv : Rvalue) : Prop :=
  match rv with
  | .use o => opndSupportedV1 o = true
  | .binaryOp _ l r => opndSupportedV1 l = true ∧ opndSupportedV1 r = true
  | .unaryOp .not o => opndSupportedV1 o = true
  | .unaryOp .neg o => opndSupportedV1 o = true
  | .cast .intToInt o castTy =>
    opndSupportedV1 o = true ∧ ∃ cTy, ATy.ofMirTy castTy = some cTy ∧ cTy.isV1 = true
  | .discriminant p => p.projection.isEmpty = true
  | _ => False

public theorem rvalueSupportedV1_of_stmtSupportedV1 {locals : List ATy} {place : Place}
    {rv : Rvalue} (hst : stmtSupportedV1 locals (.assign place rv) = true) :
    rvalueSupportedV1 rv := by
  unfold stmtSupportedV1 at hst
  by_cases hp : place.projection.isEmpty = true
  · simp only [hp, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hst
    cases h0 : locals[place.localId]? with
    | none => rw [h0] at hst; cases hst
    | some _ =>
      rw [h0] at hst
      cases rv with
      | use _ | discriminant _ => exact hst
      | binaryOp _ _ _ => exact Bool.and_eq_true _ _ |>.mp hst
      | unaryOp u _ =>
        cases u with
        | not | neg => exact hst
        | ptrMetadata => cases hst
      | cast ck _ ct =>
        cases ck with
        | intToInt =>
          simp only [Bool.and_eq_true] at hst
          rcases hst with ⟨h1, h2⟩
          cases hc : ATy.ofMirTy ct with
          | none => rw [hc] at h2; cases h2
          | some cTy => rw [hc] at h2; exact ⟨h1, cTy, hc, h2⟩
        | _ => cases hst
      | _ => cases hst
  · simp only [hp, Bool.not_false, ↓reduceIte] at hst; cases hst

private theorem compileRvalueV1_unOp_wp {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {m : Mem 64} {locals : List ATy} (hwfLocs : ∀ a, a ∈ locals → a.wf)
    {slots slots' : List LocalSlot} {mem mem' : MemoryState}
    {env : AEnv QVal locals} (henv : EnvRelV1 locals slots env)
    {dstTy : ATy} (hdwf : dstTy.wf) {uop : UnOp} {opnd : Operand}
    (hrvs : rvalueSupportedV1 (.unaryOp uop opnd)) {res : MVal}
    (heval : evalRvalue (locals.map ATy.toMirTy) slots mem dstTy.toMirTy (.unaryOp uop opnd) =
      .ok (res, slots', mem'))
    (hchk : checkVal res dstTy.toMirTy = true)
    {k : AVal QVal dstTy → Expr QVal Cont rs}
    (hk : ∀ av', AValRelV1 dstTy res av' → wp Γ Q X (k av') m) :
    wp Γ Q X (compileRvalueV1 env dstTy (.unaryOp uop opnd) k) m ∧
      EnvRelV1 locals slots' env ∧ mem' = mem := by
  cases uop with
  | not =>
    dsimp only [evalRvalue] at heval
    cases hs : evalPrimitiveOperand (locals.map ATy.toMirTy) slots mem opnd with
    | error _ => rw [hs] at heval; cases heval
    | ok tup =>
      rcases tup with ⟨v0, sls1, mem1⟩
      rw [hs] at heval; dsimp only at heval
      cases hu : evalUnOp .not v0 with
      | error _ => rw [hu] at heval; cases heval
      | ok r0 =>
        rw [hu] at heval; simp only [Except.ok.injEq, Prod.mk.injEq] at heval
        rcases heval with ⟨rfl, rfl, rfl⟩
        obtain ⟨a, av, hawf, hevO, hrel, henv', hmem⟩ :=
          evalPrimitiveOperand_sound hwfLocs henv hrvs hs
        refine ⟨?_, henv', hmem⟩
        dsimp only [compileRvalueV1]; rw [hevO]; dsimp only
        cases av with
        | bool bv =>
          dsimp only [AValRelV1, ValRelV1, AVal.eval, AVal.toTup, vals] at hrel; subst hrel
          simp only [evalUnOp, Except.ok.injEq] at hu; subst hu
          have hd : dstTy = .bool := by
            unfold checkVal Val.ty? at hchk
            exact (aty_eq_of_mirTy_beq (x := .bool) trivial hdwf hchk).symm
          subst hd
          unfold letOp1 wp Op.wp OpCode.wp vals
          exact hk _ rfl
        | int iv =>
          rename_i ws ss ns
          rcases hawf with ⟨hns, hscases⟩
          dsimp only [AValRelV1, ValRelV1, AVal.eval, AVal.toTup, vals] at hrel
          rcases hrel with ⟨sv, rfl, rfl, rfl, hsvwf, hiv⟩
          change iv.val = BitVec.ofNat ns sv.bits.toNat at hiv
          dsimp only [evalUnOp] at hu
          cases htr : truncateScalar sv.width sv.signed (intNot (decodeScalar sv)) with
          | error _ => rw [htr] at hu; cases hu
          | ok p =>
            rcases p with ⟨rsv, _⟩
            rw [htr] at hu; simp only [Except.ok.injEq] at hu; subst hu
            have ⟨hrw, hrs, hrwf, hrbits, _, _⟩ :=
              truncateScalar_ok_spec hns (by omega) (by omega) htr
            have hd : dstTy = .int sv.width sv.signed ns := by
              unfold checkVal Val.ty? at hchk
              simp only [hrwf, ↓reduceIte, hrw, hrs] at hchk
              exact (aty_eq_of_mirTy_beq (x := .int sv.width sv.signed ns)
                ⟨hns, hscases⟩ hdwf hchk).symm
            subst hd; dsimp only
            have hcond : (intWidthEq sv.width sv.width &&
                (sv.signed == sv.signed) && (ns == ns)) = true := by simp [intWidthEq_iff]
            rw [dite_eq_left hcond]
            dsimp only [letOp1, wp, Op.wp, OpCode.wp, op1, vals, lift1]
            apply hk
            refine ⟨rsv, rfl, hrw, hrs, hrwf, ?_⟩
            change (~~~ iv.val) = _
            have hdec : decodeScalar sv =
                if sv.signed then iv.val.toInt else (iv.val.toNat : Int) := by
              cases hs0 : sv.signed with
              | false => rw [decodeScalar_unsigned hns (by omega) (by omega) hs0, ← hiv]; rfl
              | true => rw [decodeScalar_signed hns (by omega) (by omega) hs0, ← hiv]; rfl
            rw [hrbits, hdec]
            exact (ofInt_intNot iv.val sv.signed).symm
        | unit =>
          dsimp only [AValRelV1, ValRelV1, AVal.eval, AVal.toTup, vals] at hrel
          subst hrel; simp [evalUnOp] at hu
        | char _ | ordering _ =>
          dsimp only [AValRelV1, ValRelV1, AVal.eval, AVal.toTup, vals] at hrel
          rcases hrel with ⟨_, rfl, _⟩; simp [evalUnOp] at hu
        | enumZst =>
          dsimp only [AValRelV1, ValRelV1, AVal.eval, AVal.toTup, vals] at hrel
          subst hrel; simp [evalUnOp] at hu
        | enumScalar _ =>
          dsimp only [AValRelV1, ValRelV1, AVal.eval, AVal.toTup, vals] at hrel
          rcases hrel with ⟨_, _, rfl, _, _⟩; simp [evalUnOp] at hu
        | ovPair _ _ =>
          dsimp only [AValRelV1, ValRelV1, AVal.eval, AVal.toTup, vals] at hrel
          rcases hrel with ⟨_, rfl, _, _, _, _⟩; simp [evalUnOp] at hu
        | sliceRef _ _ => exact False.elim hrel
  | neg =>
    dsimp only [evalRvalue] at heval
    cases hs : evalPrimitiveOperand (locals.map ATy.toMirTy) slots mem opnd with
    | error _ => rw [hs] at heval; cases heval
    | ok tup =>
      rcases tup with ⟨v0, sls1, mem1⟩
      rw [hs] at heval; dsimp only at heval
      cases hu : evalUnOp .neg v0 with
      | error _ => rw [hu] at heval; cases heval
      | ok r0 =>
        rw [hu] at heval; simp only [Except.ok.injEq, Prod.mk.injEq] at heval
        rcases heval with ⟨rfl, rfl, rfl⟩
        obtain ⟨a, av, hawf, hevO, hrel, henv', hmem⟩ :=
          evalPrimitiveOperand_sound hwfLocs henv hrvs hs
        refine ⟨?_, henv', hmem⟩
        dsimp only [compileRvalueV1]; rw [hevO]; dsimp only
        cases av with
        | int iv =>
          rename_i ws ss ns
          rcases hawf with ⟨hns, hscases⟩
          dsimp only [AValRelV1, ValRelV1, AVal.eval, AVal.toTup, vals] at hrel
          rcases hrel with ⟨sv, rfl, rfl, rfl, hsvwf, hiv⟩
          change iv.val = BitVec.ofNat ns sv.bits.toNat at hiv
          dsimp only [evalUnOp] at hu
          cases hss : sv.signed with
          | false => simp [hss] at hu
          | true =>
            simp only [hss, ↓reduceIte] at hu
            cases htr : truncateScalar sv.width true (Neg.neg (decodeScalar sv)) with
            | error _ => rw [htr] at hu; cases hu
            | ok p =>
              rcases p with ⟨rsv, _⟩
              rw [htr] at hu; simp only [Except.ok.injEq] at hu; subst hu
              have ⟨hrw, hrs, hrwf, hrbits, _, _⟩ :=
                truncateScalar_ok_spec hns (by omega) (by omega) htr
              have hd : dstTy = .int sv.width true ns := by
                unfold checkVal Val.ty? at hchk
                simp only [hrwf, ↓reduceIte, hrw, hrs] at hchk
                exact (aty_eq_of_mirTy_beq (x := .int sv.width true ns)
                  ⟨hns, hscases⟩ hdwf hchk).symm
              subst hd; dsimp only
              have hcond : (intWidthEq sv.width sv.width && (ns == ns)) = true := by
                simp [intWidthEq_iff]
              rw [dite_eq_left hcond]
              dsimp only [letOp1, wp, Op.wp, OpCode.wp, op1, vals, lift1]
              apply hk
              refine ⟨rsv, rfl, hrw, hrs, hrwf, ?_⟩
              change (- iv.val) = _
              have hdec : decodeScalar sv = iv.val.toInt := by
                rw [decodeScalar_signed hns (by omega) (by omega) hss, ← hiv]
              rw [hrbits, hdec]
              exact (ofInt_neg iv.val).symm
        | unit | bool _ | enumZst =>
          dsimp only [AValRelV1, ValRelV1, AVal.eval, AVal.toTup, vals] at hrel
          subst hrel; simp [evalUnOp] at hu
        | char _ | ordering _ =>
          dsimp only [AValRelV1, ValRelV1, AVal.eval, AVal.toTup, vals] at hrel
          rcases hrel with ⟨_, rfl, _⟩; simp [evalUnOp] at hu
        | enumScalar _ =>
          dsimp only [AValRelV1, ValRelV1, AVal.eval, AVal.toTup, vals] at hrel
          rcases hrel with ⟨_, _, rfl, _, _⟩; simp [evalUnOp] at hu
        | ovPair _ _ =>
          dsimp only [AValRelV1, ValRelV1, AVal.eval, AVal.toTup, vals] at hrel
          rcases hrel with ⟨_, rfl, _, _, _, _⟩; simp [evalUnOp] at hu
        | sliceRef _ _ => exact False.elim hrel
  | ptrMetadata => exact False.elim hrvs

private theorem compileRvalueV1_discriminant_wp {Γ : Env} {rs : List Ty} {Q : Post rs}
    {X : XPost} {m : Mem 64} {locals : List ATy} (hwfLocs : ∀ a, a ∈ locals → a.wf)
    {slots slots' : List LocalSlot} {mem mem' : MemoryState}
    {env : AEnv QVal locals} (henv : EnvRelV1 locals slots env)
    {dstTy : ATy} (hdwf : dstTy.wf) {place : Place}
    (hrvs : place.projection.isEmpty = true) {res : MVal}
    (heval : evalRvalue (locals.map ATy.toMirTy) slots mem dstTy.toMirTy (.discriminant place) =
      .ok (res, slots', mem'))
    (hchk : checkVal res dstTy.toMirTy = true)
    {k : AVal QVal dstTy → Expr QVal Cont rs}
    (hk : ∀ av', AValRelV1 dstTy res av' → wp Γ Q X (k av') m) :
    wp Γ Q X (compileRvalueV1 env dstTy (.discriminant place) k) m ∧
      EnvRelV1 locals slots' env ∧ mem' = mem := by
  dsimp only [evalRvalue] at heval
  cases hty : Trusted.MirSemantics.getElem? (locals.map ATy.toMirTy) place.localId with
  | none => simp [hty] at heval
  | some srcMirTy =>
    obtain ⟨a, av, hget, htm⟩ := locals_getElem?_toMirTy (env := env) hty
    obtain ⟨sl, hsl, hrel⟩ := envRelV1_get? locals slots env place.localId henv hget
    rw [hty, hsl] at heval
    cases sl with
    | dead => simp at heval
    | immediate optV =>
      dsimp only at heval
      rw [hrvs] at heval
      simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at heval
      have hawf : a.wf := by
        have go : ∀ (ls : List ATy) (e : AEnv QVal ls), (∀ x, x ∈ ls → x.wf) →
            ∀ i a av, AEnv.get? e i = some ⟨a, av⟩ → a.wf := by
          intro ls; induction ls with
          | nil => intro () _ i a av h; cases h
          | cons hd tl ih =>
            intro (x, xs) hwf i a av h
            cases i with
            | zero => cases h; exact hwf hd (List.mem_cons_self ..)
            | succ k => exact ih xs (fun y hy => hwf y (List.mem_cons_of_mem _ hy)) k a av h
        exact go locals env hwfLocs place.localId a av hget
      cases av with
      | ordering ov =>
        rw [← htm] at heval; dsimp only [ATy.toMirTy] at heval
        cases optV with
        | none => simp [evalOrderingDiscriminantOfVal] at heval
        | some v0 =>
          dsimp only [SlotRelV1, AValRelV1, ValRelV1, AVal.eval, AVal.toTup, vals] at hrel
          rcases hrel with ⟨ord, rfl, hov⟩
          simp only [evalOrderingDiscriminantOfVal, Except.ok.injEq, Prod.mk.injEq] at heval
          rcases heval with ⟨rfl, rfl, rfl⟩
          have hwfO : ScalarVal.wf ⟨.i8, true, BitVec.ofNat 128 (orderingTagBits ord)⟩ = true := by
            unfold ScalarVal.wf
            apply beq_iff_eq.mpr; apply BitVec.eq_of_toNat_eq
            rw [truncateBits_toNat (n := 8) rfl (by omega) (by omega), BitVec.toNat_ofNat]
            cases ord <;> decide
          have hd : dstTy = .int .i8 true 8 := by
            unfold checkVal Val.ty? at hchk
            simp only [hwfO, ↓reduceIte] at hchk
            exact (aty_eq_of_mirTy_beq (x := .int .i8 true 8) ⟨rfl, Or.inl rfl⟩ hdwf hchk).symm
          subst hd
          refine ⟨?_, henv, rfl⟩
          dsimp only [compileRvalueV1]
          rw [hrvs]; simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, hget]
          apply hk
          refine ⟨_, rfl, rfl, rfl, hwfO, ?_⟩
          dsimp only [AVal.eval, AVal.toTup, vals]
          rw [hov, BitVec.toNat_ofNat]
          cases ord <;> decide
      | enumZst =>
        rename_i ety dn d0
        rcases hawf with ⟨hdn, hdcases, htr, hds, hd0lt⟩
        rw [← htm] at heval; dsimp only [ATy.toMirTy] at heval
        unfold evalDiscriminantOfVal at heval
        split at heval
        · cases heval
        · rw [htr] at heval
          have hres : .scalar ⟨ety.discrWidth, ety.discrSigned,
              truncateBits ety.discrWidth (BitVec.ofNat 128 d0)⟩ = res ∧
              slots = slots' ∧ mem = mem' := by
            cases optV with
            | none =>
              simp only [hds, Trusted.MirSemantics.getElem?, Except.ok.injEq,
                Prod.mk.injEq] at heval
              exact heval
            | some v0 =>
              dsimp only [SlotRelV1, AValRelV1, ValRelV1] at hrel; subst hrel
              simp only [hds, Trusted.MirSemantics.getElem?] at heval
              split at heval
              · simp only [Except.ok.injEq, Prod.mk.injEq] at heval; exact heval
              · cases heval
          rcases hres with ⟨rfl, rfl, rfl⟩
          have hwfE : ScalarVal.wf ⟨ety.discrWidth, ety.discrSigned,
              truncateBits ety.discrWidth (BitVec.ofNat 128 d0)⟩ = true := by
            unfold ScalarVal.wf; apply beq_iff_eq.mpr; apply BitVec.eq_of_toNat_eq
            rw [truncateBits_toNat hdn (by omega) (by omega),
              truncateBits_toNat hdn (by omega) (by omega), Nat.mod_mod]
          have hd : dstTy = .int ety.discrWidth ety.discrSigned dn := by
            unfold checkVal Val.ty? at hchk
            simp only [hwfE, ↓reduceIte] at hchk
            exact (aty_eq_of_mirTy_beq (x := .int ety.discrWidth ety.discrSigned dn)
              ⟨hdn, hdcases⟩ hdwf hchk).symm
          subst hd
          refine ⟨?_, henv, rfl⟩
          dsimp only [compileRvalueV1]
          rw [hrvs]; simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, hget]
          have hcond : (intWidthEq ety.discrWidth ety.discrWidth &&
              (ety.discrSigned == ety.discrSigned) && (dn == dn)) = true := by
            simp [intWidthEq_iff]
          rw [ite_eq_left hcond]
          apply hk
          refine ⟨_, rfl, rfl, rfl, hwfE, ?_⟩
          dsimp only [AVal.eval, AVal.toTup, vals, Arg.val]
          rw [truncateBits_toNat hdn (by omega) (by omega), BitVec.toNat_ofNat]
          apply BitVec.eq_of_toNat_eq
          have h128 : 2 ^ dn ≤ 2 ^ 128 := Nat.pow_le_pow_right (by omega) (by omega)
          rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_mod,
            Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le hd0lt h128)]
      | enumScalar ev =>
        rename_i ety dn
        rcases hawf with ⟨hdn, hdcases, ⟨tagW, tagS, htr⟩, hfit⟩
        rw [← htm] at heval; dsimp only [ATy.toMirTy] at heval
        unfold evalDiscriminantOfVal at heval
        split at heval
        · cases heval
        · rw [htr] at heval
          cases optV with
          | none => cases heval
          | some v0 =>
            dsimp only [SlotRelV1, AValRelV1, ValRelV1, AVal.eval, AVal.toTup, vals] at hrel
            rcases hrel with ⟨idx, d, rfl, hgetD, hev⟩
            change ev.val = BitVec.ofNat dn d at hev
            dsimp only at heval
            split at heval
            · rw [hgetD] at heval
              simp only [Except.ok.injEq, Prod.mk.injEq] at heval
              rcases heval with ⟨rfl, rfl, rfl⟩
              have hwfE : ScalarVal.wf ⟨ety.discrWidth, ety.discrSigned,
                  truncateBits ety.discrWidth (BitVec.ofNat 128 d)⟩ = true := by
                unfold ScalarVal.wf; apply beq_iff_eq.mpr; apply BitVec.eq_of_toNat_eq
                rw [truncateBits_toNat hdn (by omega) (by omega),
                  truncateBits_toNat hdn (by omega) (by omega), Nat.mod_mod]
              have hd : dstTy = .int ety.discrWidth ety.discrSigned dn := by
                unfold checkVal Val.ty? at hchk
                simp only [hwfE, ↓reduceIte] at hchk
                exact (aty_eq_of_mirTy_beq (x := .int ety.discrWidth ety.discrSigned dn)
                  ⟨hdn, hdcases⟩ hdwf hchk).symm
              subst hd
              refine ⟨?_, henv, rfl⟩
              dsimp only [compileRvalueV1]
              rw [hrvs]; simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, hget]
              have hcond : (intWidthEq ety.discrWidth ety.discrWidth &&
                  (ety.discrSigned == ety.discrSigned) && (dn == dn)) = true := by
                simp [intWidthEq_iff]
              rw [dite_eq_left hcond]
              apply hk
              refine ⟨_, rfl, rfl, rfl, hwfE, ?_⟩
              dsimp only [AVal.eval, AVal.toTup, vals]
              have hdlt : d < 2 ^ dn := by
                have hmemList : d ∈ ety.discriminants := by
                  have go : ∀ (xs : List Nat) (i : Nat),
                      Trusted.MirSemantics.getElem? xs i = some d → d ∈ xs := by
                    intro xs; induction xs with
                    | nil => intro i h; cases h
                    | cons x xs ih =>
                      intro i h; cases i with
                      | zero => cases h; exact List.mem_cons_self ..
                      | succ k => exact List.mem_cons_of_mem _ (ih k h)
                  exact go ety.discriminants idx hgetD
                exact decide_eq_true_iff.mp ((List.all_eq_true.mp hfit) d hmemList)
              rw [hev, truncateBits_toNat hdn (by omega) (by omega), BitVec.toNat_ofNat]
              apply BitVec.eq_of_toNat_eq
              have h128 : 2 ^ dn ≤ 2 ^ 128 := Nat.pow_le_pow_right (by omega) (by omega)
              rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_mod,
                Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le hdlt h128)]
            · cases heval
      | unit | bool _ | int _ | char _ | ovPair _ _ | sliceRef _ _ =>
        rw [← htm] at heval; simp [ATy.toMirTy] at heval
    | indirect _ | partialTuple _ | movedEnumDiscr _ => exact False.elim hrel

private theorem compileRvalueV1_binOp_wp {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {m : Mem 64} {locals : List ATy} (hwfLocs : ∀ a, a ∈ locals → a.wf)
    {slots slots' : List LocalSlot} {mem mem' : MemoryState}
    {env : AEnv QVal locals} (henv : EnvRelV1 locals slots env)
    {dstTy : ATy} (hdwf : dstTy.wf) {op : BinOp} {lhs rhs : Operand}
    (hsupL : opndSupportedV1 lhs = true) (hsupR : opndSupportedV1 rhs = true) {res : MVal}
    (heval : evalRvalue (locals.map ATy.toMirTy) slots mem dstTy.toMirTy (.binaryOp op lhs rhs) =
      .ok (res, slots', mem'))
    (hchk : checkVal res dstTy.toMirTy = true)
    {k : AVal QVal dstTy → Expr QVal Cont rs}
    (hk : ∀ av', AValRelV1 dstTy res av' → wp Γ Q X (k av') m) :
    wp Γ Q X (compileRvalueV1 env dstTy (.binaryOp op lhs rhs) k) m ∧
      EnvRelV1 locals slots' env ∧ mem' = mem := by
  dsimp only [evalRvalue] at heval
  cases hsl : evalPrimitiveOperand (locals.map ATy.toMirTy) slots mem lhs with
  | error _ => rw [hsl] at heval; cases heval
  | ok tupl =>
    rcases tupl with ⟨vl, sls1, mem1⟩
    rw [hsl] at heval; dsimp only at heval
    cases hsr : evalPrimitiveOperand (locals.map ATy.toMirTy) sls1 mem1 rhs with
    | error _ => rw [hsr] at heval; cases heval
    | ok tupr =>
      rcases tupr with ⟨vr, sls2, mem2⟩
      rw [hsr] at heval; dsimp only at heval
      cases hbo : evalBinOp op vl vr with
      | error _ => rw [hbo] at heval; cases heval
      | ok r0 =>
        rw [hbo] at heval; simp only [Except.ok.injEq, Prod.mk.injEq] at heval
        rcases heval with ⟨rfl, rfl, rfl⟩
        obtain ⟨al, avl, halwf, hevL, hrelL, henv1, hmem1⟩ :=
          evalPrimitiveOperand_sound hwfLocs henv hsupL hsl
        obtain ⟨ar, avr, harwf, hevR, hrelR, henv2, hmem2⟩ :=
          evalPrimitiveOperand_sound hwfLocs henv1 hsupR hsr
        refine ⟨?_, henv2, hmem2.trans hmem1⟩
        dsimp only [compileRvalueV1]
        rw [hevL, hevR]; dsimp only
        cases avl with
        | int a =>
          rename_i wl sl nl
          rcases halwf with ⟨hnl, hnlc⟩
          dsimp only [AValRelV1, ValRelV1, AVal.eval, AVal.toTup, vals] at hrelL
          rcases hrelL with ⟨svl, rfl, hlw, hls, hlwf, hla⟩
          change a.val = BitVec.ofNat nl svl.bits.toNat at hla
          cases avr with
          | int b =>
            rename_i wr sr nr
            rcases harwf with ⟨hnr, hnrc⟩
            dsimp only [AValRelV1, ValRelV1, AVal.eval, AVal.toTup, vals] at hrelR
            rcases hrelR with ⟨svr, rfl, hrw, hrs, hrwf, hrb⟩
            change b.val = BitVec.ofNat nr svr.bits.toNat at hrb
            by_cases hsh : op.isShift = true
            · have his : op = .shl ∨ op = .shlUnchecked ∨ op = .shr ∨ op = .shrUnchecked := by
                cases op <;> simp [BinOp.isShift] at hsh ⊢
              rcases his with rfl | rfl | rfl | rfl <;>
                exact emitShiftBinOp_wp hnl hnlc hnr hnrc (by simp)
                  hlw hls hla hrw hrb hdwf hbo hchk hk
            · have hns : op.isShift = false := Bool.eq_false_iff.mpr hsh
              have hmatch : wl = wr ∧ sl = sr := by
                dsimp only [evalBinOp] at hbo
                rw [hns, hlw, hls, hrw, hrs] at hbo
                simp only [Bool.false_eq_true, ↓reduceIte] at hbo
                by_cases hm : (IntWidth.beq wl wr && (sl == sr)) = true
                · simp only [← intWidthEq_eq_beq, Bool.and_eq_true, intWidthEq_iff,
                    beq_iff_eq] at hm
                  exact hm
                · simp [hm] at hbo
              rcases hmatch with ⟨rfl, rfl⟩
              have hneq : nr = nl := hnr.symm.trans hnl
              subst hneq
              have hcond : (intWidthEq wl wl && (sl == sl) && (nr == nr)) = true := by
                simp [intWidthEq_iff]
              cases op <;> try (simp [BinOp.isShift] at hns; done)
              all_goals
                dsimp only
                rw [dite_eq_left hcond]
                exact emitIntBinOp_wp hnl hnlc hns hlw hls hlwf hla
                  hrw hrs hrwf hrb hdwf hbo hchk hk
          | unit | bool _ | enumZst =>
            dsimp only [AValRelV1, ValRelV1, AVal.eval, AVal.toTup, vals] at hrelR
            subst hrelR; simp [evalBinOp] at hbo
          | char _ | ordering _ =>
            dsimp only [AValRelV1, ValRelV1, AVal.eval, AVal.toTup, vals] at hrelR
            rcases hrelR with ⟨_, rfl, _⟩; simp [evalBinOp] at hbo
          | enumScalar _ =>
            dsimp only [AValRelV1, ValRelV1, AVal.eval, AVal.toTup, vals] at hrelR
            rcases hrelR with ⟨_, _, rfl, _, _⟩; simp [evalBinOp] at hbo
          | ovPair _ _ =>
            dsimp only [AValRelV1, ValRelV1, AVal.eval, AVal.toTup, vals] at hrelR
            rcases hrelR with ⟨_, rfl, _, _, _, _⟩; simp [evalBinOp] at hbo
          | sliceRef _ _ => exact False.elim hrelR
        | bool a =>
          dsimp only [AValRelV1, ValRelV1, AVal.eval, AVal.toTup, vals] at hrelL; subst hrelL
          cases avr with
          | bool b =>
            dsimp only [AValRelV1, ValRelV1, AVal.eval, AVal.toTup, vals] at hrelR; subst hrelR
            dsimp only [evalBinOp] at hbo
            cases op <;> try (simp at hbo; done)
            all_goals
              simp only [Except.ok.injEq] at hbo; subst hbo
              have hd : dstTy = .bool := by
                unfold checkVal Val.ty? at hchk
                exact (aty_eq_of_mirTy_beq (x := .bool) trivial hdwf hchk).symm
              subst hd
              dsimp only [emitBoolBinOp, letOp2, wp, Op.wp, OpCode.wp, op2, vals, lift2, liftCmp,
                CmpOp.evalBool]
              apply hk
              dsimp only [AValRelV1, ValRelV1, AVal.eval, AVal.toTup, vals]
              cases a with
              | var av | imm av =>
                cases b with
                | var bv | imm bv => cases av <;> cases bv <;> rfl
          | unit | enumZst =>
            dsimp only [AValRelV1, ValRelV1, AVal.eval, AVal.toTup, vals] at hrelR
            subst hrelR; simp [evalBinOp] at hbo
          | int _ | ovPair _ _ =>
            dsimp only [AValRelV1, ValRelV1, AVal.eval, AVal.toTup, vals] at hrelR
            rcases hrelR with ⟨_, rfl, _, _, _, _⟩; simp [evalBinOp] at hbo
          | char _ | ordering _ =>
            dsimp only [AValRelV1, ValRelV1, AVal.eval, AVal.toTup, vals] at hrelR
            rcases hrelR with ⟨_, rfl, _⟩; simp [evalBinOp] at hbo
          | enumScalar _ =>
            dsimp only [AValRelV1, ValRelV1, AVal.eval, AVal.toTup, vals] at hrelR
            rcases hrelR with ⟨_, _, rfl, _, _⟩; simp [evalBinOp] at hbo
          | sliceRef _ _ => exact False.elim hrelR
        | char a =>
          dsimp only [AValRelV1, ValRelV1, AVal.eval, AVal.toTup, vals] at hrelL
          rcases hrelL with ⟨cl, rfl, hcl⟩
          have hclLt : cl.toNat < 2 ^ 32 := by
            have hv := cl.valid; change cl.val.toNat < 2 ^ 32; unfold Nat.isValidChar at hv; omega
          have hclNat : a.val.toNat = cl.toNat := by
            rw [hcl, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hclLt]
          cases avr with
          | char b =>
            dsimp only [AValRelV1, ValRelV1, AVal.eval, AVal.toTup, vals] at hrelR
            rcases hrelR with ⟨cr, rfl, hcr⟩
            have hcrLt : cr.toNat < 2 ^ 32 := by
              have hv := cr.valid; change cr.val.toNat < 2 ^ 32; unfold Nat.isValidChar at hv; omega
            have hcrNat : b.val.toNat = cr.toNat := by
              rw [hcr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hcrLt]
            dsimp only [evalBinOp] at hbo
            cases op <;> try (simp at hbo; done)
            case cmp =>
              simp only [Except.ok.injEq] at hbo; subst hbo
              have hd : dstTy = .ordering := by
                unfold checkVal Val.ty? at hchk
                exact (aty_eq_of_mirTy_beq (x := .ordering) trivial hdwf hchk).symm
              subst hd
              unfold emitCharBinOp
              refine emitCmpOrdering_wp fun r hr => hk (.ordering r) ⟨_, rfl, ?_⟩
              simp only [Bool.false_eq_true, ↓reduceIte] at hr
              rw [hclNat, hcrNat] at hr
              exact hr
            all_goals
              simp only [Except.ok.injEq] at hbo; subst hbo
              have hd : dstTy = .bool := by
                unfold checkVal Val.ty? at hchk
                exact (aty_eq_of_mirTy_beq (x := .bool) trivial hdwf hchk).symm
              subst hd
              cases a with
              | var av | imm av =>
                cases b with
                | var bv | imm bv =>
                  all_goals
                    dsimp only [emitCharBinOp, letOp2, wp, Op.wp, OpCode.wp, op2, vals, liftCmp,
                      CmpOp.evalBits, Arg.val] at hclNat hcrNat ⊢
                    apply hk
                    dsimp only [AValRelV1, ValRelV1, AVal.eval, AVal.toTup, vals, Arg.val]
                    congr 1
                    try simp only [BitVec.ult_eq_decide, BitVec.ule_eq_decide]
                    first
                      | (by_cases h : av = bv
                         · subst h
                           have h' : cl.toNat = cr.toNat := by rw [← hclNat, ← hcrNat]
                           simp [h']
                         · have h' : cl.toNat ≠ cr.toNat := by
                             intro heq; apply h; apply BitVec.eq_of_toNat_eq
                             rw [hclNat, hcrNat, heq]
                           have hneI : ¬((cl.toNat : Int) = (cr.toNat : Int)) := by omega
                           simp [h, hneI])
                      | (rw [hclNat, hcrNat]
                         by_cases h : cl.toNat < cr.toNat <;>
                           simp [h, show ((cl.toNat : Int) < (cr.toNat : Int)) ↔ cl.toNat < cr.toNat
                             by omega])
                      | (rw [hclNat, hcrNat]
                         by_cases h : cl.toNat ≤ cr.toNat <;>
                           simp [h, show ((cl.toNat : Int) ≤ (cr.toNat : Int)) ↔ cl.toNat ≤ cr.toNat
                             by omega])
                      | (rw [hclNat, hcrNat]
                         by_cases h : cr.toNat < cl.toNat <;>
                           simp [h, show ((cl.toNat : Int) > (cr.toNat : Int)) ↔ cr.toNat < cl.toNat
                             by omega])
                      | (rw [hclNat, hcrNat]
                         by_cases h : cr.toNat ≤ cl.toNat <;>
                           simp [h, show ((cl.toNat : Int) ≥ (cr.toNat : Int)) ↔ cr.toNat ≤ cl.toNat
                             by omega])
          | unit | bool _ | enumZst =>
            dsimp only [AValRelV1, ValRelV1, AVal.eval, AVal.toTup, vals] at hrelR
            subst hrelR; simp [evalBinOp] at hbo
          | int _ | ovPair _ _ =>
            dsimp only [AValRelV1, ValRelV1, AVal.eval, AVal.toTup, vals] at hrelR
            rcases hrelR with ⟨_, rfl, _, _, _, _⟩; simp [evalBinOp] at hbo
          | ordering _ =>
            dsimp only [AValRelV1, ValRelV1, AVal.eval, AVal.toTup, vals] at hrelR
            rcases hrelR with ⟨_, rfl, _⟩; simp [evalBinOp] at hbo
          | enumScalar _ =>
            dsimp only [AValRelV1, ValRelV1, AVal.eval, AVal.toTup, vals] at hrelR
            rcases hrelR with ⟨_, _, rfl, _, _⟩; simp [evalBinOp] at hbo
          | sliceRef _ _ => exact False.elim hrelR
        | unit | enumZst =>
          dsimp only [AValRelV1, ValRelV1, AVal.eval, AVal.toTup, vals] at hrelL
          subst hrelL; simp [evalBinOp] at hbo
        | ordering _ =>
          dsimp only [AValRelV1, ValRelV1, AVal.eval, AVal.toTup, vals] at hrelL
          rcases hrelL with ⟨_, rfl, _⟩; simp [evalBinOp] at hbo
        | enumScalar _ =>
          dsimp only [AValRelV1, ValRelV1, AVal.eval, AVal.toTup, vals] at hrelL
          rcases hrelL with ⟨_, _, rfl, _, _⟩; simp [evalBinOp] at hbo
        | ovPair _ _ =>
          dsimp only [AValRelV1, ValRelV1, AVal.eval, AVal.toTup, vals] at hrelL
          rcases hrelL with ⟨_, rfl, _, _, _, _⟩; simp [evalBinOp] at hbo
        | sliceRef _ _ => exact False.elim hrelL

/-- Main Profile v1 Rvalue WP soundness theorem (`<= std3`). -/
public theorem compileRvalueV1_wp {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {locals : List ATy} (hwfLocs : ∀ a, a ∈ locals → a.wf)
    {slots slots' : List LocalSlot} {mem mem' : MemoryState}
    {env : AEnv QVal locals} (henv : EnvRelV1 locals slots env)
    {dstTy : ATy} (hdwf : dstTy.wf) {rv : Rvalue}
    (hrvs : rvalueSupportedV1 rv) {res : MVal}
    (heval : evalRvalue (locals.map ATy.toMirTy) slots mem dstTy.toMirTy rv =
      .ok (res, slots', mem'))
    (hchk : checkVal res dstTy.toMirTy = true)
    {k : AVal QVal dstTy → Expr QVal Cont rs}
    (hk : ∀ av', AValRelV1 dstTy res av' → wp Γ Q X (k av') m) :
    wp Γ Q X (compileRvalueV1 env dstTy rv k) m ∧ EnvRelV1 locals slots' env ∧ mem' = mem := by
  cases rv with
  | use opnd =>
    dsimp only [evalRvalue] at heval
    cases hs : evalOperandToSlot (locals.map ATy.toMirTy) slots mem
        (fun srcTy => MirTy.beq srcTy dstTy.toMirTy) opnd with
    | error _ => rw [hs] at heval; cases heval
    | ok tup =>
      rcases tup with ⟨srcMirTy, optV, sls1, mem1⟩
      rw [hs] at heval; dsimp only at heval
      by_cases hbeq : MirTy.beq srcMirTy dstTy.toMirTy = true
      · simp only [hbeq, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at heval
        cases optV with
        | none => cases heval
        | some v0 =>
          simp only [Except.ok.injEq, Prod.mk.injEq] at heval
          rcases heval with ⟨rfl, rfl, rfl⟩
          obtain ⟨a, av, hawf, htm, hevO, hrel, henv', hmem⟩ :=
            evalOperandAVal_sound hwfLocs henv hrvs hs
          have haeq : a = dstTy := aty_eq_of_mirTy_beq hawf hdwf (htm.symm ▸ hbeq)
          subst haeq
          refine ⟨?_, henv', hmem⟩
          dsimp only [compileRvalueV1]
          rw [hevO]; dsimp only
          rw [dite_eq_left (ATy.beq_iff.mpr rfl)]
          exact hk av hrel
      · simp only [hbeq, Bool.not_false, ↓reduceIte] at heval; cases heval
  | unaryOp uop opnd =>
    exact compileRvalueV1_unOp_wp hwfLocs henv hdwf hrvs heval hchk hk
  | cast ck opnd castTy =>
    cases ck with
    | intToInt =>
      rcases hrvs with ⟨hsuppO, cTy, hct, _⟩
      have ⟨hctm, hctwf⟩ := ATy.ofMirTy_sound hct
      dsimp only [evalRvalue] at heval
      cases hs : evalOperandToSlot (locals.map ATy.toMirTy) slots mem isIntLikeTy opnd with
      | error _ => rw [hs] at heval; cases heval
      | ok tup =>
        rcases tup with ⟨srcMirTy, optV, sls1, mem1⟩
        rw [hs] at heval; dsimp only at heval
        split at heval
        · cases heval
        · cases optV with
          | none => cases heval
          | some v0 =>
            dsimp only at heval
            cases hc : evalIntToIntCast v0 castTy with
            | error _ => rw [hc] at heval; cases heval
            | ok r0 =>
              rw [hc] at heval; simp only [Except.ok.injEq, Prod.mk.injEq] at heval
              rcases heval with ⟨rfl, rfl, rfl⟩
              obtain ⟨a, av, hawf, _, hevO, hrel, henv', hmem⟩ :=
                evalOperandAVal_sound hwfLocs henv hsuppO hs
              have hcEq : cTy = dstTy := by
                have htyR : Val.ty? r0 = some castTy := by
                  dsimp only [evalIntToIntCast] at hc
                  cases hlb : intLikeBits v0 with
                  | none => rw [hlb] at hc; cases hc
                  | some b =>
                    rw [hlb] at hc; dsimp only at hc
                    cases castTy with
                    | int wd sd =>
                      simp only [Except.ok.injEq] at hc; subst hc
                      have hwfT : ScalarVal.wf
                          ⟨wd, sd, truncateBits wd (BitVec.ofNat 128 b)⟩ = true := by
                        cases cTy with
                        | int _ _ nd =>
                          cases hctm
                          rcases hctwf with ⟨hnd, hdcases⟩
                          unfold ScalarVal.wf
                          apply beq_iff_eq.mpr; apply BitVec.eq_of_toNat_eq
                          rw [truncateBits_toNat hnd (by omega) (by omega),
                            truncateBits_toNat hnd (by omega) (by omega), Nat.mod_mod]
                        | _ => cases hctm
                      simp [Val.ty?, hwfT]
                    | char =>
                      by_cases hble : Nat.ble b 255 = true
                      · rw [ite_eq_left hble] at hc
                        simp only [Except.ok.injEq] at hc; subst hc; rfl
                      · rw [ite_eq_right hble] at hc; cases hc
                    | _ => cases hc
                unfold checkVal at hchk
                rw [htyR, ← hctm] at hchk
                exact aty_eq_of_mirTy_beq hctwf hdwf hchk
              subst hcEq
              refine ⟨?_, henv', hmem⟩
              dsimp only [compileRvalueV1]
              rw [hct, hevO]; dsimp only
              rw [ATy.beq_iff.mpr rfl]
              simp only [↓reduceIte]
              rw [← hctm] at hc
              exact emitIntCast_wp hawf hdwf hrel hc hk
    | _ => exact False.elim hrvs
  | discriminant place =>
    exact compileRvalueV1_discriminant_wp hwfLocs henv hdwf hrvs heval hchk hk
  | binaryOp op lhs rhs =>
    exact compileRvalueV1_binOp_wp hwfLocs henv hdwf hrvs.1 hrvs.2 heval hchk hk
  | _ => exact False.elim hrvs

#assert_std3 evalConstAVal_sound
#assert_std3 evalOperandAVal_sound
#assert_std3 compileRvalueV1_wp

end AnnealQbe
