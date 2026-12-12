module

public import LeanQbe.T.LeanLCNF.Sem.Perceus1

/-!
# Perceus Tier-P → Tier-H Soundness: Nat & UInt Primitive Simulations (`PerceusPrims1`)

Part 1 of safe primitive simulations (`primNatP_sim_fast`, `primUintP_sim`), plus shared
BitVec, String, `splitDot`, `HDecN`, `evalArgs`, and `ValRep` helpers used by `PerceusPrims`.
-/

set_option autoImplicit false

namespace LeanQbe.T.LeanLCNF.Sem

open LeanQbe.T
open LeanQbe.T.LeanLCNF
open LeanQbe.T.LeanLCNF.Runtime.Ref
open LeanQbe.T.LeanLCNF.Runtime.Spec
open LeanQbe.T.LeanLCNF.Runtime.Spec.Rt
open LeanQbe.T.LeanLCNF.Runtime.Spec.BigNum
open LeanQbe.T.LeanLCNF.Runtime.Spec.Containers
open LeanQbe.T.LeanLCNF.Runtime.Spec.Strings

/-! ## 1. BitVec, String, `splitDot` & `HDecN` Helpers -/

public theorem natRep_small {w : BitVec 64} {n : Nat} {objs : List LcnfObj}
    (hn : n < 2 ^ 63) : natRep w n objs ↔ w = BitVec.ofNat 64 (2 * n + 1) := by
  simp [natRep, hn]

private theorem natRep_of_small {n : Nat} (hn : n < 2 ^ 63) (objs : List LcnfObj) :
    natRep (BitVec.ofNat 64 (2 * n + 1)) n objs :=
  (natRep_small hn).mpr rfl

public theorem boxNat_and1_eq_one (n : Nat) :
    BitVec.ofNat 64 (2 * n + 1) &&& 1#64 = 1#64 :=
  bv64_tagged_and1_of_nat n

public theorem boxNat_pair_and1_ne_zero (a b : Nat) :
    (BitVec.ofNat 64 (2 * a + 1) &&& BitVec.ofNat 64 (2 * b + 1) &&& 1#64 == 0#64) = false := by
  rw [beq_eq_false_iff_ne]
  intro h
  have h0 := congrArg (fun x : BitVec 64 => x.toNat.testBit 0) h
  simp only [BitVec.toNat_and, BitVec.toNat_ofNat, Nat.testBit_and,
    Nat.testBit_mod_two_pow, show (0 : Nat) < 64 by decide, decide_true, Bool.true_and,
    Nat.mod_eq_of_lt (by decide : 1 < 2 ^ 64)] at h0
  revert h0; simp [Nat.testBit_zero]

@[simp] private theorem boxNat_testBit_zero (n : Nat) : (2 * n + 1).testBit 0 = true := by
  simp [Nat.testBit]

@[simp] private theorem boxNat_testBit_succ (n m : Nat) :
    (2 * n + 1).testBit (m + 1) = n.testBit m := by
  rw [Nat.testBit_succ, show (2 * n + 1) / 2 = n from by omega]

public theorem bv64_tagged_ofNat64 (x : BitVec 64) :
    x <<< 1 ||| 1#64 = BitVec.ofNat 64 (2 * x.toNat + 1) := by
  apply BitVec.eq_of_toNat_eq; apply Nat.eq_of_testBit_eq; intro i
  simp only [BitVec.toNat_or, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat,
    Nat.testBit_or, Nat.testBit_mod_two_pow, Nat.testBit_shiftLeft]
  by_cases hi : i < 64
  · cases i with
    | zero => simp [Nat.testBit_zero]
    | succ m => simp [hi, Nat.testBit_succ, BitVec.testBit_toNat]
  · simp [hi]

public theorem boxNat_add_eq {a b : Nat} (hs : a + b < 2 ^ 63) :
    let av := BitVec.ofNat 64 (2 * a + 1)
    let bv := BitVec.ofNat 64 (2 * b + 1)
    av - 1#64 + bv = BitVec.ofNat 64 (2 * (a + b) + 1) ∧ ¬(av - 1#64 + bv < bv) := by
  intro av bv
  have ha64 : 2 * a + 1 < 2 ^ 64 := by omega
  have hb64 : 2 * b + 1 < 2 ^ 64 := by omega
  have hab64 : 2 * (a + b) + 1 < 2 ^ 64 := by omega
  have h1le : (1#64 : BitVec 64) ≤ av := by
    simp only [av, BitVec.le_def, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha64]
    omega
  have hsub : (av - 1#64).toNat = 2 * a := by
    simp only [av, BitVec.toNat_sub_of_le h1le, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha64]
    omega
  have hadd_nat : (av - 1#64 + bv).toNat = 2 * (a + b) + 1 := by
    simp only [bv, BitVec.toNat_add, hsub, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hb64,
      Nat.mod_eq_of_lt (by omega : 2 * a + (2 * b + 1) < 2 ^ 64)]
    omega
  refine ⟨BitVec.eq_of_toNat_eq (by
    simp only [hadd_nat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hab64]), ?_⟩
  simp only [bv, BitVec.lt_def, hadd_nat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hb64]
  omega

private theorem boxNat_sub_eq {a b : Nat} (ha : a < 2 ^ 63) (hb : b < 2 ^ 63) :
    let av := BitVec.ofNat 64 (2 * a + 1)
    let bv := BitVec.ofNat 64 (2 * b + 1)
    (if av < bv then 1#64 else av - bv + 1#64) = BitVec.ofNat 64 (2 * (a - b) + 1) := by
  intro av bv
  have ha64 : 2 * a + 1 < 2 ^ 64 := by omega
  have hb64 : 2 * b + 1 < 2 ^ 64 := by omega
  have hlt_iff : av < bv ↔ a < b := by
    simp only [av, bv, BitVec.lt_def, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt ha64, Nat.mod_eq_of_lt hb64]
    omega
  by_cases h : a < b
  · rw [ite_eq_left (hlt_iff.mpr h), show a - b = 0 by omega]
  · rw [ite_eq_right (mt hlt_iff.mp h)]
    have hba : b ≤ a := Nat.not_lt.mp h
    have hle : bv ≤ av := by
      simp only [av, bv, BitVec.le_def, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt ha64, Nat.mod_eq_of_lt hb64]
      clear av bv hlt_iff h ha hb ha64 hb64; omega
    apply BitVec.eq_of_toNat_eq
    simp only [av, bv, BitVec.toNat_add, BitVec.toNat_sub_of_le hle, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt ha64, Nat.mod_eq_of_lt hb64,
      Nat.mod_eq_of_lt (by decide : 1 < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : 2 * a + 1 - (2 * b + 1) + 1 < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : 2 * (a - b) + 1 < 2 ^ 64)]
    clear av bv hlt_iff hle ha hb ha64 hb64 h; omega

private theorem boxNat_pred_sub_eq {av : Nat} (hav1 : 1 ≤ av) (hav63 : av < 2 ^ 63) :
    BitVec.ofNat 64 (2 * av + 1) - 2#64 = BitVec.ofNat 64 (2 * (av - 1) + 1) := by
  have ha64 : 2 * av + 1 < 2 ^ 64 := by omega
  have h2le : (2#64 : BitVec 64) ≤ BitVec.ofNat 64 (2 * av + 1) := by
    simp only [BitVec.le_def, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha64,
      Nat.mod_eq_of_lt (by decide : 2 < 2 ^ 64)]
    clear hav63 ha64; omega
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_sub_of_le h2le, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt ha64, Nat.mod_eq_of_lt (by decide : 2 < 2 ^ 64),
    Nat.mod_eq_of_lt (by omega : 2 * (av - 1) + 1 < 2 ^ 64)]
  clear hav63 ha64 h2le; omega

private theorem boxNat_shiftRight_eq (a b : Nat) (ha : a < 2 ^ 63) :
    (if b < 63 then BitVec.ofNat 64 (2 * a + 1) >>> (b + 1) <<< 1 ||| 1#64 else 1#64) =
      BitVec.ofNat 64 (2 * (a >>> b) + 1) := by
  by_cases hb : b < 63
  · simp only [hb, ↓reduceIte, bv64_tagged_ofNat64]
    have h1 : (BitVec.ofNat 64 (2 * a + 1) >>> (b + 1)).toNat = a >>> b := by
      simp only [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]
      rw [Nat.mod_eq_of_lt (by omega), show (2 * a + 1) / 2 ^ (b + 1) = a / 2 ^ b from by
        rw [Nat.pow_succ', ← Nat.div_div_eq_div_mul]; congr 1; omega]
    rw [h1]
  · have hzero : a >>> b = 0 := by
      rw [Nat.shiftRight_eq_div_pow]
      exact Nat.div_eq_of_lt
        (Nat.lt_of_lt_of_le ha (Nat.pow_le_pow_right (by omega) (by omega : 63 ≤ b)))
    simp [hb, hzero]

private theorem boxNat_land_eq (a b : Nat) :
    BitVec.ofNat 64 (2 * a + 1) &&& BitVec.ofNat 64 (2 * b + 1) =
      BitVec.ofNat 64 (2 * (a &&& b) + 1) := by
  apply BitVec.eq_of_toNat_eq; apply Nat.eq_of_testBit_eq; intro i
  simp only [BitVec.toNat_and, BitVec.toNat_ofNat, Nat.testBit_and, Nat.testBit_mod_two_pow]
  by_cases hi : i < 64
  · cases i <;> simp [hi, Nat.testBit_and]
  · simp [hi]

private theorem boxNat_lor_eq (a b : Nat) :
    BitVec.ofNat 64 (2 * a + 1) ||| BitVec.ofNat 64 (2 * b + 1) =
      BitVec.ofNat 64 (2 * (a ||| b) + 1) := by
  apply BitVec.eq_of_toNat_eq; apply Nat.eq_of_testBit_eq; intro i
  simp only [BitVec.toNat_or, BitVec.toNat_ofNat, Nat.testBit_or, Nat.testBit_mod_two_pow]
  by_cases hi : i < 64
  · cases i <;> simp [hi, Nat.testBit_or]
  · simp [hi]

private theorem boxNat_xor_eq (a b : Nat) :
    BitVec.ofNat 64 (2 * a + 1) ^^^ BitVec.ofNat 64 (2 * b + 1) ||| 1#64 =
      BitVec.ofNat 64 (2 * (a ^^^ b) + 1) := by
  apply BitVec.eq_of_toNat_eq; apply Nat.eq_of_testBit_eq; intro i
  simp only [BitVec.toNat_or, BitVec.toNat_xor, BitVec.toNat_ofNat, Nat.testBit_or,
    Nat.testBit_xor, Nat.testBit_mod_two_pow, Nat.mod_eq_of_lt (by decide : 1 < 2 ^ 64)]
  by_cases hi : i < 64
  · cases i <;> simp [hi, Nat.testBit_xor, Nat.testBit_succ]
  · simp [hi, Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (by decide : 1 < 2 ^ 64)
      (Nat.pow_le_pow_right (by omega) (by omega : 64 ≤ i)))]

private theorem byteArray_toList_length (bs : ByteArray) : bs.toList.length = bs.size := by
  have hloop : ∀ (n : Nat) (i : Nat) (acc : List UInt8),
      bs.size - i = n → i ≤ bs.size →
      (ByteArray.toList.loop bs i acc).length = acc.length + n := by
    intro n
    induction n with
    | zero =>
      intro i acc hsub hle
      have heq : i = bs.size := by omega
      rw [ByteArray.toList.loop.eq_1]; simp [heq]
    | succ k ih =>
      intro i acc hsub hle
      have hlt : i < bs.size := by omega
      rw [ByteArray.toList.loop.eq_1]; simp only [hlt, ↓reduceIte]
      have hrec := ih (i + 1) (bs.get! i :: acc) (by omega) (by omega)
      simp only [List.length_cons] at hrec; omega
  simpa [ByteArray.toList] using hloop bs.size 0 [] (by omega) (Nat.zero_le _)

public theorem string_toUTF8_toList_length (s : String) :
    s.toUTF8.toList.length = s.utf8ByteSize := by
  rw [String.toUTF8_eq_toByteArray, byteArray_toList_length, String.size_toByteArray]

public theorem HDecN_one_odd {x : BitVec 64} {K : HState → Prop} {σ : HState}
    (hodd : x &&& 1#64 ≠ 0#64) (hk : K σ) :
    HDecN x LcTy.tobject true 1 K σ := by
  change HDec1Pre x LcTy.tobject true σ ∧ ∀ σ', HDec1Rel x LcTy.tobject σ σ' → K σ'
  refine ⟨?_, fun σ' hrel => ?_⟩
  · simp [HDec1Pre, LcTy.needsRc, hodd]
  · simp only [HDec1Rel, LcTy.needsRc, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
      eq_true hodd] at hrel
    subst hrel; exact hk

/-! ## 2. Evaluation & `ValRep` Helpers -/

public theorem evalArg_cons_p {envP : PValEnv} {a : LcArg} {as : List LcArg} {pvs : List PVal}
    (hp : envP.evalArgs (a :: as) = some pvs) :
    ∃ pa rest, pvs = pa :: rest ∧ envP.evalArg a = some pa ∧ envP.evalArgs as = some rest := by
  change (match envP.evalArg a, envP.evalArgs as with
    | some v, some vs => some (v :: vs) | _, _ => none) = some pvs at hp
  cases h1 : envP.evalArg a with
  | none => rw [h1] at hp; cases hp
  | some pa =>
    rw [h1] at hp
    cases h2 : envP.evalArgs as with
    | none => rw [h2] at hp; cases hp
    | some rest => rw [h2] at hp; cases hp; exact ⟨pa, rest, rfl, rfl, rfl⟩

public theorem evalArg_cons_h {envH : HValEnv} {a : LcArg} {as : List LcArg} {ws : List Word}
    (hw : envH.evalArgsOwn (a :: as) = some ws) :
    ∃ wa rest, ws = wa :: rest ∧
      envH.evalArgOwn a = some wa ∧ envH.evalArgsOwn as = some rest := by
  change (match envH.evalArgOwn a, envH.evalArgsOwn as with
    | some v, some vs => some (v :: vs) | _, _ => none) = some ws at hw
  cases h1 : envH.evalArgOwn a with
  | none => rw [h1] at hw; cases hw
  | some wa =>
    rw [h1] at hw
    cases h2 : envH.evalArgsOwn as with
    | none => rw [h2] at hw; cases hw
    | some rest => rw [h2] at hw; cases hw; exact ⟨wa, rest, rfl, rfl, rfl⟩

public theorem evalArgs_len_one {envP : PValEnv} {envH : HValEnv} {a : LcArg}
    {pvs : List PVal} {ws : List Word}
    (hp : envP.evalArgs [a] = some pvs) (hw : envH.evalArgsOwn [a] = some ws) :
    ∃ pa wa, pvs = [pa] ∧ ws = [wa] ∧ envP.evalArg a = some pa ∧ envH.evalArgOwn a = some wa := by
  obtain ⟨pa, rp, rfl, h1p, hp1⟩ := evalArg_cons_p hp
  obtain ⟨wa, rw1, rfl, h1h, hw1⟩ := evalArg_cons_h hw
  cases hp1; cases hw1
  exact ⟨pa, wa, rfl, rfl, h1p, h1h⟩

public theorem evalArgs_len_two {envP : PValEnv} {envH : HValEnv} {a b : LcArg}
    {pvs : List PVal} {ws : List Word}
    (hp : envP.evalArgs [a, b] = some pvs) (hw : envH.evalArgsOwn [a, b] = some ws) :
    ∃ pa pb wa wb, pvs = [pa, pb] ∧ ws = [wa, wb] ∧
      envP.evalArg a = some pa ∧ envP.evalArg b = some pb ∧
      envH.evalArgOwn a = some wa ∧ envH.evalArgOwn b = some wb := by
  obtain ⟨pa, rp1, rfl, h1p, hp1⟩ := evalArg_cons_p hp
  obtain ⟨wa, rw1, rfl, h1h, hw1⟩ := evalArg_cons_h hw
  obtain ⟨pb, wb, rfl, rfl, h2p, h2h⟩ := evalArgs_len_one hp1 hw1
  exact ⟨pa, pb, wa, wb, rfl, rfl, h1p, h2p, h1h, h2h⟩

public theorem argNonSc_info_of {rf : RcFrame} {σ : HState}
    (hvar : ∀ v ∈ rf.ctx.vars, VarInv v rf σ.objs)
    {a : LcArg} {pv : PVal} {w : Word}
    (ha_ns : (match a with
      | .erased => true
      | .var x => match rf.ctx.get? x with | some v => !v.ty.isScalar | none => false) = true)
    (hlive : a = .erased ∨ ∃ z v, a = .var z ∧ rf.ctx.get? z = some v ∧ v.isLive = true)
    (hep : rf.envP.evalArg a = some pv) (heh : rf.envH.evalArgOwn a = some w) :
    (a = .erased ∧ pv = .erased ∧ w = Word.i64 1#64 ∧ ValRep .tobject pv w σ.objs) ∨
    (∃ z vz, a = .var z ∧ rf.ctx.get? z = some vz ∧ ¬vz.ty.isScalar ∧
      rf.envH z = some (vz.ty, w) ∧ ValRep vz.ty pv w σ.objs) := by
  cases a with
  | erased =>
    cases hep; cases heh
    exact Or.inl ⟨rfl, rfl, rfl, by
      unfold ValRep
      exact ⟨1#64, rfl, rfl, (fun h => by cases h), (fun _ => by decide)⟩⟩
  | var z =>
    dsimp only at ha_ns
    cases hgz : rf.ctx.get? z with
    | none => rw [hgz] at ha_ns; cases ha_ns
    | some vz =>
      rw [hgz] at ha_ns
      have hzl : vz.isLive = true := by
        rcases hlive with h | ⟨z', v', hq, hg', hl'⟩
        · cases h
        · cases hq; rw [hgz] at hg'; cases hg'; exact hl'
      obtain ⟨pv', w', hep', heh', hrep', _⟩ := hvar vz (RcCtx.get?_mem hgz).1 hzl
      rw [(RcCtx.get?_mem hgz).2] at hep' heh'
      change rf.envP z = some pv at hep; rw [hep'] at hep; cases hep
      change (rf.envH z).map Prod.snd = some w at heh; rw [heh'] at heh; cases heh
      have hns : ¬vz.ty.isScalar = true := by
        change (!vz.ty.isScalar) = true at ha_ns
        cases hsc : vz.ty.isScalar
        · decide
        · rw [hsc] at ha_ns; cases ha_ns
      exact Or.inr ⟨z, vz, rfl, hgz, hns, heh', hrep'⟩

public theorem argNonSc_rep_of {rf : RcFrame} {σ : HState}
    (hvar : ∀ v ∈ rf.ctx.vars, VarInv v rf σ.objs)
    {a : LcArg} {pv : PVal} {w : Word}
    (ha_ns : (match a with
      | .erased => true
      | .var x => match rf.ctx.get? x with | some v => !v.ty.isScalar | none => false) = true)
    (hlive : a = .erased ∨ ∃ z v, a = .var z ∧ rf.ctx.get? z = some v ∧ v.isLive = true)
    (hep : rf.envP.evalArg a = some pv) (heh : rf.envH.evalArgOwn a = some w) :
    ∃ ty, ¬ty.isScalar ∧ ValRep ty pv w σ.objs := by
  rcases argNonSc_info_of hvar ha_ns hlive hep heh with
    ⟨_, _, _, hrep⟩ | ⟨_, vz, _, _, hns, _, hrep⟩
  · exact ⟨.tobject, by decide, hrep⟩
  · exact ⟨vz.ty, hns, hrep⟩

public theorem valRep_nat_small_word {ty : LcTy} {n : Nat} {w : Word} {objs : List LcnfObj}
    (hns : ¬ty.isScalar) (hn : n < 2 ^ 63) (hrep : ValRep ty (PVal.nat n) w objs) :
    w = Word.i64 (BitVec.ofNat 64 (2 * n + 1)) := by
  unfold ValRep at hrep
  simp only [Bool.eq_false_iff.mpr hns, Bool.false_eq_true, ↓reduceIte] at hrep
  rcases hrep with ⟨bv, hw, hobj, _, _⟩
  change natRep bv n objs at hobj
  rw [natRep_small hn] at hobj
  rw [hw, hobj]

public theorem retValRep_small_nat {retTy : LcTy} {n : Nat} {objs : List LcnfObj}
    (ht : (retTy == LcTy.tobject || retTy == LcTy.tagged) = true) (hn : n < 2 ^ 63) :
    let rw := Word.i64 (BitVec.ofNat 64 (2 * n + 1))
    ValRep retTy (PVal.nat n) rw objs ∧
      (¬retTy.isScalar → ∃ bv, rw = Word.i64 bv ∧ bv &&& 1#64 ≠ 0#64) := by
  intro rw
  have hns : retTy.isScalar = false := by revert ht; cases retTy <;> decide
  have hno : retTy ≠ LcTy.object := by intro h; rw [h] at ht; revert ht; decide
  refine ⟨?_, fun _ => ⟨BitVec.ofNat 64 (2 * n + 1), rfl, boxNat_and1_ne_zero n⟩⟩
  unfold ValRep
  simp only [hns, Bool.false_eq_true, ↓reduceIte]
  exact ⟨BitVec.ofNat 64 (2 * n + 1), rfl, natRep_of_small hn objs, fun h => absurd h hno,
    fun _ => boxNat_and1_ne_zero n⟩

private theorem retValRep_bool {retTy : LcTy} (ht : retTy = LcTy.uint8) (b : Bool)
    (objs : List LcnfObj) :
    let rw := Word.i8 (if b = true then 1#8 else 0#8)
    ValRep retTy (PVal.bool b) rw objs ∧
      (¬retTy.isScalar → ∃ bv, rw = Word.i64 bv ∧ bv &&& 1#64 ≠ 0#64) := by
  subst ht
  refine ⟨?_, fun h => absurd (by decide : LcTy.uint8.isScalar = true) h⟩
  unfold ValRep
  simp only [LcTy.isScalar, ↓reduceIte, ScalarRep, LcTy.width]
  exact Or.inl ⟨if b = true then 1#8 else 0#8, rfl, rfl⟩

public theorem retValRep_bits {retTy : LcTy} {w : Nat}
    (hw : retTy.isScalar = true ∧ retTy.width = w)
    (bv : BitVec w) (objs : List LcnfObj) :
    let rw : Word := ⟨Ty.bits w, bv⟩
    ValRep retTy (PVal.bits w bv) rw objs ∧
      (¬retTy.isScalar → ∃ bv', rw = Word.i64 bv' ∧ bv' &&& 1#64 ≠ 0#64) := by
  refine ⟨?_, fun h => absurd hw.1 h⟩
  unfold ValRep
  simp only [hw.1, ↓reduceIte, ScalarRep]
  cases retTy with
  | uint8 | uint16 | uint32 | uint64 | usize | float =>
    simp only [LcTy.width] at hw; cases hw.2; exact Or.inl ⟨bv, rfl, rfl⟩
  | object | tobject | tagged | erased | void => exact absurd hw.1 (by decide)

/-! ## 3. `primNatP_sim_fast` -/

public theorem dite_opt_some {α : Type} {c : Prop} [Decidable c]
    {t : c → Option α} {e : ¬c → Option α} {v : α} {P : Prop}
    (ht : ∀ hc : c, t hc = some v → P) (he : ∀ hnc : ¬c, e hnc = some v → P)
    (h : dite c t e = some v) : P := by
  by_cases hc : c
  · rw [dite_eq_left hc] at h; exact ht hc h
  · rw [dite_eq_right hc] at h; exact he hc h

public theorem natBinSlowInfo?_cases {op : String} {info : Nat × Nat × Bool}
    (h : natBinSlowInfo? op = some info) :
    op = "add" ∨ op = "sub" ∨ op = "mul" ∨ op = "div" ∨ op = "mod" ∨
    op = "decEq" ∨ op = "beq" ∨ op = "decLt" ∨ op = "blt" ∨ op = "decLe" ∨
    op = "ble" ∨ op = "shiftRight" ∨ op = "land" ∨ op = "lor" ∨ op = "xor" ∨
    op = "shiftLeft" := by
  unfold natBinSlowInfo? natBinFast?.match_1 at h
  revert h
  exact dite_opt_some (fun h _ => Or.inl h) (fun _ =>
    dite_opt_some (fun h _ => Or.inr (Or.inl h)) (fun _ =>
    dite_opt_some (fun h _ => Or.inr (Or.inr (Or.inl h))) (fun _ =>
    dite_opt_some (fun h _ => Or.inr (Or.inr (Or.inr (Or.inl h)))) (fun _ =>
    dite_opt_some (fun h _ => Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))) (fun _ =>
    dite_opt_some (fun h _ => Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))) (fun _ =>
    dite_opt_some (fun h _ =>
      Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))) (fun _ =>
    dite_opt_some (fun h _ =>
      Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))))) (fun _ =>
    dite_opt_some (fun h _ =>
      Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))))) (fun _ =>
    dite_opt_some (fun h _ =>
      Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
        (Or.inl h)))))))))) (fun _ =>
    dite_opt_some (fun h _ =>
      Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
        (Or.inl h))))))))))) (fun _ =>
    dite_opt_some (fun h _ =>
      Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
        (Or.inl h)))))))))))) (fun _ =>
    dite_opt_some (fun h _ =>
      Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
        (Or.inr (Or.inl h))))))))))))) (fun _ =>
    dite_opt_some (fun h _ =>
      Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
        (Or.inr (Or.inr (Or.inl h)))))))))))))) (fun _ =>
    dite_opt_some (fun h _ =>
      Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
        (Or.inr (Or.inr (Or.inr (Or.inl h))))))))))))))) (fun _ =>
    dite_opt_some (fun h _ =>
      Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
        (Or.inr (Or.inr (Or.inr (Or.inr h))))))))))))))) (fun _ h => by cases h))))))))))))))))

private theorem sparse_nat2_eq_some {f : Nat → Nat → PVal} {pa pb pv : PVal}
    (h : PVal.beq._sparseCasesOn_3 (motive_1 := fun _ => Option PVal) pa
          (fun a => PVal.beq._sparseCasesOn_3 (motive_1 := fun _ => Option PVal) pb
            (fun b => some (f a b)) (fun _ => none))
          (fun _ => none) = some pv) :
    ∃ av bv, pa = PVal.nat av ∧ pb = PVal.nat bv := by
  cases pa with
  | nat av =>
    cases pb with
    | nat bv => exact ⟨av, bv, rfl, rfl⟩
    | erased | bits _ _ | str _ | ctor _ _ _ | arr _ | barr _ | int _ | clo _ _ _ => cases h
  | erased | bits _ _ | str _ | ctor _ _ _ | arr _ | barr _ | int _ | clo _ _ _ => cases h

public theorem primNatP_bin_nat {op : String} {pa pb pv_res : PVal}
    (hp : primNatP op [pa, pb] = some pv_res) :
    ∃ av bv, pa = PVal.nat av ∧ pb = PVal.nat bv := by
  have h1 : ∀ {h : PVal.beq._sparseCasesOn_3 (motive_1 := fun _ => Option PVal) pa
      (fun _ => none) (fun _ => none) = some pv_res}, False := by
    intro h; cases pa <;> cases h
  unfold primNatP primNatP.match_1 at hp
  revert hp
  exact
    dite_opt_some (fun h h' => by subst h; exact sparse_nat2_eq_some h') (fun _ =>
    dite_opt_some (fun h h' => by subst h; exact sparse_nat2_eq_some h') (fun _ =>
    dite_opt_some (fun h h' => by subst h; exact sparse_nat2_eq_some h') (fun _ =>
    dite_opt_some (fun h h' => by subst h; exact sparse_nat2_eq_some h') (fun _ =>
    dite_opt_some (fun h h' => by subst h; exact sparse_nat2_eq_some h') (fun _ =>
    dite_opt_some (fun h h' => by subst h; exact sparse_nat2_eq_some h') (fun _ =>
    dite_opt_some (fun h h' => by subst h; exact sparse_nat2_eq_some h') (fun _ =>
    dite_opt_some (fun h h' => by subst h; exact sparse_nat2_eq_some h') (fun _ =>
    dite_opt_some (fun h h' => by subst h; exact sparse_nat2_eq_some h') (fun _ =>
    dite_opt_some (fun h h' => by subst h; exact sparse_nat2_eq_some h') (fun _ =>
    dite_opt_some (fun h h' => by subst h; exact sparse_nat2_eq_some h') (fun _ =>
    dite_opt_some (fun h h' => by subst h; exact sparse_nat2_eq_some h') (fun _ =>
    dite_opt_some (fun h h' => by subst h; exact sparse_nat2_eq_some h') (fun _ =>
    dite_opt_some (fun h h' => by subst h; exact sparse_nat2_eq_some h') (fun _ =>
    dite_opt_some (fun h h' => by subst h; exact sparse_nat2_eq_some h') (fun _ =>
    dite_opt_some (fun h h' => by subst h; exact sparse_nat2_eq_some h') (fun _ =>
    dite_opt_some (fun h h' => by subst h; exact sparse_nat2_eq_some h') (fun _ =>
    dite_opt_some (fun h h' => by subst h; exact sparse_nat2_eq_some h') (fun _ =>
    dite_opt_some (fun h h' => by subst h; exact False.elim (h1 (h := h'))) (fun _ =>
    dite_opt_some (fun h h' => by subst h; exact False.elim (h1 (h := h'))) (fun _ =>
    dite_opt_some (fun h h' => by subst h; exact False.elim (h1 (h := h')))
      (fun _ h => by cases h)))))))))))))))))))))

private theorem hNatPrimWp_of_fast {rt : BitVec 64} {op : String} {a b : BitVec 64}
    {w : Word} {code resW : Nat} {isBits : Bool} {K : HPost} {X : HXPost} {σ : HState}
    (hi : natBinSlowInfo? op = some (code, resW, isBits))
    (hf : natBinFast? op a b = some w) (hk : K w σ) :
    HNatPrimWp rt op [Word.i64 a, Word.i64 b] K X σ := by
  unfold HNatPrimWp
  rw [hi]
  change (match natBinFast? op a b with
    | some w => K w σ
    | none => if isBits then HNatBitsSlowWp rt code a b resW K σ
              else HNatArithSlowWp rt code a b resW K σ)
  rw [hf]
  exact hk

private theorem natBinFast?_of_body {op : String} {a b : BitVec 64}
    (body : Option Word) {w : Word}
    (hpair : ((a &&& b) &&& 1#64 == 0#64) = false)
    (hdef : natBinFast? op a b =
      if ((a &&& b) &&& 1#64 == 0#64) = true then none else body)
    (hb : body = some w) : natBinFast? op a b = some w := by
  rw [hdef, ite_eq_right (by rw [hpair]; decide), hb]

private theorem natBinFast?_of_word {op : String} {a b : BitVec 64}
    {body w : Word}
    (hpair : ((a &&& b) &&& 1#64 == 0#64) = false)
    (hb : body = w)
    (hdef : natBinFast? op a b =
      if ((a &&& b) &&& 1#64 == 0#64) = true then none else some body) :
    natBinFast? op a b = some w := by
  rw [hdef, ite_eq_right (by rw [hpair]; decide), hb]

private theorem primResSafe_nat_bin_lt {name op : String} {av bv : Nat}
    (hsplit : splitDot name = ["Nat", op])
    (hop : op = "add" ∨ op = "sub" ∨ op = "mul" ∨ op = "div" ∨ op = "mod" ∨
      op = "decEq" ∨ op = "beq" ∨ op = "decLt" ∨ op = "blt" ∨ op = "decLe" ∨
      op = "ble" ∨ op = "shiftRight" ∨ op = "land" ∨ op = "lor" ∨ op = "xor" ∨
      op = "shiftLeft")
    (hsafe : primResSafe name [.nat av, .nat bv]) :
    av < 2 ^ 63 ∧ bv < 2 ^ 63 := by
  rcases hop with h | h | h | h | h | h | h | h | h | h |
    h | h | h | h | h | h
  all_goals
    have hn : name = "Nat." ++ op :=
      splitDot_inj (hsplit.trans (by subst h; rfl))
    subst h
    rw [hn] at hsafe
    first
    | exact hsafe
    | exact ⟨by change av + bv < 2 ^ 63 at hsafe; omega,
        by change av + bv < 2 ^ 63 at hsafe; omega⟩
    | exact ⟨hsafe.1, by have := hsafe.2.1; omega⟩

public theorem primNatP_sim_fast {rt : BitVec 64} {rf : RcFrame} {σ : HState}
    (hvar : ∀ v ∈ rf.ctx.vars, VarInv v rf σ.objs)
    {name op : String} (hsplit : splitDot name = ["Nat", op])
    {as : List LcArg} {pvs : List PVal} {ws : List Word} {retTy : LcTy}
    (hwf : perceusPrimWf name as.length = true)
    (hretwf : perceusPrimRetWf name retTy = true)
    (hargswf : perceusPrimArgsWf rf.ctx name as = true)
    (hlive : ∀ a ∈ as, a = .erased ∨ ∃ z v, a = .var z ∧ rf.ctx.get? z = some v ∧ v.isLive = true)
    (hpvs : rf.envP.evalArgs as = some pvs) (hws : rf.envH.evalArgsOwn as = some ws)
    (hsafe : primResSafe name pvs) {pv_res : PVal} (hprim : primNatP op pvs = some pv_res)
    {K : HPost} {X : HXPost}
    (hk : ∀ {rw : Word}, ValRep retTy pv_res rw σ.objs →
      (¬retTy.isScalar → ∃ bv, rw = Word.i64 bv ∧ bv &&& 1#64 ≠ 0#64) → K rw σ) :
    HNatPrimWp rt op ws K X σ := by
  have has_all : as.all (fun a => match a with
      | .erased => true
      | .var x => match rf.ctx.get? x with | some v => !v.ty.isScalar | none => false) = true := by
    have h := hargswf; unfold perceusPrimArgsWf at h; rw [hsplit] at h
    rcases as with _ | ⟨a1, _ | ⟨a2, _ | _⟩⟩ <;> exact h
  cases hinfo : natBinSlowInfo? op with
  | none =>
    have hpred : op = "pred" ∧ as.length = 1 := by
      have h := hwf; unfold perceusPrimWf at h; rw [hsplit] at h
      change (match natBinSlowInfo? op, as.length with
        | some _, 2 => true | none, _ => op == "pred" && as.length == 1
        | _, _ => false) = true at h
      rw [hinfo] at h; simp only [Bool.and_eq_true, beq_iff_eq] at h
      exact h
    rcases hpred with ⟨rfl, hlen⟩
    have hname : name = "Nat.pred" := splitDot_inj hsplit
    subst hname
    rcases as with _ | ⟨a, _ | _⟩ <;> simp at hlen
    obtain ⟨pa, wa, rfl, rfl, h1p, h1h⟩ := evalArgs_len_one hpvs hws
    cases pa with
    | nat av =>
      cases hprim
      change av < 2 ^ 63 at hsafe
      obtain ⟨tya, hnsa, hrepa⟩ := argNonSc_rep_of hvar
        ((List.all_eq_true.mp has_all) a List.mem_cons_self) (hlive a List.mem_cons_self) h1p h1h
      rw [valRep_nat_small_word hnsa hsafe hrepa]
      have hodd : (BitVec.ofNat 64 (2 * av + 1) &&& 1#64 != 0#64) = true := by
        rw [boxNat_and1_eq_one]; decide
      change (if (BitVec.ofNat 64 (2 * av + 1) &&& 1#64 != 0#64) = true then
          K (Word.i64 (if BitVec.ofNat 64 (2 * av + 1) = 1#64 then 1#64
            else BitVec.ofNat 64 (2 * av + 1) - 2#64)) σ
        else HNatArithSlowWp rt 17 (BitVec.ofNat 64 (2 * av + 1)) 1#64 64 K σ)
      rw [ite_eq_left hodd]
      have hres_eq : (if BitVec.ofNat 64 (2 * av + 1) = 1#64 then 1#64
          else BitVec.ofNat 64 (2 * av + 1) - 2#64) = BitVec.ofNat 64 (2 * (av - 1) + 1) := by
        by_cases h0 : av = 0
        · subst h0; simp
        · have hne : BitVec.ofNat 64 (2 * av + 1) ≠ 1#64 := fun heq => by
            have ht := congrArg BitVec.toNat heq
            simp only [BitVec.toNat_ofNat] at ht; omega
          simp only [hne, ↓reduceIte]
          exact boxNat_pred_sub_eq (by omega) hsafe
      rw [hres_eq]
      change (retTy == LcTy.tobject || retTy == LcTy.tagged) = true at hretwf
      have hrv := retValRep_small_nat hretwf (by omega : av - 1 < 2 ^ 63) (objs := σ.objs)
      exact hk hrv.1 hrv.2
    | erased | bits _ _ | str _ | ctor _ _ _ | arr _ | barr _ | int _ | clo _ _ _ =>
      cases hprim
  | some info =>
    rcases info with ⟨code, resW, isBits⟩
    have hlen : as.length = 2 := by
      have h := hwf; unfold perceusPrimWf at h; rw [hsplit] at h
      change (match natBinSlowInfo? op, as.length with
        | some _, 2 => true | none, _ => op == "pred" && as.length == 1
        | _, _ => false) = true at h
      rw [hinfo] at h; rcases as with _ | ⟨_, _ | ⟨_, _ | _⟩⟩ <;> simp at h ⊢
    rcases as with _ | ⟨a, _ | ⟨b, _ | _⟩⟩ <;> simp at hlen
    obtain ⟨pa, pb, wa, wb, rfl, rfl, h1p, h2p, h1h, h2h⟩ := evalArgs_len_two hpvs hws
    have hop := natBinSlowInfo?_cases hinfo
    obtain ⟨av, bv, rfl, rfl⟩ := primNatP_bin_nat hprim
    obtain ⟨tya, hnsa, hrepa⟩ := argNonSc_rep_of hvar
      ((List.all_eq_true.mp has_all) a List.mem_cons_self)
      (hlive a List.mem_cons_self) h1p h1h
    obtain ⟨tyb, hnsb, hrepb⟩ := argNonSc_rep_of hvar
      ((List.all_eq_true.mp has_all) b (by simp)) (hlive b (by simp)) h2p h2h
    obtain ⟨ha63, hb63⟩ := primResSafe_nat_bin_lt hsplit hop hsafe
    rw [valRep_nat_small_word hnsa ha63 hrepa, valRep_nat_small_word hnsb hb63 hrepb]
    have hpair := boxNat_pair_and1_ne_zero av bv
    have hxa := boxNat_rshift1_toNat ha63
    have hyb := boxNat_rshift1_toNat hb63
    have hav2 : (BitVec.ofNat 64 (2 * av + 1)).toNat = 2 * av + 1 := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    have hbv2 : (BitVec.ofNat 64 (2 * bv + 1)).toNat = 2 * bv + 1 := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    have hc_eq : (BitVec.ofNat 64 (2 * av + 1) = BitVec.ofNat 64 (2 * bv + 1)) ↔
        (av = bv) := ⟨fun h => by have := congrArg BitVec.toNat h; rw [hav2, hbv2] at this; omega,
      fun h => by subst h; rfl⟩
    have hc_lt : (BitVec.ofNat 64 (2 * av + 1) < BitVec.ofNat 64 (2 * bv + 1)) ↔
        (av < bv) := by simp only [BitVec.lt_def, hav2, hbv2]; omega
    have hc_le : (BitVec.ofNat 64 (2 * av + 1) ≤ BitVec.ofNat 64 (2 * bv + 1)) ↔
        (av ≤ bv) := by simp only [BitVec.le_def, hav2, hbv2]; omega
    have hcmp_step : ∀ {p : Bool},
        (if p = true then 1#8 else 0#8) = (if b : p = true then 1#8 else 0#8) := fun {_} => rfl
    have hrt_cmp : (op = "decEq" ∨ op = "beq" ∨ op = "decLt" ∨ op = "blt" ∨
        op = "decLe" ∨ op = "ble") → retTy = LcTy.uint8 := fun hcmp => by
      have h := hretwf; unfold perceusPrimRetWf at h; rw [hsplit] at h
      rcases hcmp with rfl | rfl | rfl | rfl | rfl | rfl <;>
        (cases retTy <;> first | rfl | exact absurd h Bool.false_ne_true)
    have hcmp_run : ∀ (b : Bool) (w8 : BitVec 8),
        pv_res = PVal.bool b →
        retTy = LcTy.uint8 →
        natBinFast? op (BitVec.ofNat 64 (2 * av + 1)) (BitVec.ofNat 64 (2 * bv + 1)) =
          some (Word.i8 w8) →
        w8 = (if b = true then 1#8 else 0#8) →
        HNatPrimWp rt op
          [Word.i64 (BitVec.ofNat 64 (2 * av + 1)), Word.i64 (BitVec.ofNat 64 (2 * bv + 1))]
          K X σ := fun b w8 hpv hrt_eq hfast hw8 => by
      subst hpv; subst hw8
      have hrv := retValRep_bool hrt_eq b σ.objs
      exact hNatPrimWp_of_fast hinfo hfast (hk hrv.1 hrv.2)
    have hnat_run : ∀ (nres : Nat) (hn63 : nres < 2 ^ 63),
        pv_res = PVal.nat nres →
        (retTy == LcTy.tobject || retTy == LcTy.tagged) = true →
        natBinFast? op (BitVec.ofNat 64 (2 * av + 1)) (BitVec.ofNat 64 (2 * bv + 1)) =
          some (Word.i64 (BitVec.ofNat 64 (2 * nres + 1))) →
        HNatPrimWp rt op
          [Word.i64 (BitVec.ofNat 64 (2 * av + 1)), Word.i64 (BitVec.ofNat 64 (2 * bv + 1))]
          K X σ := fun nres hn63 hpv hrt_eq hfast => by
      subst hpv
      have hrv := retValRep_small_nat hrt_eq hn63 (objs := σ.objs)
      exact hNatPrimWp_of_fast hinfo hfast (hk hrv.1 hrv.2)
    rcases hop with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl
    · have hn : name = "Nat.add" := splitDot_inj hsplit; subst hn
      cases hprim; change av + bv < 2 ^ 63 at hsafe
      obtain ⟨hadd, hnlt⟩ := boxNat_add_eq hsafe
      let r := BitVec.ofNat 64 (2 * av + 1) - 1#64 + BitVec.ofNat 64 (2 * bv + 1)
      refine hnat_run (av + bv) hsafe rfl hretwf
        (natBinFast?_of_body (if !(r < BitVec.ofNat 64 (2 * bv + 1)) then some (Word.i64 r)
          else none) hpair rfl ?_)
      dsimp only [r]
      rw [ite_eq_left (by simp [hnlt]), hadd]
    · have hn : name = "Nat.sub" := splitDot_inj hsplit; subst hn
      cases hprim
      exact hnat_run (av - bv) (by omega) rfl hretwf
        (natBinFast?_of_word hpair (congrArg Word.i64 (boxNat_sub_eq ha63 hb63)) rfl)
    · have hn : name = "Nat.mul" := splitDot_inj hsplit; subst hn
      cases hprim; change av < 2 ^ 63 ∧ bv < 2 ^ 63 ∧ av * bv < 2 ^ 63 at hsafe
      let x := (BitVec.ofNat 64 (2 * av + 1) >>> 1).toNat
      let y := (BitVec.ofNat 64 (2 * bv + 1) >>> 1).toNat
      refine hnat_run (av * bv) hsafe.2.2 rfl hretwf
        (natBinFast?_of_body (if x * y < 2 ^ 63 then
          some (Word.i64 (BitVec.ofNat 64 (2 * (x * y) + 1))) else none) hpair rfl ?_)
      dsimp only [x, y]; simp only [hxa, hyb, hsafe.2.2, ↓reduceIte]
    · have hn : name = "Nat.div" := splitDot_inj hsplit; subst hn
      cases hprim
      refine hnat_run (av / bv) (Nat.lt_of_le_of_lt (Nat.div_le_self av bv) ha63) rfl hretwf
        (natBinFast?_of_word hpair (congrArg Word.i64 ?_) rfl)
      show (if (BitVec.ofNat 64 (2 * bv + 1) >>> 1).toNat = 0 then 1#64
        else BitVec.ofNat 64 (2 * ((BitVec.ofNat 64 (2 * av + 1) >>> 1).toNat /
          (BitVec.ofNat 64 (2 * bv + 1) >>> 1).toNat) + 1)) =
        BitVec.ofNat 64 (2 * (av / bv) + 1)
      rw [hxa, hyb]; by_cases h0 : bv = 0 <;> simp [h0]
    · have hn : name = "Nat.mod" := splitDot_inj hsplit; subst hn
      cases hprim
      refine hnat_run (av % bv) (Nat.lt_of_le_of_lt (Nat.mod_le av bv) ha63) rfl hretwf
        (natBinFast?_of_word hpair (congrArg Word.i64 ?_) rfl)
      show (if (BitVec.ofNat 64 (2 * bv + 1) >>> 1).toNat = 0 then BitVec.ofNat 64 (2 * av + 1)
        else BitVec.ofNat 64 (2 * ((BitVec.ofNat 64 (2 * av + 1) >>> 1).toNat %
          (BitVec.ofNat 64 (2 * bv + 1) >>> 1).toNat) + 1)) =
        BitVec.ofNat 64 (2 * (av % bv) + 1)
      rw [hxa, hyb]; by_cases h0 : bv = 0 <;> simp [h0]
    · cases hprim
      exact hcmp_run (av == bv) _ rfl (hrt_cmp (Or.inl rfl))
        (natBinFast?_of_word hpair rfl rfl) (by simp [hc_eq])
    · cases hprim
      exact hcmp_run (av == bv) _ rfl (hrt_cmp (Or.inr (Or.inl rfl)))
        (natBinFast?_of_word hpair rfl rfl) (by simp [hc_eq])
    · cases hprim
      exact hcmp_run (decide (av < bv)) _ rfl (hrt_cmp (Or.inr (Or.inr (Or.inl rfl))))
        (natBinFast?_of_word hpair rfl rfl) (by simp [hc_lt])
    · cases hprim
      exact hcmp_run (decide (av < bv)) _ rfl (hrt_cmp (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
        (natBinFast?_of_word hpair rfl rfl) (by simp [hc_lt])
    · cases hprim
      exact hcmp_run (decide (av ≤ bv)) _ rfl
        (hrt_cmp (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))
        (natBinFast?_of_word hpair rfl rfl) (by simp [hc_le])
    · cases hprim
      exact hcmp_run (decide (av ≤ bv)) _ rfl
        (hrt_cmp (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))))
        (natBinFast?_of_word hpair rfl rfl) (by simp [hc_le])
    · have hn : name = "Nat.shiftRight" := splitDot_inj hsplit; subst hn
      cases hprim
      have hsr : av >>> bv < 2 ^ 63 := by
        rw [Nat.shiftRight_eq_div_pow]; exact Nat.lt_of_le_of_lt (Nat.div_le_self _ _) ha63
      refine hnat_run (av >>> bv) hsr rfl hretwf
        (natBinFast?_of_word hpair (congrArg Word.i64 ?_) rfl)
      show (if (BitVec.ofNat 64 (2 * bv + 1) >>> 1).toNat < 63 then
          ((BitVec.ofNat 64 (2 * av + 1) >>>
            ((BitVec.ofNat 64 (2 * bv + 1) >>> 1).toNat + 1)) <<< 1) ||| 1#64
        else 1#64) = BitVec.ofNat 64 (2 * (av >>> bv) + 1)
      rw [hyb]; exact boxNat_shiftRight_eq av bv ha63
    · have hn : name = "Nat.land" := splitDot_inj hsplit; subst hn
      cases hprim
      exact hnat_run (av &&& bv)
        (Nat.lt_of_le_of_lt (Nat.and_le_left (n := av) (m := bv)) ha63) rfl hretwf
        (natBinFast?_of_word hpair (congrArg Word.i64 (boxNat_land_eq av bv)) rfl)
    · have hn : name = "Nat.lor" := splitDot_inj hsplit; subst hn
      cases hprim
      exact hnat_run (av ||| bv) (Nat.or_lt_two_pow ha63 hb63) rfl hretwf
        (natBinFast?_of_word hpair (congrArg Word.i64 (boxNat_lor_eq av bv)) rfl)
    · have hn : name = "Nat.xor" := splitDot_inj hsplit; subst hn
      cases hprim
      exact hnat_run (av ^^^ bv) (Nat.xor_lt_two_pow ha63 hb63) rfl hretwf
        (natBinFast?_of_word hpair (congrArg Word.i64 (boxNat_xor_eq av bv)) rfl)
    · have hn : name = "Nat.shiftLeft" := splitDot_inj hsplit; subst hn
      cases hprim; change av < 2 ^ 63 ∧ bv < 63 ∧ av <<< bv < 2 ^ 63 at hsafe
      let x := (BitVec.ofNat 64 (2 * av + 1) >>> 1).toNat
      let y := (BitVec.ofNat 64 (2 * bv + 1) >>> 1).toNat
      refine hnat_run (av <<< bv) hsafe.2.2 rfl hretwf
        (natBinFast?_of_body (if y < 63 && x <<< y < 2 ^ 63 then
            some (Word.i64 (BitVec.ofNat 64 (2 * (x <<< y) + 1))) else none)
          hpair rfl ?_)
      dsimp only [x, y]
      simp only [hxa, hyb, hsafe.2.1, hsafe.2.2, decide_true, Bool.and_self, ↓reduceIte]

/-! ## 4. `primUintP_sim` -/

public theorem toBits?_self {w : Nat} (bv : BitVec w) :
    PVal.toBits? w (PVal.bits w bv) = some bv := by
  change (if h : w = w then some (h ▸ bv) else none) = some bv
  exact dite_eq_left rfl

public theorem toBits?_ne {m w : Nat} (hmw : m ≠ w) (bv : BitVec m) :
    PVal.toBits? w (PVal.bits m bv) = none := by
  change (if h : m = w then some (h ▸ bv) else none) = none
  exact dite_eq_right hmw

private theorem word_toBits?_self {w : Nat} (bv : BitVec w) :
    Word.toBits? w ⟨Ty.bits w, bv⟩ = some bv := by
  change (if h : w = w then some (h ▸ bv) else none) = some bv
  exact dite_eq_left rfl

private theorem scalar_toBits_eq {ty : LcTy} {w : Nat} {pv : PVal} {wa : Word}
    {objs : List LcnfObj} (hs : ty.isScalar = true ∧ ty.width = w)
    (hrep : ValRep ty pv wa objs) {bv : BitVec w} (hp : PVal.toBits? w pv = some bv) :
    wa = ⟨Ty.bits w, bv⟩ := by
  unfold ValRep at hrep
  simp only [hs.1, ↓reduceIte, ScalarRep, hs.2] at hrep
  cases pv with
  | bits m v =>
    change (if h : m = w then some (h ▸ v) else none) = some bv at hp
    by_cases hmw : m = w
    · subst hmw; rw [dite_eq_left rfl] at hp; cases hp
      rcases hrep with ⟨bv', heq, hw⟩ | ⟨_, hc, _⟩ | ⟨he, _⟩
      · cases heq; exact hw
      · cases hc
      · cases he
    · rw [dite_eq_right hmw] at hp; cases hp
  | erased | nat _ | str _ | ctor _ _ _ | arr _ | barr _ | int _ | clo _ _ _ =>
    cases hp

public theorem perceusUintWidth?_cases {ty : String} {w : Nat} (hw : uintWidth? ty = some w) :
    (ty = "UInt8" ∧ w = 8) ∨ (ty = "UInt16" ∧ w = 16) ∨
    (ty = "UInt32" ∧ w = 32) ∨ (ty = "UInt64" ∧ w = 64) ∨
    (ty = "USize" ∧ w = 64) := by
  unfold uintWidth? uintWidth?.match_1 at hw
  revert hw
  exact dite_opt_some (fun h hw => by subst h; cases hw; exact Or.inl ⟨rfl, rfl⟩) (fun _ =>
    dite_opt_some (fun h hw => by subst h; cases hw; exact Or.inr (Or.inl ⟨rfl, rfl⟩)) (fun _ =>
    dite_opt_some (fun h hw => by
      subst h; cases hw; exact Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))) (fun _ =>
    dite_opt_some (fun h hw => by
      subst h; cases hw; exact Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))) (fun _ =>
    dite_opt_some (fun h hw => by
      subst h; cases hw; exact Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩))))
      (fun _ hw => by cases hw)))))

public theorem uintWidth?_le64 {ty : String} {w : Nat} (hw : uintWidth? ty = some w) :
    w ≤ 64 := by
  rcases perceusUintWidth?_cases hw with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ <;>
    decide

private def argIsScalarW (ctx : RcCtx) (w : Nat) : LcArg → Bool
  | .erased => false
  | .var x => match ctx.get? x with | some v => v.ty.isScalar && v.ty.width == w | none => false

private theorem argSc_toBits_word {rf : RcFrame} {σ : HState} {w : Nat}
    (hvar : ∀ v ∈ rf.ctx.vars, VarInv v rf σ.objs)
    {a : LcArg} {pv : PVal} {wa : Word} {bv : BitVec w}
    (ha : argIsScalarW rf.ctx w a = true)
    (hlive : a = .erased ∨ ∃ z v, a = .var z ∧ rf.ctx.get? z = some v ∧ v.isLive = true)
    (hep : rf.envP.evalArg a = some pv) (heh : rf.envH.evalArgOwn a = some wa)
    (hp : PVal.toBits? w pv = some bv) :
    wa = ⟨Ty.bits w, bv⟩ := by
  cases a with
  | erased => cases ha
  | var z =>
    change (match rf.ctx.get? z with
      | some v => v.ty.isScalar && v.ty.width == w | none => false) = true at ha
    cases hgz : rf.ctx.get? z with
    | none => rw [hgz] at ha; cases ha
    | some vz =>
      rw [hgz] at ha; simp only [Bool.and_eq_true, beq_iff_eq] at ha
      have hzl : vz.isLive = true := by
        rcases hlive with h | ⟨z', v', hq, hg', hl'⟩
        · cases h
        · cases hq; rw [hgz] at hg'; cases hg'; exact hl'
      obtain ⟨pv', w', hep', heh', hrep', _⟩ := hvar vz (RcCtx.get?_mem hgz).1 hzl
      rw [(RcCtx.get?_mem hgz).2] at hep' heh'
      change rf.envP z = some pv at hep; rw [hep'] at hep; cases hep
      change (rf.envH z).map Prod.snd = some wa at heh; rw [heh'] at heh; cases heh
      exact scalar_toBits_eq ha hrep' hp

private def argIsNonSc (ctx : RcCtx) : LcArg → Bool
  | .erased => true
  | .var x => match ctx.get? x with | some v => !v.ty.isScalar | none => false

private theorem uintOfNat_core {rt : BitVec 64} {rf : RcFrame} {σ : HState}
    (hvar : ∀ v ∈ rf.ctx.vars, VarInv v rf σ.objs)
    {w n : Nat} {a : LcArg} {wa : Word} {retTy : LcTy} (decAfter : Bool)
    (ha_ns : argIsNonSc rf.ctx a = true)
    (hlive : a = .erased ∨ ∃ z v, a = .var z ∧ rf.ctx.get? z = some v ∧ v.isLive = true)
    (h1p : rf.envP.evalArg a = some (.nat n)) (h1h : rf.envH.evalArgOwn a = some wa)
    (hn : n < 2 ^ 63) (hrt_sc : retTy.isScalar = true ∧ retTy.width = w)
    {K : HPost}
    (hk : ∀ {rw : Word}, ValRep retTy (.bits w (BitVec.ofNat w n)) rw σ.objs →
      (¬retTy.isScalar → ∃ bv, rw = Word.i64 bv ∧ bv &&& 1#64 ≠ 0#64) → K rw σ) :
    HUintOfNatWp rt w wa decAfter K σ := by
  have ⟨tya, hnsa, hrepa⟩ : ∃ ty, ¬ty.isScalar ∧ ValRep ty (.nat n) wa σ.objs := by
    cases a with
    | erased => exact argNonSc_rep_of hvar (a := .erased) rfl hlive h1p h1h
    | var z => exact argNonSc_rep_of hvar (a := .var z) ha_ns hlive h1p h1h
  rw [valRep_nat_small_word hnsa hn hrepa]
  have hset : BitVec.setWidth w (BitVec.ofNat 64 (2 * n + 1) >>> 1) = BitVec.ofNat w n := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_setWidth, boxNat_rshift1_toNat hn, BitVec.toNat_ofNat]
  have hodd : (BitVec.ofNat 64 (2 * n + 1) &&& 1#64 != 0#64) = true := by
    rw [boxNat_and1_eq_one]; decide
  have hrv := retValRep_bits hrt_sc (BitVec.ofNat w n) σ.objs
  have hcall : K ⟨Ty.bits w, BitVec.ofNat w n⟩ σ := hk hrv.1 hrv.2
  unfold HUintOfNatWp
  change (let cont : HPost :=
      if decAfter then fun r σ' => HDecN (BitVec.ofNat 64 (2 * n + 1)) .tobject true 1 (K r) σ'
      else K
    if (BitVec.ofNat 64 (2 * n + 1) &&& 1#64 != 0#64) = true then
      cont ⟨Ty.bits w, (BitVec.ofNat 64 (2 * n + 1) >>> 1).setWidth w⟩ σ
    else HNatBitsSlowWp rt 13 (BitVec.ofNat 64 (2 * n + 1)) (BitVec.ofNat 64 w) w cont σ)
  dsimp only
  rw [ite_eq_left hodd, hset]
  cases decAfter with
  | false => exact hcall
  | true => exact HDecN_one_odd (boxNat_and1_ne_zero n) hcall

public theorem lcTy_beq_iff (a b : LcTy) : (a == b) = true ↔ a = b := by
  cases a <;> cases b <;>
    first | exact ⟨fun _ => rfl, fun _ => rfl⟩
          | exact ⟨fun h => False.elim (Bool.false_ne_true h), fun h => nomatch h⟩

public theorem dite_bool_true {c : Prop} [Decidable c] {t : c → Bool} {e : ¬c → Bool}
    {P : Prop} (ht : ∀ hc : c, t hc = true → P) (he : ∀ hnc : ¬c, e hnc = true → P)
    (h : dite c t e = true) : P := by
  by_cases hc : c
  · rw [dite_eq_left hc] at h; exact ht hc h
  · rw [dite_eq_right hc] at h; exact he hc h

public theorem dite_eq_nat {n k : Nat} {t : n = k → Bool}
    (h : dite (n = k) t (fun _ => false) = true) : n = k :=
  dite_bool_true (fun hn _ => hn) (fun _ hf => by cases hf) h

public theorem dite_eq_nat12 {n : Nat} {t1 : n = 1 → Bool} {t2 : n = 2 → Bool}
    (h : dite (n = 1) t1 (fun _ => dite (n = 2) t2 (fun _ => false)) = true) : n = 1 ∨ n = 2 :=
  dite_bool_true (fun h1 _ => Or.inl h1)
    (fun _ h' => dite_bool_true (fun h2 _ => Or.inr h2) (fun _ hf => by cases hf) h') h

public inductive UIntOpGroup (op : String) (n : Nat) : Prop
  | ofNat : op = "ofNat" → n = 1 → UIntOpGroup op n
  | ofNatLT : op = "ofNatLT" → (n = 1 ∨ n = 2) → UIntOpGroup op n
  | ofBitVec : op = "ofBitVec" → n = 1 → UIntOpGroup op n
  | toConv : (op = "toNat" ∨ op = "toBitVec") → n = 1 → UIntOpGroup op n
  | unary : (op = "complement" ∨ op = "neg" ∨ op = "toUInt8" ∨ op = "toUInt16" ∨
      op = "toUInt32" ∨ op = "toUInt64" ∨ op = "toUSize") → n = 1 → UIntOpGroup op n
  | binary : (op = "add" ∨ op = "sub" ∨ op = "mul" ∨ op = "land" ∨ op = "lor" ∨
      op = "xor" ∨ op = "shiftLeft" ∨ op = "shiftRight" ∨ op = "div" ∨ op = "mod" ∨
      op = "decEq" ∨ op = "beq" ∨ op = "decLt" ∨ op = "blt" ∨
      op = "decLe" ∨ op = "ble") → n = 2 → UIntOpGroup op n

private def uintMatch11Bool (op : String) (n : Nat) : Bool :=
  perceusPrimWf.match_11 (fun _ _ => Bool) op n
    (fun _ => true) (fun _ => true) (fun _ => true) (fun _ => true) (fun _ => true)
    (fun _ => true) (fun _ => true) (fun _ => true) (fun _ => true) (fun _ => true)
    (fun _ => true) (fun _ => true) (fun _ => true) (fun _ => true) (fun _ => true)
    (fun _ => true) (fun _ => true) (fun _ => true) (fun _ => true) (fun _ => true)
    (fun _ => true) (fun _ => true) (fun _ => true) (fun _ => true) (fun _ => true)
    (fun _ => true) (fun _ => true) (fun _ => true) (fun _ => true)
    (fun _ _ => false)

private theorem uintOpGroup_of_match11 {op : String} {n : Nat}
    (h11 : uintMatch11Bool op n = true) : UIntOpGroup op n := by
  unfold uintMatch11Bool perceusPrimWf.match_11 at h11
  revert h11
  exact
    dite_bool_true (fun h h' => by
      subst h; exact .binary (Or.inl rfl) (dite_eq_nat h')) (fun _ =>
    dite_bool_true (fun h h' => by
      subst h; exact .binary (Or.inr (Or.inl rfl)) (dite_eq_nat h')) (fun _ =>
    dite_bool_true (fun h h' => by
      subst h; exact .binary (Or.inr (Or.inr (Or.inl rfl))) (dite_eq_nat h')) (fun _ =>
    dite_bool_true (fun h h' => by
      subst h; exact .binary (Or.inr (Or.inr (Or.inr (Or.inl rfl)))) (dite_eq_nat h')) (fun _ =>
    dite_bool_true (fun h h' => by
      subst h; exact .binary (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
        (dite_eq_nat h')) (fun _ =>
    dite_bool_true (fun h h' => by
      subst h; exact .binary (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))
        (dite_eq_nat h')) (fun _ =>
    dite_bool_true (fun h h' => by
      subst h; exact .binary (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))
        (dite_eq_nat h')) (fun _ =>
    dite_bool_true (fun h h' => by
      subst h; exact .binary (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
        (Or.inl rfl)))))))) (dite_eq_nat h')) (fun _ =>
    dite_bool_true (fun h h' => by
      subst h; exact .binary (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
        (Or.inl rfl))))))))) (dite_eq_nat h')) (fun _ =>
    dite_bool_true (fun h h' => by
      subst h; exact .binary (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
        (Or.inr (Or.inl rfl)))))))))) (dite_eq_nat h')) (fun _ =>
    dite_bool_true (fun h h' => by
      subst h; exact .unary (Or.inl rfl) (dite_eq_nat h')) (fun _ =>
    dite_bool_true (fun h h' => by
      subst h; exact .unary (Or.inr (Or.inl rfl)) (dite_eq_nat h')) (fun _ =>
    dite_bool_true (fun h h' => by
      subst h; exact .binary (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
        (Or.inr (Or.inr (Or.inl rfl))))))))))) (dite_eq_nat h')) (fun _ =>
    dite_bool_true (fun h h' => by
      subst h; exact .binary (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
        (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))))) (dite_eq_nat h')) (fun _ =>
    dite_bool_true (fun h h' => by
      subst h; exact .binary (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
        (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))))) (dite_eq_nat h')) (fun _ =>
    dite_bool_true (fun h h' => by
      subst h; exact .binary (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
        (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))))))) (dite_eq_nat h'))
      (fun _ =>
    dite_bool_true (fun h h' => by
      subst h; exact .binary (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
        (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))))))))
        (dite_eq_nat h')) (fun _ =>
    dite_bool_true (fun h h' => by
      subst h; exact .binary (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
        (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl)))))))))))))))
        (dite_eq_nat h')) (fun _ =>
    dite_bool_true (fun h h' => by
      subst h; exact .unary (Or.inr (Or.inr (Or.inl rfl))) (dite_eq_nat h')) (fun _ =>
    dite_bool_true (fun h h' => by
      subst h; exact .unary (Or.inr (Or.inr (Or.inr (Or.inl rfl)))) (dite_eq_nat h')) (fun _ =>
    dite_bool_true (fun h h' => by
      subst h; exact .unary (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
        (dite_eq_nat h')) (fun _ =>
    dite_bool_true (fun h h' => by
      subst h; exact .unary (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))
        (dite_eq_nat h')) (fun _ =>
    dite_bool_true (fun h h' => by
      subst h; exact .unary (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))))
        (dite_eq_nat h')) (fun _ =>
    dite_bool_true (fun h h' => by
      subst h; exact .ofNat rfl (dite_eq_nat h')) (fun _ =>
    dite_bool_true (fun h h' => by
      subst h; exact .ofNatLT rfl (dite_eq_nat12 h')) (fun _ =>
    dite_bool_true (fun h h' => by
      subst h; exact .ofBitVec rfl (dite_eq_nat h')) (fun _ =>
    dite_bool_true (fun h h' => by
      subst h; exact .toConv (Or.inl rfl) (dite_eq_nat h')) (fun _ =>
    dite_bool_true (fun h h' => by
      subst h; exact .toConv (Or.inr rfl) (dite_eq_nat h'))
      (fun _ h => by cases h))))))))))))))))))))))))))))

private theorem primWf_uint_cases {name ty op : String} {w n : Nat}
    (hsplit : splitDot name = [ty, op]) (hw : uintWidth? ty = some w)
    (hwf : perceusPrimWf name n = true) : UIntOpGroup op n := by
  have h11 : uintMatch11Bool op n = true := by
    have h := hwf; unfold perceusPrimWf at h; rw [hsplit] at h
    rcases perceusUintWidth?_cases hw with
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    all_goals exact h
  exact uintOpGroup_of_match11 h11

public inductive PrimWfCase (name : String) (n : Nat) : Prop
  | natBin (op : String) (info : Nat × Nat × Bool) :
      splitDot name = ["Nat", op] → natBinSlowInfo? op = some info → n = 2 → PrimWfCase name n
  | natPred : name = "Nat.pred" → n = 1 → PrimWfCase name n
  | uint (ty op : String) (w : Nat) :
      splitDot name = [ty, op] → uintWidth? ty = some w → UIntOpGroup op n → PrimWfCase name n
  | arrSize : name = "Array.size" → n = 2 → PrimWfCase name n
  | arrUsize : name = "Array.usize" → n = 2 → PrimWfCase name n
  | arrGetB : name = "Array.get!InternalBorrowed" → n = 4 → PrimWfCase name n
  | arrPm : name = "Array.propagateMark" → n = 4 → PrimWfCase name n
  | baSize : name = "ByteArray.size" → n = 1 → PrimWfCase name n
  | baUsize : name = "ByteArray.usize" → n = 1 → PrimWfCase name n
  | baGetBang : name = "ByteArray.get!" → n = 2 → PrimWfCase name n
  | baGet : name = "ByteArray.get" → n = 3 → PrimWfCase name n
  | baPm : name = "ByteArray.propagateMark" → n = 2 → PrimWfCase name n
  | strLen : name = "String.length" → n = 1 → PrimWfCase name n
  | strIntLen : name = "String.Internal.length" → n = 1 → PrimWfCase name n
  | strUtf8 : name = "String.utf8ByteSize" → n = 1 → PrimWfCase name n
  | strPm : name = "String.propagateMark" → n = 2 → PrimWfCase name n
  | numBits : name = "System.Platform.getNumBits" → n = 0 → PrimWfCase name n
  | tagNat : name = "getObjTagNat" → (n = 1 ∨ n = 2) → PrimWfCase name n
  | oob : name = "outOfBounds._redArg" → n = 1 → PrimWfCase name n

private theorem primWf_arr_cases {name op : String} {n : Nat}
    (hsp : splitDot name = ["Array", op])
    (hw : perceusPrimWf.match_3 (fun _ _ => Bool) op n
      (fun _ => true) (fun _ => true) (fun _ => true) (fun _ => true)
      (fun _ _ => false) = true) : PrimWfCase name n := by
  unfold perceusPrimWf.match_3 at hw; revert hw
  exact dite_bool_true (fun ho h' => by
    subst ho; exact .arrSize (splitDot_inj hsp) (dite_eq_nat h')) (fun _ =>
    dite_bool_true (fun ho h' => by
      subst ho; exact .arrUsize (splitDot_inj hsp) (dite_eq_nat h')) (fun _ =>
    dite_bool_true (fun ho h' => by
      subst ho; exact .arrGetB (splitDot_inj hsp) (dite_eq_nat h')) (fun _ =>
    dite_bool_true (fun ho h' => by
      subst ho; exact .arrPm (splitDot_inj hsp) (dite_eq_nat h'))
      (fun _ hf => by cases hf))))

private theorem primWf_ba_cases {name op : String} {n : Nat}
    (hsp : splitDot name = ["ByteArray", op])
    (hw : perceusPrimWf.match_5 (fun _ _ => Bool) op n
      (fun _ => true) (fun _ => true) (fun _ => true) (fun _ => true) (fun _ => true)
      (fun _ _ => false) = true) : PrimWfCase name n := by
  unfold perceusPrimWf.match_5 at hw; revert hw
  exact dite_bool_true (fun ho h' => by
    subst ho; exact .baSize (splitDot_inj hsp) (dite_eq_nat h')) (fun _ =>
    dite_bool_true (fun ho h' => by
      subst ho; exact .baUsize (splitDot_inj hsp) (dite_eq_nat h')) (fun _ =>
    dite_bool_true (fun ho h' => by
      subst ho; exact .baGetBang (splitDot_inj hsp) (dite_eq_nat h')) (fun _ =>
    dite_bool_true (fun ho h' => by
      subst ho; exact .baGet (splitDot_inj hsp) (dite_eq_nat h')) (fun _ =>
    dite_bool_true (fun ho h' => by
      subst ho; exact .baPm (splitDot_inj hsp) (dite_eq_nat h'))
      (fun _ hf => by cases hf)))))

public theorem perceusPrimWf_all_cases {name : String} {n : Nat}
    (hwf : perceusPrimWf name n = true) : PrimWfCase name n := by
  have hw := hwf; unfold perceusPrimWf perceusPrimWf.match_15 at hw
  cases hsp : splitDot name with
  | nil => rw [hsp] at hw; cases hw
  | cons s0 rs0 =>
    rw [hsp] at hw
    revert hw
    exact dite_bool_true (fun h => by
      subst h
      cases rs0 with
      | nil => intro hw; cases hw
      | cons op tl =>
        cases tl with
        | nil =>
          intro _
          have hw := hwf; unfold perceusPrimWf at hw; rw [hsp] at hw
          change (match (generalizing := false) natBinSlowInfo? op, n with
            | some _, 2 => true | none, _ => op == "pred" && n == 1 | _, _ => false) = true at hw
          cases hbin : natBinSlowInfo? op with
          | some info =>
            rw [hbin] at hw
            exact .natBin op info hsp hbin (by cases n with
              | zero => cases hw
              | succ n1 => cases n1 with
                | zero => cases hw
                | succ n2 => cases n2 with | zero => rfl | succ _ => cases hw)
          | none =>
            rw [hbin] at hw; simp only [Bool.and_eq_true, beq_iff_eq] at hw
            rcases hw with ⟨rfl, rfl⟩
            exact .natPred (splitDot_inj (hsp.trans rfl)) rfl
        | cons _ _ => intro hw; cases hw) (fun _ =>
      dite_bool_true (fun h => by
        subst h; cases rs0 with
        | nil => intro hw; cases hw
        | cons op tl =>
          cases tl with
          | nil => intro hw; exact primWf_arr_cases hsp hw
          | cons _ _ => intro hw; cases hw) (fun _ =>
      dite_bool_true (fun h => by
        subst h; cases rs0 with
        | nil => intro hw; cases hw
        | cons op tl =>
          cases tl with
          | nil => intro hw; exact primWf_ba_cases hsp hw
          | cons _ _ => intro hw; cases hw) (fun _ =>
      dite_bool_true (fun h => by
        subst h; intro hw; unfold perceusPrimWf.match_7 at hw
        cases rs0 with
        | nil => cases hw
        | cons r0 rs1 =>
          revert hw
          exact dite_bool_true (fun hr hw => by
            subst hr; cases rs1 with
            | nil => exact .strLen (splitDot_inj hsp) (dite_eq_nat hw)
            | cons _ _ => cases hw) (fun _ =>
            dite_bool_true (fun hr hw => by
              subst hr; cases rs1 with
              | nil => cases hw
              | cons r1 rs2 =>
                revert hw
                exact dite_bool_true (fun hr1 hw => by
                  subst hr1; cases rs2 with
                  | nil => exact .strIntLen (splitDot_inj hsp) (dite_eq_nat hw)
                  | cons _ _ => cases hw) (fun _ hf => by cases hf)) (fun _ =>
            dite_bool_true (fun hr hw => by
              subst hr; cases rs1 with
              | nil => exact .strUtf8 (splitDot_inj hsp) (dite_eq_nat hw)
              | cons _ _ => cases hw) (fun _ =>
            dite_bool_true (fun hr hw => by
              subst hr; cases rs1 with
              | nil => exact .strPm (splitDot_inj hsp) (dite_eq_nat hw)
              | cons _ _ => cases hw) (fun _ hf => by cases hf))))) (fun _ =>
      dite_bool_true (fun h => by
        subst h
        cases rs0 with
        | nil => intro hw; cases hw
        | cons r1 rs1 =>
          intro hw; revert hw
          exact dite_bool_true (fun hr1 hw => by
            subst hr1; cases rs1 with
            | nil => cases hw
            | cons r2 rs2 =>
              revert hw
              exact dite_bool_true (fun hr2 hw => by
                subst hr2; cases rs2 with
                | nil => exact .numBits (splitDot_inj hsp) (beq_iff_eq.mp hw)
                | cons _ _ => cases hw) (fun _ hf => by cases hf))
            (fun _ hw => by cases rs1 with | nil => cases hw | cons _ _ => cases hw)) (fun _ =>
      dite_bool_true (fun h => by
        subst h
        cases rs0 with
        | nil =>
          intro hw; simp only [Bool.or_eq_true, beq_iff_eq] at hw
          exact .tagNat (splitDot_inj hsp) hw
        | cons _ rs1 => cases rs1 with | nil => intro hw; cases hw | cons _ _ => intro hw; cases hw)
        (fun _ =>
      dite_bool_true (fun h => by
        subst h
        cases rs0 with
        | nil => intro hw; cases hw
        | cons r1 rs1 =>
          intro hw; revert hw
          exact dite_bool_true (fun hr1 hw => by
            subst hr1; cases rs1 with
            | nil => exact .oob (splitDot_inj hsp) (beq_iff_eq.mp hw)
            | cons _ _ => cases hw)
            (fun _ hw => by cases rs1 with | nil => cases hw | cons _ _ => cases hw))
        (fun _ hw => by
          cases rs0 with
          | nil => cases hw
          | cons r1 rs1 =>
            cases rs1 with
            | nil =>
              change (match uintWidth? s0 with
                | some _ => uintMatch11Bool r1 n
                | none => false) = true at hw
              cases huw : uintWidth? s0 with
              | none => rw [huw] at hw; cases hw
              | some w =>
                rw [huw] at hw
                exact .uint s0 r1 w hsp huw (uintOpGroup_of_match11 hw)
            | cons _ _ => cases hw)))))))

private theorem primArgsWf_uint1 {ctx : RcCtx} {name ty op : String} {w : Nat} {a : LcArg}
    (hsplit : splitDot name = [ty, op]) (hw : uintWidth? ty = some w)
    (hargswf : perceusPrimArgsWf ctx name [a] = true) :
    if (op == "ofNat" || op == "ofNatLT" || op == "ofBitVec") = true then argIsNonSc ctx a = true
    else argIsScalarW ctx w a = true := by
  have h := hargswf; unfold perceusPrimArgsWf at h; rw [hsplit] at h
  dsimp only at h; rw [hw] at h; dsimp only at h
  by_cases hop : (op == "ofNat" || op == "ofNatLT" || op == "ofBitVec") = true
  · simp only [hop, ↓reduceIte] at h ⊢; exact h
  · simp only [hop, Bool.false_eq_true, ↓reduceIte] at h ⊢; exact h

private theorem primArgsWf_uint2 {ctx : RcCtx} {name ty op : String} {w : Nat} {a b : LcArg}
    (hsplit : splitDot name = [ty, op]) (hw : uintWidth? ty = some w)
    (hargswf : perceusPrimArgsWf ctx name [a, b] = true) :
    if (op == "ofNatLT") = true then argIsNonSc ctx a = true
    else argIsScalarW ctx w a = true ∧ argIsScalarW ctx w b = true := by
  have h := hargswf; unfold perceusPrimArgsWf at h; rw [hsplit] at h
  dsimp only at h; rw [hw] at h
  by_cases hop : (op == "ofNatLT") = true
  · simp only [hop, ↓reduceIte] at h ⊢; exact h
  · simp only [hop, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at h ⊢; exact h

public theorem splitDot_pair_of_eq {name ty op lit ty0 op0 : String}
    (hsplit : splitDot name = [ty, op]) (hty : ty = ty0) (hop : op = op0)
    (hlit : splitDot lit = [ty0, op0]) : name = lit := by
  subst hty; subst hop; exact splitDot_inj (hsplit.trans hlit.symm)

public theorem primResSafe_uint_nat {name ty op : String} {w : Nat} {pvs : List PVal} {n : Nat}
    (hsplit : splitDot name = [ty, op]) (hw : uintWidth? ty = some w)
    (hop : op = "ofNat" ∨ op = "ofNatLT" ∨ op = "ofBitVec")
    (hp : pvs = [PVal.nat n] ∨ ∃ pb, op = "ofNatLT" ∧ pvs = [PVal.nat n, pb])
    (hsafe : primResSafe name pvs) : n < 2 ^ 63 := by
  have hcheck : ∀ {ty0 : String} (lit1 lit2 lit3 : String),
      ty = ty0 →
      splitDot lit1 = [ty0, "ofNat"] →
      splitDot lit2 = [ty0, "ofNatLT"] →
      splitDot lit3 = [ty0, "ofBitVec"] →
      (primResSafe lit1 [PVal.nat n] → n < 2 ^ 63) →
      (primResSafe lit2 [PVal.nat n] → n < 2 ^ 63) →
      (∀ pb, primResSafe lit2 [PVal.nat n, pb] → n < 2 ^ 63) →
      (primResSafe lit3 [PVal.nat n] → n < 2 ^ 63) →
      n < 2 ^ 63 := by
    intro ty0 lit1 lit2 lit3 hty hl1 hl2 hl3 f1 f2 f2b f3
    rcases hop with rfl | rfl | rfl
    · rcases hp with rfl | ⟨_, heq, _⟩
      · exact f1 ((splitDot_pair_of_eq hsplit hty rfl hl1) ▸ hsafe)
      · exact absurd heq (by decide)
    · rcases hp with rfl | ⟨pb, _, rfl⟩
      · exact f2 ((splitDot_pair_of_eq hsplit hty rfl hl2) ▸ hsafe)
      · exact f2b pb ((splitDot_pair_of_eq hsplit hty rfl hl2) ▸ hsafe)
    · rcases hp with rfl | ⟨_, heq, _⟩
      · exact f3 ((splitDot_pair_of_eq hsplit hty rfl hl3) ▸ hsafe)
      · exact absurd heq (by decide)
  rcases perceusUintWidth?_cases hw with ⟨hty, _⟩ | ⟨hty, _⟩ | ⟨hty, _⟩ | ⟨hty, _⟩ | ⟨hty, _⟩
  · exact hcheck "UInt8.ofNat" "UInt8.ofNatLT" "UInt8.ofBitVec" hty rfl rfl rfl
      (fun h => h.2) (fun h => h.2) (fun _ h => h.2) (fun h => h.2)
  · exact hcheck "UInt16.ofNat" "UInt16.ofNatLT" "UInt16.ofBitVec" hty rfl rfl rfl
      (fun h => h.2) (fun h => h.2) (fun _ h => h.2) (fun h => h.2)
  · exact hcheck "UInt32.ofNat" "UInt32.ofNatLT" "UInt32.ofBitVec" hty rfl rfl rfl
      (fun h => h.2) (fun h => h.2) (fun _ h => h.2) (fun h => h.2)
  · exact hcheck "UInt64.ofNat" "UInt64.ofNatLT" "UInt64.ofBitVec" hty rfl rfl rfl
      (fun h => h.2) (fun h => h.2) (fun _ h => h.2) (fun h => h.2)
  · exact hcheck "USize.ofNat" "USize.ofNatLT" "USize.ofBitVec" hty rfl rfl rfl
      (fun h => h.2) (fun h => h.2) (fun _ h => h.2) (fun h => h.2)

public theorem primResSafe_uint_to {name ty op : String} {w m : Nat} {bv : BitVec m}
    (hsplit : splitDot name = [ty, op]) (hw : uintWidth? ty = some w)
    (hop : op = "toNat" ∨ op = "toBitVec")
    (hsafe : primResSafe name [PVal.bits m bv]) : m < 64 ∨ bv.toNat < 2 ^ 63 := by
  have hcheck : ∀ {ty0 : String} (lit1 lit2 : String),
      ty = ty0 →
      splitDot lit1 = [ty0, "toNat"] →
      splitDot lit2 = [ty0, "toBitVec"] →
      (primResSafe lit1 [PVal.bits m bv] → m < 64 ∨ bv.toNat < 2 ^ 63) →
      (primResSafe lit2 [PVal.bits m bv] → m < 64 ∨ bv.toNat < 2 ^ 63) →
      m < 64 ∨ bv.toNat < 2 ^ 63 := by
    intro ty0 lit1 lit2 hty hl1 hl2 f1 f2
    rcases hop with rfl | rfl
    · exact f1 ((splitDot_pair_of_eq hsplit hty rfl hl1) ▸ hsafe)
    · exact f2 ((splitDot_pair_of_eq hsplit hty rfl hl2) ▸ hsafe)
  rcases perceusUintWidth?_cases hw with ⟨hty, _⟩ | ⟨hty, _⟩ | ⟨hty, _⟩ | ⟨hty, _⟩ | ⟨hty, _⟩
  · exact hcheck "UInt8.toNat" "UInt8.toBitVec" hty rfl rfl (fun h => h.2) (fun h => h.2)
  · exact hcheck "UInt16.toNat" "UInt16.toBitVec" hty rfl rfl (fun h => h.2) (fun h => h.2)
  · exact hcheck "UInt32.toNat" "UInt32.toBitVec" hty rfl rfl (fun h => h.2) (fun h => h.2)
  · exact hcheck "UInt64.toNat" "UInt64.toBitVec" hty rfl rfl (fun h => h.2) (fun h => h.2)
  · exact hcheck "USize.toNat" "USize.toBitVec" hty rfl rfl (fun h => h.2) (fun h => h.2)

private theorem primRetWf_uint_eq {name ty op : String} {w : Nat} {retTy : LcTy}
    (hsplit : splitDot name = [ty, op]) (hw : uintWidth? ty = some w)
    (hretwf : perceusPrimRetWf name retTy = true) :
    (if (op == "decEq" || op == "beq" || op == "decLt" || op == "blt" ||
        op == "decLe" || op == "ble") = true then retTy = LcTy.uint8
     else if (op == "toNat" || op == "toBitVec") = true then
       (retTy == LcTy.tobject || retTy == LcTy.tagged) = true
     else if (op == "toUInt8") = true then retTy = LcTy.uint8
     else if (op == "toUInt16") = true then retTy = LcTy.uint16
     else if (op == "toUInt32") = true then retTy = LcTy.uint32
     else if (op == "toUInt64") = true then retTy = LcTy.uint64
     else if (op == "toUSize") = true then retTy = LcTy.usize
     else retTy.isScalar = true ∧ retTy.width = w) := by
  have h : (if (op == "decEq" || op == "beq" || op == "decLt" || op == "blt" ||
        op == "decLe" || op == "ble") = true then retTy == LcTy.uint8
      else if (op == "toNat" || op == "toBitVec") = true then
        retTy == LcTy.tobject || retTy == LcTy.tagged
      else if (op == "toUInt8") = true then retTy == LcTy.uint8
      else if (op == "toUInt16") = true then retTy == LcTy.uint16
      else if (op == "toUInt32") = true then retTy == LcTy.uint32
      else if (op == "toUInt64") = true then retTy == LcTy.uint64
      else if (op == "toUSize") = true then retTy == LcTy.usize
      else retTy.isScalar && retTy.width == w) = true := by
    have h0 := hretwf; unfold perceusPrimRetWf at h0; rw [hsplit] at h0
    rcases perceusUintWidth?_cases hw with
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    all_goals exact h0
  have hstep : ∀ {c : Bool} {u : LcTy} {t : Bool} {P : Prop},
      (c ≠ true → t = true → P) → (if c = true then retTy == u else t) = true →
      (if c = true then retTy = u else P) := by
    intro c u t P ht h0
    by_cases hc : c = true
    · rw [ite_eq_left hc] at h0 ⊢; exact (lcTy_beq_iff _ _).mp h0
    · rw [ite_eq_right hc] at h0 ⊢; exact ht hc h0
  refine hstep (fun _ h0 => ?_) h
  by_cases h2 : (op == "toNat" || op == "toBitVec") = true
  · rw [ite_eq_left h2] at h0 ⊢; exact h0
  rw [ite_eq_right h2] at h0 ⊢
  refine hstep (fun _ h0 => ?_) h0
  refine hstep (fun _ h0 => ?_) h0
  refine hstep (fun _ h0 => ?_) h0
  refine hstep (fun _ h0 => ?_) h0
  refine hstep (fun _ h0 => ?_) h0
  simpa only [Bool.and_eq_true, beq_iff_eq] using h0

private theorem match_toBits2_eq_some {w : Nat} {k : BitVec w → BitVec w → Option PVal}
    {pa pb pv : PVal}
    (h : (match pa.toBits? w, pb.toBits? w with
      | some av, some bv => k av bv | _, _ => none) = some pv) :
    ∃ (bva bvb : BitVec w), pa = PVal.bits w bva ∧ pb = PVal.bits w bvb := by
  cases pa with
  | bits ma bva =>
    by_cases h1 : ma = w
    · subst h1; rw [toBits?_self] at h
      cases pb with
      | bits mb bvb =>
        by_cases h2 : mb = ma
        · subst h2; rw [toBits?_self] at h; exact ⟨bva, bvb, rfl, rfl⟩
        · rw [toBits?_ne h2] at h; cases h
      | erased | nat _ | str _ | ctor _ _ _ | arr _ | barr _ | int _ | clo _ _ _ => cases h
    · rw [toBits?_ne h1] at h; cases h
  | erased | nat _ | str _ | ctor _ _ _ | arr _ | barr _ | int _ | clo _ _ _ => cases h

public theorem primUintP_bin_extract {w : Nat} {op : String} {pa pb pv_res : PVal}
    (hop : op = "add" ∨ op = "sub" ∨ op = "mul" ∨ op = "land" ∨ op = "lor" ∨
      op = "xor" ∨ op = "shiftLeft" ∨ op = "shiftRight" ∨ op = "div" ∨ op = "mod" ∨
      op = "decEq" ∨ op = "beq" ∨ op = "decLt" ∨ op = "blt" ∨ op = "decLe" ∨ op = "ble")
    (hp : primUintP w op [pa, pb] = some pv_res) :
    ∃ (bva bvb : BitVec w), pa = PVal.bits w bva ∧ pb = PVal.bits w bvb := by
  rcases hop with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    change (match PVal.toBits? w pa, PVal.toBits? w pb with
      | some av, some bv => some _ | _, _ => none) = some pv_res at hp
    exact match_toBits2_eq_some hp

private theorem hUintPrimWp_of_pure {rt : BitVec 64} {w : Nat} {op : String}
    {as : List Word} {r : Word} {K : HPost} {σ : HState}
    (hp : uintPure? w op as = some r) (hk : K r σ) :
    HUintPrimWp rt w op as K σ := by
  unfold HUintPrimWp; rw [hp]; exact hk

private theorem primUintP_bin_arith {rt : BitVec 64} {w : Nat} {op : String} {retTy : LcTy}
    {bva bvb : BitVec w} {pv_res : PVal} {f : BitVec w → BitVec w → BitVec w}
    (hp_def : primUintP w op [.bits w bva, .bits w bvb] =
      match PVal.toBits? w (.bits w bva), PVal.toBits? w (.bits w bvb) with
      | some av, some bv => some (.bits w (f av bv)) | _, _ => none)
    (hu_def : uintPure? w op [⟨Ty.bits w, bva⟩, ⟨Ty.bits w, bvb⟩] =
      match Word.toBits? w ⟨Ty.bits w, bva⟩, Word.toBits? w ⟨Ty.bits w, bvb⟩ with
      | some av, some bv => some ⟨Ty.bits w, f av bv⟩ | _, _ => none)
    (hp : primUintP w op [.bits w bva, .bits w bvb] = some pv_res)
    (hrt : retTy.isScalar = true ∧ retTy.width = w)
    {K : HPost} {σ : HState}
    (hk : ∀ {rw : Word}, ValRep retTy pv_res rw σ.objs →
      (¬retTy.isScalar → ∃ bv, rw = Word.i64 bv ∧ bv &&& 1#64 ≠ 0#64) → K rw σ) :
    HUintPrimWp rt w op [⟨Ty.bits w, bva⟩, ⟨Ty.bits w, bvb⟩] K σ := by
  rw [hp_def, toBits?_self, toBits?_self] at hp; cases hp
  have hrv := retValRep_bits hrt (f bva bvb) σ.objs
  refine hUintPrimWp_of_pure ?_ (hk hrv.1 hrv.2)
  rw [hu_def, word_toBits?_self, word_toBits?_self]

private theorem primUintP_bin_cmp {rt : BitVec 64} {w : Nat} {op : String} {retTy : LcTy}
    {bva bvb : BitVec w} {pv_res : PVal} {p : BitVec w → BitVec w → Bool}
    (hp_def : primUintP w op [.bits w bva, .bits w bvb] =
      match PVal.toBits? w (.bits w bva), PVal.toBits? w (.bits w bvb) with
      | some av, some bv => some (PVal.bool (p av bv)) | _, _ => none)
    (hu_def : uintPure? w op [⟨Ty.bits w, bva⟩, ⟨Ty.bits w, bvb⟩] =
      match Word.toBits? w ⟨Ty.bits w, bva⟩, Word.toBits? w ⟨Ty.bits w, bvb⟩ with
      | some av, some bv => some (Word.i8 (if p av bv then 1#8 else 0#8)) | _, _ => none)
    (hp : primUintP w op [.bits w bva, .bits w bvb] = some pv_res)
    (hrt : retTy = LcTy.uint8)
    {K : HPost} {σ : HState}
    (hk : ∀ {rw : Word}, ValRep retTy pv_res rw σ.objs →
      (¬retTy.isScalar → ∃ bv, rw = Word.i64 bv ∧ bv &&& 1#64 ≠ 0#64) → K rw σ) :
    HUintPrimWp rt w op [⟨Ty.bits w, bva⟩, ⟨Ty.bits w, bvb⟩] K σ := by
  rw [hp_def, toBits?_self, toBits?_self] at hp; cases hp
  have hrv := retValRep_bool hrt (p bva bvb) σ.objs
  refine hUintPrimWp_of_pure ?_ (hk hrv.1 hrv.2)
  rw [hu_def, word_toBits?_self, word_toBits?_self]

private theorem primUintP_bin_step {rt : BitVec 64} {w : Nat} {op : String} {retTy : LcTy}
    {bva bvb : BitVec w} {pv_res : PVal}
    (hop : op = "add" ∨ op = "sub" ∨ op = "mul" ∨ op = "land" ∨ op = "lor" ∨
      op = "xor" ∨ op = "shiftLeft" ∨ op = "shiftRight" ∨ op = "div" ∨ op = "mod" ∨
      op = "decEq" ∨ op = "beq" ∨ op = "decLt" ∨ op = "blt" ∨ op = "decLe" ∨ op = "ble")
    (hret : if (op == "decEq" || op == "beq" || op == "decLt" || op == "blt" ||
        op == "decLe" || op == "ble") = true then retTy = LcTy.uint8
      else retTy.isScalar = true ∧ retTy.width = w)
    (hp : primUintP w op [PVal.bits w bva, PVal.bits w bvb] = some pv_res)
    {K : HPost} {σ : HState}
    (hk : ∀ {rw : Word}, ValRep retTy pv_res rw σ.objs →
      (¬retTy.isScalar → ∃ bv, rw = Word.i64 bv ∧ bv &&& 1#64 ≠ 0#64) → K rw σ) :
    HUintPrimWp rt w op [⟨Ty.bits w, bva⟩, ⟨Ty.bits w, bvb⟩] K σ := by
  rcases hop with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first
    | (rw [ite_eq_right (by decide)] at hret
       exact primUintP_bin_arith rfl rfl hp hret hk)
    | (rw [ite_eq_left (by decide)] at hret
       exact primUintP_bin_cmp rfl rfl hp hret hk)

public theorem primUintP_un_bits {w : Nat} {op : String} {pa pv_res : PVal}
    {f : BitVec w → PVal}
    (hdef : primUintP w op [pa] = (pa.toBits? w).map f)
    (hp : primUintP w op [pa] = some pv_res) :
    ∃ bv : BitVec w, pa = .bits w bv ∧ pv_res = f bv := by
  rw [hdef] at hp
  cases pa with
  | bits m bv =>
    change ((if h : m = w then some (h ▸ bv) else none).map f) = some pv_res at hp
    by_cases hmw : m = w
    · subst hmw; rw [dite_eq_left rfl] at hp; cases hp; exact ⟨bv, rfl, rfl⟩
    · rw [dite_eq_right hmw] at hp; cases hp
  | erased | nat _ | str _ | ctor _ _ _ | arr _ | barr _ | int _ | clo _ _ _ =>
    cases hp

public theorem noCloRec_bool (b : Bool) : noCloRec (PVal.bool b) = true := by
  cases b <;> rfl

private theorem primUintP_un_step {rt : BitVec 64} {w w' : Nat} {op : String} {retTy : LcTy}
    {bv : BitVec w} {f : BitVec w → BitVec w'}
    (hu_def : uintPure? w op [⟨Ty.bits w, bv⟩] =
      (Word.toBits? w ⟨Ty.bits w, bv⟩).map (fun a => (⟨Ty.bits w', f a⟩ : Word)))
    (hrt : retTy.isScalar = true ∧ retTy.width = w')
    {K : HPost} {σ : HState}
    (hk : ∀ {rw : Word}, ValRep retTy (.bits w' (f bv)) rw σ.objs →
      (¬retTy.isScalar → ∃ bv', rw = Word.i64 bv' ∧ bv' &&& 1#64 ≠ 0#64) → K rw σ) :
    HUintPrimWp rt w op [⟨Ty.bits w, bv⟩] K σ := by
  have hrv := retValRep_bits hrt (f bv) σ.objs
  refine hUintPrimWp_of_pure ?_ (hk hrv.1 hrv.2)
  rw [hu_def, word_toBits?_self]; rfl

private theorem uintBin_flags {op : String}
    (hop : op = "add" ∨ op = "sub" ∨ op = "mul" ∨ op = "land" ∨ op = "lor" ∨
      op = "xor" ∨ op = "shiftLeft" ∨ op = "shiftRight" ∨ op = "div" ∨ op = "mod" ∨
      op = "decEq" ∨ op = "beq" ∨ op = "decLt" ∨ op = "blt" ∨ op = "decLe" ∨ op = "ble") :
    (op == "ofNatLT") = false ∧ (op == "toNat" || op == "toBitVec") = false ∧
    (op == "toUInt8") = false ∧ (op == "toUInt16") = false ∧ (op == "toUInt32") = false ∧
    (op == "toUInt64") = false ∧ (op == "toUSize") = false := by
  rcases hop with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl
  all_goals exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

public theorem primUintP_sim {rt : BitVec 64} {rf : RcFrame} {σ : HState}
    (hvar : ∀ v ∈ rf.ctx.vars, VarInv v rf σ.objs)
    {name ty op : String} {w : Nat} (hsplit : splitDot name = [ty, op])
    (hw : uintWidth? ty = some w)
    {as : List LcArg} {pvs : List PVal} {ws : List Word} {retTy : LcTy}
    (hwf : perceusPrimWf name as.length = true)
    (hretwf : perceusPrimRetWf name retTy = true)
    (hargswf : perceusPrimArgsWf rf.ctx name as = true)
    (hlive : ∀ a ∈ as, a = .erased ∨ ∃ z v, a = .var z ∧ rf.ctx.get? z = some v ∧ v.isLive = true)
    (hpvs : rf.envP.evalArgs as = some pvs) (hws : rf.envH.evalArgsOwn as = some ws)
    (hsafe : primResSafe name pvs) {pv_res : PVal} (hprim : primUintP w op pvs = some pv_res)
    {K : HPost}
    (hk : ∀ {rw : Word}, ValRep retTy pv_res rw σ.objs →
      (¬retTy.isScalar → ∃ bv, rw = Word.i64 bv ∧ bv &&& 1#64 ≠ 0#64) → K rw σ) :
    HUintPrimWp rt w op ws K σ := by
  have hwf_u := primWf_uint_cases hsplit hw hwf
  have hret_u := primRetWf_uint_eq hsplit hw hretwf
  have h_ofNat1 : ∀ (decAfter : Bool)
      (hop_eq : op = "ofNat" ∨ op = "ofNatLT" ∨ op = "ofBitVec")
      (hlen1 : as.length = 1)
      (hprim_eq : ∀ n, primUintP w op [PVal.nat n] = some (PVal.bits w (BitVec.ofNat w n)))
      (hprim_none : ∀ pa, (∀ n, pa ≠ PVal.nat n) → primUintP w op [pa] = none),
      (retTy.isScalar = true ∧ retTy.width = w) →
      (op == "ofNat" || op == "ofNatLT" || op == "ofBitVec") = true →
      (∀ wa, HUintOfNatWp rt w wa decAfter K σ → HUintPrimWp rt w op [wa] K σ) →
      HUintPrimWp rt w op ws K σ :=
    fun decAfter hop_eq hlen1 hprim_eq hprim_none hrt_sc hop_b hwp_eq => by
    rcases as with _ | ⟨a, _ | _⟩ <;> simp at hlen1
    obtain ⟨pa, wa, rfl, rfl, h1p, h1h⟩ := evalArgs_len_one hpvs hws
    cases pa with
    | nat n =>
      rw [hprim_eq n] at hprim; cases hprim
      have hn63 : n < 2 ^ 63 := primResSafe_uint_nat hsplit hw hop_eq (Or.inl rfl) hsafe
      have ha_ns := primArgsWf_uint1 hsplit hw hargswf
      rw [ite_eq_left hop_b] at ha_ns
      exact hwp_eq _ (uintOfNat_core hvar decAfter ha_ns (hlive a List.mem_cons_self)
        h1p h1h hn63 hrt_sc hk)
    | erased | bits _ _ | str _ | ctor _ _ _ | arr _ | barr _ | int _ | clo _ _ _ =>
      rw [hprim_none _ (fun _ h => by cases h)] at hprim; cases hprim
  rcases hwf_u with ⟨rfl, hlen⟩ | ⟨rfl, hlen12⟩ | ⟨rfl, hlen⟩ | ⟨h_to, hlen⟩ | ⟨h_un, hlen⟩ |
      ⟨h_bin, hlen⟩
  · exact h_ofNat1 false (Or.inl rfl) hlen (fun _ => rfl)
      (fun p h => by cases p <;> first | rfl | exact absurd rfl (h _)) hret_u rfl (fun _ h => h)
  · have hrt_sc : retTy.isScalar = true ∧ retTy.width = w := hret_u
    rcases hlen12 with hlen | hlen
    · exact h_ofNat1 false (Or.inr (Or.inl rfl)) hlen (fun _ => rfl)
        (fun p h => by cases p <;> first | rfl | exact absurd rfl (h _)) hrt_sc rfl (fun _ h => h)
    · rcases as with _ | ⟨a, _ | ⟨b, _ | _⟩⟩ <;> simp at hlen
      obtain ⟨pa, pb, wa, wb, rfl, rfl, h1p, _, h1h, _⟩ := evalArgs_len_two hpvs hws
      cases pa with
      | nat n =>
        cases hprim
        have hn63 : n < 2 ^ 63 :=
          primResSafe_uint_nat hsplit hw (Or.inr (Or.inl rfl)) (Or.inr ⟨pb, rfl, rfl⟩) hsafe
        have ha_ns := primArgsWf_uint2 hsplit hw hargswf
        exact uintOfNat_core hvar false ha_ns (hlive a List.mem_cons_self) h1p h1h hn63 hrt_sc hk
      | erased | bits _ _ | str _ | ctor _ _ _ | arr _ | barr _ | int _ | clo _ _ _ =>
        cases hprim
  · exact h_ofNat1 true (Or.inr (Or.inr rfl)) hlen (fun _ => rfl)
      (fun p h => by cases p <;> first | rfl | exact absurd rfl (h _)) hret_u rfl (fun _ h => h)
  · rcases as with _ | ⟨a, _ | _⟩ <;> simp at hlen
    obtain ⟨pa, wa, rfl, rfl, h1p, h1h⟩ := evalArgs_len_one hpvs hws
    obtain ⟨bv, rfl, rfl⟩ : ∃ bv : BitVec w, pa = .bits w bv ∧ pv_res = .nat bv.toNat := by
      rcases h_to with rfl | rfl <;> exact primUintP_un_bits rfl hprim
    have ha_sc : argIsScalarW rf.ctx w a = true := by
      have h := primArgsWf_uint1 hsplit hw hargswf
      rcases h_to with rfl | rfl <;> exact h
    rw [argSc_toBits_word hvar ha_sc (hlive a List.mem_cons_self) h1p h1h (toBits?_self bv)]
    have hsafe_nat : w < 64 ∨ bv.toNat < 2 ^ 63 := primResSafe_uint_to hsplit hw h_to hsafe
    have hlt63 : bv.toNat < 2 ^ 63 := by
      rcases hsafe_nat with hm64 | hlt
      · have hm32 : w ≤ 32 := by
          rcases perceusUintWidth?_cases hw with
            ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> omega
        exact Nat.lt_of_lt_of_le bv.isLt
          (Nat.le_trans (Nat.pow_le_pow_right (by omega) hm32) (by decide))
      · exact hlt
    have hsw : (BitVec.setWidth 64 bv).toNat = bv.toNat := by
      have hle := uintWidth?_le64 hw
      rw [BitVec.toNat_setWidth,
        Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le bv.isLt (Nat.pow_le_pow_right (by decide) hle))]
    have hfast : (decide (w < 64) || (BitVec.setWidth 64 bv) >>> 63 == 0#64) = true := by
      have hrs : (BitVec.setWidth 64 bv) >>> 63 = 0#64 := by
        apply BitVec.eq_of_toNat_eq
        simp only [BitVec.toNat_ushiftRight, hsw, Nat.shiftRight_eq_div_pow]
        exact Nat.div_eq_of_lt hlt63
      simp [hrs]
    have htagged :
        BitVec.setWidth 64 bv <<< 1 ||| 1#64 = BitVec.ofNat 64 (2 * bv.toNat + 1) := by
      rw [bv64_tagged_ofNat64, hsw]
    have hrt : (retTy == LcTy.tobject || retTy == LcTy.tagged) = true := by
      rcases h_to with rfl | rfl <;> exact hret_u
    have hrv := retValRep_small_nat hrt hlt63 (objs := σ.objs)
    have h_to_run : (HUintPrimWp rt w op [⟨Ty.bits w, bv⟩] K σ =
        match Word.toBits? w ⟨Ty.bits w, bv⟩ with
        | none => False
        | some av =>
          let x := av.setWidth 64
          if w < 64 || (x >>> 63) == 0#64 then K (Word.i64 ((x <<< 1) ||| 1#64)) σ
          else HNatBitsSlowWp rt 14 x 0#64 64 K σ) →
        HUintPrimWp rt w op [⟨Ty.bits w, bv⟩] K σ := fun hdef => by
      rw [hdef, word_toBits?_self]; dsimp only; rw [ite_eq_left hfast, htagged]
      exact hk hrv.1 hrv.2
    rcases h_to with rfl | rfl <;> exact h_to_run rfl
  · rcases as with _ | ⟨a, _ | _⟩ <;> simp at hlen
    obtain ⟨pa, wa, rfl, rfl, h1p, h1h⟩ := evalArgs_len_one hpvs hws
    have ha_sc : argIsScalarW rf.ctx w a = true := by
      have h := primArgsWf_uint1 hsplit hw hargswf
      rcases h_un with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact h
    have hun_run : ∀ {w' : Nat} (f : BitVec w → BitVec w'),
        primUintP w op [pa] = (pa.toBits? w).map (fun a => PVal.bits w' (f a)) →
        (∀ bv, uintPure? w op [⟨Ty.bits w, bv⟩] =
          (Word.toBits? w ⟨Ty.bits w, bv⟩).map (fun a => (⟨Ty.bits w', f a⟩ : Word))) →
        (retTy.isScalar = true ∧ retTy.width = w') →
        HUintPrimWp rt w op [wa] K σ := fun f hp_def hu_def hrt' => by
      obtain ⟨bv, rfl, rfl⟩ := primUintP_un_bits hp_def hprim
      rw [argSc_toBits_word hvar ha_sc (hlive a List.mem_cons_self) h1p h1h (toBits?_self bv)]
      exact primUintP_un_step (hu_def bv) hrt' hk
    rcases h_un with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact hun_run (fun a => ~~~a) rfl (fun _ => rfl) hret_u
    · exact hun_run (fun a => -a) rfl (fun _ => rfl) hret_u
    · have hrt : retTy = .uint8 := hret_u; subst hrt
      exact hun_run (fun a => a.setWidth 8) rfl (fun _ => rfl) ⟨rfl, rfl⟩
    · have hrt : retTy = .uint16 := hret_u; subst hrt
      exact hun_run (fun a => a.setWidth 16) rfl (fun _ => rfl) ⟨rfl, rfl⟩
    · have hrt : retTy = .uint32 := hret_u; subst hrt
      exact hun_run (fun a => a.setWidth 32) rfl (fun _ => rfl) ⟨rfl, rfl⟩
    · have hrt : retTy = .uint64 := hret_u; subst hrt
      exact hun_run (fun a => a.setWidth 64) rfl (fun _ => rfl) ⟨rfl, rfl⟩
    · have hrt : retTy = .usize := hret_u; subst hrt
      exact hun_run (fun a => a.setWidth 64) rfl (fun _ => rfl) ⟨rfl, rfl⟩
  · rcases as with _ | ⟨a, _ | ⟨b, _ | _⟩⟩ <;> simp at hlen
    obtain ⟨pa, pb, wa, wb, rfl, rfl, h1p, h2p, h1h, h2h⟩ := evalArgs_len_two hpvs hws
    obtain ⟨bva, bvb, rfl, rfl⟩ := primUintP_bin_extract h_bin hprim
    have hfl := uintBin_flags h_bin
    have ⟨ha_sc, hb_sc⟩ : argIsScalarW rf.ctx w a = true ∧ argIsScalarW rf.ctx w b = true := by
      have h := primArgsWf_uint2 hsplit hw hargswf
      rwa [ite_eq_right (Bool.eq_false_iff.mp hfl.1)] at h
    rw [argSc_toBits_word hvar ha_sc (hlive a List.mem_cons_self) h1p h1h (toBits?_self bva),
        argSc_toBits_word hvar hb_sc (hlive b (by simp)) h2p h2h (toBits?_self bvb)]
    have hret_bin : if (op == "decEq" || op == "beq" || op == "decLt" || op == "blt" ||
        op == "decLe" || op == "ble") = true then retTy = LcTy.uint8
      else retTy.isScalar = true ∧ retTy.width = w := by
      have h := hret_u
      by_cases hcmp : (op == "decEq" || op == "beq" || op == "decLt" || op == "blt" ||
          op == "decLe" || op == "ble") = true
      · simp only [hcmp, ↓reduceIte] at h ⊢; exact h
      · simp only [hcmp, Bool.false_eq_true, ↓reduceIte,
          hfl.2.1, hfl.2.2.1, hfl.2.2.2.1, hfl.2.2.2.2.1, hfl.2.2.2.2.2.1, hfl.2.2.2.2.2.2] at h ⊢
        exact h
    exact primUintP_bin_step h_bin hret_bin hprim hk

end LeanQbe.T.LeanLCNF.Sem
