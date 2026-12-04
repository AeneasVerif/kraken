module

public import RegexC0.Specs
import RegexC0.Lemmas
import LeanQbe.T.Logic.Bytes
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalc.Std.C0
meta import LeanQbe.T.Logic.C0Step
meta import LeanQbe.T.Logic.FrameCalc.C0Stepper
meta import Lean.Elab.Tactic

/-!
# `RegexC0.Proofs.Match`: `rx_match` satisfies `matchSpec`
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.foldPk true

namespace RegexC0

open Std LeanQbe.T LeanQbe.T.FC LeanQbe.T.Frontend.C0 RegexSpec
open scoped LeanQbe.T.FC

meta section
open Lean Elab Tactic Meta in
/-- Clear the inaccessible (`✝`) hypotheses that nothing else depends on: the stale heap facts
left by symbolic execution. Keeps later `sym` blocks small. -/
elab "clear_stale" : tactic => withMainContext do
  let mut g ← getMainGoal
  let lctx ← getLCtx
  let fvs := lctx.foldl (init := #[]) fun acc d =>
    if !d.isImplementationDetail && d.userName.hasMacroScopes then acc.push d.fvarId else acc
  for fv in fvs.reverse do
    try g ← g.clear fv catch _ => pure ()
  replaceMainGoal [g]
end

/-! ## Byte buffers as word arrays (after `PolyNorm.Bytes`) -/

private theorem toBytes_ofInt64_eq (x : Int) :
    Int.toBytes 8 (BitVec.ofInt 64 x).toInt = Int.toBytes 8 x := by
  rw [← Int.toBytes_emod 8, ← Int.toBytes_emod 8 x]
  congr 1
  simp only [Int.take, BitVec.toInt_eq_msb_cond]
  have hpos : (0 : Int) < 2 ^ 64 := Int.pow_pos (by decide)
  have hx : ((BitVec.ofInt 64 x).toNat : Int) = x % (2 ^ 64 : Int) := by
    rw [BitVec.toNat_ofInt]
    exact Int.toNat_of_nonneg (Int.emod_nonneg _ (Int.ne_of_gt hpos))
  rw [hx]
  cases (BitVec.ofInt 64 x).msb
  · simp
  · simp only [↓reduceIte]
    rw [show (2 : Int) ^ 64 = ((2 ^ 64 : Nat) : Int) from rfl, Int.sub_emod_right, Int.emod_emod]

private theorem exists_words :
    ∀ (k : Nat) (bs : List UInt8),
      bs.length = 8 * k → ∃ ws : List (BitVec 64), ws.length = k ∧ bytes64 ws = bs
  | 0, bs, hlen => by
    have hnil : bs = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst hnil
    exact ⟨[], rfl, rfl⟩
  | k + 1, bs, hlen => by
    have h8 : 8 ≤ bs.length := by omega
    have hlen1 : (bs.take 8).length = 8 := List.length_take_of_le h8
    have hlen2 : (bs.drop 8).length = 8 * k := by rw [List.length_drop, hlen]; omega
    obtain ⟨ws, hws, hbw⟩ := exists_words k (bs.drop 8) hlen2
    refine ⟨BitVec.ofInt 64 (Int.ofBytes (bs.take 8)) :: ws, by simp [hws], ?_⟩
    change Int.toBytes 8 (BitVec.ofInt 64 (Int.ofBytes (bs.take 8))).toInt ++ bytes64 ws = bs
    rw [hbw, toBytes_ofInt64_eq]
    have htb := Int.toBytes_ofBytes_all (bs.take 8)
    rw [hlen1] at htb
    rw [htb]
    exact List.take_append_drop 8 bs

private theorem bytesOf_i64_eq_bytes64 (ws : List (BitVec 64)) :
    bytesOf (t := i64) ws = bytes64 ws := by
  induction ws with
  | nil => rfl
  | cons w t ih =>
    change Int.toBytes 8 ((toBits i64 w).setWidth 64).toInt ++ bytesOf (t := i64) t =
      Int.toBytes 8 w.toInt ++ bytes64 t
    rw [ih]
    rfl

private theorem array64_eq_bytes (p : BitVec 64) (ws : List (BitVec 64))
    (h : 8 * ws.length ≤ 2 ^ 64) : array64 p ws = bytes p (bytes64 ws) := by
  funext m
  apply propext
  constructor
  · intro hm
    rw [array64_eq_array] at hm
    exact ((array_eq_bytesOf (t := i64) p ws h hm).trans
      (congrArg (·.At p) (bytesOf_i64_eq_bytes64 ws))).symm
  · intro hm
    rw [← hm]
    exact array64_bytes p ws h

private theorem bytes_split_at (a : BitVec 64) (bs : List UInt8) (i : Nat)
    (hi : i ≤ bs.length) (hlen : bs.length ≤ 2 ^ 64) :
    bytes a bs = (bytes a (bs.take i) ⋆ bytes (a + BitVec.ofNat 64 i) (bs.drop i)) := by
  conv => lhs; rw [← List.take_append_drop i bs]
  rw [show bytes a (bs.take i ++ bs.drop i) = _ from
    eq_append_At a (bs.take i) (bs.drop i) (by simp; omega), List.length_take_of_le hi]
  rfl

private theorem toBytes8_inj (x y : BitVec 64) (h : Int.toBytes 8 x.toInt = Int.toBytes 8 y.toInt) :
    x = y := by
  rw [← BitVec.ofInt_ofBytes_toBytes 64 8 rfl x, ← BitVec.ofInt_ofBytes_toBytes 64 8 rfl y, h]

private theorem bytes64_inj : ∀ (xs ys : List (BitVec 64)), bytes64 xs = bytes64 ys → xs = ys
  | [], ys, h => by
    have := congrArg List.length h
    rw [bytes64_length, bytes64_length] at this
    exact (List.eq_nil_of_length_eq_zero (by simp at this; omega)).symm
  | x :: xs, [], h => by
    have := congrArg List.length h
    rw [bytes64_length, bytes64_length] at this
    simp at this
  | x :: xs, y :: ys, h => by
    change Int.toBytes 8 x.toInt ++ bytes64 xs = Int.toBytes 8 y.toInt ++ bytes64 ys at h
    obtain ⟨h1, h2⟩ := List.append_inj h (by simp)
    rw [toBytes8_inj x y h1, bytes64_inj xs ys h2]

private theorem bytes64_replicate_zero (k : Nat) :
    bytes64 (List.replicate k 0#64) = List.replicate (8 * k) (0 : UInt8) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [List.replicate_succ, show 8 * (k + 1) = 8 + 8 * k by omega,
      ← List.replicate_append_replicate, ← ih]
    rfl

/-- A byte buffer as the words of its first `8 * (len / 8)` bytes, then the rest. -/
private theorem bytes_as_words (p : BitVec 64) (bs : List UInt8) (h : bs.length < 2 ^ 60) :
    ∃ ws : List (BitVec 64), ws.length = bs.length / 8 ∧ bytes64 ws = bs.take
        (8 * (bs.length / 8)) ∧
      bytes p bs = (array64 p ws ⋆
        bytes (p + BitVec.ofNat 64 (8 * (bs.length / 8))) (bs.drop (8 * (bs.length / 8)))) := by
  obtain ⟨ws, hl, hb⟩ := exists_words (bs.length / 8) (bs.take (8 * (bs.length / 8)))
    (by rw [List.length_take]; omega)
  refine ⟨ws, hl, hb, ?_⟩
  rw [bytes_split_at p bs (8 * (bs.length / 8)) (by omega) (by omega),
    array64_eq_bytes p ws (by omega), hb]

/-! ## Carving the zeroed work buffer -/

private theorem split_zero (p n : BitVec 64) (K : Nat) (h : n.toNat ≤ K) :
    array64 p (List.replicate K 0#64) = (array64 p (List.replicate n.toNat 0#64) ⋆
      array64 (p + n * 8) (List.replicate (K - n.toNat) 0#64)) := by
  conv => lhs; rw [show K = n.toNat + (K - n.toNat) by omega, ← List.replicate_append_replicate]
  rw [array64_append, List.length_replicate]
  congr 2
  bv_omega

private theorem toNat_shr3 (x : BitVec 64) : (x >>> (3 : BitVec 64)).toNat = x.toNat / 8 := by
  rw [BitVec.ushiftRight_eq', BitVec.toNat_ushiftRight, show (3 : BitVec 64).toNat = 3 from rfl,
    Nat.shiftRight_eq_div_pow]

private theorem toNat_mod8_of_and7 (x : BitVec 64) (h : x &&& 7 = 0) : x.toNat % 8 = 0 := by
  have h2 : (x &&& 7).toNat = 0 := by rw [h]; rfl
  rw [BitVec.toNat_and, show (7 : BitVec 64).toNat = 2 ^ 3 - 1 from rfl,
    Nat.and_two_pow_sub_one_eq_mod] at h2
  exact h2

private theorem toNat_one_shl (b : BitVec 64) (h : b.toNat ≤ 40) :
    ((1 : BitVec 64) <<< (b.toNat % 64)).toNat = 2 ^ b.toNat := by
  rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by omega : b.toNat < 64)]
  rw [show (1 : BitVec 64).toNat = 1 from rfl, Nat.one_mul]
  exact Nat.mod_eq_of_lt (Nat.pow_lt_pow_right (by omega) (by omega))

private theorem sub6_div3 (nw : BitVec 64) (n : Nat) (h1 : nw.toNat = n) (h2 : 6 ≤ n) :
    ((nw - 6) / 3).toNat = (n - 6) / 3 := by
  rw [BitVec.toNat_udiv, BitVec.toNat_sub, h1]
  simp only [BitVec.reduceToNat]
  have : n < 2 ^ 64 := h1 ▸ nw.isLt
  omega

private theorem toNat_kmul (k : Nat) (x : BitVec 64) (hk : k ≤ 4) (h : x.toNat < 2 ^ 41) :
    (BitVec.ofNat 64 k * x).toNat = k * x.toNat := by
  rw [BitVec.toNat_mul, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : k < 2 ^ 64)]
  exact Nat.mod_eq_of_lt (by have := Nat.mul_le_mul_right x.toNat hk; omega)

/-- The zeroed work words, carved into the eight buffers of `rx_match` and the rest. -/
private theorem carve (work cap hsz csz tcap kcap r : BitVec 64) (K : Nat)
    (hcap : cap.toNat < 2 ^ 40) (hcsz : csz.toNat ≤ 2 ^ 40) (hkc : kcap.toNat < 2 ^ 40)
    (hK : 16 + 4 * cap.toNat + hsz.toNat + 3 * csz.toNat + tcap.toNat + 3 * kcap.toNat +
      r.toNat ≤ K) :
    array64 work (List.replicate K 0#64) =
      (array64 work (List.replicate 16 0#64) ⋆
      (array64 (work + 128#64) (List.replicate (4 * cap.toNat) 0#64) ⋆
      (array64 (work + 128#64 + 4 * cap * 8) (List.replicate hsz.toNat 0#64) ⋆
      (array64 (work + 128#64 + 4 * cap * 8 + hsz * 8) (List.replicate (3 * csz.toNat) 0#64) ⋆
      (array64 (work + 128#64 + 4 * cap * 8 + hsz * 8 + 3 * csz * 8)
        (List.replicate tcap.toNat 0#64) ⋆
      (array64 (work + 128#64 + 4 * cap * 8 + hsz * 8 + 3 * csz * 8 + tcap * 8)
        (List.replicate (2 * kcap.toNat) 0#64) ⋆
      (array64 (work + 128#64 + 4 * cap * 8 + hsz * 8 + 3 * csz * 8 + tcap * 8 + 2 * kcap * 8)
        (List.replicate kcap.toNat 0#64) ⋆
      (array64 (work + 128#64 + 4 * cap * 8 + hsz * 8 + 3 * csz * 8 + tcap * 8 + 2 * kcap * 8 +
          kcap * 8) (List.replicate r.toNat 0#64) ⋆
      array64 (work + 128#64 + 4 * cap * 8 + hsz * 8 + 3 * csz * 8 + tcap * 8 + 2 * kcap * 8 +
          kcap * 8 + r * 8)
        (List.replicate (K - 16 - 4 * cap.toNat - hsz.toNat - 3 * csz.toNat - tcap.toNat -
          2 * kcap.toNat - kcap.toNat - r.toNat) 0#64))))))))) := by
  have t2 : (4 * cap).toNat = 4 * cap.toNat := toNat_kmul 4 cap (by omega) (by omega)
  have t4 : (3 * csz).toNat = 3 * csz.toNat := toNat_kmul 3 csz (by omega) (by omega)
  have t6 : (2 * kcap).toNat = 2 * kcap.toNat := toNat_kmul 2 kcap (by omega) (by omega)
  rw [split_zero work 16 _ (by simp; omega)]
  rw [split_zero (work + 16 * 8) (4 * cap) _ (by simp only [t2]; simp; omega)]
  rw [split_zero (work + 16 * 8 + 4 * cap * 8) hsz _ (by simp only [t2]; simp; omega)]
  rw [split_zero (work + 16 * 8 + 4 * cap * 8 + hsz * 8) (3 * csz) _
    (by simp only [t2, t4]; simp; omega)]
  rw [split_zero (work + 16 * 8 + 4 * cap * 8 + hsz * 8 + 3 * csz * 8) tcap _
    (by simp only [t2, t4]; simp; omega)]
  rw [split_zero (work + 16 * 8 + 4 * cap * 8 + hsz * 8 + 3 * csz * 8 + tcap * 8) (2 * kcap) _
    (by simp only [t2, t4, t6]; simp; omega)]
  rw [split_zero (work + 16 * 8 + 4 * cap * 8 + hsz * 8 + 3 * csz * 8 + tcap * 8 +
    2 * kcap * 8) kcap _ (by simp only [t2, t4, t6]; simp; omega)]
  rw [split_zero (work + 16 * 8 + 4 * cap * 8 + hsz * 8 + 3 * csz * 8 + tcap * 8 +
    2 * kcap * 8 + kcap * 8) r _ (by simp only [t2, t4, t6]; simp; omega)]
  simp only [t2, t4, t6, BitVec.reduceToNat, BitVec.reduceMul]

/-- The first 16 zero words of the work buffer hold the context struct (112 bytes), then two
spare words. -/
private theorem ctx_of_zero {work : BitVec 64} {F : Mem 64 → Prop} {m : Mem 64}
    (h : (array64 work (List.replicate 16 0#64) ⋆ F) m) :
    ∃ s : RxCtx, (Eq (s.At work) ⋆ array64 (work + 112) (List.replicate 2 0#64) ⋆ F) m := by
  rw [show List.replicate 16 0#64 = List.replicate 14 0#64 ++ List.replicate 2 0#64 from rfl,
    array64_append, array64_eq_bytes work _ (by rw [List.length_replicate]; omega),
    show BitVec.ofNat 64 (8 * (List.replicate 14 0#64).length) = 112 from rfl,
    ExtHashMap.sep_assoc] at h
  have h' : (region work 112 ⋆ (array64 (work + 112) (List.replicate 2 0#64) ⋆ F)) m :=
    sep_mono (fun x hx => ⟨bytes64 (List.replicate 14 0#64),
        by rw [bytes64_length]; rfl, hx.symm⟩) h
  obtain ⟨s, hs⟩ := RxCtx.of_region_frame h'
  exact ⟨s, by rw [ExtHashMap.sep_assoc]; exact hs⟩

private theorem split_header (p : BitVec 64) (XS : List (BitVec 64)) (h : 6 ≤ XS.length) :
    array64 p XS = (array64 p (XS.take 6) ⋆ array64 (p + 6 * 8) (XS.drop 6)) := by
  conv => lhs; rw [← List.take_append_drop 6 XS]
  rw [array64_append, List.length_take, Nat.min_eq_left h]
  rfl

/-! ## The initial arena -/

/-- The context written by `rx_match`. -/
private abbrev ctx0 (cap hsz csz tcap kcap ar ht tb dc fs vs : BitVec 64) : RxCtx :=
  ⟨⟨2#64, 0#64, cap, hsz - 1#64, csz - 1#64, tcap, kcap, 281474976710656#64⟩, ar, ht,
      tb, dc, fs, vs⟩

/-- The arena written by `rx_match`: nodes `0 = ∅` and `1 = ε`. -/
private abbrev ar0 (cap : BitVec 64) : List (BitVec 64) :=
  ((List.replicate (4 * cap.toNat) 0#64).set (32 / 8) 1#64).set (56 / 8) 1#64

private theorem wd_ar0 (cap : BitVec 64) (j : Nat) (h : 8 ≤ 4 * cap.toNat) :
    wd (ar0 cap) j = if j = 4 ∨ j = 7 then 1 else 0 := by
  simp only [wd, ar0, List.getD_eq_getElem?_getD, List.getElem?_set, List.length_set,
    List.length_replicate, List.getElem?_replicate]
  repeat' split
  all_goals first | rfl | omega | simp_all | (exfalso; omega)

private theorem inv_init (cap hsz csz tcap kcap par pht ptb pdc pfs pvs : BitVec 64)
    (hc2 : 2 ≤ cap.toNat)
    (hc : cap.toNat < 2 ^ 40) (hh1 : 1 ≤ hsz.toNat) (hh : hsz.toNat ≤ 2 ^ 40)
    (hs1 : 1 ≤ csz.toNat) (hs : csz.toNat ≤ 2 ^ 40) (ht : tcap.toNat < 2 ^ 40)
    (hk : kcap.toNat < 2 ^ 40) :
    Inv (ctx0 cap hsz csz tcap kcap par pht ptb pdc pfs pvs) (ar0 cap)
        (List.replicate hsz.toNat 0#64) ∧
      nOf (ctx0 cap hsz csz tcap kcap par pht ptb pdc pfs pvs) = 2 ∧ oomOf
          (ctx0 cap hsz csz tcap kcap par pht ptb pdc pfs pvs) = 0 ∧
      capOf (ctx0 cap hsz csz tcap kcap par pht ptb pdc pfs pvs) = cap.toNat ∧
      cmaskOf (ctx0 cap hsz csz tcap kcap par pht ptb pdc pfs pvs) + 1 = csz.toNat ∧
      tcapOf (ctx0 cap hsz csz tcap kcap par pht ptb pdc pfs pvs) = tcap.toNat ∧
      kcapOf (ctx0 cap hsz csz tcap kcap par pht ptb pdc pfs pvs) = kcap.toNat := by
  have e0 : nOf (ctx0 cap hsz csz tcap kcap par pht ptb pdc pfs pvs) = 2 := rfl
  have e1 : oomOf (ctx0 cap hsz csz tcap kcap par pht ptb pdc pfs pvs) = 0 := rfl
  have e2 : capOf (ctx0 cap hsz csz tcap kcap par pht ptb pdc pfs pvs) = cap.toNat := rfl
  have e3 : hmaskOf (ctx0 cap hsz csz tcap kcap par pht ptb pdc pfs pvs) = hsz.toNat - 1 := by
    simp only [hmaskOf]; bv_omega
  have e4 : cmaskOf (ctx0 cap hsz csz tcap kcap par pht ptb pdc pfs pvs) = csz.toNat - 1 := by
    simp only [cmaskOf]; bv_omega
  have e5 : tcapOf (ctx0 cap hsz csz tcap kcap par pht ptb pdc pfs pvs) = tcap.toNat := rfl
  have e6 : kcapOf (ctx0 cap hsz csz tcap kcap par pht ptb pdc pfs pvs) = kcap.toNat := rfl
  have hw := wd_ar0 cap
  have hnode : ∀ i, i < 2 → NodeOk (ar0 cap) i := by
    intro i hi
    have h0 := hw 0 (by omega); have h1 := hw 1 (by omega); have h2 := hw 2 (by omega)
    have h3 := hw 3 (by omega); have h4 := hw 4 (by omega); have h5 := hw 5 (by omega)
    have h6 := hw 6 (by omega); have h7 := hw 7 (by omega)
    simp at h0 h1 h2 h3 h4 h5 h6 h7
    rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl
    · refine ⟨by simp [h0], by simp [h0], by simp [h0], ?_⟩
      rw [den_eq]; simp [h0, h3, nodeRE, RE.nullable]
    · refine ⟨by simp [h4], by simp [h4], by simp [h4], ?_⟩
      rw [den_eq]; simp [h4, h7, nodeRE, RE.nullable]
  refine ⟨⟨⟨by simp [ar0, e2], by omega, by omega, by omega, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_⟩,
    e0, e1, e2, by omega, e5, e6⟩
  · have := hw 0 (by omega); simpa using this
  · have := hw 4 (by omega); simpa using this
  · rw [e0]; exact hnode
  · simp [e3]; omega
  · omega
  · omega
  · omega
  · omega

/-! ## Derivatives along the string -/

/-- The derivative of `r` along the code points `cs`. -/
private def derivs (r : RE) (cs : List (BitVec 64)) : RE := cs.foldl (fun r c => r.deriv c.toNat) r

private theorem derivs_take_succ (r : RE) (cs : List (BitVec 64)) (i : Nat) (h : i < cs.length) :
    derivs r (cs.take (i + 1)) = (derivs r (cs.take i)).deriv (cs.getD i 0#64).toNat := by
  simp only [derivs]
  rw [List.take_add_one, List.foldl_append, List.getElem?_eq_getElem h]
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h]

/-- Membership by derivatives along the words of the string. -/
private theorem derivs_lang : ∀ (r : RE) (cs : List (BitVec 64)) (w : List Char),
    w.map Char.toNat = cs.map BitVec.toNat → ((derivs r cs).lang [] ↔ r.lang w)
  | r, [], w, h => by
    have : w = [] := List.eq_nil_of_map_eq_nil (f := Char.toNat) (by simpa using h)
    subst this; exact Iff.rfl
  | r, c :: cs, [], h => by simp at h
  | r, c :: cs, d :: w, h => by
    simp only [List.map_cons, List.cons.injEq] at h
    simp only [derivs, List.foldl_cons]
    rw [← h.1]
    exact (derivs_lang (r.deriv d.toNat) cs w h.2).trans (lang_deriv r d w)

/-- Every word of `cs` is the code point of a character. -/
private abbrev Chars (cs : List (BitVec 64)) : Prop := ∀ c ∈ cs, ∃ ch : Char, ch.toNat = c.toNat

private theorem step_equiv (R0 : RE) (CS : List (BitVec 64)) (i : Nat) (hi : i < CS.length)
    (d d' : RE) (p : BitVec 64) (hp : p = CS.getD i 0#64)
    (h : Chars (CS.take i) → d.Equiv (derivs R0 (CS.take i)))
    (hd' : d'.Equiv (d.deriv p.toNat)) :
    Chars (CS.take (i + 1)) → d'.Equiv (derivs R0 (CS.take (i + 1))) := by
  intro hP
  have htk : CS.take (i + 1) = CS.take i ++ [CS.getD i 0#64] := by
    rw [List.take_add_one, List.getElem?_eq_getElem hi]
    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]
  rw [htk] at hP
  obtain ⟨ch, hch⟩ := hP (CS.getD i 0#64) (by simp)
  have hd := h (fun c hc => hP c (List.mem_append_left _ hc))
  rw [derivs_take_succ _ _ _ hi, ← hp] at *
  rw [← hp] at hch
  rw [← hch] at hd' ⊢
  exact hd'.trans (RE.Equiv.deriv hd ch)

private theorem cacheOk_zero (ws : List (BitVec 64)) (n k : Nat) :
    CacheOk ws n (List.replicate k 0#64) := by
  intro j _ hk
  exfalso; apply hk
  simp [wd, List.getD_eq_getElem?_getD, List.getElem?_replicate]
  split <;> rfl

private theorem idx43 (y : BitVec 64) (h : y.toNat < 2 ^ 40) :
    ((4#64 * y + 3#64) * 8#64).toNat / 8 = 4 * y.toNat + 3 := by
  bv_omega

private theorem idx8 (i : BitVec 64) (h : i.toNat < 2 ^ 60) : (i * 8#64).toNat / 8 = i.toNat := by
  bv_omega

private theorem toNat_succ (i : BitVec 64) (h : i.toNat < 2 ^ 60) : (i + 1).toNat =
    i.toNat + 1 := by
  bv_omega

private theorem getElem_eq_getD {α : Type} (ws : List α) (d : α) {e i : Nat}
    (h : e < ws.length) (he : e = i) : ws[e] = ws.getD i d := by
  subst he; simp [List.getD_eq_getElem?_getD, h]

/-- The return value `ar[4x+3]` means what `matchSem` says. -/
private theorem final_sem (ib sb : List UInt8) (XS CS ws : List (BitVec 64)) (y r : Nat)
    (hib8 : ib.length % 8 = 0) (hsb8 : sb.length % 8 = 0)
    (hXb : bytes64 XS = ib.take (8 * (ib.length / 8)))
    (hCb : bytes64 CS = sb.take (8 * (sb.length / 8)))
    (hr : wd XS 0 = r) (hnul : wd ws (4 * y + 3) = if (den ws y).nullable then 1 else 0)
    (heq' : Chars CS → (den ws y).Equiv (derivs (inRE (XS.drop 6) (r - 1)) CS)) :
    matchSem ib sb (ws.getD (4 * y + 3) 0#64) := by
  intro xs cs hx hc w hw
  have hxX : xs = XS := bytes64_inj _ _ (by rw [hx, hXb, List.take_of_length_le (by omega)])
  have hcC : cs = CS := bytes64_inj _ _ (by rw [hc, hCb, List.take_of_length_le (by omega)])
  subst hxX hcC
  rw [hr]
  have heq := heq' fun c hc => by
    have : c.toNat ∈ w.map Char.toNat := hw ▸ List.mem_map_of_mem hc
    obtain ⟨ch, -, hch⟩ := List.mem_map.mp this
    exact ⟨ch, hch⟩
  have key : (den ws y).nullable = true ↔ (inRE (xs.drop 6) (r - 1)).lang w := by
    rw [nullable_iff]; exact (heq []).trans (derivs_lang _ _ _ hw)
  constructor
  · intro h1
    apply key.mp
    have h' : wd ws (4 * y + 3) = 1 := by simp only [wd, h1]; rfl
    rw [hnul] at h'
    revert h'; cases (den ws y).nullable <;> simp
  · intro h0 hl
    have hn := key.mpr hl
    have h' : wd ws (4 * y + 3) = 0 := by simp only [wd, h0]; rfl
    rw [hnul, hn] at h'
    simp at h'

/-! ## The loop over the string -/

/-- The loop invariant: the context and the buffers (at the fixed pointers `ar … vs`), and `x`
denoting the derivative of `R0` along the first `i` code points (when they are characters). -/
private def LoopInv (c ar ht tb dc fs vs str : BitVec 64) (CS : List (BitVec 64))
    (tcap csz kcap : Nat) (R0 : RE) (F : Mem 64 → Prop) (st : Tup Val [i64, i64])
    (ml : Mem 64) : Prop :=
  ∃ (cx : RxCtx) (ws hts tbs dcs fss vss : List (BitVec 64)),
    Inv cx ws hts ∧ cx.ar = ar ∧ cx.ht = ht ∧ cx.tb = tb ∧ cx.dc = dc ∧ cx.fs = fs ∧
    cx.vs = vs ∧ tcapOf cx = tcap ∧ cmaskOf cx + 1 = csz ∧ kcapOf cx = kcap ∧
    tbs.length = tcap ∧ dcs.length = 3 * csz ∧ fss.length = 2 * kcap ∧ vss.length = kcap ∧
    CacheOk ws (nOf cx) dcs ∧ st.1.toNat < nOf cx ∧ oomOf cx = 0 ∧ st.2.1.toNat ≤ CS.length ∧
    (Chars (CS.take st.2.1.toNat) →
      (den ws st.1.toNat).Equiv (derivs R0 (CS.take st.2.1.toNat))) ∧
    (Eq (cx.At c) ⋆ array64 ar ws ⋆ array64 ht hts ⋆ array64 tb tbs ⋆ array64 dc dcs ⋆
      array64 fs fss ⋆ array64 vs vss ⋆ array64 str CS ⋆ F) ml

private theorem oom_of_load {cx : RxCtx} (h : cx.h.oom = 0) : oomOf cx = 0 := by
  show cx.h.oom.toNat = 0
  rw [h]; rfl

/-- One iteration re-establishes the invariant. -/
private theorem loop_step {c ar ht tb dc fs vs str y i k : BitVec 64} {cx cx' : RxCtx}
    {CS ws ws' hts' tbs tbs' dcs dcs' fss fss' vss vss' : List (BitVec 64)}
    {tcap csz kcap : Nat} {R0 : RE} {F : Mem 64 → Prop} {m' : Mem 64}
    {h8 : (i * 8#64).toNat / 8 < CS.length}
    (hinv' : Inv cx' ws' hts') (hgr' : Grows cx ws cx' ws') (har : cx.ar = ar) (hht : cx.ht = ht)
    (htbp : cx.tb = tb) (hdcp : cx.dc = dc) (hfsp : cx.fs = fs) (hvsp : cx.vs = vs)
    (htc : tcapOf cx = tcap)
    (hcm : cmaskOf cx + 1 = csz) (hkc : kcapOf cx = kcap) (htbl : tbs.length = tcap)
    (hdcl : dcs.length = 3 * csz) (hfsl : fss.length = 2 * kcap) (hvsl : vss.length = kcap)
    (htb' : tbs'.length = tbs.length) (hdc' : dcs'.length = dcs.length)
    (hfs' : fss'.length = fss.length) (hvs' : vss'.length = vss.length)
    (hco' : CacheOk ws' (nOf cx') dcs') (hk : k.toNat < nOf cx')
    (hden : oomOf cx' = 0 →
      (den ws' k.toNat).Equiv ((den ws y.toNat).deriv (CS[(i * 8#64).toNat / 8]'h8).toNat))
    (heq : Chars (CS.take i.toNat) → (den ws y.toNat).Equiv (derivs R0 (CS.take i.toNat)))
    (hiC : i.toNat < CS.length) (hcs : CS.length < 2 ^ 60) (hoom : cx'.h.oom = 0)
    (hm : (Eq (cx'.At c) ⋆ array64 ar ws' ⋆ array64 ht hts' ⋆ array64 tb tbs' ⋆
      array64 dc dcs' ⋆ array64 fs fss' ⋆ array64 vs vss' ⋆ array64 str CS ⋆ F) m') :
    LoopInv c ar ht tb dc fs vs str CS tcap csz kcap R0 F (k, i + 1, ()) m' := by
  have hi1 := toNat_succ i (by omega)
  have hoom' := oom_of_load hoom
  refine ⟨cx', ws', hts', tbs', dcs', fss', vss', hinv', hgr'.ar.trans har, hgr'.ht.trans hht,
    hgr'.tb.trans htbp, hgr'.dc.trans hdcp, hgr'.fs.trans hfsp, hgr'.vs.trans hvsp,
    by rw [hgr'.tcapOf, htc], by rw [hgr'.cmaskOf, hcm], by rw [hgr'.kcapOf, hkc], by omega,
    by omega, by omega, by omega, hco', hk, hoom', by simp only; omega, ?_, hm⟩
  simp only [hi1]
  exact step_equiv _ CS i.toNat hiC _ _ _ (getElem_eq_getD CS 0#64 _ (idx8 i (by omega))) heq
    (hden hoom')

/-! ## The calls, with a generic continuation -/

section Calls

variable {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {ml : Mem 64}
  {kk : Tup Val [i64] → Expr Val Cont rs}

private theorem call_load (hLoad : Γ.Has "rx_load" loadSpec)
    {c inp r im : BitVec 64} {cx : RxCtx} {ws hts tbs xs ims : List (BitVec 64)}
    {F : Mem 64 → Prop} (hinv : Inv cx ws hts) (htb : tbs.length = tcapOf cx)
    (hxs : 3 * r.toNat ≤ xs.length) (hims : r.toNat ≤ ims.length) (hx60 : xs.length < 2 ^ 60)
    (him60 : ims.length < 2 ^ 60)
    (hml : ctxMem c cx ws hts (array64 cx.tb tbs ⋆ array64 inp xs ⋆ array64 im ims ⋆ F) ml)
    (hk : ∀ (k : BitVec 64) (cx' : RxCtx) (ws' hts' tbs' ims' : List (BitVec 64)) (m' : Mem 64),
      Inv cx' ws' hts' → Grows cx ws cx' ws' → tbs'.length = tbs.length →
      ims'.length = ims.length →
      (k ≠ 0xFFFFFFFFFFFFFFFF#64 → k.toNat < nOf cx' ∧
        (oomOf cx' = 0 → (den ws' k.toNat).Equiv (inRE xs (r.toNat - 1)))) →
      ctxMem c cx' ws' hts' (array64 cx'.tb tbs' ⋆ array64 inp xs ⋆ array64 im ims' ⋆ F) m' →
      wp Γ Q X (kk (k, ())) m') :
    wp Γ Q X (.call "rx_load" (as := [i64, i64, i64, i64]) (bs := [i64])
      (Arg.var c, Arg.var inp, Arg.var r, Arg.var im, ()) kk) ml := by
  refine wp_call_of_spec _ _ (hLoad _ _ _ _ ?_)
  simp only [vals, Arg.val]
  exact ⟨cx, ws, hts, tbs, xs, ims, F, hinv, htb, hxs, hims, hx60, him60, hml, hk⟩

private theorem call_deriv (hDeriv : Γ.Has "rx_deriv" derivSpec)
    {c y p : BitVec 64} {cx : RxCtx} {ws hts tbs dcs fss vss : List (BitVec 64)}
    {F : Mem 64 → Prop} (hinv : Inv cx ws hts) (htb : tbs.length = tcapOf cx)
    (hdc : dcs.length = 3 * (cmaskOf cx + 1)) (hfs : fss.length = 2 * kcapOf cx)
    (hvs : vss.length = kcapOf cx) (hco : CacheOk ws (nOf cx) dcs) (hy : y.toNat < nOf cx)
    (hml : ctxMem c cx ws hts
      (array64 cx.tb tbs ⋆ array64 cx.dc dcs ⋆ array64 cx.fs fss ⋆ array64 cx.vs vss ⋆ F) ml)
    (hk : ∀ (k : BitVec 64) (cx' : RxCtx) (ws' hts' tbs' dcs' fss' vss' : List (BitVec 64))
      (m' : Mem 64),
      Inv cx' ws' hts' → Grows cx ws cx' ws' → tbs'.length = tbs.length →
      dcs'.length = dcs.length → fss'.length = fss.length → vss'.length = vss.length →
      CacheOk ws' (nOf cx') dcs' → k.toNat < nOf cx' →
      (oomOf cx' = 0 → (den ws' k.toNat).Equiv ((den ws y.toNat).deriv p.toNat)) →
      ctxMem c cx' ws' hts'
        (array64 cx'.tb tbs' ⋆ array64 cx'.dc dcs' ⋆ array64 cx'.fs fss' ⋆
          array64 cx'.vs vss' ⋆ F) m' →
      wp Γ Q X (kk (k, ())) m') :
    wp Γ Q X (.call "rx_deriv" (as := [i64, i64, i64]) (bs := [i64])
      (Arg.var c, Arg.var y, Arg.var p, ()) kk) ml := by
  refine wp_call_of_spec _ _ (hDeriv _ _ _ _ ?_)
  simp only [vals, Arg.val]
  exact ⟨cx, ws, hts, tbs, dcs, fss, vss, F, hinv, htb, hdc, hfs, hvs, hco, hy, hml, hk⟩

end Calls

public theorem rx_match_wp (Γ : Env) (hLoad : Γ.Has "rx_load" loadSpec)
    (hDeriv : Γ.Has "rx_deriv" derivSpec) :
    ∀ xs m Q X, matchSpec xs m Q X → Func.wp Γ rx_match_body xs m Q X := by
  rintro ⟨inp, inlen, str, strlen, work, worklen, ⟨⟩⟩ mem Q X
    ⟨ib, sb, wb, R, hm, hz, hil, hsl, hwl, hib, hsb, hwb, hQ⟩
  obtain ⟨XS, hXl, hXb, hXe⟩ := bytes_as_words inp ib hib
  obtain ⟨CS, hCl, hCb, hCe⟩ := bytes_as_words str sb hsb
  have hWe : bytes work wb = (array64 work (List.replicate (wb.length / 8) 0#64) ⋆
      bytes (work + BitVec.ofNat 64 (8 * (wb.length / 8))) (wb.drop (8 * (wb.length / 8)))) := by
    have htk : wb.take (8 * (wb.length / 8)) = List.replicate (8 * (wb.length / 8)) 0 :=
      List.eq_replicate_iff.mpr ⟨by simp only [List.length_take]; omega,
        fun x hx => hz x (List.mem_of_mem_take hx)⟩
    rw [array64_eq_bytes work _ (by rw [List.length_replicate]; omega), bytes64_replicate_zero,
      bytes_split_at work wb (8 * (wb.length / 8)) (by omega) (by omega), htk]
  rw [hXe, hCe, hWe] at hm
  have h2 : ∀ m, Q (2#64, ()) m := fun m => hQ _ m fun _ _ _ _ _ _ =>
    ⟨fun h => absurd h (by decide), fun h => absurd h (by decide)⟩
  have h3 : ∀ m, Q (3#64, ()) m := fun m => hQ _ m fun _ _ _ _ _ _ =>
    ⟨fun h => absurd h (by decide), fun h => absurd h (by decide)⟩
  unfold Func.wp rx_match_body
  sym =>
    fsteps
    · tactic => exact h2 _
    · tactic => exact h2 _
    · tactic => exact h2 _
    · tactic => exact h2 _
    · tactic => exact h2 _
    · tactic => exact h2 _
    · tactic => exact h2 _
    · tactic => exact h2 _
    · tactic => exact h2 _
    · tactic => exact h2 _
    · tactic => exact h2 _
    · tactic => exact h2 _
    · tactic => exact h2 _
    ftactic =>
      rename_i c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12
      have enw : (inlen >>> (3 : Nat)).toNat = XS.length := by
        rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, hil, hXl]
      have ewl : (worklen >>> (3 : Nat)).toNat = wb.length / 8 := by
        rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, hwl]
      erw [enw] at c4
      erw [ewl] at hc
      have hX6 : 6 ≤ XS.length := by simp at c4; omega
      generalize hr : XS[0 / 8] = r at *
      generalize hcap : XS[8 / 8] = cap at *
      generalize hhb : XS[16 / 8] = hb at *
      generalize htc : XS[24 / 8] = tcap at *
      generalize hcb : XS[32 / 8] = cb at *
      generalize hkc : XS[40 / 8] = kcap at *
      erw [sub6_div3 _ _ enw hX6] at c5
      simp only [BitVec.reduceToNat, Nat.not_lt, Nat.not_le] at c5 c7 c8 c9 c10 c11 c12
      have ehs := toNat_one_shl hb c11
      have ecs := toNat_one_shl cb c12
      generalize hhs : (1 : BitVec 64) <<< (hb.toNat % 64) = hsz at *
      generalize hcs : (1 : BitVec 64) <<< (cb.toNat % 64) = csz at *
      have hr0 : r.toNat ≠ 0 := fun h => c6 (BitVec.eq_of_toNat_eq h)
      have pb : 2 ^ hb.toNat ≤ 2 ^ 40 := Nat.pow_le_pow_right (by omega) c11
      have pc : 2 ^ cb.toNat ≤ 2 ^ 40 := Nat.pow_le_pow_right (by omega) c12
      have pb1 : 1 ≤ 2 ^ hb.toNat := Nat.one_le_two_pow
      have pc1 : 1 ≤ 2 ^ cb.toNat := Nat.one_le_two_pow
      simp only [BitVec.reduceToNat, Nat.not_lt] at hc
      rw [Nat.mod_eq_of_lt (by omega)] at hc
      rw [carve work cap hsz csz tcap kcap r _ (by omega) (by omega) (by omega) (by omega)] at hm
      have hl4 : 8 ≤ (List.replicate (4 * cap.toNat) 0#64).length := by simp; omega
      rw [split_header inp XS hX6] at hm
      obtain ⟨s0, hm0⟩ := ctx_of_zero (m := mem) (by framecalc using hm)
      clear hm hXe hCe hWe
    fsteps
    ftactic =>
      rename_i hmem
      dsimp only at hmem
      simp only [show (128#64 : BitVec 64) = 16 * 8 from rfl] at hmem ⊢
      have hr' : wd XS 0 = r.toNat := by
        rw [← hr]
        simp [wd, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega : 0 < XS.length)]
      clear hr hcap hhb htc hcb hkc hhs hcs
      subst_vars
      generalize hHT : List.replicate hsz.toNat 0#64 = HT at hmem ⊢
      generalize hDC : List.replicate (3 * csz.toNat) 0#64 = DC at hmem ⊢
      generalize hTB : List.replicate tcap.toNat 0#64 = TB at hmem ⊢
      generalize hFS : List.replicate (2 * kcap.toNat) 0#64 = FS at hmem ⊢
      generalize hVS : List.replicate kcap.toNat 0#64 = VS at hmem ⊢
      generalize hIM : List.replicate r.toNat 0#64 = IM at hmem ⊢
      generalize work + 16 * 8 + 4 * cap * 8 + hsz * 8 + 3 * csz * 8 + tcap * 8 + 2 * kcap * 8 +
        kcap * 8 + r * 8 = pZ at hmem ⊢
      generalize work + 16 * 8 + 4 * cap * 8 + hsz * 8 + 3 * csz * 8 + tcap * 8 + 2 * kcap * 8 +
        kcap * 8 = pIM at hmem ⊢
      generalize work + 16 * 8 + 4 * cap * 8 + hsz * 8 + 3 * csz * 8 + tcap * 8 + 2 * kcap * 8 =
        pVS at hmem ⊢
      generalize work + 16 * 8 + 4 * cap * 8 + hsz * 8 + 3 * csz * 8 + tcap * 8 = pFS at hmem ⊢
      generalize work + 16 * 8 + 4 * cap * 8 + hsz * 8 + 3 * csz * 8 = pTB at hmem ⊢
      generalize work + 16 * 8 + 4 * cap * 8 + hsz * 8 = pDC at hmem ⊢
      generalize work + 16 * 8 + 4 * cap * 8 = pHT at hmem ⊢
      generalize work + 16 * 8 = pAR at hmem ⊢
      generalize inp + 6 * 8 = pIN at hmem ⊢
      obtain ⟨hinv0, hn0, ho0, hcap0, hcm0, htc0, hkc0⟩ :=
        inv_init cap hsz csz tcap kcap pAR pHT pTB pDC pFS pVS (by omega) (by omega) (by omega)
          (by omega) (by omega) (by omega) (by omega) (by omega)
      refine call_load hLoad (c := work) (inp := pIN) (im := pIM) (tbs := TB)
        (xs := List.drop 6 XS) (ims := IM) (hHT ▸ hinv0)
        (by rw [← hTB, List.length_replicate, htc0])
        (by simp only [List.length_drop]; omega)
        (by rw [← hIM, List.length_replicate]; exact Nat.le_refl _)
        (by simp only [List.length_drop]; omega) (by rw [← hIM, List.length_replicate]; omega)
        (by unfold ctxMem; framecalc using hmem) ?_
      intro x cx1 ws1 hts1 tbs1 ims1 m1 hinv1 hgr1 htb1 him1 hx1 hm1
      unfold ctxMem at hm1
      have har1 : cx1.ar = pAR := hgr1.ar
      have hht1 : cx1.ht = pHT := hgr1.ht
      have htbp1 : cx1.tb = pTB := hgr1.tb
      have hdcp1 : cx1.dc = pDC := hgr1.dc
      have hfsp1 : cx1.fs = pFS := hgr1.fs
      have hvsp1 : cx1.vs = pVS := hgr1.vs
      rw [har1, hht1, htbp1] at hm1
      obtain ⟨F, hmF⟩ : ∃ F : Mem 64 → Prop, (Eq (cx1.At work) ⋆ array64 pAR ws1 ⋆
          array64 pHT hts1 ⋆ array64 pTB tbs1 ⋆ array64 pDC DC ⋆ array64 pFS FS ⋆
          array64 pVS VS ⋆ array64 str CS ⋆ F) m1 := ⟨_, by framecalc using hm1⟩
      clear hm1 hmem
      have hns : (strlen >>> (3 : Nat)).toNat = CS.length := by
        rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, hsl, hCl]
      have hcs60 : CS.length < 2 ^ 60 := by omega
      have hdc0 : DC.length = 3 * csz.toNat := by rw [← hDC, List.length_replicate]
      have hfs0 : FS.length = 2 * kcap.toNat := by rw [← hFS, List.length_replicate]
      have hvs0 : VS.length = kcap.toNat := by rw [← hVS, List.length_replicate]
      have hco0 : CacheOk ws1 (nOf cx1) DC := by rw [← hDC]; exact cacheOk_zero _ _ _
      have htb0 : tbs1.length = tcap.toNat := by rw [htb1, ← hTB, List.length_replicate]
      have htc1 : tcapOf cx1 = tcap.toNat := by rw [hgr1.tcapOf, htc0]
      have hcm1 : cmaskOf cx1 + 1 = csz.toNat := by rw [hgr1.cmaskOf, hcm0]
      have hkc1 : kcapOf cx1 = kcap.toNat := by rw [hgr1.kcapOf, hkc0]
      have hib8 : ib.length % 8 = 0 := by have := toNat_mod8_of_and7 _ c1; omega
      have hsb8 : sb.length % 8 = 0 := by have := toNat_mod8_of_and7 _ c2; omega
      clear_stale
      sym =>
        fsteps_nogrp
        · tactic => exact h2 _
        · tactic => exact h3 _
        ftactic =>
          rename_i hxne
          have hoom0 := oom_of_load hc
          obtain ⟨hxn, hxd⟩ := hx1 hxne
          have hden0 := hxd hoom0
          refine wp_loop_inv (ts := [i64, i64])
            (LoopInv work pAR pHT pTB pDC pFS pVS str CS tcap.toNat csz.toNat kcap.toNat
              (inRE (List.drop 6 XS) (r.toNat - 1)) F)
            (fun (_, i, ()) _ => CS.length - i.toNat) (fun J hJ => ?_)
            (fun J (y, i, ()) ml hi ih => ?_)
          · sym =>
              fsteps
              tactic =>
                exact ⟨cx1, ws1, hts1, tbs1, DC, FS, VS, hinv1, har1, hht1, htbp1, hdcp1, hfsp1,
                  hvsp1, htc1, hcm1, hkc1, htb0, hdc0, hfs0, hvs0, hco0, hxn, hoom0, Nat.zero_le _,
                  fun _ => by simpa [derivs] using hden0, hmF⟩
          · obtain ⟨cx, ws, hts, tbs, dcs, fss, vss, hinv, har, hht, htbp, hdcp, hfsp, hvsp, htc,
              hcm, hkc, htbl, hdcl, hfsl, hvsl, hco, hy, hoo, hile, heq, hml⟩ := hi
            simp only at hy hile heq
            have hwl := hinv.arena.len
            have hyc := hinv.arena.le_cap
            have hy40 : y.toNat < 2 ^ 40 := by have := hinv.arena.cap_lt; omega
            have hlt4 : 4 * y.toNat + 3 < ws.length := by omega
            sym =>
              fsteps
              · ftactic =>
                  have hiC : i.toNat < CS.length := by erw [hns] at hc; exact hc
                  refine call_deriv hDeriv hinv (by rw [htbl, htc]) (by rw [hdcl, ← hcm])
                    (by rw [hfsl, hkc]) (by rw [hvsl, hkc]) hco hy
                    (by unfold ctxMem; rw [har, hht, htbp, hdcp, hfsp, hvsp]; framecalc using hml)
                        ?_
                  intro k cx' ws' hts' tbs' dcs' fss' vss' m' hinv' hgr' htb' hdc' hfs' hvs' hco'
                    hk hden hm'
                  unfold ctxMem at hm'
                  rw [hgr'.ar, hgr'.ht, hgr'.tb, hgr'.dc, hgr'.fs, hgr'.vs, har, hht, htbp, hdcp,
                    hfsp, hvsp] at hm'
                  sym =>
                    fsteps
                    · tactic => exact h3 _
                    · tactic =>
                        have hi1 := toNat_succ i (by omega)
                        omega
                    · tactic =>
                        exact loop_step hinv' hgr' har hht htbp hdcp hfsp hvsp htc hcm hkc htbl hdcl
                          hfsl hvsl htb' hdc' hfs' hvs' hco' hk hden heq hiC hcs60 hc
                          (by framecalc)
              tactic =>
                have hiC : i.toNat = CS.length := by erw [hns] at hc; omega
                rw [hiC, List.take_of_length_le (Nat.le_refl _)] at heq
                rw [getElem_eq_getD ws 0#64 _ (idx43 y hy40)]
                exact hQ _ _ (final_sem ib sb XS CS ws y.toNat r.toNat
                    hib8 hsb8 hXb hCb hr'
                    (hinv.arena.nodes _ hy).nul heq)

end RegexC0