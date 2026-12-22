module

public import LeanQbe.T.Rega
public import LeanQbe.T.TargetLemmas
public import LeanQbe.T.WfLemmas
public import LeanQbe.T.WPLemmas

/-!
# `RegaLemmas` Part 0: Slot Splices and `execMovi_spec`

Extracted from `RegaLemmas1.lean` to keep every file well under `2,500` LOC:
* `slice`, `unpack_ofFn`, `packW`, `extract_packW`, `unpack_packW`, `unpack_inj`,
  `splice`, `Splice`.
* `execMovi_spec`: machine `FallsTo` specification for flag-liveness-gated `execMovi`.
-/

set_option autoImplicit false

namespace LeanQbe.T
namespace Rega

private theorem ite_some_none_eq_some {α : Type} {c : Bool} {x y : α}
    (h : (if c then some x else none) = some y) : c = true ∧ x = y := by
  cases c with
  | false => cases h
  | true => exact ⟨rfl, Option.some.inj h⟩

/-- The `w.slots` words of `σ` starting at slot `i`. -/
@[expose]
public def slice (σ : List (BitVec 64)) (i k : Nat) : List (BitVec 64) := (σ.drop i).take k

/-! ## Slot words and splices -/

private theorem unpack_ofFn (w : SlotWidth) (bv : BitVec 512) :
    unpackSlotWords w bv = List.ofFn (n := w.slots) fun n => bv.extractLsb' (64 * n) 64 := by
  cases w <;> rfl

public def packW : List (BitVec 64) → BitVec 512
  | [] => 0
  | x :: xs => x.setWidth 512 ||| (packW xs <<< 64)

private theorem extract_packW : ∀ (xs : List (BitVec 64)) (n : Nat) (h : n < xs.length), n < 8 →
    (packW xs).extractLsb' (64 * n) 64 = xs[n]
  | [], _, h, _ => nomatch h
  | x :: xs, 0, _, _ => by
    apply BitVec.eq_of_getLsbD_eq; intro j hj
    have hj512 : j < 512 := Nat.lt_trans hj (by decide)
    dsimp only [packW]
    simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_or, BitVec.getLsbD_setWidth,
      BitVec.getLsbD_shiftLeft, Nat.mul_zero, Nat.zero_add, hj, hj512, List.getElem_cons_zero,
      decide_true, Bool.not_true, Bool.true_and, Bool.false_and, Bool.or_false]
  | x :: xs, n + 1, h, h8 => by
    have hn : n < xs.length := Nat.lt_of_succ_lt_succ h
    have ih := extract_packW xs n hn (Nat.lt_of_succ_lt h8)
    apply BitVec.eq_of_getLsbD_eq; intro j hj
    show _ = (xs[n]'hn).getLsbD j
    rw [← ih]
    have hlt512 : 64 * (n + 1) + j < 512 :=
      Nat.add_lt_add_of_le_of_lt (Nat.mul_le_mul_left 64 (Nat.le_of_lt_succ h8)) hj
    have hge64 : 64 ≤ 64 * (n + 1) + j :=
      Nat.le_trans (Nat.le_mul_of_pos_right 64 (Nat.succ_pos n)) (Nat.le_add_right _ _)
    have hsub : 64 * (n + 1) + j - 64 = 64 * n + j := by
      rw [Nat.mul_succ, Nat.add_right_comm, Nat.add_sub_cancel]
    dsimp only [packW]
    simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_or, BitVec.getLsbD_setWidth,
      BitVec.getLsbD_shiftLeft, hj, hlt512, hsub, Nat.not_lt.mpr hge64,
      BitVec.getLsbD_of_ge x _ hge64, decide_true, decide_false, Bool.not_false,
      Bool.true_and, Bool.and_false, Bool.false_or]

public theorem unpack_packW {w : SlotWidth} {ws : List (BitVec 64)} (h : ws.length = w.slots) :
    unpackSlotWords w (packW ws) = ws := by
  rw [unpack_ofFn]; apply List.ext_getElem (by rw [List.length_ofFn, h])
  intro n h1 h2; simp only [List.getElem_ofFn]
  have h1' : n < w.slots := by simpa only [List.length_ofFn] using h1
  exact extract_packW ws n h2 (Nat.lt_of_lt_of_le h1' (SlotWidth.slots_le_eight w))

public theorem unpack_inj {w : SlotWidth} {bv bv' : BitVec 512}
    (h : unpackSlotWords w bv = unpackSlotWords w bv') :
    bv.setWidth w.bits = bv'.setWidth w.bits := by
  rw [unpack_ofFn, unpack_ofFn] at h; apply BitVec.eq_of_getLsbD_eq; intro j hj
  have hj' : j < 64 * w.slots := SlotWidth.bits_eq_64_mul_slots w ▸ hj
  have hn : j / 64 < w.slots :=
    (Nat.div_lt_iff_lt_mul (by decide : 0 < 64)).mpr (Nat.mul_comm 64 w.slots ▸ hj')
  have e := congrArg (fun l => l[j / 64]?) h
  simp only [List.getElem?_ofFn, hn, ↓reduceDIte, Option.some.injEq] at e
  have e2 := congrArg (fun x => BitVec.getLsbD x (j % 64)) e
  have hm64 : j % 64 < 64 := Nat.mod_lt j (by decide)
  simp only [BitVec.getLsbD_extractLsb', hm64, decide_true, Bool.true_and,
    Nat.div_add_mod] at e2
  simp only [BitVec.getLsbD_setWidth, hj, decide_true, Bool.true_and, e2]

@[expose]
public def splice (σ : List (BitVec 64)) (i k : Nat) (ws : List (BitVec 64)) : List (BitVec 64) :=
  σ.take i ++ ws ++ σ.drop (i + k)

section Splice
variable {σ ws : List (BitVec 64)} {i k : Nat}

public theorem length_splice (h : i + k ≤ σ.length) (hw : ws.length = k) :
    (splice σ i k ws).length = σ.length := by
  dsimp only [splice]
  rw [List.length_append, List.length_append, List.length_take, List.length_drop, hw,
    Nat.min_eq_left (Nat.le_trans (Nat.le_add_right i k) h), Nat.add_sub_of_le h]

public theorem getElem?_splice (h : i + k ≤ σ.length) (hw : ws.length = k) (j : Nat) :
    (splice σ i k ws)[j]? =
      if j < i then σ[j]? else if j < i + k then ws[j - i]? else σ[j]? := by
  dsimp only [splice]
  have hi : (σ.take i).length = i := by
    rw [List.length_take, Nat.min_eq_left (Nat.le_trans (Nat.le_add_right i k) h)]
  by_cases hji : j < i
  · rw [ite_eq_left hji, List.append_assoc, List.getElem?_append_left (by rw [hi]; exact hji),
      List.getElem?_take_of_lt hji]
  · have hij : i ≤ j := Nat.not_lt.mp hji
    rw [ite_eq_right hji, List.append_assoc, List.getElem?_append_right (by rw [hi]; exact hij), hi]
    by_cases hjik : j < i + k
    · rw [ite_eq_left hjik,
        List.getElem?_append_left (hw ▸ Nat.sub_lt_left_of_lt_add hij hjik)]
    · have hikj : i + k ≤ j := Nat.not_lt.mp hjik
      have hkle : k ≤ j - i := Nat.le_sub_of_add_le (Nat.add_comm k i ▸ hikj)
      rw [ite_eq_right hjik, List.getElem?_append_right (hw ▸ hkle), List.getElem?_drop, hw]
      congr 1; rw [← Nat.sub_add_eq, Nat.add_sub_of_le hikj]

public theorem getElem?_slice (n : Nat) :
    (slice σ i k)[n]? = if n < k then σ[i + n]? else none := by
  dsimp only [slice]; simp only [List.getElem?_take, List.getElem?_drop]

public theorem slice_splice_self (h : i + k ≤ σ.length) (hw : ws.length = k) :
    slice (splice σ i k ws) i k = ws := by
  apply List.ext_getElem?; intro n; rw [getElem?_slice, getElem?_splice h hw]
  by_cases hn : n < k
  · rw [ite_eq_left hn, ite_eq_right (Nat.not_lt.mpr (Nat.le_add_right i n)),
      ite_eq_left (Nat.add_lt_add_left hn i), Nat.add_sub_cancel_left]
  · rw [ite_eq_right hn, List.getElem?_eq_none (hw ▸ Nat.not_lt.mp hn)]

public theorem slice_splice_disj (h : i + k ≤ σ.length) (hw : ws.length = k) {j kj : Nat}
    (hd : j + kj ≤ i ∨ i + k ≤ j) : slice (splice σ i k ws) j kj = slice σ j kj := by
  apply List.ext_getElem?; intro n; rw [getElem?_slice, getElem?_slice, getElem?_splice h hw]
  by_cases hn : n < kj
  · rw [ite_eq_left hn, ite_eq_left hn]
    by_cases hji : j + n < i
    · rw [ite_eq_left hji]
    · have hge : ¬ (j + n < i + k) := by
        rcases hd with hd | hd
        · exact absurd (Nat.lt_of_lt_of_le (Nat.add_lt_add_left hn j) hd) hji
        · exact Nat.not_lt.mpr (Nat.le_trans hd (Nat.le_add_right j n))
      rw [ite_eq_right hji, ite_eq_right hge]
  · rw [ite_eq_right hn, ite_eq_right hn]

public theorem getElem?_splice_disj (h : i + k ≤ σ.length) (hw : ws.length = k) {j : Nat}
    (hd : j < i ∨ i + k ≤ j) : (splice σ i k ws)[j]? = σ[j]? := by
  rw [getElem?_splice h hw]
  by_cases hji : j < i
  · rw [ite_eq_left hji]
  · rw [ite_eq_right hji, ite_eq_right (Nat.not_lt.mpr (hd.resolve_left hji))]

public theorem slice_length (h : i + k ≤ σ.length) : (slice σ i k).length = k := by
  dsimp only [slice]
  rw [List.length_take, List.length_drop,
    Nat.min_eq_left (Nat.le_sub_of_add_le (Nat.add_comm k i ▸ h))]

public theorem splice_slice : splice σ i k (slice σ i k) = σ := by
  dsimp only [splice, slice]
  rw [List.append_assoc, ← List.drop_drop, List.take_append_drop, List.take_append_drop]

public theorem slice_one (h : i < σ.length) : slice σ i 1 = [σ[i]] := by
  apply List.ext_getElem?; intro n; rw [getElem?_slice]
  rcases n with _ | n <;> simp [List.getElem?_eq_getElem h]
end Splice

public theorem execMovi_spec {T : Target} {h : T.mach.Host} {k : Nat}
    {st : SymState T.toIsa} {deadHint : Bool} {d : T.Reg} {c : BitVec 64}
    {s : T.mach.MData} {post : T.mach.State → Prop} :
    T.mach.FallsTo T.gpr.condReads h k (execMovi T.toIsa st deadHint d c).1
      (d :: T.frame.scratch) [] (execMovi T.toIsa st deadHint d c).2 s
      (fun s' => T.mach.getGpr s' d = c ∧ T.mach.mem s' = T.mach.mem s) post := by
  dsimp only [execMovi]
  cases hmd : T.gpr.moviDeadFlags? with
  | none => exact T.gprSpec.movi_spec
  | some fn =>
    by_cases hcond : ((st.flags.isNone && !stHasFlagReg st.regs) || deadHint) = true
    · simp only [hcond, ↓reduceIte]; exact T.gprSpec.moviDeadFlags?_spec hmd
    · simp only [hcond, Bool.false_eq_true, ↓reduceIte]; exact T.gprSpec.movi_spec

@[expose]
public def SymValAt (G : Ctx Val VNat) (w : Nat) (bv : BitVec w) : SymArg → Prop
  | .var x => ⟨.bits w, bv, x⟩ ∈ G
  | .immBits w' c => w' = w ∧ c.setWidth w = bv
  | _ => False

public theorem SymValAt.mono {G G' : Ctx Val VNat} (hsub : ∀ p ∈ G, p ∈ G') {w : Nat}
    {bv : BitVec w} {sa : SymArg} (h : SymValAt G w bv sa) : SymValAt G' w bv sa := by
  cases sa with
  | var _ => exact hsub _ h
  | immBits _ _ => exact h
  | _ => exact h

public theorem ctx_uniq_cons {G : Ctx Val VNat} {nv : Nat}
    (hlt : ∀ p ∈ G, p.2.2 < nv)
    (hu : ∀ {t : Ty} {x : Nat} {v₁ v₂ : Val t}, ⟨t, v₁, x⟩ ∈ G → ⟨t, v₂, x⟩ ∈ G → v₁ = v₂)
    {t0 : Ty} {v0 : Val t0} {t : Ty} {x : Nat} {v₁ v₂ : Val t}
    (h1 : ⟨t, v₁, x⟩ ∈ (⟨t0, v0, nv⟩ :: G : Ctx Val VNat))
    (h2 : ⟨t, v₂, x⟩ ∈ (⟨t0, v0, nv⟩ :: G : Ctx Val VNat)) : v₁ = v₂ := by
  rcases List.mem_cons.mp h1 with e1 | m1 <;> rcases List.mem_cons.mp h2 with e2 | m2
  · cases e1; cases e2; rfl
  · cases e1; exact absurd (hlt _ m2) (Nat.lt_irrefl _)
  · cases e2; exact absurd (hlt _ m1) (Nat.lt_irrefl _)
  · exact hu m1 m2

private theorem mem_zip_levels_ge :
    ∀ {ts : List Ty} {rvs : Tup Val ts} {nv0 : Nat} {p : (t : Ty) × Val t × VNat t},
      p ∈ Tup.zip rvs (Tup.levels ts nv0) → nv0 ≤ p.2.2
  | [], _, _, _, h => nomatch h
  | _ :: ts, (v, rvs), nv0, _, h => by
    dsimp only [Tup.zip, Tup.levels] at h
    rcases List.mem_cons.mp h with rfl | h
    · exact Nat.le_refl _
    · exact Nat.le_of_lt (Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (mem_zip_levels_ge h))

public theorem ctx_uniq_zip {G : Ctx Val VNat} {nv : Nat}
    (hlt : ∀ p ∈ G, p.2.2 < nv)
    (hu : ∀ {t : Ty} {x : Nat} {v₁ v₂ : Val t}, ⟨t, v₁, x⟩ ∈ G → ⟨t, v₂, x⟩ ∈ G → v₁ = v₂) :
    ∀ (ts : List Ty) (rvs : Tup Val ts) (nv0 : Nat), nv ≤ nv0 →
    ∀ {t : Ty} {x : Nat} {v₁ v₂ : Val t},
      ⟨t, v₁, x⟩ ∈ Tup.zip rvs (Tup.levels ts nv0) ++ G →
      ⟨t, v₂, x⟩ ∈ Tup.zip rvs (Tup.levels ts nv0) ++ G → v₁ = v₂
  | [], (), _, _, _, _, _, _, h1, h2 => hu h1 h2
  | _ :: ts, (v, rvs), nv0, hle, _, _, _, _, h1, h2 => by
    dsimp only [Tup.zip, Tup.levels, List.cons_append] at h1 h2
    have hge : ∀ p ∈ Tup.zip rvs (Tup.levels ts (nv0 + 1)) ++ G, p.2.2 ≠ nv0 := by
      intro p hp
      rcases List.mem_append.mp hp with hm | hm
      · exact Nat.ne_of_gt (Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (mem_zip_levels_ge hm))
      · exact Nat.ne_of_lt (Nat.lt_of_lt_of_le (hlt p hm) hle)
    rcases List.mem_cons.mp h1 with e1 | m1 <;> rcases List.mem_cons.mp h2 with e2 | m2
    · cases e1; cases e2; rfl
    · cases e1; exact absurd rfl (hge _ m2)
    · cases e2; exact absurd rfl (hge _ m1)
    · exact ctx_uniq_zip hlt hu ts rvs (nv0 + 1) (Nat.le_succ_of_le hle) m1 m2

public abbrev VCtx : Type := Ctx Val VNat

public theorem scrOk_nil {R V C D : Type} (M : Machine R V C D) (scratch : List R) (s : M.MData) :
    ScrOk M scratch [] s := fun _ h => False.elim (List.not_mem_nil h)

public theorem scrOk_killScr {R V C D : Type} [DecidableEq R] {M : Machine R V C D}
    {scratch gClob : List R} {scr : List (R × BitVec 64)} {s s' : M.MData}
    (hk : M.KeepsGpr s s' gClob) (h : ScrOk M scratch scr s) :
    ScrOk M scratch (Rega.killScr gClob scr) s' := by
  intro p hp
  dsimp only [Rega.killScr] at hp
  simp only [List.mem_filter, Bool.not_eq_true'] at hp
  refine ⟨(h p hp.1).1, ?_⟩
  rw [hk p.1 (by simpa [List.contains_iff_mem] using hp.2), (h p hp.1).2]

public theorem scrOk_moveKeepsScr {T : Target} {d r : T.Reg} {scr : List (T.Reg × BitVec 64)}
    {s s' : T.mach.MData} (hk : T.mach.KeepsGpr s s' [d])
    (h : ScrOk T.mach T.frame.scratch scr s) :
    ScrOk T.mach T.frame.scratch (Rega.moveKeepsScr T.toIsa (.mov d r) scr) s' := by
  dsimp only [Rega.moveKeepsScr]
  by_cases hc : T.frame.scratch.contains d = true
  · rw [ite_eq_left hc]; exact scrOk_nil _ _ _
  · rw [ite_eq_right hc]; exact scrOk_killScr hk h

public theorem scrOk_frame {R V C D : Type} {M : Machine R V C D} {scratch gClob : List R}
    {scr : List (R × BitVec 64)} {s s' : M.MData}
    (hdisj : ∀ r ∈ scratch, r ∉ gClob) (hk : M.KeepsGpr s s' gClob)
    (h : ScrOk M scratch scr s) : ScrOk M scratch scr s' := fun p hp =>
  ⟨(h p hp).1, (hk p.1 (hdisj p.1 (h p hp).1)).trans (h p hp).2⟩

@[expose]
public def RmwOp.eval {w : Nat} : RmwOp → BitVec w → BitVec w → BitVec w
  | .add => (· + ·)
  | .sub => (· - ·)
  | .and => (· &&& ·)
  | .or  => (· ||| ·)
  | .xor => (· ^^^ ·)

public theorem RmwOp.eval_comm {w : Nat} {op : RmwOp} (h : op.isComm = true) (a b : BitVec w) :
    op.eval a b = op.eval b a := by
  cases op with
  | add => exact BitVec.add_comm a b
  | sub => cases h
  | and => exact BitVec.and_comm a b
  | or  => exact BitVec.or_comm a b
  | xor => exact BitVec.xor_comm a b

public theorem RmwOp.wp_eval {w : Nat} (op : RmwOp) (a b : BitVec w)
    (P : Tup Val [.bits w] → Prop) :
    (op.toOpCode w).wp (a, b, ()) P ↔ P (op.eval a b, ()) := by
  cases op <;>
    (dsimp only [RmwOp.toOpCode, RmwOp.eval, OpCode.wp, lift2]; exact Iff.rfl)

@[expose]
public def DefOk (G : VCtx) (x : Nat) : DefFact → Prop
  | .addImm64 b d => (∀ t v, ⟨t, v, x⟩ ∈ G → t = i64) ∧
      (∀ v, ⟨i64, v, x⟩ ∈ G → ∃ vb : BitVec 64, ⟨i64, vb, b⟩ ∈ G ∧ v = vb + d) ∧
      (∃ v : BitVec 64, ⟨i64, v, x⟩ ∈ G)
  | .scaleOff i sh d =>
    ∀ v, ⟨i64, v, x⟩ ∈ G → ∃ vi : BitVec 64, ⟨i64, vi, i⟩ ∈ G ∧ v = (vi <<< sh) + d
  | .addrSum b i sh d =>
    (∀ v, ⟨i64, v, x⟩ ∈ G → ∃ vb vi : BitVec 64, ⟨i64, vb, b⟩ ∈ G ∧ ⟨i64, vi, i⟩ ∈ G ∧
      v = vb + (vi <<< sh) + d) ∧
    (∃ v : BitVec 64, ⟨i64, v, x⟩ ∈ G)
  | .imm64 c => ∀ v, ⟨i64, v, x⟩ ∈ G → v = c
  | .andVarVar w a b => w ≤ 64 ∧ ∀ v : BitVec w, ⟨.bits w, v, x⟩ ∈ G →
    ∃ va vb : BitVec w, ⟨.bits w, va, a⟩ ∈ G ∧ ⟨.bits w, vb, b⟩ ∈ G ∧ v = va &&& vb
  | .andVarImm w a c => w ≤ 64 ∧ ∀ v : BitVec w, ⟨.bits w, v, x⟩ ∈ G →
    ∃ va : BitVec w, ⟨.bits w, va, a⟩ ∈ G ∧ v = va &&& c.setWidth w
  | .binVarVar w op a b => w ≤ 64 ∧ ∀ v : BitVec w, ⟨.bits w, v, x⟩ ∈ G →
    ∃ va vb : BitVec w, ⟨.bits w, va, a⟩ ∈ G ∧ ⟨.bits w, vb, b⟩ ∈ G ∧ v = op.eval va vb
  | .binVarImm w op a c => w ≤ 64 ∧ ∀ v : BitVec w, ⟨.bits w, v, x⟩ ∈ G →
    ∃ va : BitVec w, ⟨.bits w, va, a⟩ ∈ G ∧ v = op.eval va (c.setWidth w)
  | .shlVarImm w a sh => w ≤ 64 ∧ sh < w ∧ ∀ v : BitVec w, ⟨.bits w, v, x⟩ ∈ G →
    ∃ va : BitVec w, ⟨.bits w, va, a⟩ ∈ G ∧ v = va <<< sh
  | .shiftVarImm w sk a k => w ≤ 64 ∧ k < w ∧ ∀ v : BitVec w, ⟨.bits w, v, x⟩ ∈ G →
    ∃ va : BitVec w, ⟨.bits w, va, a⟩ ∈ G ∧ v = sk.eval va k
  | .sextVar m n a => 0 < m ∧ m < n ∧ n ≤ 64 ∧ ∀ v : BitVec n, ⟨.bits n, v, x⟩ ∈ G →
    ∃ va : BitVec m, ⟨.bits m, va, a⟩ ∈ G ∧ v = va.signExtend n
  | .zextVar m n a => 0 < m ∧ m < n ∧ n ≤ 64 ∧ ∀ v : BitVec n, ⟨.bits n, v, x⟩ ∈ G →
    ∃ va : BitVec m, ⟨.bits m, va, a⟩ ∈ G ∧ v = va.zeroExtend n
  | .truncVar m n a => 0 < n ∧ n < m ∧ m ≤ 64 ∧ ∀ v : BitVec n, ⟨.bits n, v, x⟩ ∈ G →
    ∃ va : BitVec m, ⟨.bits m, va, a⟩ ∈ G ∧ v = va.truncate n
  | .cmpZeroVar co w a => w ≤ 64 ∧ ∀ cv : Bool, ⟨.bool, cv, x⟩ ∈ G →
    ∃ va : BitVec w, ⟨.bits w, va, a⟩ ∈ G ∧ cv = co.evalBits va 0#w
  | .testBitVar neg w a c => w ≤ 64 ∧ ∀ cv : Bool, ⟨.bool, cv, x⟩ ∈ G →
    ∃ va : BitVec w, ⟨.bits w, va, a⟩ ∈ G ∧
      cv = (if neg then CmpOp.ne else CmpOp.eq).evalBits (va &&& c.setWidth w) 0#w
  | .negVar w a => w ≤ 64 ∧ ∀ v : BitVec w, ⟨.bits w, v, x⟩ ∈ G →
    ∃ va : BitVec w, ⟨.bits w, va, a⟩ ∈ G ∧ v = -va
  | .mulVarVar w a b => w ≤ 64 ∧ ∀ v : BitVec w, ⟨.bits w, v, x⟩ ∈ G →
    ∃ va vb : BitVec w, ⟨.bits w, va, a⟩ ∈ G ∧ ⟨.bits w, vb, b⟩ ∈ G ∧ v = va * vb
  | .mulVarImm w a c => w ≤ 64 ∧ ∀ v : BitVec w, ⟨.bits w, v, x⟩ ∈ G →
    ∃ va : BitVec w, ⟨.bits w, va, a⟩ ∈ G ∧ v = va * c.setWidth w
  | .ofBoolVar w b => 0 < w ∧ w ≤ 64 ∧ ∀ v : BitVec w, ⟨.bits w, v, x⟩ ∈ G →
    ∃ vb : Bool, ⟨.bool, vb, b⟩ ∈ G ∧ v = BitVec.ofNat w vb.toNat
  | .vecConst w c => ∀ t (v : Val t), ⟨t, v, x⟩ ∈ G →
    t.size ≤ w.bits ∧ (toBits t v).setWidth 512 = c
  | .fcmpF64 o av? ai bv? bi => ∀ cv : Bool, ⟨.bool, cv, x⟩ ∈ G →
    ∃ a₁ b₁ : Arg Val f64, ArgRel G f64 a₁ (defToF64Arg av? ai) ∧
      ArgRel G f64 b₁ (defToF64Arg bv? bi) ∧ cv = fcmpLeaf o .d a₁.val b₁.val

private theorem scope_lt {nv x : Nat} (h : symArgScopeOk nv (.var x) = true) : x < nv := by
  dsimp only [symArgScopeOk] at h; rw [Nat.ble_eq] at h; exact h

public theorem mem_grow {G G' : VCtx} {nv : Nat} (hG : ∀ p ∈ G', p ∈ G ∨ nv ≤ p.2.2) {sa : SymArg}
    (hs : symArgScopeOk nv sa = true) :
    ∀ x, sa = .var x → ∀ t (v : Val t), ⟨t, v, x⟩ ∈ G' → ⟨t, v, x⟩ ∈ G := by
  rintro x rfl t v hm; exact (hG _ hm).resolve_right (Nat.not_le.mpr (scope_lt hs))

public theorem DefOk.grow {G G' : VCtx} {nv x : Nat} {d : DefFact}
    (hG : ∀ p ∈ G', p ∈ G ∨ nv ≤ p.2.2)
    (hsub : ∀ p ∈ G, p ∈ G') (hx : x < nv) (h : DefOk G x d) : DefOk G' x d := by
  have hm := mem_grow hG (sa := .var x) (by dsimp only [symArgScopeOk]; exact Nat.ble_eq.mpr hx)
    x rfl
  cases d with
  | addImm64 b c =>
    refine ⟨fun t v hv => h.1 t v (hm _ _ hv), fun v hv => ?_,
      let ⟨v, hv⟩ := h.2.2; ⟨v, hsub _ hv⟩⟩
    obtain ⟨vb, h1, h2⟩ := h.2.1 v (hm _ _ hv); exact ⟨vb, hsub _ h1, h2⟩
  | scaleOff i sh d =>
    intro v hv; obtain ⟨vi, h1, h2⟩ := h v (hm _ _ hv); exact ⟨vi, hsub _ h1, h2⟩
  | addrSum b i sh d =>
    refine ⟨fun v hv => ?_, let ⟨v, hv⟩ := h.2; ⟨v, hsub _ hv⟩⟩
    obtain ⟨vb, vi, h1, h2, h3⟩ := h.1 v (hm _ _ hv)
    exact ⟨vb, vi, hsub _ h1, hsub _ h2, h3⟩
  | imm64 c => intro v hv; exact h v (hm _ _ hv)
  | andVarVar w a b =>
    refine ⟨h.1, fun v hv => ?_⟩
    obtain ⟨va, vb, h1, h2, h3⟩ := h.2 v (hm _ _ hv); exact ⟨va, vb, hsub _ h1, hsub _ h2, h3⟩
  | andVarImm w a c =>
    refine ⟨h.1, fun v hv => ?_⟩
    obtain ⟨va, h1, h2⟩ := h.2 v (hm _ _ hv); exact ⟨va, hsub _ h1, h2⟩
  | binVarVar w op a b =>
    refine ⟨h.1, fun v hv => ?_⟩
    obtain ⟨va, vb, h1, h2, h3⟩ := h.2 v (hm _ _ hv); exact ⟨va, vb, hsub _ h1, hsub _ h2, h3⟩
  | binVarImm w op a c =>
    refine ⟨h.1, fun v hv => ?_⟩
    obtain ⟨va, h1, h2⟩ := h.2 v (hm _ _ hv); exact ⟨va, hsub _ h1, h2⟩
  | shlVarImm _ _ _ | shiftVarImm _ _ _ _ =>
    refine ⟨h.1, h.2.1, fun v hv => ?_⟩
    obtain ⟨va, h1, h2⟩ := h.2.2 v (hm _ _ hv); exact ⟨va, hsub _ h1, h2⟩
  | sextVar m n a =>
    refine ⟨h.1, h.2.1, h.2.2.1, fun v hv => ?_⟩
    obtain ⟨va, h1, h2⟩ := h.2.2.2 v (hm _ _ hv); exact ⟨va, hsub _ h1, h2⟩
  | zextVar m n a =>
    refine ⟨h.1, h.2.1, h.2.2.1, fun v hv => ?_⟩
    obtain ⟨va, h1, h2⟩ := h.2.2.2 v (hm _ _ hv); exact ⟨va, hsub _ h1, h2⟩
  | truncVar m n a =>
    refine ⟨h.1, h.2.1, h.2.2.1, fun v hv => ?_⟩
    obtain ⟨va, h1, h2⟩ := h.2.2.2 v (hm _ _ hv); exact ⟨va, hsub _ h1, h2⟩
  | cmpZeroVar co w a =>
    refine ⟨h.1, fun cv hcv => ?_⟩
    obtain ⟨va, h1, h2⟩ := h.2 cv (hm _ _ hcv); exact ⟨va, hsub _ h1, h2⟩
  | testBitVar neg w a c =>
    refine ⟨h.1, fun cv hcv => ?_⟩
    obtain ⟨va, h1, h2⟩ := h.2 cv (hm _ _ hcv); exact ⟨va, hsub _ h1, h2⟩
  | negVar w a =>
    refine ⟨h.1, fun v hv => ?_⟩
    obtain ⟨va, h1, h2⟩ := h.2 v (hm _ _ hv); exact ⟨va, hsub _ h1, h2⟩
  | mulVarVar w a b =>
    refine ⟨h.1, fun v hv => ?_⟩
    obtain ⟨va, vb, h1, h2, h3⟩ := h.2 v (hm _ _ hv); exact ⟨va, vb, hsub _ h1, hsub _ h2, h3⟩
  | mulVarImm w a c =>
    refine ⟨h.1, fun v hv => ?_⟩
    obtain ⟨va, h1, h2⟩ := h.2 v (hm _ _ hv); exact ⟨va, hsub _ h1, h2⟩
  | ofBoolVar w b =>
    refine ⟨h.1, h.2.1, fun v hv => ?_⟩
    obtain ⟨vb, h1, h2⟩ := h.2.2 v (hm _ _ hv); exact ⟨vb, hsub _ h1, h2⟩
  | vecConst _ _ =>
    intro t v hv; exact h t v (hm _ _ hv)
  | fcmpF64 o av? ai bv? bi =>
    intro cv hcv
    obtain ⟨a₁, b₁, ha, hb, hres⟩ := h cv (hm _ _ hcv)
    refine ⟨a₁, b₁, ?_, ?_, hres⟩
    · cases av? with
      | some _ => cases ha with | var hm' => exact .var (hsub _ hm')
      | none => cases ha with | imm => exact .imm _
    · cases bv? with
      | some _ => cases hb with | var hm' => exact .var (hsub _ hm')
      | none => cases hb with | imm => exact .imm _

public theorem orElse_eq_some {α : Type} {a b : Option α} {r : α} (h : (a <|> b) = some r) :
    a = some r ∨ b = some r := by
  cases a with
  | none => exact Or.inr h
  | some _ => exact Or.inl h
public theorem slotWidthEq_eq {a b : SlotWidth} (h : slotWidthEq a b = true) : a = b := by
  cases a <;> cases b <;> first | rfl | cases h
public theorem symArgEq_eq {a b : SymArg} (h : symArgEq a b = true) : a = b := by
  cases a <;> cases b <;> try cases h
  · dsimp only [symArgEq] at h; exact congrArg SymArg.var (Nat.beq_eq.mp h)
  · rename_i x y; revert h; cases x <;> cases y <;> decide
  · dsimp only [symArgEq] at h; rw [Bool.and_eq_true, Nat.beq_eq, beq_iff_eq] at h
    cases h.1; exact congrArg (SymArg.immBits _) h.2
  · dsimp only [symArgEq] at h; rw [Bool.and_eq_true, beq_iff_eq] at h
    rw [slotWidthEq_eq h.1, h.2]
public theorem regLocEq_eq {I : Isa} {a b : RegLoc I.Reg I.VReg I.Cond}
    (h : regLocEq a b = true) : a = b := by
  cases a <;> cases b <;>
    first | cases h | (dsimp only [regLocEq] at h; rw [beq_iff_eq] at h; exact congrArg _ h)

public theorem mem_cons_top {G : VCtx} {nv : Nat} (hlt : ∀ p ∈ G, p.2.2 < nv) {t t' : Ty}
    {v : Val t} {v' : Val t'}
    (h : (⟨t', v', nv⟩ : (a : Ty) × Val a × VNat a) ∈ ⟨t, v, nv⟩ :: G) :
    (⟨t', v'⟩ : Sigma Val) = ⟨t, v⟩ := by
  rcases List.mem_cons.mp h with h | h
  · cases h; rfl
  · exact absurd (hlt _ h) (Nat.lt_irrefl _)

private theorem bv_shiftLeft_shiftLeft {w : Nat} (a : BitVec w) (k1 k2 : Nat) :
    (a <<< k1) <<< k2 = a <<< (k1 + k2) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]
  rw [Nat.mod_mul_mod, Nat.pow_add, Nat.mul_assoc]

private theorem bv64_mul_one_add_pow2 (vx : BitVec 64) (k : Nat) :
    vx * BitVec.ofNat 64 (1 + 2 ^ k) = vx + (vx <<< k) + 0#64 := by
  rw [BitVec.add_zero]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_mul, BitVec.toNat_add, BitVec.toNat_shiftLeft,
    BitVec.toNat_ofNat, Nat.shiftLeft_eq]
  rw [Nat.mul_mod_mod, Nat.add_mod_mod, Nat.mul_add, Nat.mul_one]

private theorem defFact_casesOn_addr4 {α : Type} (df : DefFact)
    (fAI : Nat → BitVec 64 → α) (fSc : Nat → Nat → BitVec 64 → α)
    (fAS : Nat → Nat → Nat → BitVec 64 → α) (fIm : BitVec 64 → α) (d0 : α)
    {P : α → Prop}
    (hAI : ∀ b d, df = .addImm64 b d → P (fAI b d))
    (hSc : ∀ i s d, df = .scaleOff i s d → P (fSc i s d))
    (hAS : ∀ b i s d, df = .addrSum b i s d → P (fAS b i s d))
    (hIm : ∀ c, df = .imm64 c → P (fIm c))
    (hDef : P d0) :
    P (DefFact.casesOn (motive := fun _ => α) df fAI fSc fAS fIm
      (fun _ _ _ => d0) (fun _ _ _ => d0) (fun _ _ _ _ => d0) (fun _ _ _ _ => d0)
      (fun _ _ _ => d0) (fun _ _ _ => d0) (fun _ _ _ => d0) (fun _ _ _ => d0)
      (fun _ _ _ _ => d0) (fun _ _ _ => d0) (fun _ _ _ _ => d0) (fun _ _ => d0)
      (fun _ _ _ => d0) (fun _ _ _ => d0) (fun _ _ => d0) (fun _ _ => d0)
      (fun _ _ _ _ _ => d0)) := by
  exact DefFact.casesOn
    (motive := fun x =>
      (∀ b d, x = .addImm64 b d → P (fAI b d)) →
      (∀ i s d, x = .scaleOff i s d → P (fSc i s d)) →
      (∀ b i s d, x = .addrSum b i s d → P (fAS b i s d)) →
      (∀ c, x = .imm64 c → P (fIm c)) →
      P (DefFact.casesOn (motive := fun _ => α) x fAI fSc fAS fIm
        (fun _ _ _ => d0) (fun _ _ _ => d0) (fun _ _ _ _ => d0) (fun _ _ _ _ => d0)
        (fun _ _ _ => d0) (fun _ _ _ => d0) (fun _ _ _ => d0) (fun _ _ _ => d0)
        (fun _ _ _ _ => d0) (fun _ _ _ => d0) (fun _ _ _ _ => d0) (fun _ _ => d0)
        (fun _ _ _ => d0) (fun _ _ _ => d0) (fun _ _ => d0) (fun _ _ => d0)
        (fun _ _ _ _ _ => d0)))
    df
    (fun b d h1 _ _ _ => h1 b d rfl)
    (fun i s d _ h2 _ _ => h2 i s d rfl)
    (fun b i s d _ _ h3 _ => h3 b i s d rfl)
    (fun c _ _ _ h4 => h4 c rfl)
    (fun _ _ _ _ _ _ _ => hDef) (fun _ _ _ _ _ _ _ => hDef)
    (fun _ _ _ _ _ _ _ _ => hDef) (fun _ _ _ _ _ _ _ _ => hDef)
    (fun _ _ _ _ _ _ _ => hDef) (fun _ _ _ _ _ _ _ => hDef)
    (fun _ _ _ _ _ _ _ => hDef) (fun _ _ _ _ _ _ _ => hDef)
    (fun _ _ _ _ _ _ _ _ => hDef) (fun _ _ _ _ _ _ _ => hDef)
    (fun _ _ _ _ _ _ _ _ => hDef) (fun _ _ _ _ _ _ => hDef)
    (fun _ _ _ _ _ _ _ => hDef) (fun _ _ _ _ _ _ _ => hDef)
    (fun _ _ _ _ _ _ => hDef) (fun _ _ _ _ _ _ => hDef)
    (fun _ _ _ _ _ _ _ _ _ => hDef)
    hAI hSc hAS hIm

private theorem defOk_addImm64_self {G : VCtx} {nv x : Nat} {vx c : BitVec 64}
    (hlt : ∀ p ∈ G, p.2.2 < nv) (hm : ⟨i64, vx, x⟩ ∈ G) :
    DefOk (⟨i64, vx + c, nv⟩ :: G) nv (.addImm64 x c) := by
  refine ⟨fun t v hv => by cases mem_cons_top hlt hv; rfl, fun v hv => ?_,
    ⟨vx + c, List.mem_cons_self⟩⟩
  cases mem_cons_top hlt hv
  exact ⟨vx, List.mem_cons_of_mem _ hm, rfl⟩

private theorem defOk_addVarImm {G : VCtx} {nv x : Nat} {vx c : BitVec 64}
    {defs : Trie DefFact} (hdefs : ∀ y d, defs.find? y = some d → DefOk G y d)
    (hlt : ∀ p ∈ G, p.2.2 < nv) (hm : ⟨i64, vx, x⟩ ∈ G) :
    DefOk (⟨i64, vx + c, nv⟩ :: G) nv (recordAddVarImm defs x c) := by
  have hdef := defOk_addImm64_self hlt hm (c := c)
  dsimp only [recordAddVarImm]
  cases hd : defs.find? x with
  | none => exact hdef
  | some d =>
    refine defFact_casesOn_addr4 d _ _ _ _ _
      (P := DefOk (⟨i64, vx + c, nv⟩ :: G) nv) ?_ ?_ ?_ ?_ hdef
    · intro b disp heq
      have hdx := hdefs x _ (heq ▸ hd)
      refine ⟨fun t v hv => by cases mem_cons_top hlt hv; rfl, fun v hv => ?_,
        ⟨vx + c, List.mem_cons_self⟩⟩
      cases mem_cons_top hlt hv
      obtain ⟨vb, hb, hvx⟩ := hdx.2.1 vx hm
      exact ⟨vb, List.mem_cons_of_mem _ hb, by rw [hvx, BitVec.add_assoc]⟩
    · intro idx sh disp heq
      have hdx := hdefs x _ (heq ▸ hd)
      intro v hv; cases mem_cons_top hlt hv
      obtain ⟨vi, hi, hvx⟩ := hdx vx hm
      exact ⟨vi, List.mem_cons_of_mem _ hi, by rw [hvx, BitVec.add_assoc]⟩
    · intro b idx sh disp heq
      have hdx := hdefs x _ (heq ▸ hd)
      by_cases hsh : Nat.beq sh 0 = true
      · rw [ite_eq_left hsh]; exact hdef
      · rw [ite_eq_right hsh]
        refine ⟨fun v hv => ?_, ⟨vx + c, List.mem_cons_self⟩⟩
        cases mem_cons_top hlt hv
        obtain ⟨vb, vi, hb, hi, hvx⟩ := hdx.1 vx hm
        exact ⟨vb, vi, List.mem_cons_of_mem _ hb, List.mem_cons_of_mem _ hi,
          by rw [hvx, BitVec.add_assoc]⟩
    · intro c0 heq
      have hdx := hdefs x _ (heq ▸ hd)
      intro v hv; cases mem_cons_top hlt hv
      rw [hdx vx hm]

private theorem defOk_addScale {G : VCtx} {nv x y : Nat} {vx vy : BitVec 64}
    {defs : Trie DefFact} {dfx : DefFact} {dfy? : Option DefFact} {df : DefFact}
    (hx : DefOk G x dfx) (hy : ∀ d, dfy? = some d → DefOk G y d)
    (hlt : ∀ p ∈ G, p.2.2 < nv) (hmx : ⟨i64, vx, x⟩ ∈ G) (hmy : ⟨i64, vy, y⟩ ∈ G)
    (h : recordAddScale defs dfx dfy? y = some df) :
    DefOk (⟨i64, vx + vy, nv⟩ :: G) nv df := by
  dsimp only [recordAddScale] at h
  have hno : ∀ h : (none : Option DefFact) = some df, DefOk (⟨i64, vx + vy, nv⟩ :: G) nv df :=
    fun h => nomatch h
  refine defFact_casesOn_addr4 dfx _ _ _ _ _
    (P := fun o => o = some df → DefOk (⟨i64, vx + vy, nv⟩ :: G) nv df)
    (fun _ _ _ => hno) ?_ (fun _ _ _ _ _ => hno) (fun _ _ => hno) hno h
  intro idx sh d1 heq h
  subst heq; dsimp only at h
  by_cases hsh : Nat.ble sh 3 = true
  · rw [ite_eq_left hsh] at h
    have hfall : ∀ h : some (.addrSum y idx sh d1) = some df,
        DefOk (⟨i64, vx + vy, nv⟩ :: G) nv df := by
      intro h; cases h
      refine ⟨fun v hv => ?_, ⟨vx + vy, List.mem_cons_self⟩⟩
      cases mem_cons_top hlt hv
      obtain ⟨vi, hi, hvx⟩ := hx vx hmx
      refine ⟨vy, vi, List.mem_cons_of_mem _ hmy, List.mem_cons_of_mem _ hi, ?_⟩
      rw [hvx]; ac_rfl
    cases dfy? with
    | none => exact hfall h
    | some dy =>
      refine defFact_casesOn_addr4 dy _ _ _ _ _
        (P := fun o => o = some df → DefOk (⟨i64, vx + vy, nv⟩ :: G) nv df)
        ?_ (fun _ _ _ _ => hfall) (fun _ _ _ _ _ => hfall) (fun _ _ => hfall) hfall h
      intro b d2 hdy h
      by_cases hc : isScaledAddrSum defs b = true
      · rw [ite_eq_left hc] at h; exact hfall h
      · rw [ite_eq_right hc] at h; cases h
        refine ⟨fun v hv => ?_, ⟨vx + vy, List.mem_cons_self⟩⟩
        cases mem_cons_top hlt hv
        obtain ⟨vi, hi, hvx⟩ := hx vx hmx
        obtain ⟨vb, hb, hvy⟩ := (hy (.addImm64 b d2) (congrArg some hdy)).2.1 vy hmy
        refine ⟨vb, vi, List.mem_cons_of_mem _ hb, List.mem_cons_of_mem _ hi, ?_⟩
        rw [hvx, hvy]; ac_rfl
  · rw [ite_eq_right hsh] at h; exact nomatch h

private theorem defOk_addBase {G : VCtx} {nv x y : Nat} {vx vy : BitVec 64}
    {dfx : DefFact} {dfy? : Option DefFact} {df : DefFact}
    (hx : DefOk G x dfx) (hy : ∀ d, dfy? = some d → DefOk G y d)
    (hlt : ∀ p ∈ G, p.2.2 < nv) (hmx : ⟨i64, vx, x⟩ ∈ G) (hmy : ⟨i64, vy, y⟩ ∈ G)
    (h : recordAddBase dfx y dfy? = some df) :
    DefOk (⟨i64, vx + vy, nv⟩ :: G) nv df := by
  dsimp only [recordAddBase] at h
  have hno : ∀ h : (none : Option DefFact) = some df, DefOk (⟨i64, vx + vy, nv⟩ :: G) nv df :=
    fun h => nomatch h
  refine defFact_casesOn_addr4 dfx _ _ _ _ _
    (P := fun o => o = some df → DefOk (⟨i64, vx + vy, nv⟩ :: G) nv df)
    ?_ (fun _ _ _ _ => hno) (fun _ _ _ _ _ => hno) (fun _ _ => hno) hno h
  intro b d1 heq h
  subst heq; dsimp only at h
  have hfall : ∀ h : some (.addrSum b y 0 d1) = some df,
      DefOk (⟨i64, vx + vy, nv⟩ :: G) nv df := by
    intro h; cases h
    refine ⟨fun v hv => ?_, ⟨vx + vy, List.mem_cons_self⟩⟩
    cases mem_cons_top hlt hv
    obtain ⟨vb, hb, hvx⟩ := hx.2.1 vx hmx
    refine ⟨vb, vy, List.mem_cons_of_mem _ hb, List.mem_cons_of_mem _ hmy, ?_⟩
    rw [hvx, BitVec.shiftLeft_zero]; ac_rfl
  cases dfy? with
  | none => exact hfall h
  | some dy =>
    refine defFact_casesOn_addr4 dy _ _ _ _ _
      (P := fun o => o = some df → DefOk (⟨i64, vx + vy, nv⟩ :: G) nv df)
      ?_ (fun _ _ _ _ => hfall) (fun _ _ _ _ _ => hfall) (fun _ _ => hfall) hfall h
    intro b2 d2 hdy h; cases h
    refine ⟨fun v hv => ?_, ⟨vx + vy, List.mem_cons_self⟩⟩
    cases mem_cons_top hlt hv
    obtain ⟨vb, hb, hvx⟩ := hx.2.1 vx hmx
    obtain ⟨vb2, hb2, hvy⟩ := (hy (.addImm64 b2 d2) (congrArg some hdy)).2.1 vy hmy
    refine ⟨vb, vb2, List.mem_cons_of_mem _ hb, List.mem_cons_of_mem _ hb2, ?_⟩
    rw [hvx, hvy, BitVec.shiftLeft_zero]; ac_rfl

private theorem defOk_addVarVar {G : VCtx} {nv x y : Nat} {vx vy : BitVec 64}
    {defs : Trie DefFact} (hdefs : ∀ z d, defs.find? z = some d → DefOk G z d)
    (hlt : ∀ p ∈ G, p.2.2 < nv) (hmx : ⟨i64, vx, x⟩ ∈ G) (hmy : ⟨i64, vy, y⟩ ∈ G) :
    DefOk (⟨i64, vx + vy, nv⟩ :: G) nv (recordAddVarVar defs x y) := by
  let s1 := (defs.find? x).bind (recordAddScale defs · (defs.find? y) y)
  let s2 := (defs.find? y).bind (recordAddScale defs · (defs.find? x) x)
  let b1 := (defs.find? x).bind (recordAddBase · y (defs.find? y))
  let b2 := (defs.find? y).bind (recordAddBase · x (defs.find? x))
  have fall : DefOk (⟨i64, vx + vy, nv⟩ :: G) nv (.addrSum x y 0 0) := by
    refine ⟨fun v hv => ?_, ⟨vx + vy, List.mem_cons_self⟩⟩
    cases mem_cons_top hlt hv
    exact ⟨vx, vy, List.mem_cons_of_mem _ hmx, List.mem_cons_of_mem _ hmy, by simp⟩
  have hmid : DefOk (⟨i64, vx + vy, nv⟩ :: G) nv
      ((s1 <|> s2 <|> b1 <|> b2).getD (.addrSum x y 0 0)) := by
    cases ho : (s1 <|> s2 <|> b1 <|> b2) with
    | none => exact fall
    | some df =>
      rcases orElse_eq_some ho with h | h
      · obtain ⟨dx, hdx, hk⟩ := Option.bind_eq_some_iff.mp h
        exact defOk_addScale (hdefs x dx hdx) (fun d hd => hdefs y d hd) hlt hmx hmy hk
      rcases orElse_eq_some h with h | h
      · obtain ⟨dy, hdy, hk⟩ := Option.bind_eq_some_iff.mp h
        rw [BitVec.add_comm]
        exact defOk_addScale (hdefs y dy hdy) (fun d hd => hdefs x d hd) hlt hmy hmx hk
      rcases orElse_eq_some h with h | h
      · obtain ⟨dx, hdx, hk⟩ := Option.bind_eq_some_iff.mp h
        exact defOk_addBase (hdefs x dx hdx) (fun d hd => hdefs y d hd) hlt hmx hmy hk
      · obtain ⟨dy, hdy, hk⟩ := Option.bind_eq_some_iff.mp h
        rw [BitVec.add_comm]
        exact defOk_addBase (hdefs y dy hdy) (fun d hd => hdefs x d hd) hlt hmy hmx hk
  dsimp only [recordAddVarVar]
  have hchkY : DefOk (⟨i64, vx + vy, nv⟩ :: G) nv
      (Option.casesOn (defs.find? y) ((s1 <|> s2 <|> b1 <|> b2).getD (.addrSum x y 0 0))
        fun dfy =>
          let fb := (s1 <|> s2 <|> b1 <|> b2).getD (.addrSum x y 0 0)
          DefFact.casesOn (motive := fun _ => DefFact) dfy (fun _ _ => fb) (fun _ _ _ => fb)
            (fun _ _ _ _ => fb) (fun c => recordAddVarImm defs x c)
            (fun _ _ _ => fb) (fun _ _ _ => fb) (fun _ _ _ _ => fb) (fun _ _ _ _ => fb)
            (fun _ _ _ => fb) (fun _ _ _ => fb) (fun _ _ _ => fb) (fun _ _ _ => fb)
            (fun _ _ _ _ => fb) (fun _ _ _ => fb) (fun _ _ _ _ => fb) (fun _ _ => fb)
            (fun _ _ _ => fb) (fun _ _ _ => fb) (fun _ _ => fb) (fun _ _ => fb)
            (fun _ _ _ _ _ => fb)) := by
    cases hy : defs.find? y with
    | none => exact hmid
    | some dy =>
      refine defFact_casesOn_addr4 dy _ _ _ _ _
        (P := DefOk (⟨i64, vx + vy, nv⟩ :: G) nv)
        (fun _ _ _ => hmid) (fun _ _ _ _ => hmid) (fun _ _ _ _ _ => hmid) ?_ hmid
      intro c heq
      have hc := hdefs y (.imm64 c) (heq ▸ hy) vy hmy; subst hc
      exact defOk_addVarImm hdefs hlt hmx (c := vy)
  dsimp only [s1, s2, b1, b2] at hchkY
  cases hx : defs.find? x with
  | none => rw [hx] at hchkY; exact hchkY
  | some dx =>
    rw [hx] at hchkY
    refine defFact_casesOn_addr4 dx _ _ _ _ _
      (P := DefOk (⟨i64, vx + vy, nv⟩ :: G) nv)
      (fun _ _ _ => hchkY) (fun _ _ _ _ => hchkY) (fun _ _ _ _ _ => hchkY) ?_ hchkY
    intro c heq
    have hc := hdefs x (.imm64 c) (heq ▸ hx) vx hmx; subst hc
    rw [BitVec.add_comm]
    exact defOk_addVarImm hdefs hlt hmy (c := vx)

private theorem defOk_rmwBin {G : VCtx} {nv w : Nat} {op : RmwOp}
    {a₁ b₁ : Arg Val (.bits w)} {a b : Arg VNat (.bits w)} {df : DefFact}
    (ha : ArgRel G (.bits w) a₁ a) (hb : ArgRel G (.bits w) b₁ b)
    (hlt : ∀ p ∈ G, p.2.2 < nv) (h : recordRmwBin w op a b = some df) :
    DefOk (Tup.zip (op.eval a₁.val b₁.val, ()) (Tup.levels [.bits w] nv) ++ G) nv df := by
  dsimp only [recordRmwBin] at h
  cases hwb : Nat.ble w 64 with
  | false => rw [hwb] at h; cases h
  | true =>
    rw [hwb, Bool.not_true, ite_eq_right Bool.false_ne_true] at h
    have hw : w ≤ 64 := Nat.ble_eq.mp hwb
    cases a with
    | var x =>
      cases b with
      | var y =>
        cases h; cases ha with | var hmx => cases hb with | var hmy =>
        refine ⟨hw, fun v hv => ?_⟩
        dsimp only [Tup.zip, Tup.levels] at hv; cases mem_cons_top hlt hv
        exact ⟨_, _, List.mem_cons_of_mem _ hmx, List.mem_cons_of_mem _ hmy, rfl⟩
      | imm c =>
        cases h; cases ha with | var hmx => cases hb with | imm =>
        refine ⟨hw, fun v hv => ?_⟩
        dsimp only [Tup.zip, Tup.levels] at hv; cases mem_cons_top hlt hv
        exact ⟨_, List.mem_cons_of_mem _ hmx, by
          rw [BitVec.setWidth_setWidth_of_le c hw, BitVec.setWidth_eq]; rfl⟩
    | imm c =>
      cases b with
      | var y =>
        obtain ⟨hcomm, rfl⟩ := ite_some_none_eq_some h
        cases ha with | imm => cases hb with | var hmy =>
        refine ⟨hw, fun v hv => ?_⟩
        dsimp only [Tup.zip, Tup.levels] at hv; cases mem_cons_top hlt hv
        exact ⟨_, List.mem_cons_of_mem _ hmy, by
          dsimp only [Arg.val]
          rw [BitVec.setWidth_setWidth_of_le c hw, BitVec.setWidth_eq, RmwOp.eval_comm hcomm]⟩
      | imm _ => cases h

private theorem recordMulVarImm_ok {G : VCtx} {nv n x : Nat} {vx c : BitVec n} {df : DefFact}
    (hlt : ∀ p ∈ G, p.2.2 < nv) (hmx : ⟨.bits n, vx, x⟩ ∈ G)
    (hd : recordMulVarImm n x (c.setWidth 64) = some df) :
    DefOk (⟨.bits n, vx * c, nv⟩ :: G) nv df := by
  dsimp only [recordMulVarImm] at hd
  by_cases hn64 : n = 64
  · subst hn64
    rw [ite_eq_left (Nat.beq_eq.mpr rfl), BitVec.setWidth_eq] at hd
    have hsum {sh : Nat} (hm : vx * c = vx + (vx <<< sh) + 0#64) :
        DefOk (⟨i64, vx * c, nv⟩ :: G) nv (.addrSum x x sh 0) :=
      ⟨fun v hv => by
        cases mem_cons_top hlt hv
        exact ⟨vx, vx, List.mem_cons_of_mem _ hmx, List.mem_cons_of_mem _ hmx, hm⟩,
       ⟨vx * c, List.mem_cons_self⟩⟩
    by_cases hc3 : c = 3#64
    · subst hc3; cases hd; exact hsum (bv64_mul_one_add_pow2 vx 1)
    · rw [ite_eq_right (fun h => hc3 (beq_iff_eq.mp h))] at hd
      by_cases hc5 : c = 5#64
      · subst hc5; cases hd; exact hsum (bv64_mul_one_add_pow2 vx 2)
      · rw [ite_eq_right (fun h => hc5 (beq_iff_eq.mp h))] at hd
        by_cases hc9 : c = 9#64
        · subst hc9; cases hd; exact hsum (bv64_mul_one_add_pow2 vx 3)
        · rw [ite_eq_right (fun h => hc9 (beq_iff_eq.mp h))] at hd
          obtain ⟨_, rfl⟩ := ite_some_none_eq_some hd
          refine ⟨Nat.le_refl 64, fun v hv => ?_⟩
          cases mem_cons_top hlt hv
          exact ⟨vx, List.mem_cons_of_mem _ hmx, by simp⟩
  · rw [ite_eq_right (fun h => hn64 (Nat.beq_eq.mp h))] at hd
    by_cases hn32 : n = 32
    · subst hn32
      rw [ite_eq_left (Nat.beq_eq.mpr rfl)] at hd
      obtain ⟨_, rfl⟩ := ite_some_none_eq_some hd
      refine ⟨by decide, fun v hv => ?_⟩
      cases mem_cons_top hlt hv
      exact ⟨vx, List.mem_cons_of_mem _ hmx, by
        rw [BitVec.setWidth_setWidth_of_le c (by decide), BitVec.setWidth_eq]⟩
    · rw [ite_eq_right (fun h => hn32 (Nat.beq_eq.mp h))] at hd; cases hd

private theorem recordDef_elim {defs : Trie DefFact} {sig rs : List Ty}
    {code : OpCode sig rs} {args : Tup (Arg VNat) sig} {df : DefFact}
    {M : (sig rs : List Ty) → OpCode sig rs → Tup (Arg VNat) sig → Prop}
    (hCopy : ∀ n a, recordDef defs (.copy (.bits n)) a = some df → M _ _ (.copy (.bits n)) a)
    (hAdd  : ∀ n a, recordDef defs (.add (.bits n)) a = some df → M _ _ (.add (.bits n)) a)
    (hSub  : ∀ n a, recordDef defs (.sub (.bits n)) a = some df → M _ _ (.sub (.bits n)) a)
    (hMul  : ∀ n a, recordDef defs (.mul (.bits n)) a = some df → M _ _ (.mul (.bits n)) a)
    (hNeg  : ∀ n a, recordDef defs (.neg (.bits n)) a = some df → M _ _ (.neg (.bits n)) a)
    (hAnd  : ∀ n a, recordDef defs (.and (.bits n)) a = some df → M _ _ (.and (.bits n)) a)
    (hOr   : ∀ n a, recordDef defs (.or (.bits n)) a = some df → M _ _ (.or (.bits n)) a)
    (hXor  : ∀ n a, recordDef defs (.xor (.bits n)) a = some df → M _ _ (.xor (.bits n)) a)
    (hNot  : ∀ n a, recordDef defs (.not (.bits n)) a = some df → M _ _ (.not (.bits n)) a)
    (hShl  : ∀ n a, recordDef defs (.shl (.bits n)) a = some df → M _ _ (.shl (.bits n)) a)
    (hLshr : ∀ n a, recordDef defs (.lshr (.bits n)) a = some df → M _ _ (.lshr (.bits n)) a)
    (hAshr : ∀ n a, recordDef defs (.ashr (.bits n)) a = some df → M _ _ (.ashr (.bits n)) a)
    (hZext : ∀ m n a, recordDef defs (.zext m n) a = some df → M _ _ (.zext m n) a)
    (hSext : ∀ m n a, recordDef defs (.sext m n) a = some df → M _ _ (.sext m n) a)
    (hTrunc : ∀ m n a, recordDef defs (.trunc m n) a = some df → M _ _ (.trunc m n) a)
    (hOfBool : ∀ n a, recordDef defs (.ofBool n) a = some df → M _ _ (.ofBool n) a)
    (hd : recordDef defs code args = some df) : M sig rs code args := by
  let no {P : Prop} (h : (none : Option DefFact) = some df) : P := nomatch h
  let ty1 (mk : (t : Ty) → OpCode [t] [t])
      (hB : ∀ n a, recordDef defs (mk (.bits n)) a = some df → M _ _ (mk (.bits n)) a)
      (hN : ∀ a, recordDef defs (mk .bool) a = some df → M _ _ (mk .bool) a)
      (hF : ∀ f a, recordDef defs (mk (.float f)) a = some df → M _ _ (mk (.float f)) a)
      (hP : ∀ x y a, recordDef defs (mk (.pair x y)) a = some df → M _ _ (mk (.pair x y)) a)
      (t : Ty) : ∀ a, recordDef defs (mk t) a = some df → M _ _ (mk t) a :=
    Ty.casesOn (motive := fun t => ∀ a, recordDef defs (mk t) a = some df → M _ _ (mk t) a)
      t hN hB hF hP
  let ty2 (mk : (t : Ty) → OpCode [t, t] [t])
      (hB : ∀ n a, recordDef defs (mk (.bits n)) a = some df → M _ _ (mk (.bits n)) a)
      (hN : ∀ a, recordDef defs (mk .bool) a = some df → M _ _ (mk .bool) a)
      (hF : ∀ f a, recordDef defs (mk (.float f)) a = some df → M _ _ (mk (.float f)) a)
      (hP : ∀ x y a, recordDef defs (mk (.pair x y)) a = some df → M _ _ (mk (.pair x y)) a)
      (t : Ty) : ∀ a, recordDef defs (mk t) a = some df → M _ _ (mk t) a :=
    Ty.casesOn (motive := fun t => ∀ a, recordDef defs (mk t) a = some df → M _ _ (mk t) a)
      t hN hB hF hP
  exact @OpCode.casesOn
    (fun sig rs c => ∀ a, recordDef defs c a = some df → M sig rs c a) _ _ code
    (ty1 .copy hCopy (fun _ => no) (fun _ _ => no) (fun _ _ _ => no))
    (ty2 .add hAdd (fun _ => no) (fun _ _ => no) (fun _ _ _ => no))
    (ty2 .sub hSub (fun _ => no) (fun _ _ => no) (fun _ _ _ => no))
    (ty2 .mul hMul (fun _ => no) (fun _ _ => no) (fun _ _ _ => no))
    (ty1 .neg hNeg (fun _ => no) (fun _ _ => no) (fun _ _ _ => no))
    (ty2 .and hAnd (fun _ => no) (fun _ _ => no) (fun _ _ _ => no))
    (ty2 .or hOr (fun _ => no) (fun _ _ => no) (fun _ _ _ => no))
    (ty2 .xor hXor (fun _ => no) (fun _ _ => no) (fun _ _ _ => no))
    (ty1 .not hNot (fun _ => no) (fun _ _ => no) (fun _ _ _ => no))
    (fun _ _ _ => no)
    (ty2 .shl hShl (fun _ => no) (fun _ _ => no) (fun _ _ _ => no))
    (ty2 .lshr hLshr (fun _ => no) (fun _ _ => no) (fun _ _ _ => no))
    (ty2 .ashr hAshr (fun _ => no) (fun _ _ => no) (fun _ _ _ => no))
    (fun _ _ => no) (fun _ _ => no) (fun _ _ => no) (fun _ _ => no)
    (fun _ _ => no) (fun _ _ => no) (fun _ _ => no) (fun _ _ => no)
    (fun _ _ => no) (fun _ _ => no) (fun _ _ _ _ _ => no)
    (fun _ _ => no) (fun _ _ _ _ => no) hZext hSext hTrunc hOfBool
    (fun _ _ => no) (fun _ _ => no) (fun _ _ => no) (fun _ _ => no)
    (fun _ _ => no) (fun _ _ => no) (fun _ _ => no) (fun _ _ => no)
    (fun _ _ => no) (fun _ _ => no) (fun _ _ => no) (fun _ _ => no)
    (fun _ _ _ => no) (fun _ _ _ => no) (fun _ _ _ _ => no) (fun _ _ _ => no)
    (fun _ _ => no) (fun _ _ _ => no) (fun _ _ _ => no) (fun _ => no)
    (fun _ => no) (fun _ => no) (fun _ _ _ => no) (fun _ _ => no)
    (fun _ _ _ => no) (fun _ _ _ _ => no) (fun _ _ _ _ => no) (fun _ _ _ => no)
    (fun _ _ _ => no) (fun _ _ => no) (fun _ _ => no) (fun _ _ => no)
    (fun _ _ => no) (fun _ _ => no) (fun _ _ => no) (fun _ _ => no)
    (fun _ _ => no) (fun _ _ _ _ _ => no) (fun _ _ _ => no) (fun _ _ _ => no)
    (fun _ _ _ => no) (fun _ _ _ => no) (fun _ _ _ => no) (fun _ _ _ => no)
    (fun _ _ => no) (fun _ _ => no) args hd

private theorem defOk_copy_isAddr {G : VCtx} {nv x : Nat} {vx : BitVec 64} {d : DefFact}
    (hlt : ∀ p ∈ G, p.2.2 < nv) (hm : ⟨i64, vx, x⟩ ∈ G)
    (hdx : DefOk G x d) (his : d.isAddr = true) :
    DefOk (⟨i64, vx, nv⟩ :: G) nv d := by
  cases d with
  | imm64 c0 =>
    intro v hv; cases mem_cons_top hlt hv; exact hdx _ hm
  | addImm64 b disp =>
    refine ⟨fun t v hv => by cases mem_cons_top hlt hv; rfl, fun v hv => ?_,
      ⟨vx, List.mem_cons_self⟩⟩
    cases mem_cons_top hlt hv
    obtain ⟨vb, hb, hvx⟩ := hdx.2.1 _ hm
    exact ⟨vb, List.mem_cons_of_mem _ hb, hvx⟩
  | scaleOff idx sh disp =>
    intro v hv; cases mem_cons_top hlt hv
    obtain ⟨vi, hi, hvx⟩ := hdx _ hm
    exact ⟨vi, List.mem_cons_of_mem _ hi, hvx⟩
  | addrSum b idx sh disp =>
    refine ⟨fun v hv => ?_, ⟨vx, List.mem_cons_self⟩⟩
    cases mem_cons_top hlt hv
    obtain ⟨vb, vi, hb, hi, hvx⟩ := hdx.1 _ hm
    exact ⟨vb, vi, List.mem_cons_of_mem _ hb, List.mem_cons_of_mem _ hi, hvx⟩
  | _ => cases his

private theorem defOk_shl64 {G : VCtx} {nv x : Nat} {vx k : BitVec 64} {defs : Trie DefFact}
    (hdefs : ∀ y d, defs.find? y = some d → DefOk G y d)
    (hlt : ∀ p ∈ G, p.2.2 < nv) (hm : ⟨i64, vx, x⟩ ∈ G) {df : DefFact}
    (hd : (match defs.find? x with
      | some (.imm64 c0) => some (.imm64 (c0 <<< k.toNat))
      | some (.addImm64 b d) => some (.scaleOff b k.toNat (d <<< k.toNat))
      | some (.scaleOff idx sh d) =>
        if Nat.blt (sh + k.toNat) 64 then some (.scaleOff idx (sh + k.toNat) (d <<< k.toNat))
        else none
      | _ => some (.scaleOff x k.toNat 0)) = some df) :
    DefOk (⟨i64, vx <<< k.toNat, nv⟩ :: G) nv df := by
  have hdef : ∀ h : some (.scaleOff x k.toNat 0) = some df,
      DefOk (⟨i64, vx <<< k.toNat, nv⟩ :: G) nv df := by
    intro h; cases h; intro v hv; cases mem_cons_top hlt hv
    exact ⟨vx, List.mem_cons_of_mem _ hm, by simp⟩
  cases hdx : defs.find? x with
  | none => rw [hdx] at hd; exact hdef hd
  | some d =>
    rw [hdx] at hd
    have hxok := hdefs x d hdx
    cases d with
    | imm64 c0 =>
      cases hd; intro v hv; cases mem_cons_top hlt hv
      dsimp only [DefOk] at hxok; rw [hxok _ hm]
    | addImm64 b d =>
      cases hd; intro v hv; cases mem_cons_top hlt hv
      obtain ⟨vb, hb, hvx⟩ := hxok.2.1 _ hm
      exact ⟨vb, List.mem_cons_of_mem _ hb, by simp [hvx]⟩
    | scaleOff idx sh d =>
      dsimp only at hd
      cases hsh : Nat.blt (sh + k.toNat) 64
      · rw [hsh] at hd; cases hd
      · rw [hsh] at hd; cases hd
        intro v hv; cases mem_cons_top hlt hv
        obtain ⟨vi, hi, hvx⟩ := hxok _ hm
        exact ⟨vi, List.mem_cons_of_mem _ hi, by simp [hvx, bv_shiftLeft_shiftLeft]⟩
    | _ => exact hdef hd

private theorem wp_recordDef_add {G : VCtx} {nv n : Nat} {defs : Trie DefFact}
    (hdefs : ∀ x d, defs.find? x = some d → DefOk G x d)
    {args₁ : Tup (Arg Val) [.bits n, .bits n]} {args : Tup (Arg VNat) [.bits n, .bits n]}
    (hrel : TRel (ArgRel G) args₁ args) (hlt : ∀ p ∈ G, p.2.2 < nv)
    {P : Tup Val [.bits n] → Prop} (hwp : (OpCode.add (.bits n)).wp (vals args₁) P)
    {df : DefFact} (hd : recordDef defs (.add (.bits n)) args = some df) :
    (OpCode.add (.bits n)).wp (vals args₁) (fun rvs => P rvs ∧ 0 < ([.bits n] : List Ty).length ∧
      DefOk (Tup.zip rvs (Tup.levels [.bits n] nv) ++ G) nv df) := by
  rcases args with ⟨a, b, ⟨⟩⟩
  rcases hrel with _ | ⟨h1, _ | ⟨h2, -⟩⟩
  by_cases hn64 : n = 64
  · subst hn64
    cases a with
    | var x =>
      cases b with
      | var y =>
        dsimp only [recordDef] at hd; cases hd
        cases h1 with | var hmx => cases h2 with | var hmy =>
        dsimp only [vals, Arg.val, Tup.zip, Tup.levels] at hwp ⊢
        rw [OpCode.wp_add] at hwp ⊢; dsimp only [lift2] at hwp ⊢
        exact ⟨hwp, Nat.zero_lt_one, defOk_addVarVar hdefs hlt hmx hmy⟩
      | imm c =>
        dsimp only [recordDef] at hd; cases hd
        cases h1 with | var hm => cases h2 with | imm =>
        dsimp only [vals, Arg.val, Tup.zip, Tup.levels] at hwp ⊢
        rw [OpCode.wp_add] at hwp ⊢; dsimp only [lift2] at hwp ⊢
        rw [BitVec.setWidth_eq]
        exact ⟨hwp, Nat.zero_lt_one, defOk_addVarImm hdefs hlt hm⟩
    | imm c =>
      cases b with
      | var y =>
        dsimp only [recordDef] at hd; cases hd
        cases h1 with | imm => cases h2 with | var hm =>
        dsimp only [vals, Arg.val, Tup.zip, Tup.levels] at hwp ⊢
        rw [OpCode.wp_add] at hwp ⊢; dsimp only [lift2] at hwp ⊢
        rw [BitVec.setWidth_eq]
        refine ⟨hwp, Nat.zero_lt_one, ?_⟩
        rw [BitVec.add_comm]; exact defOk_addVarImm hdefs hlt hm
      | imm _ => cases hd
  · have hnf : Nat.beq n 64 = false := Bool.eq_false_iff.mpr fun h => hn64 (Nat.beq_eq.mp h)
    dsimp only [recordDef] at hd
    rw [hnf, Bool.not_false, ite_eq_left rfl] at hd
    dsimp only [vals] at hwp ⊢
    rw [OpCode.wp_add] at hwp ⊢; dsimp only [lift2] at hwp ⊢
    exact ⟨hwp, Nat.zero_lt_one, defOk_rmwBin h1 h2 hlt hd⟩

private theorem wp_recordDef_sub {G : VCtx} {nv n : Nat} {defs : Trie DefFact}
    (hdefs : ∀ x d, defs.find? x = some d → DefOk G x d)
    {args₁ : Tup (Arg Val) [.bits n, .bits n]} {args : Tup (Arg VNat) [.bits n, .bits n]}
    (hrel : TRel (ArgRel G) args₁ args) (hlt : ∀ p ∈ G, p.2.2 < nv)
    {P : Tup Val [.bits n] → Prop} (hwp : (OpCode.sub (.bits n)).wp (vals args₁) P)
    {df : DefFact} (hd : recordDef defs (.sub (.bits n)) args = some df) :
    (OpCode.sub (.bits n)).wp (vals args₁) (fun rvs => P rvs ∧ 0 < ([.bits n] : List Ty).length ∧
      DefOk (Tup.zip rvs (Tup.levels [.bits n] nv) ++ G) nv df) := by
  rcases args with ⟨a, b, ⟨⟩⟩
  rcases hrel with _ | ⟨h1, _ | ⟨h2, -⟩⟩
  cases a with
  | var x =>
    cases b with
    | imm c =>
      by_cases hn64 : n = 64
      · subst hn64
        dsimp only [recordDef] at hd
        rw [ite_eq_left (Nat.beq_eq.mpr rfl)] at hd; cases hd
        cases h1 with | var hm => cases h2 with | imm =>
        dsimp only [vals, Arg.val, Tup.zip, Tup.levels] at hwp ⊢
        rw [OpCode.wp_sub] at hwp ⊢; dsimp only [lift2] at hwp ⊢
        rw [BitVec.setWidth_eq]
        refine ⟨hwp, Nat.zero_lt_one, ?_⟩
        rw [BitVec.sub_eq_add_neg]; exact defOk_addVarImm hdefs hlt hm
      · have hnf : Nat.beq n 64 = false := Bool.eq_false_iff.mpr fun h => hn64 (Nat.beq_eq.mp h)
        dsimp only [recordDef] at hd
        rw [hnf, ite_eq_right Bool.false_ne_true] at hd
        dsimp only [vals] at hwp ⊢
        rw [OpCode.wp_sub] at hwp ⊢; dsimp only [lift2] at hwp ⊢
        exact ⟨hwp, Nat.zero_lt_one, defOk_rmwBin h1 h2 hlt hd⟩
    | var y =>
      dsimp only [recordDef] at hd
      dsimp only [vals] at hwp ⊢
      rw [OpCode.wp_sub] at hwp ⊢; dsimp only [lift2] at hwp ⊢
      exact ⟨hwp, Nat.zero_lt_one, defOk_rmwBin h1 h2 hlt hd⟩
  | imm _ =>
    dsimp only [recordDef, recordRmwBin, RmwOp.isComm] at hd
    cases hnb : Nat.ble n 64 <;> rw [hnb] at hd <;> cases b <;> cases hd

private theorem wp_recordDef_shl {G : VCtx} {nv n : Nat} {defs : Trie DefFact}
    (hdefs : ∀ x d, defs.find? x = some d → DefOk G x d)
    {args₁ : Tup (Arg Val) [.bits n, .bits n]} {args : Tup (Arg VNat) [.bits n, .bits n]}
    (hrel : TRel (ArgRel G) args₁ args) (hlt : ∀ p ∈ G, p.2.2 < nv)
    {P : Tup Val [.bits n] → Prop} (hwp : (OpCode.shl (.bits n)).wp (vals args₁) P)
    {df : DefFact} (hd : recordDef defs (.shl (.bits n)) args = some df) :
    (OpCode.shl (.bits n)).wp (vals args₁) (fun rvs => P rvs ∧ 0 < ([.bits n] : List Ty).length ∧
      DefOk (Tup.zip rvs (Tup.levels [.bits n] nv) ++ G) nv df) := by
  rcases args with ⟨a, b, ⟨⟩⟩
  cases a with
  | imm _ => cases hd
  | var x =>
    cases b with
    | var _ => cases hd
    | imm k =>
      by_cases hn : n = 64
      · subst hn
        dsimp only [recordDef] at hd
        cases hkl : Nat.blt k.toNat 64 with
        | false => rw [hkl] at hd; cases hd
        | true =>
          have hk : k.toNat < 64 := Nat.blt_eq.mp hkl
          rw [hkl, Bool.not_true, ite_eq_right Bool.false_ne_true] at hd
          rcases hrel with _ | ⟨h1, _ | ⟨h2, -⟩⟩
          cases h1 with | var hm => cases h2 with | imm =>
          dsimp only [vals, Arg.val, Tup.zip, Tup.levels] at hwp ⊢
          rw [OpCode.wp_shl] at hwp ⊢; dsimp only [lift2] at hwp ⊢
          rw [Nat.mod_eq_of_lt hk] at hwp ⊢
          exact ⟨hwp, Nat.zero_lt_one, defOk_shl64 hdefs hlt hm hd⟩
      · have hnf : Nat.beq n 64 = false := Bool.eq_false_iff.mpr fun h => hn (Nat.beq_eq.mp h)
        dsimp only [recordDef] at hd
        rw [hnf, ite_eq_right Bool.false_ne_true] at hd
        obtain ⟨hc, rfl⟩ := ite_some_none_eq_some hd
        simp only [Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq] at hc
        obtain ⟨⟨hnle, _⟩, hklt⟩ := hc
        rcases hrel with _ | ⟨h1, _ | ⟨h2, -⟩⟩
        cases h1 with | var hm => cases h2 with | imm =>
        dsimp only [vals, Arg.val, Tup.zip, Tup.levels] at hwp ⊢
        rw [OpCode.wp_shl] at hwp ⊢; dsimp only [lift2] at hwp ⊢
        rw [Nat.mod_eq_of_lt hklt] at hwp ⊢
        refine ⟨hwp, Nat.zero_lt_one, hnle, hklt, fun v hv => ?_⟩
        cases mem_cons_top hlt hv; exact ⟨_, List.mem_cons_of_mem _ hm, rfl⟩

private theorem wp_recordDef_copy {G : VCtx} {nv n : Nat} {defs : Trie DefFact}
    (hdefs : ∀ x d, defs.find? x = some d → DefOk G x d)
    {args₁ : Tup (Arg Val) [.bits n]} {args : Tup (Arg VNat) [.bits n]}
    (hrel : TRel (ArgRel G) args₁ args) (hlt : ∀ p ∈ G, p.2.2 < nv)
    {P : Tup Val [.bits n] → Prop} (hwp : (OpCode.copy (.bits n)).wp (vals args₁) P)
    {df : DefFact} (hd : recordDef defs (.copy (.bits n)) args = some df) :
    (OpCode.copy (.bits n)).wp (vals args₁) (fun rvs => P rvs ∧ 0 < ([.bits n] : List Ty).length ∧
      DefOk (Tup.zip rvs (Tup.levels [.bits n] nv) ++ G) nv df) := by
  rcases args with ⟨a, ⟨⟩⟩
  by_cases hn : n = 64
  · subst hn
    rcases hrel with _ | ⟨h1, -⟩
    cases a with
    | imm c =>
      dsimp only [recordDef] at hd; cases hd; cases h1 with | imm =>
      dsimp only [vals, Arg.val, Tup.zip, Tup.levels] at hwp ⊢
      rw [OpCode.wp_copy] at hwp ⊢; rw [BitVec.setWidth_eq]
      refine ⟨hwp, Nat.zero_lt_one, fun v' hm' => ?_⟩
      cases mem_cons_top hlt hm'; rfl
    | var x =>
      dsimp only [recordDef] at hd; cases h1 with | var hm =>
      dsimp only [vals, Arg.val, Tup.zip, Tup.levels] at hwp ⊢
      rw [OpCode.wp_copy] at hwp ⊢
      have hself := defOk_addImm64_self hlt hm (c := 0#64)
      rw [BitVec.add_zero] at hself
      refine ⟨hwp, Nat.zero_lt_one, ?_⟩
      cases hdx : defs.find? x with
      | none => rw [hdx] at hd; cases hd; exact hself
      | some d =>
        rw [hdx] at hd; dsimp only at hd
        cases his : d.isAddr with
        | true =>
          have hdx' := hdefs x d hdx
          rw [his, ite_eq_left rfl] at hd; cases hd
          exact defOk_copy_isAddr hlt hm hdx' his
        | false =>
          rw [his, ite_eq_right Bool.false_ne_true] at hd; cases hd; exact hself
  · have hnf : Nat.beq n 64 = false := Bool.eq_false_iff.mpr fun h => hn (Nat.beq_eq.mp h)
    cases a <;> (dsimp only [recordDef] at hd; rw [hnf] at hd; cases hd)

private theorem wp_recordDef_and {G : VCtx} {nv n : Nat} {defs : Trie DefFact}
    {args₁ : Tup (Arg Val) [.bits n, .bits n]} {args : Tup (Arg VNat) [.bits n, .bits n]}
    (hrel : TRel (ArgRel G) args₁ args) (hlt : ∀ p ∈ G, p.2.2 < nv)
    {P : Tup Val [.bits n] → Prop} (hwp : (OpCode.and (.bits n)).wp (vals args₁) P)
    {df : DefFact} (hd : recordDef defs (.and (.bits n)) args = some df) :
    (OpCode.and (.bits n)).wp (vals args₁) (fun rvs => P rvs ∧ 0 < ([.bits n] : List Ty).length ∧
      DefOk (Tup.zip rvs (Tup.levels [.bits n] nv) ++ G) nv df) := by
  rcases args with ⟨a, b, ⟨⟩⟩
  dsimp only [recordDef] at hd
  cases hbt : Nat.ble n 64 with
  | false => rw [hbt] at hd; cases hd
  | true =>
    have hn : n ≤ 64 := Nat.ble_eq.mp hbt
    rw [hbt, Bool.not_true, ite_eq_right Bool.false_ne_true] at hd
    rcases hrel with _ | ⟨h1, _ | ⟨h2, -⟩⟩
    cases a with
    | var x =>
      cases b with
      | var y =>
        cases hd; cases h1 with | var hmx => cases h2 with | var hmy =>
        dsimp only [vals, Arg.val, Tup.zip, Tup.levels] at hwp ⊢
        rw [OpCode.wp_and] at hwp ⊢; dsimp only [lift2] at hwp ⊢
        refine ⟨hwp, Nat.zero_lt_one, hn, fun v hv => ?_⟩
        cases mem_cons_top hlt hv
        exact ⟨_, _, List.mem_cons_of_mem _ hmx, List.mem_cons_of_mem _ hmy, rfl⟩
      | imm c =>
        cases hd; cases h1 with | var hmx => cases h2 with | imm =>
        dsimp only [vals, Arg.val, Tup.zip, Tup.levels] at hwp ⊢
        rw [OpCode.wp_and] at hwp ⊢; dsimp only [lift2] at hwp ⊢
        refine ⟨hwp, Nat.zero_lt_one, hn, fun v hv => ?_⟩
        cases mem_cons_top hlt hv
        exact ⟨_, List.mem_cons_of_mem _ hmx, by
          rw [BitVec.setWidth_setWidth_of_le c hn, BitVec.setWidth_eq]⟩
    | imm c =>
      cases b with
      | var y =>
        cases hd; cases h1 with | imm => cases h2 with | var hmy =>
        dsimp only [vals, Arg.val, Tup.zip, Tup.levels] at hwp ⊢
        rw [OpCode.wp_and] at hwp ⊢; dsimp only [lift2] at hwp ⊢
        refine ⟨hwp, Nat.zero_lt_one, hn, fun v hv => ?_⟩
        cases mem_cons_top hlt hv
        exact ⟨_, List.mem_cons_of_mem _ hmy, by
          rw [BitVec.setWidth_setWidth_of_le c hn, BitVec.setWidth_eq, BitVec.and_comm]⟩
      | imm _ => cases hd

private theorem wp_recordDef_mul {G : VCtx} {nv n : Nat} {defs : Trie DefFact}
    {args₁ : Tup (Arg Val) [.bits n, .bits n]} {args : Tup (Arg VNat) [.bits n, .bits n]}
    (hrel : TRel (ArgRel G) args₁ args) (hlt : ∀ p ∈ G, p.2.2 < nv)
    {P : Tup Val [.bits n] → Prop} (hwp : (OpCode.mul (.bits n)).wp (vals args₁) P)
    {df : DefFact} (hd : recordDef defs (.mul (.bits n)) args = some df) :
    (OpCode.mul (.bits n)).wp (vals args₁) (fun rvs => P rvs ∧ 0 < ([.bits n] : List Ty).length ∧
      DefOk (Tup.zip rvs (Tup.levels [.bits n] nv) ++ G) nv df) := by
  rcases args with ⟨a, b, ⟨⟩⟩
  cases a with
  | imm c =>
    cases b with
    | imm _ => cases hd
    | var x =>
      dsimp only [recordDef] at hd
      rcases hrel with _ | ⟨h1, _ | ⟨h2, -⟩⟩
      cases h1 with | imm => cases h2 with | var hmx =>
      dsimp only [vals, Arg.val, Tup.zip, Tup.levels] at hwp ⊢
      rw [OpCode.wp_mul] at hwp ⊢; dsimp only [lift2] at hwp ⊢
      refine ⟨hwp, Nat.zero_lt_one, ?_⟩
      rw [BitVec.mul_comm]; exact recordMulVarImm_ok hlt hmx hd
  | var x =>
    cases b with
    | imm c =>
      dsimp only [recordDef] at hd
      rcases hrel with _ | ⟨h1, _ | ⟨h2, -⟩⟩
      cases h1 with | var hmx => cases h2 with | imm =>
      dsimp only [vals, Arg.val, Tup.zip, Tup.levels] at hwp ⊢
      rw [OpCode.wp_mul] at hwp ⊢; dsimp only [lift2] at hwp ⊢
      exact ⟨hwp, Nat.zero_lt_one, recordMulVarImm_ok hlt hmx hd⟩
    | var y =>
      dsimp only [recordDef] at hd
      obtain ⟨hn, rfl⟩ := ite_some_none_eq_some hd
      have hnle : n ≤ 64 := by
        simp only [Bool.or_eq_true, Nat.beq_eq] at hn
        rcases hn with rfl | rfl <;> decide
      rcases hrel with _ | ⟨h1, _ | ⟨h2, -⟩⟩
      cases h1 with | var hmx => cases h2 with | var hmy =>
      dsimp only [vals, Arg.val, Tup.zip, Tup.levels] at hwp ⊢
      rw [OpCode.wp_mul] at hwp ⊢; dsimp only [lift2] at hwp ⊢
      refine ⟨hwp, Nat.zero_lt_one, hnle, fun v hv => ?_⟩
      cases mem_cons_top hlt hv
      exact ⟨_, _, List.mem_cons_of_mem _ hmx, List.mem_cons_of_mem _ hmy, rfl⟩

private theorem bv_not_eq_xor_allOnes {n : Nat} (hn : n ≤ 64) (v : BitVec n) :
    ~~~v = v ^^^ (~~~0#64).setWidth n := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  rw [show (~~~0#64) = BitVec.allOnes 64 from rfl]
  simp only [BitVec.getLsbD_not, BitVec.getLsbD_xor, BitVec.getLsbD_setWidth,
    BitVec.getLsbD_allOnes, hi, Nat.lt_of_lt_of_le hi hn, decide_true, Bool.true_and,
    Bool.bne_true]

public theorem wp_recordDef {G : VCtx} {nv : Nat} {defs : Trie DefFact}
    (hdefs : ∀ x d, defs.find? x = some d → DefOk G x d)
    {sig rs : List Ty} {code : OpCode sig rs}
    {args₁ : Tup (Arg Val) sig} {args : Tup (Arg VNat) sig}
    (hrel : TRel (ArgRel G) args₁ args) (hlt : ∀ p ∈ G, p.2.2 < nv) {P : Tup Val rs → Prop}
    (hwp : code.wp (vals args₁) P) {df : DefFact} (hd : recordDef defs code args = some df) :
    code.wp (vals args₁) (fun rvs => P rvs ∧
      0 < rs.length ∧ DefOk (Tup.zip rvs (Tup.levels rs nv) ++ G) nv df) := by
  refine recordDef_elim
    (M := fun sig rs code args => ∀ {args₁} (_ : TRel (ArgRel G) args₁ args)
      {P : Tup Val rs → Prop} (_ : code.wp (vals args₁) P),
      code.wp (vals args₁) (fun rvs => P rvs ∧
        0 < rs.length ∧ DefOk (Tup.zip rvs (Tup.levels rs nv) ++ G) nv df))
    (fun n a hd _ hrel _ hwp => wp_recordDef_copy hdefs hrel hlt hwp hd)
    (fun n a hd _ hrel _ hwp => wp_recordDef_add hdefs hrel hlt hwp hd)
    (fun n a hd _ hrel _ hwp => wp_recordDef_sub hdefs hrel hlt hwp hd)
    (fun n a hd _ hrel _ hwp => wp_recordDef_mul hrel hlt hwp hd)
    ?_ ?_ ?_ ?_ ?_
    (fun n a hd _ hrel _ hwp => wp_recordDef_shl hdefs hrel hlt hwp hd)
    ?_ ?_ ?_ ?_ ?_ ?_ hd hrel hwp
  · intro n a hd args₁ hrel P hwp
    rcases a with ⟨a, ⟨⟩⟩
    cases a with
    | imm _ => cases hd
    | var x =>
      dsimp only [recordDef] at hd
      obtain ⟨hn, rfl⟩ := ite_some_none_eq_some hd
      rcases hrel with _ | ⟨h1, -⟩; cases h1 with | var hmx =>
      dsimp only [vals, Arg.val, Tup.zip, Tup.levels] at hwp ⊢
      rw [OpCode.wp_neg] at hwp ⊢; dsimp only [lift1] at hwp ⊢
      refine ⟨hwp, Nat.zero_lt_one, Nat.ble_eq.mp hn, fun v hv => ?_⟩
      cases mem_cons_top hlt hv; exact ⟨_, List.mem_cons_of_mem _ hmx, rfl⟩
  · intro n a hd args₁ hrel P hwp; exact wp_recordDef_and hrel hlt hwp hd
  · intro n a hd args₁ hrel P hwp
    rcases a with ⟨a, b, ⟨⟩⟩; rcases hrel with _ | ⟨h1, _ | ⟨h2, -⟩⟩
    dsimp only [recordDef] at hd; dsimp only [vals] at hwp ⊢
    rw [OpCode.wp_or] at hwp ⊢; dsimp only [lift2] at hwp ⊢
    exact ⟨hwp, Nat.zero_lt_one, defOk_rmwBin h1 h2 hlt hd⟩
  · intro n a hd args₁ hrel P hwp
    rcases a with ⟨a, b, ⟨⟩⟩; rcases hrel with _ | ⟨h1, _ | ⟨h2, -⟩⟩
    dsimp only [recordDef] at hd; dsimp only [vals] at hwp ⊢
    rw [OpCode.wp_xor] at hwp ⊢; dsimp only [lift2] at hwp ⊢
    exact ⟨hwp, Nat.zero_lt_one, defOk_rmwBin h1 h2 hlt hd⟩
  · intro n a hd args₁ hrel P hwp
    rcases a with ⟨a, ⟨⟩⟩
    cases a with
    | imm _ => cases hd
    | var x =>
      dsimp only [recordDef] at hd
      obtain ⟨hn, rfl⟩ := ite_some_none_eq_some hd
      have hnle : n ≤ 64 := Nat.ble_eq.mp hn
      rcases hrel with _ | ⟨h1, -⟩; cases h1 with | var hmx =>
      dsimp only [vals, Arg.val, Tup.zip, Tup.levels] at hwp ⊢
      rw [OpCode.wp_not] at hwp ⊢; dsimp only [lift1] at hwp ⊢
      refine ⟨hwp, Nat.zero_lt_one, hnle, fun v hv => ?_⟩
      cases mem_cons_top hlt hv
      exact ⟨_, List.mem_cons_of_mem _ hmx, bv_not_eq_xor_allOnes hnle _⟩
  · intro n a hd args₁ hrel P hwp
    rcases a with ⟨a, b, ⟨⟩⟩; rcases hrel with _ | ⟨h1, _ | ⟨h2, -⟩⟩
    cases a with | imm _ => cases hd | var x =>
    cases b with | var _ => cases hd | imm k =>
    dsimp only [recordDef, recordShiftImm] at hd
    obtain ⟨hc, rfl⟩ := ite_some_none_eq_some hd
    simp only [Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq] at hc
    cases h1 with | var hm => cases h2 with | imm =>
    dsimp only [vals, Arg.val, Tup.zip, Tup.levels] at hwp ⊢
    rw [OpCode.wp_lshr] at hwp ⊢; dsimp only [lift2] at hwp ⊢
    rw [Nat.mod_eq_of_lt hc.2] at hwp ⊢
    refine ⟨hwp, Nat.zero_lt_one, hc.1, hc.2, fun v hv => ?_⟩
    cases mem_cons_top hlt hv; exact ⟨_, List.mem_cons_of_mem _ hm, rfl⟩
  · intro n a hd args₁ hrel P hwp
    rcases a with ⟨a, b, ⟨⟩⟩; rcases hrel with _ | ⟨h1, _ | ⟨h2, -⟩⟩
    cases a with | imm _ => cases hd | var x =>
    cases b with | var _ => cases hd | imm k =>
    dsimp only [recordDef, recordShiftImm] at hd
    obtain ⟨hc, rfl⟩ := ite_some_none_eq_some hd
    simp only [Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq] at hc
    cases h1 with | var hm => cases h2 with | imm =>
    dsimp only [vals, Arg.val, Tup.zip, Tup.levels] at hwp ⊢
    rw [OpCode.wp_ashr] at hwp ⊢; dsimp only [lift2] at hwp ⊢
    rw [Nat.mod_eq_of_lt hc.2] at hwp ⊢
    refine ⟨hwp, Nat.zero_lt_one, hc.1, hc.2, fun v hv => ?_⟩
    cases mem_cons_top hlt hv; exact ⟨_, List.mem_cons_of_mem _ hm, rfl⟩
  · intro m n a hd args₁ hrel P hwp
    rcases a with ⟨a, ⟨⟩⟩; cases a with | imm _ => cases hd | var x =>
    dsimp only [recordDef] at hd
    obtain ⟨hc, rfl⟩ := ite_some_none_eq_some hd
    simp only [Bool.and_eq_true, Nat.blt_eq, Nat.ble_eq] at hc
    rcases hrel with _ | ⟨h1, -⟩; cases h1 with | var hmx =>
    dsimp only [vals, Arg.val, Tup.zip, Tup.levels] at hwp ⊢
    rw [OpCode.wp_zext] at hwp ⊢
    refine ⟨hwp, Nat.zero_lt_one, hc.1.1, hc.1.2, hc.2, fun v hv => ?_⟩
    cases mem_cons_top hlt hv; exact ⟨_, List.mem_cons_of_mem _ hmx, rfl⟩
  · intro m n a hd args₁ hrel P hwp
    rcases a with ⟨a, ⟨⟩⟩; cases a with | imm _ => cases hd | var x =>
    dsimp only [recordDef] at hd
    obtain ⟨hc, rfl⟩ := ite_some_none_eq_some hd
    simp only [Bool.and_eq_true, Nat.blt_eq, Nat.ble_eq] at hc
    rcases hrel with _ | ⟨h1, -⟩; cases h1 with | var hmx =>
    dsimp only [vals, Arg.val, Tup.zip, Tup.levels] at hwp ⊢
    rw [OpCode.wp_sext] at hwp ⊢
    refine ⟨hwp, Nat.zero_lt_one, hc.1.1, hc.1.2, hc.2, fun v hv => ?_⟩
    cases mem_cons_top hlt hv; exact ⟨_, List.mem_cons_of_mem _ hmx, rfl⟩
  · intro m n a hd args₁ hrel P hwp
    rcases a with ⟨a, ⟨⟩⟩; cases a with | imm _ => cases hd | var x =>
    dsimp only [recordDef] at hd
    obtain ⟨hc, rfl⟩ := ite_some_none_eq_some hd
    simp only [Bool.and_eq_true, Nat.blt_eq, Nat.ble_eq] at hc
    rcases hrel with _ | ⟨h1, -⟩; cases h1 with | var hmx =>
    dsimp only [vals, Arg.val, Tup.zip, Tup.levels] at hwp ⊢
    rw [OpCode.wp_trunc] at hwp ⊢
    refine ⟨hwp, Nat.zero_lt_one, hc.1.1, hc.1.2, hc.2, fun v hv => ?_⟩
    cases mem_cons_top hlt hv; exact ⟨_, List.mem_cons_of_mem _ hmx, rfl⟩
  · intro n a hd args₁ hrel P hwp
    rcases a with ⟨a, ⟨⟩⟩; cases a with | imm _ => cases hd | var b =>
    dsimp only [recordDef] at hd
    obtain ⟨hn, rfl⟩ := ite_some_none_eq_some hd
    simp only [Bool.and_eq_true, Nat.blt_eq, Nat.ble_eq] at hn
    rcases hrel with _ | ⟨h1, -⟩; cases h1 with | var hmb =>
    dsimp only [OpCode.wp, vals, Arg.val, Tup.zip, Tup.levels] at hwp ⊢
    refine ⟨hwp, Nat.zero_lt_one, hn.1, hn.2, fun v hv => ?_⟩
    cases mem_cons_top hlt hv; exact ⟨_, List.mem_cons_of_mem _ hmb, rfl⟩

private theorem recordDef_wp_nonempty {defs : Trie DefFact} {sig rs : List Ty}
    {code : OpCode sig rs} {args : Tup (Arg VNat) sig} {df : DefFact}
    (hd : recordDef defs code args = some df)
    {vs : Tup Val sig} {Q : Tup Val rs → Prop} (hwp : code.wp vs Q) :
    ∃ (w : Nat) (_h : rs = [.bits w]) (rvs : Tup Val rs), Q rvs :=
  recordDef_elim
    (M := fun sig rs code _ => ∀ {vs : Tup Val sig} {Q : Tup Val rs → Prop},
      code.wp vs Q → ∃ (w : Nat) (_h : rs = [.bits w]) (rvs : Tup Val rs), Q rvs)
    (fun n _ _ vs Q h => ⟨n, rfl, _, OpCode.wp_copy (.bits n) vs Q ▸ h⟩)
    (fun n _ _ vs Q h => ⟨n, rfl, _, OpCode.wp_add (.bits n) vs Q ▸ h⟩)
    (fun n _ _ vs Q h => ⟨n, rfl, _, OpCode.wp_sub (.bits n) vs Q ▸ h⟩)
    (fun n _ _ vs Q h => ⟨n, rfl, _, OpCode.wp_mul (.bits n) vs Q ▸ h⟩)
    (fun n _ _ vs Q h => ⟨n, rfl, _, OpCode.wp_neg (.bits n) vs Q ▸ h⟩)
    (fun n _ _ vs Q h => ⟨n, rfl, _, OpCode.wp_and (.bits n) vs Q ▸ h⟩)
    (fun n _ _ vs Q h => ⟨n, rfl, _, OpCode.wp_or (.bits n) vs Q ▸ h⟩)
    (fun n _ _ vs Q h => ⟨n, rfl, _, OpCode.wp_xor (.bits n) vs Q ▸ h⟩)
    (fun n _ _ vs Q h => ⟨n, rfl, _, OpCode.wp_not (.bits n) vs Q ▸ h⟩)
    (fun n _ _ vs Q h => ⟨n, rfl, _, OpCode.wp_shl (.bits n) vs Q ▸ h⟩)
    (fun n _ _ vs Q h => ⟨n, rfl, _, OpCode.wp_lshr (.bits n) vs Q ▸ h⟩)
    (fun n _ _ vs Q h => ⟨n, rfl, _, OpCode.wp_ashr (.bits n) vs Q ▸ h⟩)
    (fun m n _ _ vs Q h => ⟨n, rfl, _, OpCode.wp_zext m n vs Q ▸ h⟩)
    (fun m n _ _ vs Q h => ⟨n, rfl, _, OpCode.wp_sext m n vs Q ▸ h⟩)
    (fun m n _ _ vs Q h => ⟨n, rfl, _, OpCode.wp_trunc m n vs Q ▸ h⟩)
    (fun n _ _ _ _ h => ⟨n, rfl, _, h⟩)
    hd hwp

public theorem recordDef_elide_ok {G : VCtx} {nv : Nat} {defs : Trie DefFact}
    (hdefs : ∀ x d, defs.find? x = some d → DefOk G x d)
    {sig rs : List Ty} {code : OpCode sig rs}
    {args₁ : Tup (Arg Val) sig} {args : Tup (Arg VNat) sig}
    (hrel : TRel (ArgRel G) args₁ args) (hlt : ∀ p ∈ G, p.2.2 < nv) {P : Tup Val rs → Prop}
    (hwp : code.wp (vals args₁) P) {df : DefFact} (hd : recordDef defs code args = some df) :
    ∃ (w : Nat) (_h : rs = [.bits w]) (rvs : Tup Val rs), P rvs ∧
      DefOk (Tup.zip rvs (Tup.levels rs nv) ++ G) nv df :=
  let ⟨w, hrs, rvs, hp, _, hok⟩ :=
    recordDef_wp_nonempty hd (wp_recordDef hdefs hrel hlt hwp hd)
  ⟨w, hrs, rvs, hp, hok⟩

/-- `addrDefOf` (the `GprIsa.addrCse` address view) preserves `DefOk`. -/
public theorem addrDefOf_ok {G : VCtx} {cse : Bool} {defs : Trie DefFact}
    (hdefs : ∀ x d, defs.find? x = some d → DefOk G x d) {x : Nat} {df : DefFact}
    (h : addrDefOf cse defs x = some df) : DefOk G x df := by
  dsimp only [addrDefOf] at h
  cases hx : defs.find? x with
  | none => rw [hx] at h; exact nomatch h
  | some dx =>
    rw [hx] at h; dsimp only at h
    have hdx := hdefs x dx hx
    have hself : ∀ h : some dx = some df, DefOk G x df := fun h => by cases h; exact hdx
    refine defFact_casesOn_addr4 dx _ _ _ _ _
      (P := fun o => o = some df → DefOk G x df)
      ?_ (fun _ _ _ _ => hself) (fun _ _ _ _ _ => hself) (fun _ _ => hself) hself h
    intro p c heq h
    subst heq; dsimp only at h
    have hself' : ∀ h : some (.addImm64 p c) = some df, DefOk G x df :=
      fun h => by cases h; exact hdx
    cases hp : defs.find? p with
    | none => rw [hp] at h; exact hself' h
    | some dp =>
      rw [hp] at h; dsimp only at h
      refine defFact_casesOn_addr4 dp _ _ _ _ _
        (P := fun o => o = some df → DefOk G x df)
        (fun _ _ _ => hself') (fun _ _ _ _ => hself') ?_ (fun _ _ => hself') hself' h
      intro b i sh d hdp h
      by_cases hc : (cse || Nat.beq sh 0) = true
      · rw [ite_eq_left hc] at h; cases h
        refine ⟨fun v hv => ?_, hdx.2.2⟩
        obtain ⟨vp, hmp, hvp⟩ := hdx.2.1 v hv
        obtain ⟨vb, vi, hb, hi, hvb⟩ := (hdefs p (.addrSum b i sh d) (hdp ▸ hp)).1 vp hmp
        exact ⟨vb, vi, hb, hi, by rw [hvp, hvb, BitVec.add_assoc]⟩
      · rw [ite_eq_right hc] at h; exact hself' h

private theorem singleton_sub {defs : Trie DefFact} {k : Nat} {v : DefFact}
    (hk : defs.find? k = some v) {z : Nat} {d : DefFact}
    (hz : (Trie.empty.insert k v).find? z = some d) : defs.find? z = some d := by
  rw [Trie.find?_insert] at hz
  by_cases heq : z = k
  · subst heq; rw [ite_eq_left rfl] at hz; cases hz; exact hk
  · rw [ite_eq_right heq] at hz; cases hz

private theorem ite_trie_sub {defs a b : Trie DefFact} (c : Bool)
    (ha : ∀ z d, a.find? z = some d → defs.find? z = some d)
    (hb : ∀ z d, b.find? z = some d → defs.find? z = some d)
    {z : Nat} {d : DefFact} (hz : (if c then a else b).find? z = some d) :
    defs.find? z = some d := by
  cases c; exact hb z d hz; exact ha z d hz

private theorem addrCseFilterDefs_add_sub (defs : Trie DefFact) (x y z : Nat) (d : DefFact)
    (hz : (addrCseFilterDefs defs (.add (.bits 64)) (.var x, .var y, ())).find? z = some d) :
    defs.find? z = some d := by
  have hemp : ∀ z' d', (Trie.empty : Trie DefFact).find? z' = some d' → defs.find? z' = some d' :=
    fun _ _ h => nomatch h
  have hid : ∀ z' d', defs.find? z' = some d' → defs.find? z' = some d' := fun _ _ h => h
  have hred : addrCseFilterDefs defs (.add (.bits 64)) (.var x, .var y, ()) =
      match defs.find? x, defs.find? y with
      | some (.imm64 _), _ | _, some (.imm64 _) => defs
      | some (.scaleOff idx sh d1), some (.addImm64 _ d2) =>
        if d1 == 0#64 && d2 != 0#64 && !Nat.beq x y then
          Trie.empty.insert x (.scaleOff idx sh d1)
        else defs
      | some (.addImm64 _ d2), some (.scaleOff idx sh d1) =>
        if d1 == 0#64 && d2 != 0#64 && !Nat.beq x y then
          Trie.empty.insert y (.scaleOff idx sh d1)
        else defs
      | some (.addImm64 _ d1), some (.addImm64 _ d2) =>
        if d1 + d2 == 0#64 then defs else .empty
      | some (.addImm64 _ d1), _ => if d1 != 0#64 then .empty else defs
      | _, some (.addImm64 _ d2) => if d2 != 0#64 then .empty else defs
      | _, _ => defs := rfl
  rw [hred] at hz
  split at hz
  · exact hz
  · exact hz
  · rename_i hx _
    exact ite_trie_sub _ (fun _ _ h => singleton_sub hx h) hid hz
  · rename_i _ hy
    exact ite_trie_sub _ (fun _ _ h => singleton_sub hy h) hid hz
  · exact ite_trie_sub _ hid hemp hz
  · exact ite_trie_sub _ hemp hid hz
  · exact ite_trie_sub _ hemp hid hz
  · exact hz

private theorem addrCseFilterDefs_sub (defs : Trie DefFact) {sig rs : List Ty}
    (code : OpCode sig rs) (args : Tup (Arg VNat) sig) (z : Nat) (d : DefFact)
    (hz : (addrCseFilterDefs defs code args).find? z = some d) : defs.find? z = some d := by
  let idH : defs.find? z = some d → defs.find? z = some d := fun h => h
  have onAdd : ∀ t a, (addrCseFilterDefs defs (.add t) a).find? z = some d →
      defs.find? z = some d := by
    intro t a h
    cases t with
    | bits n =>
      rcases a with ⟨a, b, ⟨⟩⟩
      by_cases hn : n = 64
      · subst hn
        cases a with
        | imm _ => exact h
        | var x =>
          cases b with
          | imm _ => exact h
          | var y => exact addrCseFilterDefs_add_sub defs x y z d h
      · have hnf : (!Nat.beq n 64) = true := by
          cases hb : Nat.beq n 64
          · rfl
          · exact absurd (Nat.beq_eq.mp hb) hn
        dsimp only [addrCseFilterDefs] at h; rw [ite_eq_left hnf] at h; exact h
    | _ => exact h
  have onShl : ∀ t a, (addrCseFilterDefs defs (.shl t) a).find? z = some d →
      defs.find? z = some d := by
    intro t a h
    cases t with
    | bits n =>
      rcases a with ⟨a, b, ⟨⟩⟩
      by_cases hn : n = 64
      · subst hn
        cases a with
        | imm _ => exact h
        | var x =>
          cases b with
          | var _ => exact h
          | imm k =>
            have hred : addrCseFilterDefs defs (.shl (.bits 64)) (.var x, .imm k, ()) =
                match defs.find? x with
                | some (.addImm64 _ d) => if d != 0#64 then .empty else defs
                | _ => defs := rfl
            rw [hred] at h
            split at h
            · exact ite_trie_sub _ (fun _ _ e => by cases e) (fun _ _ e => e) h
            · exact h
      · have hnf : (!Nat.beq n 64) = true := by
          cases hb : Nat.beq n 64
          · rfl
          · exact absurd (Nat.beq_eq.mp hb) hn
        dsimp only [addrCseFilterDefs] at h; rw [ite_eq_left hnf] at h; exact h
    | _ => exact h
  exact @OpCode.casesOn
    (fun sig _ c => ∀ a, (addrCseFilterDefs defs c a).find? z = some d → defs.find? z = some d)
    _ _ code
    (fun _ _ => idH) onAdd (fun _ _ => idH) (fun _ _ => idH) (fun _ _ => idH)
    (fun _ _ => idH) (fun _ _ => idH) (fun _ _ => idH) (fun _ _ => idH) (fun _ _ _ => idH)
    onShl (fun _ _ => idH) (fun _ _ => idH) (fun _ _ => idH) (fun _ _ => idH)
    (fun _ _ => idH) (fun _ _ => idH) (fun _ _ => idH) (fun _ _ => idH) (fun _ _ => idH)
    (fun _ _ => idH) (fun _ _ => idH) (fun _ _ => idH) (fun _ _ _ _ _ => idH) (fun _ _ => idH)
    (fun _ _ _ _ => idH) (fun _ _ _ => idH) (fun _ _ _ => idH) (fun _ _ _ => idH)
    (fun _ _ => idH) (fun _ _ => idH) (fun _ _ => idH) (fun _ _ => idH) (fun _ _ => idH)
    (fun _ _ => idH) (fun _ _ => idH) (fun _ _ => idH) (fun _ _ => idH) (fun _ _ => idH)
    (fun _ _ => idH) (fun _ _ => idH) (fun _ _ => idH) (fun _ _ _ => idH) (fun _ _ _ => idH)
    (fun _ _ _ _ => idH) (fun _ _ _ => idH) (fun _ _ => idH) (fun _ _ _ => idH)
    (fun _ _ _ => idH) (fun _ => idH) (fun _ => idH) (fun _ => idH) (fun _ _ _ => idH)
    (fun _ _ => idH) (fun _ _ _ => idH) (fun _ _ _ _ => idH) (fun _ _ _ _ => idH)
    (fun _ _ _ => idH) (fun _ _ _ => idH) (fun _ _ => idH) (fun _ _ => idH) (fun _ _ => idH)
    (fun _ _ => idH) (fun _ _ => idH) (fun _ _ => idH) (fun _ _ => idH) (fun _ _ => idH)
    (fun _ _ _ _ _ => idH) (fun _ _ _ => idH) (fun _ _ _ => idH) (fun _ _ _ => idH)
    (fun _ _ _ => idH) (fun _ _ _ => idH) (fun _ _ _ => idH) (fun _ _ => idH)
    (fun _ _ => idH) args hz

private theorem recordDefC_ok_app {G : VCtx} {cse : Bool} {defs : Trie DefFact}
    (hdefs : ∀ x d, defs.find? x = some d → DefOk G x d) {sig rs : List Ty}
    {code : OpCode sig rs} {args : Tup (Arg VNat) sig} {df : DefFact}
    (hd : recordDefC cse defs code args = some df) :
    ∃ defs' : Trie DefFact, (∀ x d, defs'.find? x = some d → DefOk G x d) ∧
      recordDef defs' code args = some df := by
  dsimp only [recordDefC] at hd
  cases cse with
  | false => rw [ite_eq_right Bool.false_ne_true] at hd; exact ⟨defs, hdefs, hd⟩
  | true =>
    rw [ite_eq_left rfl] at hd
    cases hhit : addrCseHit defs code args with
    | true => rw [hhit, ite_eq_left rfl] at hd; exact ⟨.empty, (fun _ _ h => nomatch h), hd⟩
    | false =>
      rw [hhit, ite_eq_right Bool.false_ne_true] at hd
      exact ⟨addrCseFilterDefs defs code args,
        fun z d hz => hdefs z d (addrCseFilterDefs_sub defs code args z d hz), hd⟩

public theorem wp_recordDefC {G : VCtx} {nv : Nat} {cse : Bool} {defs : Trie DefFact}
    (hdefs : ∀ x d, defs.find? x = some d → DefOk G x d) {sig rs : List Ty}
    {code : OpCode sig rs} {args₁ : Tup (Arg Val) sig} {args : Tup (Arg VNat) sig}
    (hrel : TRel (ArgRel G) args₁ args) (hlt : ∀ p ∈ G, p.2.2 < nv) {P : Tup Val rs → Prop}
    (hwp : code.wp (vals args₁) P) {df : DefFact}
    (hd : recordDefC cse defs code args = some df) :
    code.wp (vals args₁) (fun rvs => P rvs ∧
      0 < rs.length ∧ DefOk (Tup.zip rvs (Tup.levels rs nv) ++ G) nv df) :=
  let ⟨_, hok, hd'⟩ := recordDefC_ok_app hdefs hd
  wp_recordDef hok hrel hlt hwp hd'

public theorem recordDefC_elide_ok {G : VCtx} {nv : Nat} {cse : Bool} {defs : Trie DefFact}
    (hdefs : ∀ x d, defs.find? x = some d → DefOk G x d) {sig rs : List Ty}
    {code : OpCode sig rs} {args₁ : Tup (Arg Val) sig} {args : Tup (Arg VNat) sig}
    (hrel : TRel (ArgRel G) args₁ args) (hlt : ∀ p ∈ G, p.2.2 < nv) {P : Tup Val rs → Prop}
    (hwp : code.wp (vals args₁) P) {df : DefFact}
    (hd : recordDefC cse defs code args = some df) :
    ∃ (w : Nat) (_h : rs = [.bits w]) (rvs : Tup Val rs), P rvs ∧
      DefOk (Tup.zip rvs (Tup.levels rs nv) ++ G) nv df :=
  let ⟨_, hok, hd'⟩ := recordDefC_ok_app hdefs hd
  recordDef_elide_ok hok hrel hlt hwp hd'

private theorem recordDefVec_elim {I : Isa} {sig rs : List Ty} {code : OpCode sig rs}
    {args : Tup (Arg VNat) sig} {r : SlotWidth × BitVec 512}
    {M : (sig rs : List Ty) → OpCode sig rs → Tup (Arg VNat) sig → Prop}
    (hCopy : ∀ a b p, recordDefVec I (.copy (.pair a b)) p = some r →
      M _ _ (.copy (.pair a b)) p)
    (hDecl : ∀ a b p, recordDefVec I (.declassify (.pair a b)) p = some r →
      M _ _ (.declassify (.pair a b)) p)
    (hSplat : ∀ s a b p, recordDefVec I (.splat s (.pair a b)) p = some r →
      M _ _ (.splat s (.pair a b)) p)
    (hd : recordDefVec I code args = some r) : M sig rs code args := by
  let no {P : Prop} (h : (none : Option (SlotWidth × BitVec 512)) = some r) : P := nomatch h
  let tyPair (mk : (t : Ty) → OpCode [t] [t])
      (hP : ∀ a b p, recordDefVec I (mk (.pair a b)) p = some r → M _ _ (mk (.pair a b)) p)
      (hB : ∀ p, recordDefVec I (mk .bool) p = some r → M _ _ (mk .bool) p)
      (hN : ∀ n p, recordDefVec I (mk (.bits n)) p = some r → M _ _ (mk (.bits n)) p)
      (hF : ∀ f p, recordDefVec I (mk (.float f)) p = some r → M _ _ (mk (.float f)) p)
      (t : Ty) : ∀ p, recordDefVec I (mk t) p = some r → M _ _ (mk t) p :=
    Ty.casesOn (motive := fun t => ∀ p, recordDefVec I (mk t) p = some r → M _ _ (mk t) p)
      t hB hN hF hP
  let tySplat (s v : Ty) : ∀ p, recordDefVec I (.splat s v) p = some r → M _ _ (.splat s v) p :=
    Ty.casesOn
      (motive := fun v => ∀ p, recordDefVec I (.splat s v) p = some r → M _ _ (.splat s v) p)
      v (fun _ => no) (fun _ _ => no) (fun _ _ => no) (hSplat s)
  exact @OpCode.casesOn
    (fun sig rs c => ∀ p, recordDefVec I c p = some r → M sig rs c p) _ _ code
    (tyPair .copy hCopy (fun _ => no) (fun _ _ => no) (fun _ _ => no))
    (fun _ _ => no) (fun _ _ => no) (fun _ _ => no) (fun _ _ => no)
    (fun _ _ => no) (fun _ _ => no) (fun _ _ => no) (fun _ _ => no) (fun _ _ _ => no)
    (fun _ _ => no) (fun _ _ => no) (fun _ _ => no) (fun _ _ => no) (fun _ _ => no)
    (fun _ _ => no) (fun _ _ => no) (fun _ _ => no) (fun _ _ => no) (fun _ _ => no)
    (fun _ _ => no) (fun _ _ => no) (fun _ _ => no) (fun _ _ _ _ _ => no) (fun _ _ => no)
    (fun _ _ _ _ => no) (fun _ _ _ => no) (fun _ _ _ => no) (fun _ _ _ => no) (fun _ _ => no)
    (fun _ _ => no) (fun _ _ => no) (fun _ _ => no) (fun _ _ => no) (fun _ _ => no)
    (fun _ _ => no) (fun _ _ => no) (fun _ _ => no) (fun _ _ => no) (fun _ _ => no)
    (fun _ _ => no) (fun _ _ => no) (fun _ _ _ => no) (fun _ _ _ => no) (fun _ _ _ _ => no)
    (fun _ _ _ => no) (fun _ _ => no) (fun _ _ _ => no) (fun _ _ _ => no) (fun _ => no)
    (fun _ => no) (fun _ => no) (fun _ _ _ => no) (fun _ _ => no) tySplat
    (fun _ _ _ _ => no) (fun _ _ _ _ => no) (fun _ _ _ => no) (fun _ _ _ => no)
    (fun _ _ => no) (fun _ _ => no) (fun _ _ => no) (fun _ _ => no) (fun _ _ => no)
    (fun _ _ => no) (fun _ _ => no) (fun _ _ => no) (fun _ _ _ _ _ => no) (fun _ _ _ => no)
    (fun _ _ _ => no) (fun _ _ _ => no) (fun _ _ _ => no) (fun _ _ _ => no) (fun _ _ _ => no)
    (fun _ _ => no)
    (tyPair .declassify hDecl (fun _ => no) (fun _ _ => no) (fun _ _ => no))
    args hd

private theorem vecWidth?_le {I : Isa} {a b : Ty} {sw : SlotWidth}
    (hw : vecWidth? I (.pair a b) = some sw) : (Ty.pair a b).size ≤ sw.bits := by
  dsimp only [vecWidth?] at hw
  cases hsw : I.vec.vecSlotWidth (.pair a b) with
  | none => rw [hsw] at hw; cases hw
  | some sw0 =>
    rw [hsw] at hw; dsimp only at hw
    obtain ⟨hb, rfl⟩ := ite_some_none_eq_some hw
    exact Nat.le_of_ble_eq_true hb

public theorem recordDefVec_elide_ok {I : Isa} {G : VCtx} {nv : Nat} {sig rs : List Ty}
    {code : OpCode sig rs} {args₁ : Tup (Arg Val) sig} {args : Tup (Arg VNat) sig}
    (hrel : TRel (ArgRel G) args₁ args) (hlt : ∀ p ∈ G, p.2.2 < nv) {P : Tup Val rs → Prop}
    (hwp : code.wp (vals args₁) P) {w : SlotWidth} {c512 : BitVec 512}
    (hd : recordDefVec I code args = some (w, c512)) :
    ∃ (a b : Ty) (_h : rs = [.pair a b]) (rvs : Tup Val rs),
      vecWidth? I (.pair a b) = some w ∧ P rvs ∧
      DefOk (Tup.zip rvs (Tup.levels rs nv) ++ G) nv (.vecConst w c512) := by
  refine recordDefVec_elim
    (M := fun sig rs code args => ∀ {args₁} (_ : TRel (ArgRel G) args₁ args)
      {P : Tup Val rs → Prop} (_ : code.wp (vals args₁) P),
      ∃ (a b : Ty) (_h : rs = [.pair a b]) (rvs : Tup Val rs),
        vecWidth? I (.pair a b) = some w ∧ P rvs ∧
        DefOk (Tup.zip rvs (Tup.levels rs nv) ++ G) nv (.vecConst w c512))
    ?_ ?_ ?_ hd hrel hwp
  · intro a b p hd args₁ hrel P hwp
    rcases p with ⟨a0, ⟨⟩⟩; cases a0 with | var _ => cases hd | imm c =>
    rcases hrel with _ | ⟨h1, -⟩; cases h1
    dsimp only [recordDefVec] at hd
    obtain ⟨w', hw, heq⟩ := Option.map_eq_some_iff.mp hd
    rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
    dsimp only [OpCode.wp, vals, Arg.val] at hwp
    refine ⟨a, b, rfl, (c, ()), hw, hwp, fun t' v' hm => ?_⟩
    dsimp only [Tup.zip, Tup.levels, List.cons_append, List.nil_append] at hm
    cases mem_cons_top hlt hm; exact ⟨vecWidth?_le hw, rfl⟩
  · intro a b p hd args₁ hrel P hwp
    rcases p with ⟨a0, ⟨⟩⟩; cases a0 with | var _ => cases hd | imm c =>
    rcases hrel with _ | ⟨h1, -⟩; cases h1
    dsimp only [recordDefVec] at hd
    obtain ⟨w', hw, heq⟩ := Option.map_eq_some_iff.mp hd
    rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
    dsimp only [OpCode.wp, vals, Arg.val] at hwp
    refine ⟨a, b, rfl, (c, ()), hw, hwp, fun t' v' hm => ?_⟩
    dsimp only [Tup.zip, Tup.levels, List.cons_append, List.nil_append] at hm
    cases mem_cons_top hlt hm; exact ⟨vecWidth?_le hw, rfl⟩
  · intro s a b p hd args₁ hrel P hwp
    rcases p with ⟨a0, ⟨⟩⟩; cases a0 with | var _ => cases hd | imm cs =>
    rcases hrel with _ | ⟨h1, -⟩; cases h1
    dsimp only [recordDefVec] at hd
    obtain ⟨w', hw, heq⟩ := Option.map_eq_some_iff.mp hd
    rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
    dsimp only [OpCode.wp, vals, Arg.val] at hwp
    refine ⟨a, b, rfl, (evalSplat s (.pair a b) cs, ()), hw, hwp, fun t' v' hm => ?_⟩
    dsimp only [Tup.zip, Tup.levels, List.cons_append, List.nil_append] at hm
    cases mem_cons_top hlt hm; exact ⟨vecWidth?_le hw, rfl⟩

private theorem trel_abiHolds_vzero {T : Target} {s s' : T.mach.MData}
    (hkg : ∀ r, T.mach.getGpr s' r = T.mach.getGpr s r)
    (hlow : ∀ vr, (T.mach.getVec s' vr).setWidth 128 = (T.mach.getVec s vr).setWidth 128)
    {ts : List Ty} {locs : Tup (AbiReg T.Reg T.VReg) ts} {xs : Tup Val ts}
    (h128 : abiVecs128Ok ts = true) (hr : TRel (T.mach.AbiHolds s) locs xs) :
    TRel (T.mach.AbiHolds s') locs xs := by
  induction hr with
  | nil => exact .nil
  | cons h1 _ ih =>
    dsimp only [abiVecs128Ok] at h128
    simp only [List.all_cons, Bool.and_eq_true, Nat.ble_eq] at h128
    refine .cons ?_ (ih h128.2)
    rename_i t _ loc _ _ _ _
    cases loc with
    | gpr r => dsimp only [Machine.AbiHolds] at h1 ⊢; rwa [hkg r]
    | vec vr =>
      dsimp only [Machine.AbiHolds, VecHolds] at h1 ⊢
      refine ⟨h1.1, ?_⟩
      have hsw : ∀ bv : BitVec 512, bv.setWidth t.size = (bv.setWidth 128).setWidth t.size := by
        intro bv; apply BitVec.eq_of_getLsbD_eq; intro i hi
        simp only [BitVec.getLsbD_setWidth, hi, Nat.lt_of_lt_of_le hi h128.1,
          decide_true, Bool.true_and]
      rw [hsw (T.mach.getVec s' vr), hlow vr, ← hsw (T.mach.getVec s vr), h1.2]

private theorem cond_vzero_abi_ok {T : Target} {host : T.mach.Host} {usesYmm : Bool}
    {ts : List Ty} {locs : Tup (AbiReg T.Reg T.VReg) ts} {xs : Tup Val ts} {k : Nat}
    {s : T.mach.MData} {post : T.mach.State → Prop} (vz? : Option (List T.Directive))
    (hspec : ∀ {vz}, vz? = some vz → ∃ vClob,
      T.mach.FallsTo T.gpr.condReads host k vz [] vClob FlagMask.none s
        (fun s' => (∀ vr, (T.mach.getVec s' vr).setWidth 128 =
          (T.mach.getVec s vr).setWidth 128) ∧ T.mach.mem s' = T.mach.mem s) post)
    (hc : (if usesYmm && abiVecs128Ok ts then vz?.getD [] else []).IsInfixAt (T.mach.prog host) k)
    (hab : TRel (T.mach.AbiHolds s) locs xs)
    (kont : ∀ s', TRel (T.mach.AbiHolds s') locs xs →
      (∀ r, T.mach.getGpr s' r = T.mach.getGpr s r) → T.mach.mem s' = T.mach.mem s →
      T.mach.Run host
        (k + (if usesYmm && abiVecs128Ok ts then vz?.getD [] else []).length) s' post) :
    T.mach.Run host k s post := by
  cases hdo : usesYmm && abiVecs128Ok ts with
  | false =>
    simpa only [hdo, Bool.false_eq_true, ↓reduceIte, List.length_nil, Nat.add_zero] using
      kont s hab (fun _ => rfl) rfl
  | true =>
    have h128 : abiVecs128Ok ts = true := (Bool.and_eq_true _ _).mp hdo |>.2
    cases hvz : vz? with
    | none =>
      simpa only [hdo, hvz, ↓reduceIte, Option.getD_none, List.length_nil, Nat.add_zero] using
        kont s hab (fun _ => rfl) rfl
    | some vz =>
      obtain ⟨_, hft⟩ := hspec hvz
      refine hft (by simpa only [hdo, hvz, ↓reduceIte, Option.getD_some] using hc)
        fun s' ⟨hlow, hmem⟩ hfr => ?_
      simpa only [hdo, hvz, ↓reduceIte, Option.getD_some] using
        kont s' (trel_abiHolds_vzero (fun r => hfr.1 r List.not_mem_nil) hlow h128 hab)
          (fun r => hfr.1 r List.not_mem_nil) hmem

/-- Conditional `vzeroupper` preserves all GPRs, memory, and `≤ 128`-bit ABI register holdings. -/
public theorem vzero_abi_ok {T : Target} {host : T.mach.Host} {usesYmm : Bool} {ts : List Ty}
    {locs : Tup (AbiReg T.Reg T.VReg) ts} {xs : Tup Val ts} {k : Nat} {s : T.mach.MData}
    {post : T.mach.State → Prop}
    (hc : (T.frame.preCallVzero (usesYmm && abiVecs128Ok ts)).IsInfixAt (T.mach.prog host) k)
    (hab : TRel (T.mach.AbiHolds s) locs xs)
    (kont : ∀ s', TRel (T.mach.AbiHolds s') locs xs →
      (∀ r, T.mach.getGpr s' r = T.mach.getGpr s r) → T.mach.mem s' = T.mach.mem s →
      T.mach.Run host (k + (T.frame.preCallVzero (usesYmm && abiVecs128Ok ts)).length) s' post) :
    T.mach.Run host k s post :=
  cond_vzero_abi_ok T.frame.preCallVzero?
    (fun hvz => let ⟨vClob, h⟩ := T.frameSpec.spec.preCallVzero_spec hvz; ⟨vClob, h⟩) hc hab kont

/-- Conditional epilogue `vzeroupper` preserves all GPRs, memory, and `≤ 128`-bit ABI holdings. -/
public theorem epilogue_vzero_abi_ok {T : Target} {host : T.mach.Host} {usesYmm : Bool}
    {ts : List Ty} {locs : Tup (AbiReg T.Reg T.VReg) ts} {xs : Tup Val ts} {k : Nat}
    {s : T.mach.MData} {post : T.mach.State → Prop}
    (hc : (T.frame.epilogueVzero (usesYmm && abiVecs128Ok ts)).IsInfixAt (T.mach.prog host) k)
    (hab : TRel (T.mach.AbiHolds s) locs xs)
    (kont : ∀ s', TRel (T.mach.AbiHolds s') locs xs →
      (∀ r, T.mach.getGpr s' r = T.mach.getGpr s r) → T.mach.mem s' = T.mach.mem s →
      T.mach.Run host (k + (T.frame.epilogueVzero (usesYmm && abiVecs128Ok ts)).length) s' post) :
    T.mach.Run host k s post :=
  cond_vzero_abi_ok T.frame.epilogueVzero?
    (fun hvz => let ⟨vClob, h⟩ := T.frameSpec.spec.epilogueVzero_spec hvz; ⟨vClob, h⟩) hc hab kont

end Rega
end LeanQbe.T
