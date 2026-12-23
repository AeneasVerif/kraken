module

public import KrakenASL.Proofs.Wp
public import KrakenASL.Asl.Env
import all Kraken.Mem

/-! # Bytes and words

The spec assembles a misaligned load byte by byte, writing byte `k` into bits `8k` to `8k + 7` of
the result (`Bits.setSlice`), and splits a misaligned store into the bytes `value[8k +: 8]`. Kraken
reads and writes the whole little-endian byte list at once (`Mem.loadInt`, `Mem.storeInt`). These
lemmas relate the two, and the loops (`forIn`) the spec runs them in. -/

@[expose] public section

namespace KrakenASL.Proofs

open KrakenASL KrakenASL.Asl

theorem Nat.ofBytes_append_single (l : List UInt8) (b : UInt8) :
    Nat.ofBytes (l ++ [b]) = Nat.ofBytes l + b.toNat * 256 ^ l.length := by
  induction l with
  | nil => simp [Nat.ofBytes]
  | cons a l ih =>
    simp only [Nat.ofBytes, List.cons_append, List.foldr_cons, List.length_cons] at ih ⊢
    rw [ih, Nat.pow_succ, Nat.add_mul, Nat.mul_assoc]
    omega

theorem Nat.ofBytes_lt (l : List UInt8) : Nat.ofBytes l < 256 ^ l.length := by
  induction l with
  | nil => simp [Nat.ofBytes]
  | cons a l ih =>
    simp only [Nat.ofBytes, List.foldr_cons, List.length_cons] at ih ⊢
    have := a.toNat_lt
    rw [Nat.pow_succ]
    have : (List.foldr (fun b acc => acc * 256 + b.toNat) 0 l) * 256 + 256 ≤ 256 ^ l.length * 256 := by
      have := Nat.mul_le_mul_right 256 (Nat.succ_le_of_lt ih)
      simpa [Nat.succ_mul] using this
    omega

theorem pow256 (k : Nat) : 256 ^ k = 2 ^ (8 * k) := by
  rw [Nat.pow_mul]

/-- Writing byte `l.length` of a value whose low bytes are `l` (and the rest zero). -/
theorem setSlice_byte (N : Nat) (l : List UInt8) (b : UInt8) (hk : 8 * (l.length + 1) ≤ N) :
    (BitVec.ofNat N (Nat.ofBytes l) &&& ~~~((BitVec.allOnes 8).setWidth N <<< (8 * l.length))) |||
        ((b.toBitVec.setWidth 8).setWidth N <<< (8 * l.length)) =
      BitVec.ofNat N (Nat.ofBytes (l ++ [b])) := by
  have hl := Nat.ofBytes_lt l
  rw [pow256] at hl
  have hpN : 2 ^ (8 * l.length) * 256 ≤ 2 ^ N := by
    rw [show (256 : Nat) = 2 ^ 8 from rfl, ← Nat.pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have hb := b.toNat_lt
  have hx : BitVec.ofNat N (Nat.ofBytes l) &&& ~~~((BitVec.allOnes 8).setWidth N <<< (8 * l.length)) =
      BitVec.ofNat N (Nat.ofBytes l) := by
    ext j hj
    simp only [BitVec.getElem_and, BitVec.getElem_not, BitVec.getElem_shiftLeft,
      BitVec.getElem_setWidth, BitVec.getLsbD_allOnes]
    by_cases h1 : j < 8 * l.length
    · simp [h1]
    · have : (Nat.ofBytes l).testBit j = false :=
        Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hl (Nat.pow_le_pow_right (by decide) (by omega)))
      simp [BitVec.getElem_eq_testBit_toNat, BitVec.toNat_ofNat, Nat.testBit_mod_two_pow, this]
  rw [hx]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_or, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    BitVec.toNat_setWidth, BitVec.toNat_setWidth, Nat.ofBytes_append_single, pow256]
  have hs : (b.toBitVec.toNat % 2 ^ 8) % 2 ^ N = b.toNat := by
    have : b.toNat < 2 ^ N := Nat.lt_of_lt_of_le hb (by
      have := Nat.one_le_two_pow (n := 8 * l.length); omega)
    rw [Nat.mod_eq_of_lt b.toBitVec.isLt]; exact Nat.mod_eq_of_lt this
  rw [hs, Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le hl (by
      have := Nat.one_le_two_pow (n := 8 * l.length); omega))]
  have hlt : b.toNat <<< (8 * l.length) < 2 ^ N := by
    rw [Nat.shiftLeft_eq]
    exact Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right hb (Nat.two_pow_pos _)) (by
      rw [Nat.mul_comm]; exact hpN)
  rw [Nat.mod_eq_of_lt hlt, Nat.mod_eq_of_lt (by
    have := Nat.mul_lt_mul_of_pos_right hb (Nat.two_pow_pos (8 * l.length))
    calc Nat.ofBytes l + b.toNat * 2 ^ (8 * l.length)
        < 2 ^ (8 * l.length) + b.toNat * 2 ^ (8 * l.length) := by omega
      _ = (b.toNat + 1) * 2 ^ (8 * l.length) := by rw [Nat.add_mul, Nat.one_mul]; omega
      _ ≤ 256 * 2 ^ (8 * l.length) := Nat.mul_le_mul_right _ (by simp at hb; omega)
      _ ≤ 2 ^ N := by rw [Nat.mul_comm]; exact hpN)]
  rw [Nat.or_comm, ← Nat.shiftLeft_add_eq_or_of_lt hl, Nat.shiftLeft_eq]
  omega

/-! ## Loops -/

/-- A loop each of whose iterations returns normally, without changing the state. -/
theorem forIn_run {σ ε β γ} (s : σ) (I : β → Prop) (g : γ → β → β) (body : γ → β → M σ ε (ForInStep β))
    (l : List γ) (init : β) (h0 : I init) (hI : ∀ i ∈ l, ∀ v, I v → I (g i v))
    (hb : ∀ i ∈ l, ∀ v, I v → (body i v).run s = .ok (.yield (g i v), s)) :
    (forIn l init body).run s = .ok (l.foldl (fun v i => g i v) init, s) := by
  induction l generalizing init with
  | nil => rfl
  | cons a l ih =>
    rw [List.forIn_cons, bind_run, hb a (List.mem_cons_self ..) init h0, Outcome.ok_bind']
    exact ih (g a init) (hI a (List.mem_cons_self ..) init h0)
      (fun i hi => hI i (List.mem_cons_of_mem _ hi)) (fun i hi => hb i (List.mem_cons_of_mem _ hi))

/-- A loop with no value that changes the state by `st` at each iteration. -/
theorem forIn_unit_run {σ ε γ} (I : σ → Prop) (st : γ → σ → σ)
    (body : γ → PUnit → M σ ε (ForInStep PUnit)) (l : List γ) (s0 : σ) (h0 : I s0)
    (hI : ∀ i ∈ l, ∀ s, I s → I (st i s))
    (hb : ∀ i ∈ l, ∀ s, I s → (body i ⟨⟩).run s = .ok (.yield ⟨⟩, st i s)) :
    (forIn l PUnit.unit body).run s0 = .ok (⟨⟩, l.foldl (fun s i => st i s) s0) := by
  induction l generalizing s0 with
  | nil => rfl
  | cons a l ih =>
    rw [List.forIn_cons, bind_run, hb a (List.mem_cons_self ..) s0 h0, Outcome.ok_bind']
    exact ih (st a s0) (hI a (List.mem_cons_self ..) s0 h0)
      (fun i hi => hI i (List.mem_cons_of_mem _ hi)) (fun i hi => hb i (List.mem_cons_of_mem _ hi))

/-- A loop each iteration of which either steps normally (where `P` holds of its index) or has a
faulting behaviour (where it does not) has a faulting behaviour if `P` fails somewhere. -/
theorem forIn_bad {σ β γ} (I : β → σ → Prop) (P : γ → Prop) (g : γ → β → β) (st : γ → σ → σ)
    (body : γ → β → M σ Spec.Exn (ForInStep β)) (l : List γ) (init : β) (s0 : σ) (h0 : I init s0)
    (hI : ∀ i ∈ l, ∀ v s, I v s → P i → I (g i v) (st i s))
    (hok : ∀ i ∈ l, ∀ v s, I v s → P i → (body i v).run s = .ok (.yield (g i v), st i s))
    (hbad : ∀ i ∈ l, ∀ v s, I v s → ¬ P i → ((body i v).run s).Bad)
    (hex : ∃ i ∈ l, ¬ P i) : ((forIn l init body).run s0).Bad := by
  induction l generalizing init s0 with
  | nil => obtain ⟨i, hi, -⟩ := hex; cases hi
  | cons a l ih =>
    rw [List.forIn_cons, bind_run]
    by_cases hP : P a
    · rw [hok a (List.mem_cons_self ..) init s0 h0 hP, Outcome.ok_bind']
      obtain ⟨i, hi, hn⟩ := hex
      rcases List.mem_cons.mp hi with rfl | hi'
      · exact absurd hP hn
      exact ih (g a init) (st a s0) (hI a (List.mem_cons_self ..) init s0 h0 hP)
        (fun i hi => hI i (List.mem_cons_of_mem _ hi)) (fun i hi => hok i (List.mem_cons_of_mem _ hi))
        (fun i hi => hbad i (List.mem_cons_of_mem _ hi)) ⟨i, hi', hn⟩
    · exact Outcome.Bad_bind_left _ _ (hbad a (List.mem_cons_self ..) init s0 h0 hP)

/-! ## Kraken's memory, byte by byte -/

theorem mapM_map_range {α} (f : Nat → Option α) (n : Nat) (bs : List α)
    (h : ((List.range n).map f).mapM id = some bs) : bs.length = n ∧ ∀ i < n, f i = bs[i]? := by
  induction n generalizing bs with
  | zero => simp at h; subst h; simp
  | succ n ih =>
    rw [List.range_succ, List.map_append, List.mapM_append] at h
    cases h1 : ((List.range n).map f).mapM id with
    | none => simp [h1] at h
    | some bs1 =>
      cases h2 : f n with
      | none => simp [h1, h2] at h
      | some b =>
        simp [h1, h2] at h
        subst h
        obtain ⟨hl, hg⟩ := ih bs1 h1
        refine ⟨by simp [hl], fun i hi => ?_⟩
        by_cases hin : i < n
        · rw [hg i hin, List.getElem?_append_left (by omega)]
        · obtain rfl : i = n := by omega
          rw [h2, List.getElem?_append_right (by omega)]; simp [hl]

theorem loadBytes_spec {m : Asl.Mem} {a : BitVec 64} {n : Nat} {bs : List UInt8}
    (h : m.loadBytes a n = some bs) :
    bs.length = n ∧ ∀ i (_ : i < n), m.get? (a + BitVec.ofNat 64 i) = bs[i]? := by
  unfold _root_.Mem.loadBytes at h
  exact mapM_map_range _ n bs h

theorem loadBytes_one {m : Asl.Mem} {a : BitVec 64} {b : UInt8} (hb : m.get? a = some b) :
    m.loadBytes a 1 = some [b] := by
  simp [_root_.Mem.loadBytes, -Std.ExtHashMap.get?_eq_getElem?, hb]

theorem mapped_of_loadBytes {m : Asl.Mem} {a : BitVec 64} {n : Nat} {bs : List UInt8}
    (h : m.loadBytes a n = some bs) : Asl.Mem.mapped m a n = true := by
  obtain ⟨hl, hg⟩ := loadBytes_spec h
  simp only [Asl.Mem.mapped, List.all_eq_true, List.mem_range]
  intro i hi
  rw [hg i hi]; simp [hl, hi]

theorem mapM_map_range_some {α} (f : Nat → Option α) (n : Nat) (h : ∀ i < n, (f i).isSome) :
    ∃ bs, ((List.range n).map f).mapM id = some bs := by
  induction n with
  | zero => exact ⟨[], rfl⟩
  | succ n ih =>
    obtain ⟨bs1, h1⟩ := ih (fun i hi => h i (by omega))
    obtain ⟨b, h2⟩ := Option.isSome_iff_exists.mp (h n (by omega))
    refine ⟨bs1 ++ [b], ?_⟩
    rw [List.range_succ, List.map_append, List.mapM_append]
    simp [h1, h2]

theorem loadBytes_of_mapped {m : Asl.Mem} {a : BitVec 64} {n : Nat}
    (h : Asl.Mem.mapped m a n = true) : ∃ bs, m.loadBytes a n = some bs := by
  unfold _root_.Mem.loadBytes
  simp only [Asl.Mem.mapped, List.all_eq_true, List.mem_range] at h
  exact mapM_map_range_some _ n h

/-! ## Assembling a value byte by byte -/

/-- `x[lo +: 8] = y` (`Bits.setSlice`), when the slice lies within `x`. -/
def setByte (x : Bits) (lo : Int) (y : Bits) : Bits :=
  ⟨x.w, (x.v &&& ~~~((BitVec.allOnes (8 : Int).toNat).setWidth x.w <<< lo.toNat)) |||
    ((y.v.setWidth (8 : Int).toNat).setWidth x.w <<< lo.toNat)⟩

theorem setSlice_run {σ ε} (s : σ) (x y : Bits) (lo : Int) (h : 0 ≤ lo ∧ lo + 8 ≤ x.w) :
    (Bits.setSlice x lo 8 y : M σ ε Bits).run s = .ok (setByte x lo y, s) := by
  simp only [Bits.setSlice, setByte]
  rw [ite_eq_left (show 0 ≤ lo ∧ 0 ≤ (8 : Int) ∧ lo + 8 ≤ x.w from ⟨h.1, by decide, h.2⟩)]; rfl

theorem setByte_step (N k : Nat) (l : List UInt8) (hl : l.length = k) (b : UInt8) (hk : 8 * (k + 1) ≤ N) :
    setByte ⟨N, BitVec.ofNat N (Nat.ofBytes l)⟩ ((k : Int) * 8) ⟨8, b.toBitVec⟩ =
      ⟨N, BitVec.ofNat N (Nat.ofBytes (l ++ [b]))⟩ := by
  subst hl
  have e : (((l.length : Nat) : Int) * 8).toNat = 8 * l.length := by omega
  simp only [setByte, e, Int.reduceToNat]
  rw [setSlice_byte N l b hk]

theorem take_succ_eq (bs : List UInt8) (k : Nat) (h : k < bs.length) :
    bs.take (k + 1) = bs.take k ++ [bs.getD k 0] := by
  rw [List.take_add_one, List.getElem?_eq_getElem h]
  simp [List.getD, List.getElem?_eq_getElem h]

theorem fold_setByte (N : Nat) (bs : List UInt8) (hN : 8 * bs.length ≤ N) (m : Nat)
    (hm : m + 1 ≤ bs.length) :
    (List.map (fun k => 1 + Int.ofNat k) (List.range m)).foldl
        (fun v i => setByte v (i * 8) ⟨8, (bs.getD i.toNat 0).toBitVec⟩)
        ⟨N, BitVec.ofNat N (Nat.ofBytes (bs.take 1))⟩ =
      ⟨N, BitVec.ofNat N (Nat.ofBytes (bs.take (m + 1)))⟩ := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [List.range_succ, List.map_append, List.foldl_append, ih (by omega)]
    simp only [List.map_cons, List.map_nil, List.foldl_cons, List.foldl_nil]
    have e1 : (1 + Int.ofNat m) = ((m + 1 : Nat) : Int) := by simp; omega
    have e2 : (1 + Int.ofNat m).toNat = m + 1 := by simp; omega
    rw [e2, e1, setByte_step N (m + 1) _ (by simp; omega) _ (by omega), take_succ_eq bs (m + 1) (by omega)]

/-- The spec's misaligned read: byte 0, then bytes `1` to `n - 1`, into a zero value of `N` bits. -/
theorem bytes_value (N : Nat) (bs : List UInt8) (hN : 8 * bs.length ≤ N) (h1 : 1 ≤ bs.length) :
    (List.map (fun k => 1 + Int.ofNat k) (List.range (bs.length - 1))).foldl
        (fun v i => setByte v (i * 8) ⟨8, (bs.getD i.toNat 0).toBitVec⟩)
        (setByte ⟨N, 0⟩ 0 ⟨8, (bs.getD 0 0).toBitVec⟩) =
      ⟨N, BitVec.ofNat N (Nat.ofBytes bs)⟩ := by
  have h0 := setByte_step N 0 [] rfl (bs.getD 0 0) (by omega)
  simp only [Int.natCast_zero, Int.zero_mul, List.nil_append] at h0
  rw [show (⟨N, 0⟩ : Bits) = ⟨N, BitVec.ofNat N (Nat.ofBytes [])⟩ from rfl, h0,
    show [bs.getD 0 0] = bs.take 1 by
      rw [show (1 : Nat) = 0 + 1 from rfl, take_succ_eq bs 0 (by omega)]; rfl,
    fold_setByte N bs hN _ (by omega), Nat.sub_add_cancel h1, List.take_length]

/-! ## Writing: the bytes of a value -/

theorem Int.toBytes_natCast (n y : Nat) : Int.toBytes n (y : Int) = Nat.toBytes n y := by
  induction n generalizing y with
  | zero => rfl
  | succ n ih =>
    simp only [Int.toBytes, Nat.toBytes]
    rw [show ((y : Int) / 256) = ((y / 256 : Nat) : Int) by omega, ih]
    congr 1

/-- Kraken stores a `w`-bit value as the little-endian bytes of its unsigned value. -/
theorem toBytes_toInt (n : Nat) (v : BitVec (8 * n)) :
    Int.toBytes n v.toInt = Nat.toBytes n v.toNat := by
  rw [← Int.toBytes_emod, ← Int.toBytes_natCast]
  congr 1
  simp only [Int.take]
  rw [BitVec.toInt_eq_toNat_cond]
  have := v.isLt
  have hp : ((2 ^ (8 * n) : Nat) : Int) = (2 : Int) ^ (8 * n) := by push_cast; rfl
  have hlt : (v.toNat : Int) < (2 : Int) ^ (8 * n) := by rw [← hp]; omega
  split
  · rw [Int.emod_eq_of_lt (by omega) hlt]
  · rw [hp, Int.sub_emod, Int.emod_self, Int.sub_zero, Int.emod_emod_of_dvd _ (Int.dvd_refl _),
      Int.emod_eq_of_lt (by omega) hlt]

theorem getElem_natToBytes (n y i : Nat) (hi : i < (Nat.toBytes n y).length) :
    (Nat.toBytes n y)[i] = UInt8.ofNat ((y >>> (8 * i)) % 256) := by
  induction n generalizing y i with
  | zero => simp [Nat.toBytes] at hi
  | succ n ih =>
    cases i with
    | zero => simp [Nat.toBytes, Nat.take]
    | succ i =>
      simp only [Nat.toBytes, List.getElem_cons_succ]
      rw [ih]
      congr 2
      rw [Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow, Nat.div_div_eq_div_mul,
        show 8 * (i + 1) = 8 + 8 * i by omega, Nat.pow_add]

/-- The bytes `KrakenMemWrite` stores are Kraken's. -/
theorem memWrite_bytes (k x : Nat) :
    (List.range k).map (fun i => UInt8.ofNat ((x >>> (8 * i)) % 256)) = Nat.toBytes k x := by
  apply List.ext_getElem (by simp [Nat.toBytes_length])
  intro i h1 h2
  rw [getElem_natToBytes]
  simp

/-! ## Writing: Kraken's memory -/

theorem storeBytes_append (m : Asl.Mem) (a : BitVec 64) (l1 l2 : List UInt8)
    (h : l1.length + l2.length ≤ 2 ^ 64) :
    m.storeBytes a (l1 ++ l2) = (m.storeBytes a l1).storeBytes (a + BitVec.ofNat 64 l1.length) l2 := by
  simp only [_root_.Mem.storeBytes]
  rw [List.At_append _ _ _ h]
  apply Std.ExtHashMap.ext_getElem?
  intro k
  simp only [Std.ExtHashMap.union_eq, Std.ExtHashMap.getElem?_union, Option.or_assoc]

theorem get?_storeBytes (m : Asl.Mem) (a : BitVec 64) (bs : List UInt8) (p : BitVec 64)
    (h : bs.length ≤ 2 ^ 64) :
    (m.storeBytes a bs).get? p = (bs[(p - a).toNat]?).or (m.get? p) := by
  simp only [_root_.Mem.storeBytes, Std.ExtHashMap.get?_eq_getElem?, Std.ExtHashMap.union_eq,
    Std.ExtHashMap.getElem?_union]
  rw [get?_At _ _ _ h]

theorem mapped_storeBytes (m : Asl.Mem) (a : BitVec 64) (bs : List UInt8) (b : BitVec 64) (n : Nat)
    (hbs : bs.length ≤ 2 ^ 64) (h : Asl.Mem.mapped m b n = true) :
    Asl.Mem.mapped (m.storeBytes a bs) b n = true := by
  simp only [Asl.Mem.mapped, List.all_eq_true, List.mem_range] at h ⊢
  intro i hi
  rw [get?_storeBytes _ _ _ _ hbs]
  have := h i hi
  cases h1 : bs[(b + BitVec.ofNat 64 i - a).toNat]? <;> simp_all

/-- Kraken's store of an integer is a store of its bytes. -/
theorem storeInt_eq_storeBytes (m : Asl.Mem) (a : BitVec 64) (n : Nat) (v : Int) :
    _root_.Mem.storeInt m a n v = m.storeBytes a (Int.toBytes n v) := by
  unfold _root_.Mem.storeInt; rfl

/-- An address mapped after a store was mapped before, or is one of the bytes stored. -/
theorem mem_storeBytes {m : Asl.Mem} {a p : BitVec 64} {bs : List UInt8}
    (h : p ∈ m.storeBytes a bs) : p ∈ m ∨ ∃ i < bs.length, p = a + BitVec.ofNat 64 i := by
  simp only [_root_.Mem.storeBytes, Std.ExtHashMap.union_eq, Std.ExtHashMap.mem_union_iff] at h
  rcases h with h | h
  · exact .inl h
  · exact .inr ((mem_At_iff bs a p).mp h)

/-- Storing one byte at a mapped address leaves the set of mapped addresses unchanged. -/
theorem isSome_storeBytes1 (m : Asl.Mem) (q : BitVec 64) (b : List UInt8) (hb : b.length = 1)
    (hq : (m.get? q).isSome = true) (p : BitVec 64) :
    ((m.storeBytes q b).get? p).isSome = (m.get? p).isSome := by
  rw [get?_storeBytes _ _ _ _ (by omega)]
  by_cases hpq : p = q
  · subst hpq
    match b, hb with
    | [x], _ =>
      simp only [BitVec.sub_self, BitVec.toNat_zero, List.getElem?_cons_zero, Option.some_or,
        Option.isSome_some, hq]
  · have hne : (p - q).toNat ≠ 0 := fun h0 => hpq (by bv_omega)
    have : b[(p - q).toNat]? = none := List.getElem?_eq_none (by omega)
    rw [this, Option.none_or]

end KrakenASL.Proofs
