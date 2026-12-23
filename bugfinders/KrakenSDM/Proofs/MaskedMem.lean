module
public import KrakenSDM.Proofs.Xmm
import all Kraken.Mem

open Kraken.X64
open KrakenSDM KrakenSDM.Spec
/-!
# EVEX masked vector memory accesses without a mask

Every EVEX load and store form reads and writes memory through `Masked_Vector_Mem_Read`/`Write`,
element by element under the opmask, with fault suppression: before the element accesses, the
lowest byte of the lowest unmasked element and the highest byte of the highest unmasked element are
translated. Kraken never masks: its EVEX instructions name `k0`, for which `Read_Mask` returns all
ones (`Read_Mask_zero`). With an all-ones mask, 32-bit elements and no broadcast, at each vector
length (16, 32 or 64 bytes: `c = 4, 8, 16` elements) the masked access behaves like Kraken's single
access of the whole vector:

- a load where Kraken's load succeeds returns its value and leaves the state alone
  (`Masked_Vector_Mem_Read_det`, `Masked_Vector_Mem_Read_det_rel`); where it fails, the spec faults
  (`Masked_Vector_Mem_Read_fault`, `_fault_rel`);
- a store where Kraken's load succeeds stores the vector's bytes (`wbytes`, which are Kraken's
  `storeInt` bytes by `wbytes_eq`) (`Masked_Vector_Mem_Write_det`, `_det_rel`); where it fails, the
  spec faults (`Masked_Vector_Mem_Write_fault`, `_fault_rel`);
- `vmovdqa32`'s alignment check (`Is_Linear_Aligned`, #GP) tests the address modulo the vector
  size (`Is_Linear_Aligned_run`).

As in the rest of the proofs, a fault is any non-return (`¬ All`), without its vector: the probe of
the first and last byte can raise #GP (non-canonical) and the element accesses #PF, where Kraken
reports a single kind of fault.
-/

@[expose] public section
namespace KrakenSDM.Spec

theorem ofBytes_append (xs ys : List UInt8) :
    Int.ofBytes (xs ++ ys) = Int.ofBytes xs + 2 ^ (8 * xs.length) * Int.ofBytes ys := by
  induction xs with
  | nil => simp [Int.ofBytes]
  | cons x xs ih =>
    simp only [List.cons_append, Int.ofBytes_cons, ih, List.length_cons]
    rw [show 8 * (xs.length + 1) = 8 * xs.length + 8 by omega, Int.pow_add]
    generalize (2 : Int) ^ (8 * xs.length) = P
    generalize Int.ofBytes ys = Y
    rw [show (2 : Int) ^ 8 = 256 from rfl, Int.add_mul, Int.mul_right_comm P 256 Y]
    omega

theorem setSlice_add (N lo w x c : Nat) (hx : x < 2 ^ lo) (hc : c < 2 ^ w) (hN : lo + w ≤ N) :
    Isa.setSlice ⟨N, BitVec.ofNat N x⟩ (lo : Int) (w : Int) ⟨w, BitVec.ofNat w c⟩ =
      ⟨N, BitVec.ofNat N (x + 2 ^ lo * c)⟩ := by
  simp only [Isa.setSlice_mk, Int.toNat_natCast, Bits.mk_inj]
  apply BitVec.eq_of_getLsbD_eq
  intro t ht
  have hor : x + 2 ^ lo * c = c <<< lo ||| x := by
    rw [Nat.shiftLeft_eq, Nat.mul_comm, ← Nat.shiftLeft_eq, Nat.add_comm]
    exact Nat.shiftLeft_add_eq_or_of_lt hx c
  rw [hor]
  simp only [BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_not, BitVec.getLsbD_shiftLeft,
    BitVec.getLsbD_setWidth, BitVec.getLsbD_allOnes, BitVec.getLsbD_ofNat, Nat.testBit_or,
    Nat.testBit_shiftLeft, ht, decide_true, Bool.true_and]
  by_cases h1 : t < lo
  · have : ¬ lo ≤ t := by omega
    simp [h1, this]
  · have hxt : x.testBit t = false :=
      Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hx (Nat.pow_le_pow_right (by decide) (by omega)))
    simp only [h1, hxt]
    by_cases h2 : t - lo < w
    · simp [h2, show lo ≤ t by omega]; omega
    · have hct : c.testBit (t - lo) = false :=
        Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hc (Nat.pow_le_pow_right (by decide) (by omega)))
      simp [h2, hct]

/-- Byte `4 * i` to `4 * i + 3` of `bs`, as the spec reads a 32-bit element. -/
def chunk32 (bs : List UInt8) (i : Nat) : Int := Int.ofBytes ((bs.drop (4 * i)).take 4)

theorem ofBytes_nat (bs : List UInt8) : Int.ofBytes bs = ((Int.ofBytes bs).toNat : Int) :=
  (Int.toNat_of_nonneg (Int.ofBytes_ge_zero bs)).symm

theorem ofBytes_lt2 (bs : List UInt8) : (Int.ofBytes bs).toNat < 2 ^ (8 * bs.length) := by
  have h1 := Int.ofBytes_lt bs
  have h0 := Int.ofBytes_ge_zero bs
  have : (256 : Int) ^ bs.length = ((2 ^ (8 * bs.length) : Nat) : Int) := by
    rw [Nat.pow_mul, Int.natCast_pow]; rfl
  omega

theorem fold_chunks_aux (bs : List UInt8) (c : Nat) (hlen : bs.length = 4 * c) :
    ∀ m, m ≤ c → ((List.range m).map (fun (j : Nat) => (0 : Int) + (j : Int))).foldl
      (fun b i => Isa.setSlice b (i * 32) 32 ⟨32, BitVec.ofInt 32 (chunk32 bs i.toNat)⟩) ⟨32 * c, 0⟩ =
      ⟨32 * c, BitVec.ofNat (32 * c) (Int.ofBytes (bs.take (4 * m))).toNat⟩
  | 0, _ => by simp [Int.ofBytes]
  | m + 1, hm => by
    rw [List.range_succ, List.map_append, List.foldl_append, fold_chunks_aux bs c hlen m (by omega)]
    simp only [List.map_cons, List.map_nil, List.foldl_cons, List.foldl_nil, Int.zero_add, Int.toNat_natCast]
    have htake : bs.take (4 * (m + 1)) = bs.take (4 * m) ++ (bs.drop (4 * m)).take 4 := by
      rw [show 4 * (m + 1) = 4 * m + 4 by omega, List.take_add]
    have hl1 : (bs.take (4 * m)).length = 4 * m := by simp; omega
    have hl2 : ((bs.drop (4 * m)).take 4).length = 4 := by simp; omega
    have hx := ofBytes_lt2 (bs.take (4 * m))
    have hc : (chunk32 bs m).toNat < 2 ^ 32 := by
      have := ofBytes_lt2 ((bs.drop (4 * m)).take 4); rw [hl2] at this; exact this
    rw [hl1] at hx
    have e1 : (m : Int) * 32 = ((32 * m : Nat) : Int) := by omega
    have e2 : BitVec.ofInt 32 (chunk32 bs m) = BitVec.ofNat 32 (chunk32 bs m).toNat := by
      have h0 : 0 ≤ chunk32 bs m := Int.ofBytes_ge_zero _
      obtain ⟨k, hk⟩ := Int.eq_ofNat_of_zero_le h0
      rw [hk, Int.toNat_natCast]; exact BitVec.ofInt_natCast _ _
    rw [e1, e2, show (32 : Int) = ((32 : Nat) : Int) from rfl,
      setSlice_add (32 * c) (32 * m) 32 _ _ (by rw [show 32 * m = 8 * (4 * m) by omega]; exact hx) hc (by omega)]
    rw [htake, ofBytes_append, hl1, Bits.mk_inj]
    congr 1
    rw [chunk32]
    have h0 := Int.ofBytes_ge_zero (bs.take (4 * m))
    have h0' := Int.ofBytes_ge_zero ((bs.drop (4 * m)).take 4)
    rw [show 8 * (4 * m) = 32 * m by omega]
    obtain ⟨x, hx⟩ := Int.eq_ofNat_of_zero_le h0
    obtain ⟨y, hy⟩ := Int.eq_ofNat_of_zero_le h0'
    rw [hx, hy, Int.toNat_natCast, Int.toNat_natCast,
      show (x : Int) + 2 ^ (32 * m) * (y : Int) = ((x + 2 ^ (32 * m) * y : Nat) : Int) by push_cast; rfl,
      Int.toNat_natCast]


theorem loadBytes_add (m : Mem 64) (a : BitVec 64) (p q : Nat) :
    m.loadBytes a (p + q) = (do let xs ← m.loadBytes a p; let ys ← m.loadBytes (a + BitVec.ofNat 64 p) q; pure (xs ++ ys)) := by
  simp only [Mem.loadBytes, List.range_add, List.map_append, List.map_map, List.mapM_append]
  have : ∀ i, a + BitVec.ofNat 64 (p + i) = a + BitVec.ofNat 64 p + BitVec.ofNat 64 i := by
    intro i; rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq; simp
  simp only [Function.comp_def, this]

theorem loadBytes_length (m : Mem 64) (a : BitVec 64) (n : Nat) (bs : List UInt8) (h : m.loadBytes a n = some bs) :
    bs.length = n := by
  have := (mapM_id_some _ _ h).1; simpa using this

/-- Bytes `j` to `j + k - 1` of a successful load are a successful load. -/
theorem loadBytes_sub (m : Mem 64) (a : BitVec 64) (n : Nat) (bs : List UInt8) (h : m.loadBytes a n = some bs)
    (j k : Nat) (hjk : j + k ≤ n) : m.loadBytes (a + BitVec.ofNat 64 j) k = some ((bs.drop j).take k) := by
  rw [show n = j + (k + (n - j - k)) by omega, loadBytes_add, loadBytes_add] at h
  cases h1 : m.loadBytes a j with
  | none => simp [h1] at h
  | some xs =>
    cases h2 : m.loadBytes (a + BitVec.ofNat 64 j) k with
    | none => simp [h1, h2] at h
    | some ys =>
      cases h3 : m.loadBytes (a + BitVec.ofNat 64 j + BitVec.ofNat 64 k) (n - j - k) with
      | none => simp [h1, h2, h3] at h
      | some zs =>
        simp only [h1, h2, h3, Option.bind_eq_bind, Option.bind_some, Option.pure_def, Option.some.injEq] at h
        subst h
        have := loadBytes_length _ _ _ _ h1
        have := loadBytes_length _ _ _ _ h2
        simp [*]

/-- A load of `4 * c` bytes succeeds if each of its `c` 4-byte pieces does. -/
theorem loadBytes_of_chunks (m : Mem 64) (a : BitVec 64) :
    ∀ c, (∀ j < c, ∃ bs, m.loadBytes (a + BitVec.ofNat 64 (4 * j)) 4 = some bs) → ∃ bs, m.loadBytes a (4 * c) = some bs
  | 0, _ => ⟨[], rfl⟩
  | c + 1, h => by
    obtain ⟨xs, hx⟩ := loadBytes_of_chunks m a c fun j hj => h j (by omega)
    obtain ⟨ys, hy⟩ := h c (by omega)
    refine ⟨xs ++ ys, ?_⟩
    rw [show 4 * (c + 1) = 4 * c + 4 by omega, loadBytes_add, hx]
    simp [hy]


/-- A loop whose every iteration returns `.yield (g i b)` and leaves the state alone. -/
theorem forIn_det {β} (σ : St) (g : Int → β → β) :
    ∀ (l : List Int) (b : β) (f : Int → β → M (ForInStep β)),
      (∀ i ∈ l, ∀ b, ((f i b).run σ).Det (.yield (g i b), σ)) →
      ((forIn l b f).run σ).Det (l.foldl (fun b i => g i b) b, σ)
  | [], b, f, _ => rfl
  | i :: l, b, f, hf => by
    rw [List.forIn_cons, run_bind]
    refine (hf i (by simp) b).bind_det ?_
    exact forIn_det σ g l (g i b) f fun j hj b => hf j (by simp [hj]) b

/-- A loop whose iterations either fault or yield and leave the state alone, and one of whose
iterations always faults, faults. -/
theorem forIn_fault {β} (σ : St) :
    ∀ (l : List Int) (b : β) (f : Int → β → M (ForInStep β)),
      (∀ i ∈ l, ∀ b, ((f i b).run σ).Ok (fun r => r.2 = σ ∧ ∃ b', r.1 = .yield b')) →
      (∃ i ∈ l, ∀ b (P : ForInStep β × St → Prop), ¬ ((f i b).run σ).All P) →
      ∀ P, ¬ ((forIn l b f).run σ).All P
  | [], b, f, _, ⟨i, hi, _⟩, _ => by simp at hi
  | i :: l, b, f, hf, ⟨j, hj, hbad⟩, P => by
    rw [List.forIn_cons, run_bind]
    by_cases hij : j = i
    · subst hij
      intro hall
      exact hbad b _ ((Outcome.All_bind _ _ _).mp hall)
    · have hj' : j ∈ l := by simpa [hij] using hj
      refine (hf i (by simp) b).not_all_bind fun r ⟨hr, b', hb'⟩ => ?_
      obtain ⟨s, τ⟩ := r
      simp only at hr hb'
      subst hb'; subst τ
      exact forIn_fault σ l b' f (fun k hk b => hf k (by simp [hk]) b) ⟨j, hj', hbad⟩ P


theorem ctz_allOnes (n : Nat) (hn : 0 < n) :
    Isa.Count_Trailing_Zero_Bits ⟨n, BitVec.allOnes n⟩ = 0 := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  simp [Isa.Count_Trailing_Zero_Bits, List.range_succ_eq_map]

theorem clz_allOnes (n : Nat) (hn : 0 < n) :
    Isa.Count_Leading_Zero_Bits ⟨n, BitVec.allOnes n⟩ = 0 := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  simp [Isa.Count_Leading_Zero_Bits, List.range_succ]

theorem slice_allOnes (lo w : Nat) (h : lo + w ≤ 64) :
    Sliceable.slice (Isa.All_Ones 64) (lo : Int) (w : Int) = ⟨w, BitVec.allOnes w⟩ := by
  simp only [Isa.All_Ones, Sliceable.slice_mk, Int.toNat_natCast, Bits.mk_inj]
  apply BitVec.eq_of_getLsbD_eq
  intro t ht
  simp [BitVec.getLsbD_ushiftRight, ht]
  rw [show (18446744073709551615#64) = BitVec.allOnes 64 from rfl, BitVec.getLsbD_allOnes]
  simp; omega

/-- The spec's probe of one byte (`Create_Logical_Address(…, 8)` and a translation) at a low
address returns, leaving the state alone. -/
theorem probe_bind {β} (σ : St) (h : Inv σ) (seg : Segment) (hseg : NullData seg) (x : BitVec 64) (hl : Low x)
    (K : Address_Translation × St → Outcome β) (P : β → Prop) (hK : ∀ q, q.2 = σ → (K q).All P) :
    (((Create_Logical_Address seg ⟨64, x⟩ 8).run σ).bind fun p =>
      ((Translate_Logical_To_Linear p.1 .Normal_Alignment).run p.2).bind K).All P := by
  refine (Create_Logical_Address_all σ seg ⟨64, x⟩ 1 (by decide)).bind_of fun p ⟨hp, hs, ho, hnb, hcpl⟩ => ?_
  rw [hp]
  refine (Translate_Logical_To_Linear_low σ h p.1 seg hseg x 1 (by decide) ⟨hs, ho, hnb, hcpl⟩ hl
    (by simpa using hl)).bind_of fun q hq => hK q hq.1

/-- Whatever the address, the probe faults or returns leaving the state alone. -/
theorem probe_not {β} (σ : St) (h : Inv σ) (seg : Segment) (hseg : NullData seg) (x : BitVec 64)
    (K : Address_Translation × St → Outcome β) (P : β → Prop) (hK : ∀ q, q.2 = σ → ¬ (K q).All P) :
    ¬ (((Create_Logical_Address seg ⟨64, x⟩ 8).run σ).bind fun p =>
      ((Translate_Logical_To_Linear p.1 .Normal_Alignment).run p.2).bind K).All P := by
  refine (Outcome.All.ok (Create_Logical_Address_all σ seg ⟨64, x⟩ 1 (by decide))).not_all_bind
    fun p ⟨hp, hs, ho, hnb, _⟩ => ?_
  rw [hp]
  exact (Translate_Logical_To_Linear_ok σ h p.1 seg hseg x 1 ⟨hs, ho, hnb⟩).not_all_bind fun q hq => hK q hq.1

theorem elem_addr (a : BitVec 64) (j : Nat) :
    (⟨64, a⟩ : Bits) + (j : Int) * 4 = ⟨64, a + BitVec.ofNat 64 (4 * j)⟩ := by
  show (⟨64, a + BitVec.ofInt 64 ((j : Int) * 4)⟩ : Bits) = _
  rw [show (j : Int) * 4 = ((4 * j : Nat) : Int) by omega, BitVec.ofInt_natCast]

private theorem ok_imp {α} {x : Outcome α} {P Q : α → Prop} (h : x.Ok P) (hpq : ∀ a, P a → Q a) : x.Ok Q := by
  induction x with
  | ok a => exact hpq a h
  | exc v => trivial
  | fail m => trivial
  | choose w k ih => exact fun v => ih v (h v)

/-- A 4-byte unaligned read where Kraken's load succeeds. -/
theorem read4_det (σ : St) (h : Inv σ) (seg : Segment) (hseg : NullData seg) (x : BitVec 64)
    (bs : List UInt8) (hbs : σ.mem.loadBytes x 4 = some bs) (hlow : ∀ y, y ∈ σ.mem → Low y) :
    ((Logical_Mem_Read seg ⟨64, x⟩ 32 .Memory_Read .Explicitly_Unaligned).run σ).Det
      (⟨32, BitVec.ofInt 32 (Int.ofBytes bs)⟩, σ) := by
  have hin := mem_of_loadBytes _ _ _ _ hbs
  have hload : Mem.loadInt σ.mem x 4 = some (Int.ofBytes bs) := by simp [Mem.loadInt, hbs]
  have hl0 : Low x := by simpa using hlow _ (hin 0 (by decide))
  rw [show (32 : Int) = ((4 : Nat) : Int) * 8 from rfl, Logical_Mem_Read_unaligned σ h seg hseg _ 4 (by decide)]
  exact Logical_Mem_Read_det_sz σ h seg hseg _ 4 (by decide) (by decide) .Memory_Read (by decide) _ hload hl0
    (hlow _ (hin 3 (by decide)))

/-- A 4-byte unaligned read faults or returns, leaving the state alone. -/
theorem read4_ok (σ : St) (h : Inv σ) (seg : Segment) (hseg : NullData seg) (x : BitVec 64)
    (hlow : ∀ y, y ∈ σ.mem → Low y) :
    ((Logical_Mem_Read seg ⟨64, x⟩ 32 .Memory_Read .Explicitly_Unaligned).run σ).Ok (fun r => r.2 = σ) := by
  cases hl : σ.mem.loadBytes x 4 with
  | some bs => exact ok_imp (read4_det σ h seg hseg x bs hl hlow).ok fun r hr => by rw [hr]
  | none =>
    rw [show (32 : Int) = ((4 : Nat) : Int) * 8 from rfl, Logical_Mem_Read_unaligned σ h seg hseg _ 4 (by decide)]
    exact ok_imp (Logical_Mem_Read_noret σ h seg hseg x 4 (by decide) _ (by simp [Mem.loadInt, hl])) fun _ => False.elim

/-- Element `j` of a masked read, where Kraken's load of the whole vector succeeds. -/
theorem elem_read_det (σ : St) (h : Inv σ) (seg : Segment) (hseg : NullData seg) (a : BitVec 64) (n : Nat)
    (bs : List UInt8) (hbs : σ.mem.loadBytes a n = some bs) (hlow : ∀ x, x ∈ σ.mem → Low x) (j : Nat)
    (hj : 4 * j + 4 ≤ n) :
    ((Logical_Mem_Read seg ((⟨64, a⟩ : Bits) + (j : Int) * 4) 32 .Memory_Read .Explicitly_Unaligned).run σ).Det
      (⟨32, BitVec.ofInt 32 (chunk32 bs j)⟩, σ) := by
  rw [elem_addr]
  exact read4_det σ h seg hseg _ _ (loadBytes_sub _ _ _ _ hbs (4 * j) 4 hj) hlow

/-- Element `j` of a masked read faults where Kraken's load of it fails. -/
theorem elem_read_fault (σ : St) (h : Inv σ) (seg : Segment) (hseg : NullData seg) (a : BitVec 64) (j : Nat)
    (hload : Mem.loadInt σ.mem (a + BitVec.ofNat 64 (4 * j)) 4 = none) (P : Bits × St → Prop) :
    ¬ ((Logical_Mem_Read seg ((⟨64, a⟩ : Bits) + (j : Int) * 4) 32 .Memory_Read .Explicitly_Unaligned).run σ).All P := by
  rw [elem_addr, show (32 : Int) = ((4 : Nat) : Int) * 8 from rfl, Logical_Mem_Read_unaligned σ h seg hseg _ 4 (by decide)]
  exact Logical_Mem_Read_fault σ h seg hseg _ 4 (by decide) _ hload P

theorem intRange_nat (c : Nat) : Isa.intRange 0 ((c : Int) - 1) = (List.range c).map (fun (j : Nat) => (0 : Int) + (j : Int)) := by
  simp only [Isa.intRange]; congr; omega

theorem zero_bits (c : Nat) : Isa.Zero (((4 * c : Nat) : Int) * 8) = ⟨32 * c, 0⟩ :=
  Bits.ext' _ _ (by omega) (by simp)

theorem loadBytes_some_iff (m : Mem 64) (y : BitVec 64) (k : Nat) :
    (∃ bs, m.loadBytes y k = some bs) ↔ ∀ i < k, y + BitVec.ofNat 64 i ∈ m := by
  constructor
  · rintro ⟨bs, hbs⟩; exact mem_of_loadBytes _ _ _ _ hbs
  · intro h
    induction k with
    | zero => exact ⟨[], rfl⟩
    | succ k ih =>
      obtain ⟨xs, hx⟩ := ih fun i hi => h i (by omega)
      have hk := h k (by omega)
      rw [Std.ExtHashMap.mem_iff_isSome_getElem?] at hk
      obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp hk
      refine ⟨xs ++ [b], ?_⟩
      rw [loadBytes_add, hx]
      simp [Mem.loadBytes, Std.ExtHashMap.get?_eq_getElem?, hb]

/-- A store where Kraken's load succeeds keeps the set of mapped addresses. -/
theorem mem_storeBytes (m : Mem 64) (a : BitVec 64) (bs : List UInt8)
    (hl : ∃ cs, m.loadBytes a bs.length = some cs) (x : BitVec 64) : x ∈ m.storeBytes a bs ↔ x ∈ m := by
  have hin := (loadBytes_some_iff _ _ _).mp hl
  rw [Mem.storeBytes, Std.ExtHashMap.union_eq, Std.ExtHashMap.mem_union_iff, mem_At_iff]
  constructor
  · rintro (h | ⟨j, hj, rfl⟩)
    · exact h
    · exact hin j hj
  · exact Or.inl

theorem storeBytes_append (m : Mem 64) (a : BitVec 64) (xs ys : List UInt8) (hlen : xs.length + ys.length ≤ 2 ^ 64) :
    (m.storeBytes a xs).storeBytes (a + BitVec.ofNat 64 xs.length) ys = m.storeBytes a (xs ++ ys) := by
  apply Std.ExtHashMap.ext_getElem?
  intro p
  simp only [Mem.storeBytes, Std.ExtHashMap.union_eq, Std.ExtHashMap.getElem?_union]
  rw [get?_At _ _ _ (by omega), get?_At _ _ _ (by omega), get?_At _ _ _ (by simp; omega)]
  have hd : (p - (a + BitVec.ofNat 64 xs.length)).toNat = ((p - a).toNat + 2 ^ 64 - xs.length) % 2 ^ 64 := by
    simp only [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat]
    omega
  rw [hd]
  generalize hD : (p - a).toNat = d
  have hdlt : d < 2 ^ 64 := by rw [← hD]; exact (p - a).isLt
  by_cases h1 : d < xs.length
  · have e : (d + 2 ^ 64 - xs.length) % 2 ^ 64 = d + 2 ^ 64 - xs.length := Nat.mod_eq_of_lt (by omega)
    rw [e, List.getElem?_eq_none (l := ys) (by omega), List.getElem?_append_left h1]
    simp
  · have e : (d + 2 ^ 64 - xs.length) % 2 ^ 64 = d - xs.length := by omega
    rw [e, List.getElem?_eq_none (l := xs) (by omega), List.getElem?_append_right (by omega)]
    cases ys[d - xs.length]? <;> simp

theorem wbytes_split (N : Nat) (v : BitVec N) (j : Nat) :
    wbytes (4 * (j + 1)) v = wbytes (4 * j) v ++ wbytes 4 ((v >>> (32 * j)).setWidth 32) := by
  simp only [wbytes]
  rw [show 4 * (j + 1) = 4 * j + 4 by omega, List.range_add, List.map_append, List.map_map]
  congr 1
  apply List.map_congr_left
  intro i hi
  rw [List.mem_range] at hi
  simp only [Function.comp_apply]
  apply UInt8.toNat_inj.mp
  simp only [BitVec.toNat_ushiftRight, BitVec.toNat_setWidth]
  rw [Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow,
    show 8 * (4 * j + i) = 32 * j + 8 * i by omega, Nat.pow_add, ← Nat.div_div_eq_div_mul]
  generalize v.toNat / 2 ^ (32 * j) = x
  rw [show 2 ^ 32 = 2 ^ (8 * i) * 2 ^ (32 - 8 * i) by rw [← Nat.pow_add]; congr 1; omega, Nat.mod_mul_right_div_self,
    show 2 ^ (32 - 8 * i) = 256 * 2 ^ (24 - 8 * i) by rw [show 32 - 8 * i = 8 + (24 - 8 * i) by omega, Nat.pow_add]]
  simp [Nat.mod_mul_right_mod]


theorem storeBytes_nil (m : Mem 64) (a : BitVec 64) : m.storeBytes a [] = m := by
  apply Std.ExtHashMap.ext_getElem?
  intro p
  simp only [Mem.storeBytes, Std.ExtHashMap.union_eq, Std.ExtHashMap.getElem?_union]
  rw [get?_At _ _ _ (by simp)]
  simp

theorem wbytes_length (n : Nat) {w} (v : BitVec w) : (wbytes n v).length = n := by simp [wbytes]

/-- A loop over `0, …, n-1` from state `S k` whose iteration `j` yields `B (j+1)` in state `S (j+1)`. -/
theorem forIn_range_det {β} (f : Int → β → M (ForInStep β)) (B : Nat → β) (S : Nat → St) :
    ∀ n k, (∀ j : Nat, k ≤ j → j < k + n → ((f (0 + (j : Int)) (B j)).run (S j)).Det (.yield (B (j + 1)), S (j + 1))) →
      ((forIn ((List.range' k n).map (fun (j : Nat) => (0 : Int) + (j : Int))) (B k) f).run (S k)).Det (B (k + n), S (k + n))
  | 0, k, _ => rfl
  | n + 1, k, hf => by
    rw [List.range'_succ, List.map_cons, List.forIn_cons, run_bind]
    refine (hf k (Nat.le_refl k) (by omega)).bind_det ?_
    rw [show k + (n + 1) = (k + 1) + n by omega]
    exact forIn_range_det f B S n (k + 1) fun j hj hj' => hf j (by omega) (by omega)

/-- A loop whose iterations, from a state satisfying `R`, fault or yield in a state satisfying `R`,
and one of whose iterations always faults from such a state, faults. -/
theorem forIn_fault_R {β} (R : St → Prop) :
    ∀ (l : List Int) (b : β) (f : Int → β → M (ForInStep β)) (s : St), R s →
      (∀ i ∈ l, ∀ b s, R s → ((f i b).run s).Ok (fun r => R r.2 ∧ ∃ b', r.1 = .yield b')) →
      (∃ i ∈ l, ∀ b s, R s → ∀ (P : ForInStep β × St → Prop), ¬ ((f i b).run s).All P) →
      ∀ P, ¬ ((forIn l b f).run s).All P
  | [], b, f, s, _, _, ⟨i, hi, _⟩, _ => by simp at hi
  | i :: l, b, f, s, hs, hf, ⟨j, hj, hbad⟩, P => by
    rw [List.forIn_cons, run_bind]
    by_cases hij : j = i
    · subst hij
      intro hall
      exact hbad b s hs _ ((Outcome.All_bind _ _ _).mp hall)
    · have hj' : j ∈ l := by simpa [hij] using hj
      refine (hf i (by simp) b s hs).not_all_bind fun r ⟨hr, b', hb'⟩ => ?_
      obtain ⟨st, τ⟩ := r
      simp only at hr hb'
      subst hb'
      exact forIn_fault_R R l b' f τ hr (fun k hk b s hs => hf k (by simp [hk]) b s hs) ⟨j, hj', hbad⟩ P

/-- The spec's writability probe of a mapped low byte returns, leaving the state alone. -/
theorem probe_w_det (s : St) (h : Inv s) (seg : Segment) (hseg : NullData seg) (x : BitVec 64) (hx : x ∈ s.mem)
    (hl : Low x) : ((Check_Logical_Address_Is_Writable seg ⟨64, x⟩ 8).run s).Det ((), s) := by
  obtain ⟨bs, hbs⟩ := (loadBytes_some_iff s.mem x 1).mpr fun i hi => by
    rw [show i = 0 by omega]; simpa using hx
  have hload : Mem.loadInt s.mem x 1 = some (Int.ofBytes bs) := by simp [Mem.loadInt, hbs]
  unfold Check_Logical_Address_Is_Writable
  simp only [run_bind, Check_Write_Permission_run s h, Outcome.bind_ok]
  refine (Create_Logical_Address_all s seg ⟨64, x⟩ 1 (by decide)).bind_of fun p ⟨hp, hs, ho, hnb, hcpl⟩ => ?_
  rw [hp]
  refine (Translate_Logical_To_Linear_low s h p.1 seg hseg x 1 (by decide) ⟨hs, ho, hnb, hcpl⟩ hl
    (by simpa using hl)).bind_of fun q ⟨hq, hla, hnb'⟩ => ?_
  rw [hq, Translate_Linear_To_Physical_run s q.1 _ x 1 hla hnb' _ hload]
  rfl

/-- Whatever the address, the writability probe faults or returns, leaving the state alone. -/
theorem probe_w_ok (s : St) (h : Inv s) (seg : Segment) (hseg : NullData seg) (x : BitVec 64) :
    ((Check_Logical_Address_Is_Writable seg ⟨64, x⟩ 8).run s).Ok (fun r => r.2 = s) := by
  unfold Check_Logical_Address_Is_Writable
  simp only [run_bind, Check_Write_Permission_run s h, Outcome.bind_ok]
  refine (Outcome.All.ok (Create_Logical_Address_all s seg ⟨64, x⟩ 1 (by decide))).bind fun p ⟨hp, hs, ho, hnb, _⟩ => ?_
  rw [hp]
  refine (Translate_Logical_To_Linear_ok s h p.1 seg hseg x 1 ⟨hs, ho, hnb⟩).bind fun q ⟨hq, hla, hnb'⟩ => ?_
  rw [hq]
  cases hload : Mem.loadInt s.mem x 1 with
  | some i => rw [Translate_Linear_To_Physical_run s q.1 _ x 1 hla hnb' i hload]; rfl
  | none => rw [Translate_Linear_To_Physical_fault s q.1 _ x 1 hla hnb' hload]; trivial

theorem slice_elem32 (N : Nat) (v : BitVec N) (j : Nat) :
    Sliceable.slice (⟨N, v⟩ : Bits) ((j : Int) * 32) 32 = ⟨8 * 4, (v >>> (32 * j)).setWidth 32⟩ := by
  rw [Sliceable.slice_mk, show ((j : Int) * 32).toNat = 32 * j by omega]
  rfl

theorem addr_lo (a : BitVec 64) : (⟨64, a⟩ : Bits) + Sliceable.slice ((0 : Int) * 4) 0 64 = ⟨64, a⟩ := by
  simp

theorem addr_hi (a : BitVec 64) (c : Nat) (hc : 0 < c) :
    (⟨64, a⟩ : Bits) + Sliceable.slice (((c : Int) - 1 - 0) * 4 + 4 - 1) 0 64 = ⟨64, a + BitVec.ofNat 64 (4 * c - 1)⟩ := by
  rw [show ((c : Int) - 1 - 0) * 4 + 4 - 1 = ((4 * c - 1 : Nat) : Int) by omega]
  simp

theorem Masked_Vector_Mem_Read_det (σ : St) (h : Inv σ) (seg : Segment) (hseg : NullData seg) (a : BitVec 64)
    (c : Nat) (hc : c = 4 ∨ c = 8 ∨ c = 16) (bs : List UInt8) (hbs : σ.mem.loadBytes a (4 * c) = some bs)
    (hlow : ∀ x, x ∈ σ.mem → Low x) :
    ((Masked_Vector_Mem_Read (((4 * c : Nat) : Int) * 8) 32 false (Isa.All_Ones 64) seg ⟨64, a⟩ true).run σ).Det
      (⟨8 * (4 * c), BitVec.ofInt (8 * (4 * c)) (Int.ofBytes bs)⟩, σ) := by
  have hc0 : 0 < c := by omega
  have hsz : (IsaEq.eq (((4 * c : Nat) : Int) * 8) 16 || IsaEq.eq (((4 * c : Nat) : Int) * 8) 32 ||
      IsaEq.eq (((4 * c : Nat) : Int) * 8) 64 || IsaEq.eq (((4 * c : Nat) : Int) * 8) 128 ||
      IsaEq.eq (((4 * c : Nat) : Int) * 8) 256 || IsaEq.eq (((4 * c : Nat) : Int) * 8) 512) = true := by
    rcases hc with rfl | rfl | rfl <;> decide
  have hes : (IsaEq.eq (32 : Int) 8 || IsaEq.eq (32 : Int) 16 || IsaEq.eq (32 : Int) 32 || IsaEq.eq (32 : Int) 64) = true := by
    decide
  have hdiv : Isa.div (((4 * c : Nat) : Int) * 8) 32 = .ok (c : Int) := by
    simp only [Isa.div]; rw [ite_eq_left (by omega)]; congr 1; omega
  have hdiv8 : Isa.div 32 8 = .ok 4 := rfl
  have hk : Sliceable.slice (Isa.All_Ones 64) 0 (c : Int) = ⟨c, BitVec.allOnes c⟩ :=
    slice_allOnes 0 c (by omega)
  have hz : Isa.Is_Zero ⟨c, BitVec.allOnes c⟩ = false := by
    simp only [Isa.Is_Zero, beq_eq_false_iff_ne, ne_eq]
    intro h0
    have := congrArg (fun v => v.getLsbD 0) h0
    simp at this; omega
  unfold Masked_Vector_Mem_Read
  simp only [run_bind, Isa.assert, hsz, hes, ite_true, Outcome.pure_eq, run_lift_ok, Outcome.bind_ok, hdiv, hdiv8, hk,
    hz, Logic.and_bool, Logic.not_bool, Bool.false_and, Bool.false_eq_true, ite_false, ctz_allOnes c hc0,
    clz_allOnes c hc0, Is_Alignment_Checking_Enabled_run σ h]
  have hin := mem_of_loadBytes _ _ _ _ hbs
  have hl0 : Low a := by simpa using hlow _ (hin 0 (by omega))
  have hl1 : Low (a + BitVec.ofNat 64 (4 * c - 1)) := hlow _ (hin (4 * c - 1) (by omega))
  have ha0 : (⟨64, a⟩ : Bits) + Sliceable.slice ((0 : Int) * 4) 0 64 = ⟨64, a⟩ := by
    simp
  have ha1 : (⟨64, a⟩ : Bits) + Sliceable.slice (((c : Int) - 1 - 0) * 4 + 4 - 1) 0 64 =
      ⟨64, a + BitVec.ofNat 64 (4 * c - 1)⟩ := by
    rw [show ((c : Int) - 1 - 0) * 4 + 4 - 1 = ((4 * c - 1 : Nat) : Int) by omega]
    simp
    done
  rw [ha0, ha1]
  refine probe_bind σ h seg hseg a hl0 _ _ fun q hq => ?_
  rw [hq]
  refine probe_bind σ h seg hseg _ hl1 _ _ fun q hq => ?_
  rw [hq, Is_Alignment_Checking_Enabled_run σ h]
  simp only [Outcome.bind_ok, Bool.false_and, Bool.false_eq_true, ite_false, run_bind]
  rw [zero_bits, intRange_nat]
  refine (forIn_det σ (fun i b => Isa.setSlice b (i * 32) 32 ⟨32, BitVec.ofInt 32 (chunk32 bs i.toNat)⟩) _ _ _
    fun i hi b => ?_).bind_det ?_
  · obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hi
    rw [List.mem_range] at hj
    have hb : Sliceable.slice (Isa.All_Ones 64) (j : Int) 1 = ⟨1, BitVec.allOnes 1⟩ := slice_allOnes j 1 (by omega)
    rw [Int.zero_add, hb]
    simp only [show IsaEq.eq (⟨1, BitVec.allOnes 1⟩ : Bits) (Isa.bv 1 1) = true from rfl, ite_true, run_bind,
      run_lift_ok, Outcome.bind_ok, Int.toNat_natCast]
    exact (elem_read_det σ h seg hseg a (4 * c) bs hbs hlow j (by omega)).bind_det rfl
  · rw [fold_chunks_aux bs c (loadBytes_length _ _ _ _ hbs) c (Nat.le_refl c),
      List.take_of_length_le (by rw [loadBytes_length _ _ _ _ hbs]; exact Nat.le_refl _)]
    show Outcome.Det (.ok _) _
    congr 1
    refine Bits.ext' _ _ (by omega) ?_
    obtain ⟨x, hx⟩ := Int.eq_ofNat_of_zero_le (Int.ofBytes_ge_zero bs)
    rw [hx, Int.toNat_natCast, BitVec.ofInt_natCast]
    apply BitVec.eq_of_toNat_eq
    simp

theorem Masked_Vector_Mem_Read_fault (σ : St) (h : Inv σ) (seg : Segment) (hseg : NullData seg) (a : BitVec 64)
    (c : Nat) (hc : c = 4 ∨ c = 8 ∨ c = 16) (hbs : σ.mem.loadBytes a (4 * c) = none)
    (hlow : ∀ x, x ∈ σ.mem → Low x) (P : Bits × St → Prop) :
    ¬ ((Masked_Vector_Mem_Read (((4 * c : Nat) : Int) * 8) 32 false (Isa.All_Ones 64) seg ⟨64, a⟩ true).run σ).All P := by
  have hc0 : 0 < c := by omega
  have hsz : (IsaEq.eq (((4 * c : Nat) : Int) * 8) 16 || IsaEq.eq (((4 * c : Nat) : Int) * 8) 32 ||
      IsaEq.eq (((4 * c : Nat) : Int) * 8) 64 || IsaEq.eq (((4 * c : Nat) : Int) * 8) 128 ||
      IsaEq.eq (((4 * c : Nat) : Int) * 8) 256 || IsaEq.eq (((4 * c : Nat) : Int) * 8) 512) = true := by
    rcases hc with rfl | rfl | rfl <;> decide
  have hes : (IsaEq.eq (32 : Int) 8 || IsaEq.eq (32 : Int) 16 || IsaEq.eq (32 : Int) 32 || IsaEq.eq (32 : Int) 64) = true := by
    decide
  have hdiv : Isa.div (((4 * c : Nat) : Int) * 8) 32 = .ok (c : Int) := by
    simp only [Isa.div]; rw [ite_eq_left (by omega)]; congr 1; omega
  have hdiv8 : Isa.div 32 8 = .ok 4 := rfl
  have hk : Sliceable.slice (Isa.All_Ones 64) 0 (c : Int) = ⟨c, BitVec.allOnes c⟩ :=
    slice_allOnes 0 c (by omega)
  have hz : Isa.Is_Zero ⟨c, BitVec.allOnes c⟩ = false := by
    simp only [Isa.Is_Zero, beq_eq_false_iff_ne, ne_eq]
    intro h0
    have := congrArg (fun v => v.getLsbD 0) h0
    simp at this; omega
  obtain ⟨j, hj, hjn⟩ : ∃ j < c, σ.mem.loadBytes (a + BitVec.ofNat 64 (4 * j)) 4 = none := by
    apply Classical.byContradiction
    intro hne
    obtain ⟨bs, hb⟩ := loadBytes_of_chunks σ.mem a c fun j hj => by
      cases hx : σ.mem.loadBytes (a + BitVec.ofNat 64 (4 * j)) 4 with
      | some bs => exact ⟨bs, rfl⟩
      | none => exact absurd ⟨j, hj, hx⟩ hne
    rw [hbs] at hb; cases hb
  unfold Masked_Vector_Mem_Read
  simp only [run_bind, Isa.assert, hsz, hes, ite_true, Outcome.pure_eq, run_lift_ok, Outcome.bind_ok, hdiv, hdiv8, hk,
    hz, Logic.and_bool, Logic.not_bool, Bool.false_and, Bool.false_eq_true, ite_false, ctz_allOnes c hc0,
    clz_allOnes c hc0]
  refine probe_not σ h seg hseg _ _ _ fun q hq => ?_
  rw [hq]
  refine probe_not σ h seg hseg _ _ _ fun q hq => ?_
  rw [hq, Is_Alignment_Checking_Enabled_run σ h]
  simp only [Outcome.bind_ok, Bool.false_and, Bool.false_eq_true, ite_false, run_bind]
  rw [zero_bits, intRange_nat]
  intro hall
  refine forIn_fault σ _ _ _ (fun i hi b => ?_) ⟨(j : Int), ?_, fun b Q => ?_⟩ _ ((Outcome.All_bind _ _ _).mp hall)
  · obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hi
    rw [List.mem_range] at hj
    have hb : Sliceable.slice (Isa.All_Ones 64) (j : Int) 1 = ⟨1, BitVec.allOnes 1⟩ := slice_allOnes j 1 (by omega)
    rw [Int.zero_add, hb]
    simp only [show IsaEq.eq (⟨1, BitVec.allOnes 1⟩ : Bits) (Isa.bv 1 1) = true from rfl, ite_true, run_bind,
      run_lift_ok, Outcome.bind_ok]
    rw [elem_addr]
    exact (read4_ok σ h seg hseg _ hlow).bind fun r hr => ⟨hr, _, rfl⟩
  · exact List.mem_map.mpr ⟨j, List.mem_range.mpr hj, Int.zero_add _⟩
  · have hb : Sliceable.slice (Isa.All_Ones 64) (j : Int) 1 = ⟨1, BitVec.allOnes 1⟩ := slice_allOnes j 1 (by omega)
    simp only [hb, show IsaEq.eq (⟨1, BitVec.allOnes 1⟩ : Bits) (Isa.bv 1 1) = true from rfl, ite_true, run_bind,
      run_lift_ok, Outcome.bind_ok]
    intro hQ
    exact elem_read_fault σ h seg hseg a j (by simp [Mem.loadInt, hjn]) _ ((Outcome.All_bind _ _ _).mp hQ)


theorem Masked_Vector_Mem_Write_det (σ : St) (h : Inv σ) (seg : Segment) (hseg : NullData seg) (a : BitVec 64)
    (c : Nat) (hc : c = 4 ∨ c = 8 ∨ c = 16) (hl : ∃ bs, σ.mem.loadBytes a (4 * c) = some bs)
    (hlow : ∀ x, x ∈ σ.mem → Low x) (v : BitVec (8 * (4 * c))) :
    ((Masked_Vector_Mem_Write (((4 * c : Nat) : Int) * 8) 32 (Isa.All_Ones 64) seg ⟨64, a⟩ ⟨8 * (4 * c), v⟩ true).run σ).Det
      ((), { σ with mem := σ.mem.storeBytes a (wbytes (4 * c) v) }) := by
  have hc0 : 0 < c := by omega
  have hsz : (IsaEq.eq (((4 * c : Nat) : Int) * 8) 16 || IsaEq.eq (((4 * c : Nat) : Int) * 8) 32 ||
      IsaEq.eq (((4 * c : Nat) : Int) * 8) 64 || IsaEq.eq (((4 * c : Nat) : Int) * 8) 128 ||
      IsaEq.eq (((4 * c : Nat) : Int) * 8) 256 || IsaEq.eq (((4 * c : Nat) : Int) * 8) 512) = true := by
    rcases hc with rfl | rfl | rfl <;> decide
  have hes : (IsaEq.eq (32 : Int) 8 || IsaEq.eq (32 : Int) 16 || IsaEq.eq (32 : Int) 32 || IsaEq.eq (32 : Int) 64) = true := by
    decide
  have hdiv : Isa.div (((4 * c : Nat) : Int) * 8) 32 = .ok (c : Int) := by
    simp only [Isa.div]; rw [ite_eq_left (by omega)]; congr 1; omega
  have hdiv8 : Isa.div 32 8 = .ok 4 := rfl
  have hk : Sliceable.slice (Isa.All_Ones 64) 0 (c : Int) = ⟨c, BitVec.allOnes c⟩ :=
    slice_allOnes 0 c (by omega)
  have hz : Isa.Is_Zero ⟨c, BitVec.allOnes c⟩ = false := by
    simp only [Isa.Is_Zero, beq_eq_false_iff_ne, ne_eq]
    intro h0
    have := congrArg (fun v => v.getLsbD 0) h0
    simp at this; omega
  have hin := (loadBytes_some_iff _ _ _).mp hl
  unfold Masked_Vector_Mem_Write
  simp only [run_bind, Isa.assert, hsz, hes, ite_true, Outcome.pure_eq, run_lift_ok, Outcome.bind_ok, hdiv, hdiv8, hk, hz]
  simp only [Logic.and_bool, Logic.not_bool, Logic.or_bool, Bool.not_false, Bool.true_or, ite_true]
  simp only [run_bind, run_lift_ok, Outcome.bind_ok, ctz_allOnes c hc0, clz_allOnes c hc0]
  rw [addr_lo, addr_hi a c hc0]
  refine (probe_w_det σ h seg hseg a (by simpa using hin 0 (by omega)) (by simpa using hlow _ (hin 0 (by omega)))).bind_det ?_
  refine (probe_w_det σ h seg hseg _ (hin _ (by omega)) (hlow _ (hin _ (by omega)))).bind_det ?_
  rw [Is_Alignment_Checking_Enabled_run σ h]
  simp only [Outcome.bind_ok, Bool.false_and, Bool.false_eq_true, ite_false, run_bind, intRange_nat, List.range_eq_range']
  let S : Nat → St := fun j => { σ with mem := σ.mem.storeBytes a (wbytes (4 * j) v) }
  have hS0 : S 0 = σ := by simp only [S, Nat.mul_zero, wbytes, List.range_zero, List.map_nil, storeBytes_nil]
  rw [← hS0]
  refine (forIn_range_det _ (fun _ => PUnit.unit) S c 0 fun j _ hj => ?_).bind_det ?_
  · have hb : Sliceable.slice (Isa.All_Ones 64) (j : Int) 1 = ⟨1, BitVec.allOnes 1⟩ := slice_allOnes j 1 (by omega)
    rw [Int.zero_add, hb]
    simp only [show IsaEq.eq (⟨1, BitVec.allOnes 1⟩ : Bits) (Isa.bv 1 1) = true from rfl, ite_true, run_bind,
      run_lift_ok, Outcome.bind_ok]
    rw [elem_addr, slice_elem32]
    have hinvS : Inv (S j) := h.congr rfl rfl
    have hmemS : ∀ x, x ∈ (S j).mem ↔ x ∈ σ.mem := mem_storeBytes σ.mem a _ (by
      rw [wbytes_length]; exact (loadBytes_some_iff _ _ _).mpr fun i hi => hin i (by omega))
    obtain ⟨cs, hcs⟩ := (loadBytes_some_iff (S j).mem (a + BitVec.ofNat 64 (4 * j)) 4).mpr fun i hi => by
      rw [hmemS, BitVec.add_assoc, show BitVec.ofNat 64 (4 * j) + BitVec.ofNat 64 i = BitVec.ofNat 64 (4 * j + i) by
        apply BitVec.eq_of_toNat_eq; simp]
      exact hin _ (by omega)
    have hload : Mem.loadInt (S j).mem (a + BitVec.ofNat 64 (4 * j)) 4 = some (Int.ofBytes cs) := by
      simp [Mem.loadInt, hcs]
    have hl0 : Low (a + BitVec.ofNat 64 (4 * j)) := hlow _ (hin _ (by omega))
    have hl1 : Low (a + BitVec.ofNat 64 (4 * j) + BitVec.ofNat 64 (4 - 1)) := by
      rw [BitVec.add_assoc, show BitVec.ofNat 64 (4 * j) + BitVec.ofNat 64 (4 - 1) = BitVec.ofNat 64 (4 * j + 3) by
        apply BitVec.eq_of_toNat_eq; simp]
      exact hlow _ (hin _ (by omega))
    rw [Logical_Mem_Write_unaligned (S j) hinvS seg hseg _ 4 (by decide)]
    refine (Logical_Mem_Write_det (S j) hinvS seg hseg _ 4 (by decide) _ hload hl0 hl1 _).bind_det ?_
    show Outcome.Det (.ok _) _
    congr 2
    simp only [S]
    congr 1
    rw [wbytes_split, ← storeBytes_append _ _ _ _ (by simp only [wbytes_length]; omega), wbytes_length]
  · show Outcome.Det (.ok _) _
    simp only [S, Nat.zero_add, Nat.mul_zero]
    rw [show wbytes 0 v = [] from rfl, storeBytes_nil]
    rfl




theorem Masked_Vector_Mem_Write_fault (σ : St) (h : Inv σ) (seg : Segment) (hseg : NullData seg) (a : BitVec 64)
    (c : Nat) (hc : c = 4 ∨ c = 8 ∨ c = 16) (hl : σ.mem.loadBytes a (4 * c) = none)
    (hlow : ∀ x, x ∈ σ.mem → Low x) (v : BitVec (8 * (4 * c))) (P : Unit × St → Prop) :
    ¬ ((Masked_Vector_Mem_Write (((4 * c : Nat) : Int) * 8) 32 (Isa.All_Ones 64) seg ⟨64, a⟩ ⟨8 * (4 * c), v⟩ true).run σ).All P := by
  have hc0 : 0 < c := by omega
  have hsz : (IsaEq.eq (((4 * c : Nat) : Int) * 8) 16 || IsaEq.eq (((4 * c : Nat) : Int) * 8) 32 ||
      IsaEq.eq (((4 * c : Nat) : Int) * 8) 64 || IsaEq.eq (((4 * c : Nat) : Int) * 8) 128 ||
      IsaEq.eq (((4 * c : Nat) : Int) * 8) 256 || IsaEq.eq (((4 * c : Nat) : Int) * 8) 512) = true := by
    rcases hc with rfl | rfl | rfl <;> decide
  have hes : (IsaEq.eq (32 : Int) 8 || IsaEq.eq (32 : Int) 16 || IsaEq.eq (32 : Int) 32 || IsaEq.eq (32 : Int) 64) = true := by
    decide
  have hdiv : Isa.div (((4 * c : Nat) : Int) * 8) 32 = .ok (c : Int) := by
    simp only [Isa.div]; rw [ite_eq_left (by omega)]; congr 1; omega
  have hdiv8 : Isa.div 32 8 = .ok 4 := rfl
  have hk : Sliceable.slice (Isa.All_Ones 64) 0 (c : Int) = ⟨c, BitVec.allOnes c⟩ :=
    slice_allOnes 0 c (by omega)
  have hz : Isa.Is_Zero ⟨c, BitVec.allOnes c⟩ = false := by
    simp only [Isa.Is_Zero, beq_eq_false_iff_ne, ne_eq]
    intro h0
    have := congrArg (fun v => v.getLsbD 0) h0
    simp at this; omega
  obtain ⟨j, hj, hjn⟩ : ∃ j < c, σ.mem.loadBytes (a + BitVec.ofNat 64 (4 * j)) 4 = none := by
    apply Classical.byContradiction
    intro hne
    obtain ⟨bs, hb⟩ := loadBytes_of_chunks σ.mem a c fun j hj => by
      cases hx : σ.mem.loadBytes (a + BitVec.ofNat 64 (4 * j)) 4 with
      | some bs => exact ⟨bs, rfl⟩
      | none => exact absurd ⟨j, hj, hx⟩ hne
    rw [hl] at hb; cases hb
  unfold Masked_Vector_Mem_Write
  simp only [run_bind, Isa.assert, hsz, hes, ite_true, Outcome.pure_eq, run_lift_ok, Outcome.bind_ok, hdiv, hdiv8, hk, hz]
  simp only [Logic.and_bool, Logic.not_bool, Logic.or_bool, Bool.not_false, Bool.true_or, ite_true]
  simp only [run_bind, run_lift_ok, Outcome.bind_ok, ctz_allOnes c hc0, clz_allOnes c hc0]
  refine (probe_w_ok σ h seg hseg _).not_all_bind fun q hq => ?_
  rw [hq]
  refine (probe_w_ok σ h seg hseg _).not_all_bind fun q hq => ?_
  rw [hq, Is_Alignment_Checking_Enabled_run σ h]
  simp only [Outcome.bind_ok, Bool.false_and, Bool.false_eq_true, ite_false, run_bind, intRange_nat]
  intro hall
  let R : St → Prop := fun s => Inv s ∧ ∀ x, x ∈ s.mem ↔ x ∈ σ.mem
  have hsub : ∀ s, R s → ∀ k : Nat, (∃ cs, s.mem.loadBytes (a + BitVec.ofNat 64 (4 * k)) 4 = some cs) ↔
      (∃ cs, σ.mem.loadBytes (a + BitVec.ofNat 64 (4 * k)) 4 = some cs) := fun s hs k => by
    rw [loadBytes_some_iff, loadBytes_some_iff]
    exact forall_congr' fun i => imp_congr_right fun _ => hs.2 _
  refine forIn_fault_R R _ _ _ σ ⟨h, fun _ => Iff.rfl⟩ (fun i hi b s hs => ?_) ⟨(j : Int), ?_, fun b s hs Q => ?_⟩ _
    ((Outcome.All_bind _ _ _).mp hall)
  · obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hi
    rw [List.mem_range] at hk
    have hb : Sliceable.slice (Isa.All_Ones 64) (k : Int) 1 = ⟨1, BitVec.allOnes 1⟩ := slice_allOnes k 1 (by omega)
    rw [Int.zero_add, hb]
    simp only [show IsaEq.eq (⟨1, BitVec.allOnes 1⟩ : Bits) (Isa.bv 1 1) = true from rfl, ite_true, run_bind,
      run_lift_ok, Outcome.bind_ok]
    rw [elem_addr, slice_elem32, Logical_Mem_Write_unaligned s hs.1 seg hseg _ 4 (by decide)]
    cases hx : s.mem.loadBytes (a + BitVec.ofNat 64 (4 * k)) 4 with
    | none =>
      exact (Logical_Mem_Write_noret s hs.1 seg hseg.zero _ 4 (by decide) (by simp [Mem.loadInt, hx]) _).bind
        fun _ (hf : False) => hf.elim
    | some cs =>
      have hin := mem_of_loadBytes _ _ _ _ hx
      have hl0 : Low (a + BitVec.ofNat 64 (4 * k)) := hlow _ ((hs.2 _).mp (by simpa using hin 0 (by decide)))
      have hl1 : Low (a + BitVec.ofNat 64 (4 * k) + BitVec.ofNat 64 (4 - 1)) := hlow _ ((hs.2 _).mp (hin 3 (by decide)))
      have hload : Mem.loadInt s.mem (a + BitVec.ofNat 64 (4 * k)) 4 = some (Int.ofBytes cs) := by
        simp [Mem.loadInt, hx]
      refine (Outcome.All.ok (Logical_Mem_Write_det s hs.1 seg hseg _ 4 (by decide) _ hload hl0 hl1 _)).bind
        fun r hr => ?_
      rw [hr]
      refine ⟨⟨hs.1.congr rfl rfl, fun x => ?_⟩, _, rfl⟩
      exact (mem_storeBytes s.mem _ _ (by rw [wbytes_length]; exact ⟨cs, hx⟩) x).trans (hs.2 x)
  · exact List.mem_map.mpr ⟨j, List.mem_range.mpr hj, Int.zero_add _⟩
  · have hb : Sliceable.slice (Isa.All_Ones 64) (j : Int) 1 = ⟨1, BitVec.allOnes 1⟩ := slice_allOnes j 1 (by omega)
    simp only [hb, show IsaEq.eq (⟨1, BitVec.allOnes 1⟩ : Bits) (Isa.bv 1 1) = true from rfl, ite_true, run_bind,
      run_lift_ok, Outcome.bind_ok]
    rw [elem_addr, slice_elem32, Logical_Mem_Write_unaligned s hs.1 seg hseg _ 4 (by decide)]
    have hnone : s.mem.loadBytes (a + BitVec.ofNat 64 (4 * j)) 4 = none := by
      cases hx : s.mem.loadBytes (a + BitVec.ofNat 64 (4 * j)) 4 with
      | none => rfl
      | some cs => obtain ⟨_, h'⟩ := (hsub s hs j).mp ⟨cs, hx⟩; rw [hjn] at h'; cases h'
    intro hQ
    exact Logical_Mem_Write_fault s hs.1 seg hseg _ 4 (by decide) (by simp [Mem.loadInt, hnone]) _ _
      ((Outcome.All_bind _ _ _).mp hQ)


/-- `Read_Mask(0b000)`: `k0` as an opmask means no mask. -/
theorem Read_Mask_zero (σ : St) : (Read_Mask (Isa.bv 3 0)).run σ = .ok (Isa.All_Ones 64, σ) := rfl

/-- `Is_Linear_Aligned` on a `NullData` segment: the address is a multiple of the access size. -/
theorem Is_Linear_Aligned_run (σ : St) (h : Inv σ) (seg : Segment) (hseg : NullData seg) (a : BitVec 64) (n : Nat)
    (hn : n = 16 ∨ n = 32 ∨ n = 64) :
    ((Is_Linear_Aligned seg ⟨64, a⟩ ((n : Int) * 8)).run σ).Det (decide (a.toNat % n = 0), σ) := by
  have hsz : (IsaEq.eq ((n : Int) * 8) 8 || IsaEq.eq ((n : Int) * 8) 16 || IsaEq.eq ((n : Int) * 8) 32 ||
      IsaEq.eq ((n : Int) * 8) 64 || IsaEq.eq ((n : Int) * 8) 80 || IsaEq.eq ((n : Int) * 8) 128 ||
      IsaEq.eq ((n : Int) * 8) 256 || IsaEq.eq ((n : Int) * 8) 384 || IsaEq.eq ((n : Int) * 8) 512 ||
      IsaEq.eq ((n : Int) * 8) 1024) = true := by
    rcases hn with rfl | rfl | rfl <;> decide
  have hdiv : Isa.div ((n : Int) * 8) 8 = .ok (n : Int) := by simp [Isa.div]; omega
  unfold Is_Linear_Aligned
  simp only [run_bind, Isa.assert, hsz, ite_true, Outcome.pure_eq, run_lift_ok, Outcome.bind_ok]
  refine (Create_Logical_Address_all σ seg ⟨64, a⟩ n (by omega)).bind_of fun p ⟨hp, hs, ho, _, _⟩ => ?_
  have hcl : (Compute_Linear_Address seg ⟨64, a⟩).run σ = .ok (⟨64, a⟩, σ) := by
    rw [← Compute_Linear_Address_run σ h seg hseg ⟨64, a⟩]
    simp only [Compute_Linear_Address, CS, run_bind, run_get, run_pure, Outcome.bind]
  rw [hp, hs, ho, hcl, Outcome.bind_ok, hdiv, run_lift_ok, Outcome.bind_ok,
    Is_Aligned_run σ a n (by omega)]
  rfl


-- Kraken's view: one access of the whole vector (`Rel`: `σ.mem` is Kraken's data memory).

theorem loadBytes_of_loadInt (m : Mem 64) (a : BitVec 64) (n : Nat) (i : Int) (h : Mem.loadInt m a n = some i) :
    ∃ bs, m.loadBytes a n = some bs ∧ Int.ofBytes bs = i := by
  simp only [Mem.loadInt, Option.map_eq_some_iff] at h; exact h

/-- An unmasked EVEX vector load (`k0`, fault suppression, no broadcast) where Kraken's load of the
whole vector succeeds returns Kraken's value. -/
theorem Masked_Vector_Mem_Read_det_rel (st : MachineState) (σ : St) (h : Inv σ) (hr : Rel st σ) (seg : Segment)
    (hseg : NullData seg) (a : BitVec 64) (c : Nat) (hc : c = 4 ∨ c = 8 ∨ c = 16) (i : Int)
    (hload : Mem.loadInt st.data.dmem a (4 * c) = some i) :
    ((Masked_Vector_Mem_Read (((4 * c : Nat) : Int) * 8) 32 false (Isa.All_Ones 64) seg ⟨64, a⟩ true).run σ).Det
      (⟨8 * (4 * c), BitVec.ofInt (8 * (4 * c)) i⟩, σ) := by
  obtain ⟨bs, hbs, rfl⟩ := loadBytes_of_loadInt _ _ _ _ hload
  rw [← hr.mem] at hbs
  exact Masked_Vector_Mem_Read_det σ h seg hseg a c hc bs hbs (hr.mem ▸ hr.memLow)

/-- An unmasked EVEX vector load faults where Kraken's load of the whole vector fails. -/
theorem Masked_Vector_Mem_Read_fault_rel (st : MachineState) (σ : St) (h : Inv σ) (hr : Rel st σ) (seg : Segment)
    (hseg : NullData seg) (a : BitVec 64) (c : Nat) (hc : c = 4 ∨ c = 8 ∨ c = 16)
    (hload : Mem.loadInt st.data.dmem a (4 * c) = none) (P : Bits × St → Prop) :
    ¬ ((Masked_Vector_Mem_Read (((4 * c : Nat) : Int) * 8) 32 false (Isa.All_Ones 64) seg ⟨64, a⟩ true).run σ).All P :=
  Masked_Vector_Mem_Read_fault σ h seg hseg a c hc (by rw [hr.mem]; simpa [Mem.loadInt] using hload)
    (hr.mem ▸ hr.memLow) P

/-- An unmasked EVEX vector store (`k0`, fault suppression) where Kraken's load of the whole
vector succeeds stores the vector's bytes, as Kraken's `storeInt` does (`wbytes_eq`). -/
theorem Masked_Vector_Mem_Write_det_rel (st : MachineState) (σ : St) (h : Inv σ) (hr : Rel st σ) (seg : Segment)
    (hseg : NullData seg) (a : BitVec 64) (c : Nat) (hc : c = 4 ∨ c = 8 ∨ c = 16) (j : Int)
    (hload : Mem.loadInt st.data.dmem a (4 * c) = some j) (v : BitVec (8 * (4 * c))) :
    ((Masked_Vector_Mem_Write (((4 * c : Nat) : Int) * 8) 32 (Isa.All_Ones 64) seg ⟨64, a⟩ ⟨8 * (4 * c), v⟩ true).run σ).Det
      ((), { σ with mem := σ.mem.storeBytes a (wbytes (4 * c) v) }) := by
  obtain ⟨bs, hbs, -⟩ := loadBytes_of_loadInt _ _ _ _ hload
  rw [← hr.mem] at hbs
  exact Masked_Vector_Mem_Write_det σ h seg hseg a c hc ⟨bs, hbs⟩ (hr.mem ▸ hr.memLow) v

/-- An unmasked EVEX vector store faults where Kraken's load of the whole vector fails. -/
theorem Masked_Vector_Mem_Write_fault_rel (st : MachineState) (σ : St) (h : Inv σ) (hr : Rel st σ) (seg : Segment)
    (hseg : NullData seg) (a : BitVec 64) (c : Nat) (hc : c = 4 ∨ c = 8 ∨ c = 16)
    (hload : Mem.loadInt st.data.dmem a (4 * c) = none) (v : BitVec (8 * (4 * c))) (P : Unit × St → Prop) :
    ¬ ((Masked_Vector_Mem_Write (((4 * c : Nat) : Int) * 8) 32 (Isa.All_Ones 64) seg ⟨64, a⟩ ⟨8 * (4 * c), v⟩ true).run σ).All P :=
  Masked_Vector_Mem_Write_fault σ h seg hseg a c hc (by rw [hr.mem]; simpa [Mem.loadInt] using hload)
    (hr.mem ▸ hr.memLow) v P

end KrakenSDM.Spec
