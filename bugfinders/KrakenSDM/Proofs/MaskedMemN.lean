module
public import KrakenSDM.Proofs.MaskedMem
import all Kraken.Mem

open Kraken.X64
open KrakenSDM KrakenSDM.Spec
/-!
# EVEX masked vector loads without a mask, at every element size

`MaskedMem.lean` proves the spec's `Masked_Vector_Mem_Read` with an all-ones mask and 32-bit
elements; here the same at element sizes of 2, 4 or 8 bytes (16-, 32- or 64-bit elements), at each
vector length (16, 32 or 64 bytes): `eb` bytes per element and `c` elements. Where Kraken's load of
the whole vector succeeds, the masked read returns its value and leaves the state alone
(`Masked_Vector_Mem_ReadN_det`, `Masked_Vector_Mem_ReadN_det_rel`); where it fails, the spec faults
(`Masked_Vector_Mem_ReadN_fault`, `Masked_Vector_Mem_ReadN_fault_rel`).
-/

@[expose] public section
namespace KrakenSDM.Spec

/-- Bytes `eb * i` to `eb * i + eb - 1` of `bs`, as the spec reads an element of `eb` bytes. -/
def chunkN (eb : Nat) (bs : List UInt8) (i : Nat) : Int := Int.ofBytes ((bs.drop (eb * i)).take eb)

theorem fold_chunksN_aux (eb : Nat) (bs : List UInt8) (c : Nat) (hlen : bs.length = eb * c) :
    ∀ m, m ≤ c → ((List.range m).map (fun (j : Nat) => (0 : Int) + (j : Int))).foldl
      (fun b i => Isa.setSlice b (i * ((eb : Int) * 8)) ((eb : Int) * 8)
        ⟨8 * eb, BitVec.ofInt (8 * eb) (chunkN eb bs i.toNat)⟩) ⟨8 * (eb * c), 0⟩ =
      ⟨8 * (eb * c), BitVec.ofNat (8 * (eb * c)) (Int.ofBytes (bs.take (eb * m))).toNat⟩
  | 0, _ => by simp [Int.ofBytes]
  | m + 1, hm => by
    rw [List.range_succ, List.map_append, List.foldl_append, fold_chunksN_aux eb bs c hlen m (by omega)]
    simp only [List.map_cons, List.map_nil, List.foldl_cons, List.foldl_nil, Int.zero_add, Int.toNat_natCast]
    have hle : eb * m + eb ≤ eb * c := by rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left eb hm
    have htake : bs.take (eb * (m + 1)) = bs.take (eb * m) ++ (bs.drop (eb * m)).take eb := by
      rw [Nat.mul_succ, List.take_add]
    have hl1 : (bs.take (eb * m)).length = eb * m := by simp; omega
    have hl2 : ((bs.drop (eb * m)).take eb).length = eb := by simp; omega
    have hx := ofBytes_lt2 (bs.take (eb * m))
    have hc : (chunkN eb bs m).toNat < 2 ^ (8 * eb) := by
      have := ofBytes_lt2 ((bs.drop (eb * m)).take eb); rw [hl2] at this; exact this
    rw [hl1] at hx
    have e1 : (m : Int) * ((eb : Int) * 8) = ((8 * (eb * m) : Nat) : Int) := by
      push_cast; ac_rfl
    have e1' : (eb : Int) * 8 = ((8 * eb : Nat) : Int) := by omega
    have e2 : BitVec.ofInt (8 * eb) (chunkN eb bs m) = BitVec.ofNat (8 * eb) (chunkN eb bs m).toNat := by
      have h0 : 0 ≤ chunkN eb bs m := Int.ofBytes_ge_zero _
      obtain ⟨k, hk⟩ := Int.eq_ofNat_of_zero_le h0
      rw [hk, Int.toNat_natCast]; exact BitVec.ofInt_natCast _ _
    rw [e1, e1', e2, setSlice_add (8 * (eb * c)) (8 * (eb * m)) (8 * eb) _ _ hx hc (by omega)]
    rw [htake, ofBytes_append, hl1, Bits.mk_inj]
    congr 1
    rw [chunkN]
    have h0 := Int.ofBytes_ge_zero (bs.take (eb * m))
    have h0' := Int.ofBytes_ge_zero ((bs.drop (eb * m)).take eb)
    obtain ⟨x, hx⟩ := Int.eq_ofNat_of_zero_le h0
    obtain ⟨y, hy⟩ := Int.eq_ofNat_of_zero_le h0'
    rw [hx, hy, Int.toNat_natCast, Int.toNat_natCast,
      show (x : Int) + 2 ^ (8 * (eb * m)) * (y : Int) = ((x + 2 ^ (8 * (eb * m)) * y : Nat) : Int) by push_cast; rfl,
      Int.toNat_natCast]

/-- A load of `eb * c` bytes succeeds if each of its `c` pieces of `eb` bytes does. -/
theorem loadBytes_of_chunksN (m : Mem 64) (a : BitVec 64) (eb : Nat) :
    ∀ c, (∀ j < c, ∃ bs, m.loadBytes (a + BitVec.ofNat 64 (eb * j)) eb = some bs) →
      ∃ bs, m.loadBytes a (eb * c) = some bs
  | 0, _ => ⟨[], rfl⟩
  | c + 1, h => by
    obtain ⟨xs, hx⟩ := loadBytes_of_chunksN m a eb c fun j hj => h j (by omega)
    obtain ⟨ys, hy⟩ := h c (by omega)
    refine ⟨xs ++ ys, ?_⟩
    rw [Nat.mul_succ, loadBytes_add, hx]
    simp [hy]

theorem elem_addrN (a : BitVec 64) (eb j : Nat) :
    (⟨64, a⟩ : Bits) + (j : Int) * (eb : Int) = ⟨64, a + BitVec.ofNat 64 (eb * j)⟩ := by
  show (⟨64, a + BitVec.ofInt 64 ((j : Int) * (eb : Int))⟩ : Bits) = _
  rw [Int.mul_comm, ← Int.natCast_mul, BitVec.ofInt_natCast]

private theorem ok_impN {α} {x : Outcome α} {P Q : α → Prop} (h : x.Ok P) (hpq : ∀ a, P a → Q a) : x.Ok Q := by
  induction x with
  | ok a => exact hpq a h
  | exc v => trivial
  | fail m => trivial
  | choose w k ih => exact fun v => ih v (h v)

/-- An unaligned read of `eb` bytes where Kraken's load succeeds. -/
theorem readN_det (σ : St) (h : Inv σ) (seg : Segment) (hseg : NullData seg) (x : BitVec 64) (eb : Nat)
    (heb : eb = 2 ∨ eb = 4 ∨ eb = 8)
    (bs : List UInt8) (hbs : σ.mem.loadBytes x eb = some bs) (hlow : ∀ y, y ∈ σ.mem → Low y) :
    ((Logical_Mem_Read seg ⟨64, x⟩ ((eb : Int) * 8) .Memory_Read .Explicitly_Unaligned).run σ).Det
      (⟨8 * eb, BitVec.ofInt (8 * eb) (Int.ofBytes bs)⟩, σ) := by
  have hin := mem_of_loadBytes _ _ _ _ hbs
  have hload : Mem.loadInt σ.mem x eb = some (Int.ofBytes bs) := by simp [Mem.loadInt, hbs]
  have hl0 : Low x := by simpa using hlow _ (hin 0 (by omega))
  rw [Logical_Mem_Read_unaligned σ h seg hseg _ eb (by omega)]
  exact Logical_Mem_Read_det_sz σ h seg hseg _ eb (by omega) (by rcases heb with rfl | rfl | rfl <;> decide)
    .Memory_Read (by decide) _ hload hl0 (hlow _ (hin (eb - 1) (by omega)))

/-- An unaligned read of `eb` bytes faults or returns, leaving the state alone. -/
theorem readN_ok (σ : St) (h : Inv σ) (seg : Segment) (hseg : NullData seg) (x : BitVec 64) (eb : Nat)
    (heb : eb = 2 ∨ eb = 4 ∨ eb = 8) (hlow : ∀ y, y ∈ σ.mem → Low y) :
    ((Logical_Mem_Read seg ⟨64, x⟩ ((eb : Int) * 8) .Memory_Read .Explicitly_Unaligned).run σ).Ok (fun r => r.2 = σ) := by
  cases hl : σ.mem.loadBytes x eb with
  | some bs => exact ok_impN (readN_det σ h seg hseg x eb heb bs hl hlow).ok fun r hr => by rw [hr]
  | none =>
    rw [Logical_Mem_Read_unaligned σ h seg hseg _ eb (by omega)]
    exact ok_impN (Logical_Mem_Read_noret σ h seg hseg x eb (by omega) _ (by simp [Mem.loadInt, hl])) fun _ => False.elim

/-- Element `j` of a masked read, where Kraken's load of the whole vector succeeds. -/
theorem elem_readN_det (σ : St) (h : Inv σ) (seg : Segment) (hseg : NullData seg) (a : BitVec 64) (eb : Nat)
    (heb : eb = 2 ∨ eb = 4 ∨ eb = 8) (n : Nat)
    (bs : List UInt8) (hbs : σ.mem.loadBytes a n = some bs) (hlow : ∀ x, x ∈ σ.mem → Low x) (j : Nat)
    (hj : eb * j + eb ≤ n) :
    ((Logical_Mem_Read seg ((⟨64, a⟩ : Bits) + (j : Int) * (eb : Int)) ((eb : Int) * 8) .Memory_Read
      .Explicitly_Unaligned).run σ).Det (⟨8 * eb, BitVec.ofInt (8 * eb) (chunkN eb bs j)⟩, σ) := by
  rw [elem_addrN]
  exact readN_det σ h seg hseg _ eb heb _ (loadBytes_sub _ _ _ _ hbs (eb * j) eb hj) hlow

/-- Element `j` of a masked read faults where Kraken's load of it fails. -/
theorem elem_readN_fault (σ : St) (h : Inv σ) (seg : Segment) (hseg : NullData seg) (a : BitVec 64) (eb : Nat)
    (heb : eb = 2 ∨ eb = 4 ∨ eb = 8) (j : Nat)
    (hload : Mem.loadInt σ.mem (a + BitVec.ofNat 64 (eb * j)) eb = none) (P : Bits × St → Prop) :
    ¬ ((Logical_Mem_Read seg ((⟨64, a⟩ : Bits) + (j : Int) * (eb : Int)) ((eb : Int) * 8) .Memory_Read
      .Explicitly_Unaligned).run σ).All P := by
  rw [elem_addrN, Logical_Mem_Read_unaligned σ h seg hseg _ eb (by omega)]
  exact Logical_Mem_Read_fault σ h seg hseg _ eb (by omega) _ hload P

theorem zero_bitsN (n : Nat) : Isa.Zero ((n : Int) * 8) = ⟨8 * n, 0⟩ :=
  Bits.ext' _ _ (by omega) (by simp)

/-- The size and element-size facts of the masked-read lemmas. -/
theorem maskedN_facts (eb c : Nat) (heb : eb = 2 ∨ eb = 4 ∨ eb = 8) (hc : eb * c = 16 ∨ eb * c = 32 ∨ eb * c = 64) :
    0 < c ∧ c ≤ 32 ∧
    (IsaEq.eq (((eb * c : Nat) : Int) * 8) 16 || IsaEq.eq (((eb * c : Nat) : Int) * 8) 32 ||
      IsaEq.eq (((eb * c : Nat) : Int) * 8) 64 || IsaEq.eq (((eb * c : Nat) : Int) * 8) 128 ||
      IsaEq.eq (((eb * c : Nat) : Int) * 8) 256 || IsaEq.eq (((eb * c : Nat) : Int) * 8) 512) = true ∧
    (IsaEq.eq ((eb : Int) * 8) 8 || IsaEq.eq ((eb : Int) * 8) 16 || IsaEq.eq ((eb : Int) * 8) 32 ||
      IsaEq.eq ((eb : Int) * 8) 64) = true ∧
    Isa.div (((eb * c : Nat) : Int) * 8) ((eb : Int) * 8) = .ok (c : Int) ∧
    Isa.div ((eb : Int) * 8) 8 = .ok (eb : Int) ∧
    ((c : Int) - 1 - 0) * (eb : Int) + (eb : Int) - 1 = ((eb * c - 1 : Nat) : Int) := by
  have hsz : (IsaEq.eq (((eb * c : Nat) : Int) * 8) 16 || IsaEq.eq (((eb * c : Nat) : Int) * 8) 32 ||
      IsaEq.eq (((eb * c : Nat) : Int) * 8) 64 || IsaEq.eq (((eb * c : Nat) : Int) * 8) 128 ||
      IsaEq.eq (((eb * c : Nat) : Int) * 8) 256 || IsaEq.eq (((eb * c : Nat) : Int) * 8) 512) = true := by
    rcases hc with h | h | h <;> rw [h] <;> decide
  rcases heb with rfl | rfl | rfl <;>
    refine ⟨by omega, by omega, hsz, by decide, ?_, rfl, by omega⟩ <;>
    (simp only [Isa.div]; rw [ite_eq_left ⟨by omega, by decide⟩]; congr 1; omega)

theorem Masked_Vector_Mem_ReadN_det (σ : St) (h : Inv σ) (seg : Segment) (hseg : NullData seg) (a : BitVec 64)
    (eb c : Nat) (heb : eb = 2 ∨ eb = 4 ∨ eb = 8) (hc : eb * c = 16 ∨ eb * c = 32 ∨ eb * c = 64)
    (bs : List UInt8) (hbs : σ.mem.loadBytes a (eb * c) = some bs) (hlow : ∀ x, x ∈ σ.mem → Low x) :
    ((Masked_Vector_Mem_Read (((eb * c : Nat) : Int) * 8) ((eb : Int) * 8) false (Isa.All_Ones 64) seg ⟨64, a⟩
      true).run σ).Det (⟨8 * (eb * c), BitVec.ofInt (8 * (eb * c)) (Int.ofBytes bs)⟩, σ) := by
  obtain ⟨hc0, hc32, hsz, hes, hdiv, hdiv8, hhi⟩ := maskedN_facts eb c heb hc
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
    clz_allOnes c hc0]
  have hin := mem_of_loadBytes _ _ _ _ hbs
  have hl0 : Low a := by simpa using hlow _ (hin 0 (by omega))
  have hl1 : Low (a + BitVec.ofNat 64 (eb * c - 1)) := hlow _ (hin (eb * c - 1) (by omega))
  have ha0 : (⟨64, a⟩ : Bits) + Sliceable.slice ((0 : Int) * (eb : Int)) 0 64 = ⟨64, a⟩ := by
    simp
  have ha1 : (⟨64, a⟩ : Bits) + Sliceable.slice (((c : Int) - 1 - 0) * (eb : Int) + (eb : Int) - 1) 0 64 =
      ⟨64, a + BitVec.ofNat 64 (eb * c - 1)⟩ := by
    rw [hhi]
    simp
  rw [ha0, ha1]
  refine probe_bind σ h seg hseg a hl0 _ _ fun q hq => ?_
  rw [hq]
  refine probe_bind σ h seg hseg _ hl1 _ _ fun q hq => ?_
  rw [hq, Is_Alignment_Checking_Enabled_run σ h]
  simp only [Outcome.bind_ok, Bool.false_and, Bool.false_eq_true, ite_false, run_bind]
  rw [zero_bitsN, intRange_nat]
  refine (forIn_det σ (fun i b => Isa.setSlice b (i * ((eb : Int) * 8)) ((eb : Int) * 8)
    ⟨8 * eb, BitVec.ofInt (8 * eb) (chunkN eb bs i.toNat)⟩) _ _ _ fun i hi b => ?_).bind_det ?_
  · obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hi
    rw [List.mem_range] at hj
    have hb : Sliceable.slice (Isa.All_Ones 64) (j : Int) 1 = ⟨1, BitVec.allOnes 1⟩ := slice_allOnes j 1 (by omega)
    rw [Int.zero_add, hb]
    simp only [show IsaEq.eq (⟨1, BitVec.allOnes 1⟩ : Bits) (Isa.bv 1 1) = true from rfl, ite_true, run_bind,
      run_lift_ok, Outcome.bind_ok, Int.toNat_natCast]
    have hje : eb * j + eb ≤ eb * c := by rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left eb hj
    exact (elem_readN_det σ h seg hseg a eb heb (eb * c) bs hbs hlow j hje).bind_det rfl
  · rw [fold_chunksN_aux eb bs c (loadBytes_length _ _ _ _ hbs) c (Nat.le_refl c),
      List.take_of_length_le (by rw [loadBytes_length _ _ _ _ hbs]; exact Nat.le_refl _)]
    show Outcome.Det (.ok _) _
    congr 1
    refine Bits.ext' _ _ rfl ?_
    obtain ⟨x, hx⟩ := Int.eq_ofNat_of_zero_le (Int.ofBytes_ge_zero bs)
    rw [hx, Int.toNat_natCast, BitVec.ofInt_natCast]
    apply BitVec.eq_of_toNat_eq
    simp

theorem Masked_Vector_Mem_ReadN_fault (σ : St) (h : Inv σ) (seg : Segment) (hseg : NullData seg) (a : BitVec 64)
    (eb c : Nat) (heb : eb = 2 ∨ eb = 4 ∨ eb = 8) (hc : eb * c = 16 ∨ eb * c = 32 ∨ eb * c = 64)
    (hbs : σ.mem.loadBytes a (eb * c) = none) (hlow : ∀ x, x ∈ σ.mem → Low x) (P : Bits × St → Prop) :
    ¬ ((Masked_Vector_Mem_Read (((eb * c : Nat) : Int) * 8) ((eb : Int) * 8) false (Isa.All_Ones 64) seg ⟨64, a⟩
      true).run σ).All P := by
  obtain ⟨hc0, hc32, hsz, hes, hdiv, hdiv8, -⟩ := maskedN_facts eb c heb hc
  have hk : Sliceable.slice (Isa.All_Ones 64) 0 (c : Int) = ⟨c, BitVec.allOnes c⟩ :=
    slice_allOnes 0 c (by omega)
  have hz : Isa.Is_Zero ⟨c, BitVec.allOnes c⟩ = false := by
    simp only [Isa.Is_Zero, beq_eq_false_iff_ne, ne_eq]
    intro h0
    have := congrArg (fun v => v.getLsbD 0) h0
    simp at this; omega
  obtain ⟨j, hj, hjn⟩ : ∃ j < c, σ.mem.loadBytes (a + BitVec.ofNat 64 (eb * j)) eb = none := by
    apply Classical.byContradiction
    intro hne
    obtain ⟨bs, hb⟩ := loadBytes_of_chunksN σ.mem a eb c fun j hj => by
      cases hx : σ.mem.loadBytes (a + BitVec.ofNat 64 (eb * j)) eb with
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
  rw [zero_bitsN, intRange_nat]
  intro hall
  refine forIn_fault σ _ _ _ (fun i hi b => ?_) ⟨(j : Int), ?_, fun b Q => ?_⟩ _ ((Outcome.All_bind _ _ _).mp hall)
  · obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hi
    rw [List.mem_range] at hj
    have hb : Sliceable.slice (Isa.All_Ones 64) (j : Int) 1 = ⟨1, BitVec.allOnes 1⟩ := slice_allOnes j 1 (by omega)
    rw [Int.zero_add, hb]
    simp only [show IsaEq.eq (⟨1, BitVec.allOnes 1⟩ : Bits) (Isa.bv 1 1) = true from rfl, ite_true, run_bind,
      run_lift_ok, Outcome.bind_ok]
    rw [elem_addrN]
    exact (readN_ok σ h seg hseg _ eb heb hlow).bind fun r hr => ⟨hr, _, rfl⟩
  · exact List.mem_map.mpr ⟨j, List.mem_range.mpr hj, Int.zero_add _⟩
  · have hb : Sliceable.slice (Isa.All_Ones 64) (j : Int) 1 = ⟨1, BitVec.allOnes 1⟩ := slice_allOnes j 1 (by omega)
    simp only [hb, show IsaEq.eq (⟨1, BitVec.allOnes 1⟩ : Bits) (Isa.bv 1 1) = true from rfl, ite_true, run_bind,
      run_lift_ok, Outcome.bind_ok]
    intro hQ
    exact elem_readN_fault σ h seg hseg a eb heb j (by simp [Mem.loadInt, hjn]) _ ((Outcome.All_bind _ _ _).mp hQ)

/-- An unmasked EVEX vector load (`k0`, fault suppression, no broadcast) of `e`-bit elements, at
vector length `aw`, where Kraken's load of the whole vector succeeds returns Kraken's value. -/
theorem Masked_Vector_Mem_ReadN_det_rel (aw : AvxWidth) (e : Int) (he : e = 16 ∨ e = 32 ∨ e = 64)
    (st : MachineState) (σ : St) (h : Inv σ) (hr : Rel st σ) (seg : Segment) (hseg : NullData seg) (a : BitVec 64)
    (i : Int) (hload : Mem.loadInt st.data.dmem a aw.bytes = some i) :
    ((Masked_Vector_Mem_Read (aw.bits : Int) e false (Isa.All_Ones 64) seg ⟨64, a⟩ true).run σ).Det
      (⟨aw.bits, BitVec.ofInt aw.bits i⟩, σ) := by
  obtain ⟨bs, hbs, rfl⟩ := loadBytes_of_loadInt _ _ _ _ hload
  rw [← hr.mem] at hbs
  have hlow := hr.mem ▸ hr.memLow
  rcases he with rfl | rfl | rfl <;> cases aw
  · exact Masked_Vector_Mem_ReadN_det σ h seg hseg a 2 8 (by decide) (by decide) bs hbs hlow
  · exact Masked_Vector_Mem_ReadN_det σ h seg hseg a 2 16 (by decide) (by decide) bs hbs hlow
  · exact Masked_Vector_Mem_ReadN_det σ h seg hseg a 2 32 (by decide) (by decide) bs hbs hlow
  · exact Masked_Vector_Mem_ReadN_det σ h seg hseg a 4 4 (by decide) (by decide) bs hbs hlow
  · exact Masked_Vector_Mem_ReadN_det σ h seg hseg a 4 8 (by decide) (by decide) bs hbs hlow
  · exact Masked_Vector_Mem_ReadN_det σ h seg hseg a 4 16 (by decide) (by decide) bs hbs hlow
  · exact Masked_Vector_Mem_ReadN_det σ h seg hseg a 8 2 (by decide) (by decide) bs hbs hlow
  · exact Masked_Vector_Mem_ReadN_det σ h seg hseg a 8 4 (by decide) (by decide) bs hbs hlow
  · exact Masked_Vector_Mem_ReadN_det σ h seg hseg a 8 8 (by decide) (by decide) bs hbs hlow

/-- An unmasked EVEX vector load of `e`-bit elements faults where Kraken's load of the whole vector
fails. -/
theorem Masked_Vector_Mem_ReadN_fault_rel (aw : AvxWidth) (e : Int) (he : e = 16 ∨ e = 32 ∨ e = 64)
    (st : MachineState) (σ : St) (h : Inv σ) (hr : Rel st σ) (seg : Segment) (hseg : NullData seg) (a : BitVec 64)
    (hload : Mem.loadInt st.data.dmem a aw.bytes = none) (P : Bits × St → Prop) :
    ¬ ((Masked_Vector_Mem_Read (aw.bits : Int) e false (Isa.All_Ones 64) seg ⟨64, a⟩ true).run σ).All P := by
  have hbs : σ.mem.loadBytes a aw.bytes = none := by rw [hr.mem]; simpa [Mem.loadInt] using hload
  have hlow := hr.mem ▸ hr.memLow
  rcases he with rfl | rfl | rfl <;> cases aw
  · exact Masked_Vector_Mem_ReadN_fault σ h seg hseg a 2 8 (by decide) (by decide) hbs hlow P
  · exact Masked_Vector_Mem_ReadN_fault σ h seg hseg a 2 16 (by decide) (by decide) hbs hlow P
  · exact Masked_Vector_Mem_ReadN_fault σ h seg hseg a 2 32 (by decide) (by decide) hbs hlow P
  · exact Masked_Vector_Mem_ReadN_fault σ h seg hseg a 4 4 (by decide) (by decide) hbs hlow P
  · exact Masked_Vector_Mem_ReadN_fault σ h seg hseg a 4 8 (by decide) (by decide) hbs hlow P
  · exact Masked_Vector_Mem_ReadN_fault σ h seg hseg a 4 16 (by decide) (by decide) hbs hlow P
  · exact Masked_Vector_Mem_ReadN_fault σ h seg hseg a 8 2 (by decide) (by decide) hbs hlow P
  · exact Masked_Vector_Mem_ReadN_fault σ h seg hseg a 8 4 (by decide) (by decide) hbs hlow P
  · exact Masked_Vector_Mem_ReadN_fault σ h seg hseg a 8 8 (by decide) (by decide) hbs hlow P

end KrakenSDM.Spec
