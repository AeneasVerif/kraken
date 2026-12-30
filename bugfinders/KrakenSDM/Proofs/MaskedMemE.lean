module
public import KrakenSDM.Proofs.MaskedMem
import all Kraken.Mem

open Kraken.X64
open KrakenSDM KrakenSDM.Spec
/-!
# EVEX masked vector loads without a mask, at any element size

`Proofs/MaskedMem.lean` for loads of `c` elements of `e` bytes each (`e` = 1, 2, 4 or 8; the byte,
word, dword and qword lanes of `vpadd`): with an all-ones mask, no broadcast and fault suppression,
`Masked_Vector_Mem_Read` behaves like Kraken's single load of the whole vector. The numeric facts
about `e` and `c` (the spec's size assertions and divisions) are hypotheses, checked by `decide` at
each use.
-/

@[expose] public section
namespace KrakenSDM.Spec

/-- Bytes `e * i` to `e * i + e - 1` of `bs`, as the spec reads an `e`-byte element. -/
def chunkE (e : Nat) (bs : List UInt8) (i : Nat) : Int := Int.ofBytes ((bs.drop (e * i)).take e)

theorem fold_chunksE_aux (e : Nat) (bs : List UInt8) (c : Nat) (hlen : bs.length = e * c) :
    ∀ m, m ≤ c → ((List.range m).map (fun (j : Nat) => (0 : Int) + (j : Int))).foldl
      (fun b i => Isa.setSlice b (i * ((8 * e : Nat) : Int)) ((8 * e : Nat) : Int)
        ⟨8 * e, BitVec.ofInt (8 * e) (chunkE e bs i.toNat)⟩) ⟨8 * e * c, 0⟩ =
      ⟨8 * e * c, BitVec.ofNat (8 * e * c) (Int.ofBytes (bs.take (e * m))).toNat⟩
  | 0, _ => by simp [Int.ofBytes]
  | m + 1, hm => by
    rw [List.range_succ, List.map_append, List.foldl_append, fold_chunksE_aux e bs c hlen m (by omega)]
    simp only [List.map_cons, List.map_nil, List.foldl_cons, List.foldl_nil, Int.zero_add, Int.toNat_natCast]
    have hle : e * (m + 1) ≤ e * c := Nat.mul_le_mul_left e hm
    have hem : e * (m + 1) = e * m + e := Nat.mul_succ e m
    have htake : bs.take (e * (m + 1)) = bs.take (e * m) ++ (bs.drop (e * m)).take e := by
      rw [hem, List.take_add]
    have hl1 : (bs.take (e * m)).length = e * m := by simp; omega
    have hl2 : ((bs.drop (e * m)).take e).length = e := by simp; omega
    have hx := ofBytes_lt2 (bs.take (e * m))
    have hc : (chunkE e bs m).toNat < 2 ^ (8 * e) := by
      have := ofBytes_lt2 ((bs.drop (e * m)).take e); rw [hl2] at this; exact this
    rw [hl1] at hx
    have e1 : (m : Int) * ((8 * e : Nat) : Int) = ((8 * e * m : Nat) : Int) := by
      rw [Int.mul_comm, ← Int.natCast_mul]
    have e2 : BitVec.ofInt (8 * e) (chunkE e bs m) = BitVec.ofNat (8 * e) (chunkE e bs m).toNat := by
      have h0 : 0 ≤ chunkE e bs m := Int.ofBytes_ge_zero _
      obtain ⟨k, hk⟩ := Int.eq_ofNat_of_zero_le h0
      rw [hk, Int.toNat_natCast]; exact BitVec.ofInt_natCast _ _
    have h8 : 8 * e * m + 8 * e ≤ 8 * e * c := by
      rw [Nat.mul_assoc, Nat.mul_assoc, ← Nat.mul_add, ← Nat.mul_succ]; exact Nat.mul_le_mul_left 8 hle
    rw [e1, e2, setSlice_add (8 * e * c) (8 * e * m) (8 * e) _ _
      (by rw [show 8 * e * m = 8 * (e * m) by rw [Nat.mul_assoc]]; exact hx) hc h8]
    rw [htake, ofBytes_append, hl1, Bits.mk_inj]
    congr 1
    rw [chunkE]
    have h0 := Int.ofBytes_ge_zero (bs.take (e * m))
    have h0' := Int.ofBytes_ge_zero ((bs.drop (e * m)).take e)
    rw [show 8 * (e * m) = 8 * e * m by rw [Nat.mul_assoc]]
    obtain ⟨x, hx⟩ := Int.eq_ofNat_of_zero_le h0
    obtain ⟨y, hy⟩ := Int.eq_ofNat_of_zero_le h0'
    rw [hx, hy, Int.toNat_natCast, Int.toNat_natCast,
      show (x : Int) + 2 ^ (8 * e * m) * (y : Int) = ((x + 2 ^ (8 * e * m) * y : Nat) : Int) by push_cast; rfl,
      Int.toNat_natCast]

/-- A load of `e * c` bytes succeeds if each of its `c` `e`-byte pieces does. -/
theorem loadBytes_of_chunksE (m : Mem 64) (a : BitVec 64) (e : Nat) :
    ∀ c, (∀ j < c, ∃ bs, m.loadBytes (a + BitVec.ofNat 64 (e * j)) e = some bs) → ∃ bs, m.loadBytes a (e * c) = some bs
  | 0, _ => ⟨[], rfl⟩
  | c + 1, h => by
    obtain ⟨xs, hx⟩ := loadBytes_of_chunksE m a e c fun j hj => h j (by omega)
    obtain ⟨ys, hy⟩ := h c (by omega)
    refine ⟨xs ++ ys, ?_⟩
    rw [Nat.mul_succ, loadBytes_add, hx]
    simp [hy]

/-- The numeric facts about an element size of `e` bytes the proofs need, checked by `decide`. -/
structure ElemSize (e : Nat) : Prop where
  pos : 0 < e
  assert : (IsaEq.eq ((8 * e : Nat) : Int) 8 || IsaEq.eq ((8 * e : Nat) : Int) 16 ||
    IsaEq.eq ((8 * e : Nat) : Int) 32 || IsaEq.eq ((8 * e : Nat) : Int) 64) = true
  read : (IsaEq.eq ((e : Int) * 8) 8 || IsaEq.eq ((e : Int) * 8) 16 || IsaEq.eq ((e : Int) * 8) 32 ||
      IsaEq.eq ((e : Int) * 8) 64 || IsaEq.eq ((e : Int) * 8) 80 || IsaEq.eq ((e : Int) * 8) 112 ||
      IsaEq.eq ((e : Int) * 8) 128 || IsaEq.eq ((e : Int) * 8) 224 || IsaEq.eq ((e : Int) * 8) 256 ||
      IsaEq.eq ((e : Int) * 8) 384 || IsaEq.eq ((e : Int) * 8) 512 || IsaEq.eq ((e : Int) * 8) 1024) = true
  div8 : Isa.div ((8 * e : Nat) : Int) 8 = .ok (e : Int)

/-- The numeric facts about `c` elements of `e` bytes. -/
structure VecSize (e c : Nat) : Prop where
  pos : 0 < c
  le64 : c ≤ 64
  assert : (IsaEq.eq ((8 * e * c : Nat) : Int) 16 || IsaEq.eq ((8 * e * c : Nat) : Int) 32 ||
      IsaEq.eq ((8 * e * c : Nat) : Int) 64 || IsaEq.eq ((8 * e * c : Nat) : Int) 128 ||
      IsaEq.eq ((8 * e * c : Nat) : Int) 256 || IsaEq.eq ((8 * e * c : Nat) : Int) 512) = true
  div : Isa.div ((8 * e * c : Nat) : Int) ((8 * e : Nat) : Int) = .ok (c : Int)
  hi : ((c : Int) - 1 - 0) * (e : Int) + (e : Int) - 1 = ((e * c - 1 : Nat) : Int)

theorem elem_addrE (a : BitVec 64) (e j : Nat) :
    (⟨64, a⟩ : Bits) + (j : Int) * (e : Int) = ⟨64, a + BitVec.ofNat 64 (e * j)⟩ := by
  show (⟨64, a + BitVec.ofInt 64 ((j : Int) * (e : Int))⟩ : Bits) = _
  rw [Int.mul_comm, ← Int.natCast_mul, BitVec.ofInt_natCast]

private theorem ok_impE {α} {x : Outcome α} {P Q : α → Prop} (h : x.Ok P) (hpq : ∀ a, P a → Q a) : x.Ok Q := by
  induction x with
  | ok a => exact hpq a h
  | exc v => trivial
  | fail m => trivial
  | choose w k ih => exact fun v => ih v (h v)

/-- An `e`-byte unaligned read where Kraken's load succeeds. -/
theorem readE_det (e : Nat) (he : ElemSize e) (σ : St) (h : Inv σ) (seg : Segment) (hseg : NullData seg)
    (x : BitVec 64) (bs : List UInt8) (hbs : σ.mem.loadBytes x e = some bs) (hlow : ∀ y, y ∈ σ.mem → Low y) :
    ((Logical_Mem_Read seg ⟨64, x⟩ ((8 * e : Nat) : Int) .Memory_Read .Explicitly_Unaligned).run σ).Det
      (⟨8 * e, BitVec.ofInt (8 * e) (Int.ofBytes bs)⟩, σ) := by
  have hin := mem_of_loadBytes _ _ _ _ hbs
  have hload : Mem.loadInt σ.mem x e = some (Int.ofBytes bs) := by simp [Mem.loadInt, hbs]
  have hl0 : Low x := by simpa using hlow _ (hin 0 he.pos)
  rw [show ((8 * e : Nat) : Int) = (e : Int) * 8 by omega, Logical_Mem_Read_unaligned σ h seg hseg _ e he.pos]
  have := Logical_Mem_Read_det_sz σ h seg hseg _ e he.pos he.read .Memory_Read (by decide) _ hload hl0
    (hlow _ (hin (e - 1) (by have := he.pos; omega)))
  exact this

theorem readE_ok (e : Nat) (he : ElemSize e) (σ : St) (h : Inv σ) (seg : Segment) (hseg : NullData seg)
    (x : BitVec 64) (hlow : ∀ y, y ∈ σ.mem → Low y) :
    ((Logical_Mem_Read seg ⟨64, x⟩ ((8 * e : Nat) : Int) .Memory_Read .Explicitly_Unaligned).run σ).Ok
      (fun r => r.2 = σ) := by
  cases hl : σ.mem.loadBytes x e with
  | some bs => exact ok_impE (readE_det e he σ h seg hseg x bs hl hlow).ok fun r hr => by rw [hr]
  | none =>
    rw [show ((8 * e : Nat) : Int) = (e : Int) * 8 by omega, Logical_Mem_Read_unaligned σ h seg hseg _ e he.pos]
    exact ok_impE (Logical_Mem_Read_noret σ h seg hseg x e he.pos _ (by simp [Mem.loadInt, hl])) fun _ => False.elim

theorem zero_bitsE (e c : Nat) : Isa.Zero ((8 * e * c : Nat) : Int) = ⟨8 * e * c, 0⟩ := by
  simp only [Isa.Zero, Int.toNat_natCast]

theorem Masked_Vector_Mem_Read_detE (σ : St) (h : Inv σ) (seg : Segment) (hseg : NullData seg) (a : BitVec 64)
    (e c : Nat) (he : ElemSize e) (hc : VecSize e c) (bs : List UInt8) (hbs : σ.mem.loadBytes a (e * c) = some bs)
    (hlow : ∀ x, x ∈ σ.mem → Low x) :
    ((Masked_Vector_Mem_Read ((8 * e * c : Nat) : Int) ((8 * e : Nat) : Int) false (Isa.All_Ones 64) seg ⟨64, a⟩
      true).run σ).Det (⟨8 * e * c, BitVec.ofInt (8 * e * c) (Int.ofBytes bs)⟩, σ) := by
  have hc0 := hc.pos
  have he0 := he.pos
  have hk : Sliceable.slice (Isa.All_Ones 64) 0 (c : Int) = ⟨c, BitVec.allOnes c⟩ :=
    slice_allOnes 0 c (by have := hc.le64; omega)
  have hz : Isa.Is_Zero ⟨c, BitVec.allOnes c⟩ = false := by
    simp only [Isa.Is_Zero, beq_eq_false_iff_ne, ne_eq]
    intro h0
    have := congrArg (fun v => v.getLsbD 0) h0
    simp at this; omega
  unfold Masked_Vector_Mem_Read
  simp only [run_bind, Isa.assert, hc.assert, he.assert, ite_true, Outcome.pure_eq, run_lift_ok, Outcome.bind_ok,
    hc.div, he.div8, hk, hz, Logic.and_bool, Logic.not_bool, Bool.false_and, Bool.false_eq_true, ite_false,
    ctz_allOnes c hc0, clz_allOnes c hc0]
  have hin := mem_of_loadBytes _ _ _ _ hbs
  have hpos : 0 < e * c := Nat.mul_pos he0 hc0
  have hl0 : Low a := by simpa using hlow _ (hin 0 hpos)
  have hl1 : Low (a + BitVec.ofNat 64 (e * c - 1)) := hlow _ (hin (e * c - 1) (by omega))
  have ha0 : (⟨64, a⟩ : Bits) + Sliceable.slice ((0 : Int) * (e : Int)) 0 64 = ⟨64, a⟩ := by
    simp
  have ha1 : (⟨64, a⟩ : Bits) + Sliceable.slice (((c : Int) - 1 - 0) * (e : Int) + (e : Int) - 1) 0 64 =
      ⟨64, a + BitVec.ofNat 64 (e * c - 1)⟩ := by
    rw [hc.hi]
    simp
  rw [ha0, ha1]
  refine probe_bind σ h seg hseg a hl0 _ _ fun q hq => ?_
  rw [hq]
  refine probe_bind σ h seg hseg _ hl1 _ _ fun q hq => ?_
  rw [hq, Is_Alignment_Checking_Enabled_run σ h]
  simp only [Outcome.bind_ok, Bool.false_and, Bool.false_eq_true, ite_false, run_bind]
  rw [zero_bitsE, intRange_nat]
  refine (forIn_det σ (fun i b => Isa.setSlice b (i * ((8 * e : Nat) : Int)) ((8 * e : Nat) : Int)
    ⟨8 * e, BitVec.ofInt (8 * e) (chunkE e bs i.toNat)⟩) _ _ _ fun i hi b => ?_).bind_det ?_
  · obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hi
    rw [List.mem_range] at hj
    have hb : Sliceable.slice (Isa.All_Ones 64) (j : Int) 1 = ⟨1, BitVec.allOnes 1⟩ :=
      slice_allOnes j 1 (by have := hc.le64; omega)
    rw [Int.zero_add, hb]
    simp only [show IsaEq.eq (⟨1, BitVec.allOnes 1⟩ : Bits) (Isa.bv 1 1) = true from rfl, ite_true, run_bind,
      run_lift_ok, Outcome.bind_ok, Int.toNat_natCast]
    rw [elem_addrE]
    have hj' : e * j + e ≤ e * c := by rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left e hj
    exact (readE_det e he σ h seg hseg _ _ (loadBytes_sub _ _ _ _ hbs (e * j) e hj') hlow).bind_det rfl
  · rw [fold_chunksE_aux e bs c (loadBytes_length _ _ _ _ hbs) c (Nat.le_refl c),
      List.take_of_length_le (by rw [loadBytes_length _ _ _ _ hbs]; exact Nat.le_refl _)]
    show Outcome.Det (.ok _) _
    congr 1
    refine Bits.ext' _ _ rfl ?_
    obtain ⟨x, hx⟩ := Int.eq_ofNat_of_zero_le (Int.ofBytes_ge_zero bs)
    rw [hx, Int.toNat_natCast, BitVec.ofInt_natCast]
    rfl

theorem Masked_Vector_Mem_Read_faultE (σ : St) (h : Inv σ) (seg : Segment) (hseg : NullData seg) (a : BitVec 64)
    (e c : Nat) (he : ElemSize e) (hc : VecSize e c) (hbs : σ.mem.loadBytes a (e * c) = none)
    (hlow : ∀ x, x ∈ σ.mem → Low x) (P : Bits × St → Prop) :
    ¬ ((Masked_Vector_Mem_Read ((8 * e * c : Nat) : Int) ((8 * e : Nat) : Int) false (Isa.All_Ones 64) seg ⟨64, a⟩
      true).run σ).All P := by
  have hc0 := hc.pos
  have hk : Sliceable.slice (Isa.All_Ones 64) 0 (c : Int) = ⟨c, BitVec.allOnes c⟩ :=
    slice_allOnes 0 c (by have := hc.le64; omega)
  have hz : Isa.Is_Zero ⟨c, BitVec.allOnes c⟩ = false := by
    simp only [Isa.Is_Zero, beq_eq_false_iff_ne, ne_eq]
    intro h0
    have := congrArg (fun v => v.getLsbD 0) h0
    simp at this; omega
  obtain ⟨j, hj, hjn⟩ : ∃ j < c, σ.mem.loadBytes (a + BitVec.ofNat 64 (e * j)) e = none := by
    apply Classical.byContradiction
    intro hne
    obtain ⟨bs, hb⟩ := loadBytes_of_chunksE σ.mem a e c fun j hj => by
      cases hx : σ.mem.loadBytes (a + BitVec.ofNat 64 (e * j)) e with
      | some bs => exact ⟨bs, rfl⟩
      | none => exact absurd ⟨j, hj, hx⟩ hne
    rw [hbs] at hb; cases hb
  unfold Masked_Vector_Mem_Read
  simp only [run_bind, Isa.assert, hc.assert, he.assert, ite_true, Outcome.pure_eq, run_lift_ok, Outcome.bind_ok,
    hc.div, he.div8, hk, hz, Logic.and_bool, Logic.not_bool, Bool.false_and, Bool.false_eq_true, ite_false,
    ctz_allOnes c hc0, clz_allOnes c hc0]
  refine probe_not σ h seg hseg _ _ _ fun q hq => ?_
  rw [hq]
  refine probe_not σ h seg hseg _ _ _ fun q hq => ?_
  rw [hq, Is_Alignment_Checking_Enabled_run σ h]
  simp only [Outcome.bind_ok, Bool.false_and, Bool.false_eq_true, ite_false, run_bind]
  rw [zero_bitsE, intRange_nat]
  intro hall
  refine forIn_fault σ _ _ _ (fun i hi b => ?_) ⟨(j : Int), ?_, fun b Q => ?_⟩ _ ((Outcome.All_bind _ _ _).mp hall)
  · obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hi
    rw [List.mem_range] at hj
    have hb : Sliceable.slice (Isa.All_Ones 64) (j : Int) 1 = ⟨1, BitVec.allOnes 1⟩ :=
      slice_allOnes j 1 (by have := hc.le64; omega)
    rw [Int.zero_add, hb]
    simp only [show IsaEq.eq (⟨1, BitVec.allOnes 1⟩ : Bits) (Isa.bv 1 1) = true from rfl, ite_true, run_bind,
      run_lift_ok, Outcome.bind_ok]
    rw [elem_addrE]
    exact (readE_ok e he σ h seg hseg _ hlow).bind fun r hr => ⟨hr, _, rfl⟩
  · exact List.mem_map.mpr ⟨j, List.mem_range.mpr hj, Int.zero_add _⟩
  · have hb : Sliceable.slice (Isa.All_Ones 64) (j : Int) 1 = ⟨1, BitVec.allOnes 1⟩ :=
      slice_allOnes j 1 (by have := hc.le64; omega)
    simp only [hb, show IsaEq.eq (⟨1, BitVec.allOnes 1⟩ : Bits) (Isa.bv 1 1) = true from rfl, ite_true, run_bind,
      run_lift_ok, Outcome.bind_ok]
    intro hQ
    rw [elem_addrE, show ((8 * e : Nat) : Int) = (e : Int) * 8 by omega,
      Logical_Mem_Read_unaligned σ h seg hseg _ e he.pos] at hQ
    exact Logical_Mem_Read_fault σ h seg hseg _ e he.pos _ (by simp [Mem.loadInt, hjn]) _
      ((Outcome.All_bind _ _ _).mp hQ)

theorem Masked_Vector_Mem_Read_det_relE (st : MachineState) (σ : St) (h : Inv σ) (hr : Rel st σ) (seg : Segment)
    (hseg : NullData seg) (a : BitVec 64) (e c : Nat) (he : ElemSize e) (hc : VecSize e c) (i : Int)
    (hload : Mem.loadInt st.data.dmem a (e * c) = some i) :
    ((Masked_Vector_Mem_Read ((8 * e * c : Nat) : Int) ((8 * e : Nat) : Int) false (Isa.All_Ones 64) seg ⟨64, a⟩
      true).run σ).Det (⟨8 * e * c, BitVec.ofInt (8 * e * c) i⟩, σ) := by
  obtain ⟨bs, hbs, rfl⟩ := loadBytes_of_loadInt _ _ _ _ hload
  rw [← hr.mem] at hbs
  exact Masked_Vector_Mem_Read_detE σ h seg hseg a e c he hc bs hbs (hr.mem ▸ hr.memLow)

theorem Masked_Vector_Mem_Read_fault_relE (st : MachineState) (σ : St) (h : Inv σ) (hr : Rel st σ) (seg : Segment)
    (hseg : NullData seg) (a : BitVec 64) (e c : Nat) (he : ElemSize e) (hc : VecSize e c)
    (hload : Mem.loadInt st.data.dmem a (e * c) = none) (P : Bits × St → Prop) :
    ¬ ((Masked_Vector_Mem_Read ((8 * e * c : Nat) : Int) ((8 * e : Nat) : Int) false (Isa.All_Ones 64) seg ⟨64, a⟩
      true).run σ).All P :=
  Masked_Vector_Mem_Read_faultE σ h seg hseg a e c he hc (by rw [hr.mem]; simpa [Mem.loadInt] using hload)
    (hr.mem ▸ hr.memLow) P

end KrakenSDM.Spec
