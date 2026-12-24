module

public import KrakenASL.Proofs.Mem
import all Kraken.Mem

/-! # The spec's memory access for a pair

A load or store pair (`LDP`, `STP`, `LDPSW`) makes one access of twice the register size with
`ispair` set. The spec's `Mem` then checks alignment against the size of one register, and either
makes one access (FEAT_LSE2, within the atomicity granule), or two, one per register (aligned), or
one per byte (misaligned). Whichever path it takes, a read returns the bytes little-endian, and a
write stores them, when every byte is mapped; when one is not, the access faults. Kraken makes two
accesses, one per register, lower address first. -/

@[expose] public section

open Kraken.AArch64

namespace KrakenASL.Proofs

open KrakenASL KrakenASL.Spec KrakenASL.Asl

theorem Nat.ofBytes_append (l1 l2 : List UInt8) :
    Nat.ofBytes (l1 ++ l2) = Nat.ofBytes l1 + Nat.ofBytes l2 * 256 ^ l1.length := by
  induction l1 with
  | nil => simp [Nat.ofBytes]
  | cons a l ih =>
    simp only [Nat.ofBytes, List.cons_append, List.foldr_cons, List.length_cons] at ih ⊢
    rw [ih, Nat.pow_succ]
    simp only [Nat.add_mul, Nat.mul_assoc]
    omega

/-- Writing `m` bytes, valued `v`, above a value whose low bytes are `l` (and the rest zero). -/
theorem setSlice_chunk (N m : Nat) (l : List UInt8) (v : Nat) (hv : v < 2 ^ (8 * m))
    (hk : 8 * (l.length + m) ≤ N) :
    (BitVec.ofNat N (Nat.ofBytes l) &&& ~~~((BitVec.allOnes (8 * m)).setWidth N <<< (8 * l.length))) |||
        (((BitVec.ofNat (8 * m) v).setWidth (8 * m)).setWidth N <<< (8 * l.length)) =
      BitVec.ofNat N (Nat.ofBytes l + v * 2 ^ (8 * l.length)) := by
  have hl := Nat.ofBytes_lt l
  rw [pow256] at hl
  have hpN : 2 ^ (8 * l.length) * 2 ^ (8 * m) ≤ 2 ^ N := by
    rw [← Nat.pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have hx : BitVec.ofNat N (Nat.ofBytes l) &&& ~~~((BitVec.allOnes (8 * m)).setWidth N <<< (8 * l.length)) =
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
  have h1 : 1 ≤ 2 ^ (8 * m) := Nat.one_le_two_pow
  have h2 : 1 ≤ 2 ^ (8 * l.length) := Nat.one_le_two_pow
  have hvN : v < 2 ^ N := Nat.lt_of_lt_of_le hv (by
    have := Nat.mul_le_mul_left (2 ^ (8 * m)) h2
    rw [Nat.mul_one] at this
    exact Nat.le_trans this (by rw [Nat.mul_comm]; exact hpN))
  have hlN : Nat.ofBytes l < 2 ^ N := Nat.lt_of_lt_of_le hl (by
    have := Nat.mul_le_mul_left (2 ^ (8 * l.length)) h1
    rw [Nat.mul_one] at this
    exact Nat.le_trans this hpN)
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_or, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    BitVec.toNat_setWidth, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt hv, Nat.mod_eq_of_lt hv, Nat.mod_eq_of_lt hvN, Nat.mod_eq_of_lt hlN]
  have hlt : v <<< (8 * l.length) < 2 ^ N := by
    rw [Nat.shiftLeft_eq]
    calc v * 2 ^ (8 * l.length) < 2 ^ (8 * m) * 2 ^ (8 * l.length) :=
          Nat.mul_lt_mul_of_pos_right hv (Nat.two_pow_pos _)
      _ ≤ 2 ^ N := by rw [Nat.mul_comm]; exact hpN
  have hsum : Nat.ofBytes l + v * 2 ^ (8 * l.length) < 2 ^ N := by
    calc Nat.ofBytes l + v * 2 ^ (8 * l.length)
        < 2 ^ (8 * l.length) + v * 2 ^ (8 * l.length) := by omega
      _ = (v + 1) * 2 ^ (8 * l.length) := by rw [Nat.add_mul, Nat.one_mul]; omega
      _ ≤ 2 ^ (8 * m) * 2 ^ (8 * l.length) := Nat.mul_le_mul_right _ (by omega)
      _ ≤ 2 ^ N := by rw [Nat.mul_comm]; exact hpN
  rw [Nat.mod_eq_of_lt hlt, Nat.mod_eq_of_lt hsum]
  rw [Nat.or_comm, ← Nat.shiftLeft_add_eq_or_of_lt hl, Nat.shiftLeft_eq]
  omega

theorem setSlice_half_run {σ' ε} (s : σ') (k : Nat) (l : List UInt8) (hl : l.length = k ∨ l = [])
    (bs : List UInt8) (hb : bs.length = k) :
    (Bits.setSlice ⟨8 * (2 * k), BitVec.ofNat (8 * (2 * k)) (Nat.ofBytes l)⟩ ((8 * l.length : Nat) : Int)
      ((8 * k : Nat) : Int) ⟨8 * k, BitVec.ofNat (8 * k) (Nat.ofBytes bs)⟩ : M σ' ε Bits).run s =
      .ok (⟨8 * (2 * k), BitVec.ofNat (8 * (2 * k)) (Nat.ofBytes (l ++ bs))⟩, s) := by
  have hlen : l.length ≤ k := by rcases hl with h | h <;> simp [h]
  simp only [Bits.setSlice]
  rw [ite_eq_left (by omega)]
  show Outcome.ok _ = _
  simp only [Int.toNat_natCast]
  rw [setSlice_chunk (8 * (2 * k)) k l _ (by have := Nat.ofBytes_lt bs; rw [pow256, hb] at this; exact this)
    (by omega), Nat.ofBytes_append, pow256]

/-- Kraken's two loads of one register each are one load of both. -/
theorem loadBytes_append (m : Asl.Mem) (addr : BitVec 64) (k : Nat) (b1 b2 : List UInt8)
    (h1 : m.loadBytes addr k = some b1) (h2 : m.loadBytes (addr + BitVec.ofNat 64 k) k = some b2) :
    m.loadBytes addr (k + k) = some (b1 ++ b2) := by
  unfold _root_.Mem.loadBytes at *
  rw [List.range_add, List.map_append, List.mapM_append, h1, List.map_map]
  have : ((List.map (fun x => k + x) (List.range k)).map (fun i => m.get? (addr + BitVec.ofNat 64 i))) =
      (List.range k).map (fun i => m.get? (addr + BitVec.ofNat 64 k + BitVec.ofNat 64 i)) := by
    rw [List.map_map]
    congr 1; funext i
    simp only [Function.comp, BitVec.ofNat_add, BitVec.add_assoc]
  rw [Function.comp_def] at *
  simp only [List.map_map, Function.comp_def] at this
  rw [this, h2]
  rfl

theorem mapped_split (m : Asl.Mem) (addr : BitVec 64) (k k' : Nat)
    (h : Asl.Mem.mapped m addr (k + k') = true) :
    Asl.Mem.mapped m addr k = true ∧ Asl.Mem.mapped m (addr + BitVec.ofNat 64 k) k' = true := by
  simp only [Asl.Mem.mapped, List.all_eq_true, List.mem_range] at h ⊢
  refine ⟨fun i hi => h i (by omega), fun i hi => ?_⟩
  have := h (k + i) (by omega)
  rwa [BitVec.ofNat_add, ← BitVec.add_assoc] at this

/-- One load of both registers is Kraken's two loads of one each. -/
theorem loadBytes_split (m : Asl.Mem) (addr : BitVec 64) (k : Nat) (bs : List UInt8)
    (h : m.loadBytes addr (k + k) = some bs) :
    ∃ b1 b2, bs = b1 ++ b2 ∧ b1.length = k ∧ b2.length = k ∧ m.loadBytes addr k = some b1 ∧
      m.loadBytes (addr + BitVec.ofNat 64 k) k = some b2 := by
  obtain ⟨hm1, hm2⟩ := mapped_split m addr k k (mapped_of_loadBytes h)
  obtain ⟨b1, h1⟩ := loadBytes_of_mapped hm1
  obtain ⟨b2, h2⟩ := loadBytes_of_mapped hm2
  have := loadBytes_append m addr k b1 b2 h1 h2
  rw [h] at this
  exact ⟨b1, b2, Option.some.inj this, (loadBytes_spec h1).1, (loadBytes_spec h2).1, h1, h2⟩

theorem div2_run (σ : St) (k : Nat) :
    (Asl.div ((8 * (2 * k) : Nat) : Int) 2 : M Int).run σ = .ok (((8 * k : Nat) : Int), σ) := by
  simp only [Asl.div]; rw [ite_eq_left (by omega)]; show Outcome.ok _ = _; congr 2
  show ((8 * (2 * k) : Nat) : Int) / 2 = ((8 * k : Nat) : Int); omega

theorem checkHalf (k : Nat) (hk : k = 4 ∨ k = 8) :
    (Asl.checkInt ((8 * k : Nat) : Int) ((((8 * k : Nat) : Int) == 32) || (((8 * k : Nat) : Int) == 64) ||
      (((8 * k : Nat) : Int) == 128)) : M Int) = pure ((8 * k : Nat) : Int) := by
  rcases hk with rfl | rfl <;> rfl

theorem addrInc_nat (σ : St) (h : Inv σ) (addr : BitVec 64) (k : Nat) (a : AccessDescriptor)
    (ha : a.el = Bits.lit 2 0) :
    (AddressIncrement ⟨64, addr⟩ (k : Int) a).run σ = .ok (⟨64, addr + BitVec.ofNat 64 k⟩, σ) := by
  rw [addressIncrement_run σ h _ _ a rfl ha]
  simp

/-- The high half of an aligned pair is aligned. -/
theorem aligned_add (addr : BitVec 64) (k : Nat) (hk : k = 4 ∨ k = 8) (hA : addr.toNat % k = 0) :
    (addr + BitVec.ofNat 64 k).toNat % k = 0 := by
  have := addr.isLt
  rw [BitVec.toNat_add, BitVec.toNat_ofNat]
  rcases hk with rfl | rfl <;> omega

theorem setSlice_lo_run {σ' ε} (s : σ') (k : Nat) (bs : List UInt8) (hb : bs.length = k) :
    (Bits.setSlice ⟨8 * (2 * k), 0⟩ 0 ((8 * k : Nat) : Int) ⟨8 * k, BitVec.ofNat (8 * k) (Nat.ofBytes bs)⟩ :
      M σ' ε Bits).run s = .ok (⟨8 * (2 * k), BitVec.ofNat (8 * (2 * k)) (Nat.ofBytes bs)⟩, s) := by
  have := setSlice_half_run (ε := ε) s k [] (.inr rfl) bs hb
  simpa [Nat.ofBytes] using this

theorem setSlice_hi_run {σ' ε} (s : σ') (k : Nat) (b1 b2 : List UInt8) (h1 : b1.length = k)
    (h2 : b2.length = k) :
    (Bits.setSlice ⟨8 * (2 * k), BitVec.ofNat (8 * (2 * k)) (Nat.ofBytes b1)⟩ ((8 * k : Nat) : Int)
      ((8 * k : Nat) : Int) ⟨8 * k, BitVec.ofNat (8 * k) (Nat.ofBytes b2)⟩ : M σ' ε Bits).run s =
      .ok (⟨8 * (2 * k), BitVec.ofNat (8 * (2 * k)) (Nat.ofBytes (b1 ++ b2))⟩, s) := by
  have := setSlice_half_run (ε := ε) s k b1 (.inl h1) b2 h2
  rwa [h1] at this

/-- The spec's misaligned read after byte 0: bytes `1` to `n - 1`, one at a time. -/
theorem read_loop (σ : St) (h : Inv σ) (n : Nat) (hn1 : 1 < n) (addr : BitVec 64) (bs : List UInt8)
    (hl : σ.mem.loadBytes addr n = some bs) (al : Bool) (acc : AccessDescriptor)
    (hel : acc.el = Bits.lit 2 0) (hlow : MemLow σ.mem) :
    (forIn (List.map (fun k => 1 + Int.ofNat k) (List.range ((n : Int) - 1 - 1 + 1).toNat))
        (setByte ⟨8 * n, 0⟩ 0 ⟨8, (bs.getD 0 0).toBitVec⟩)
        (fun (l_i : Int) (r : Bits) => (do
          let x ← AddressIncrement ⟨64, addr⟩ l_i acc
          let y ← AArch64_MemSingle 8 x acc al
          let z ← Bits.setSlice r (l_i * 8) 8 y
          pure (ForInStep.yield z) : Spec.M (ForInStep Bits)))).run σ =
      .ok (⟨8 * n, BitVec.ofNat (8 * n) (Nat.ofBytes bs)⟩, σ) := by
  obtain ⟨hlen, hget⟩ := loadBytes_spec hl
  have hr : (((n : Int) - 1 - 1 + 1).toNat) = bs.length - 1 := by omega
  have hv0 : (setByte ⟨8 * n, 0⟩ 0 ⟨8, (bs.getD 0 0).toBitVec⟩).w = 8 * n := rfl
  have hfold := bytes_value (8 * n) bs (by omega) (by omega)
  rw [hr, forIn_run σ (fun v : Bits => v.w = 8 * n)
    (fun i v => setByte v (i * 8) ⟨8, (bs.getD i.toNat 0).toBitVec⟩) _ _ _ hv0 ?_ ?_, hfold]
  · intro i _ v hv; exact hv
  · intro i hi v hv
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hi
    rw [List.mem_range] at hj
    have hjk : j + 1 < n := by omega
    have hb1 : σ.mem.get? (addr + BitVec.ofNat 64 (j + 1)) = some (bs.getD (j + 1) 0) := by
      rw [hget (j + 1) hjk, List.getElem?_eq_getElem (by omega)]
      simp [List.getD, List.getElem?_eq_getElem (show j + 1 < bs.length by omega)]
    have e3 : (1 + Int.ofNat j).toNat = j + 1 := by simp; omega
    have hsl := setSlice_run (ε := Exn) σ v ⟨8, (bs.getD (j + 1) 0).toBitVec⟩
      ((1 + Int.ofNat j) * 8) ⟨by omega, by rw [hv]; omega⟩
    simp only [bind_run]
    rw [addressIncrement_run σ h ⟨64, addr⟩ _ _ rfl hel]
    simp only [ofInt_idx, BitVec.setWidth_eq, Outcome.ok_bind',
      memSingle8_run σ _ _ _ _ hb1 h hel (low_of_isSome hlow (by rw [hb1]; rfl)), pure_run, e3, hsl]

/-- A pair read of `2 * k` bytes, every one mapped, returns them little-endian. -/
theorem mem_read_pair (σ : St) (h : Inv σ) (k : Nat) (hk : k = 4 ∨ k = 8)
    (addr : BitVec 64) (a : AccessDescriptor) (ha : GprAcc a) (hp : a.ispair = true)
    (hh : a.highestaddressfirst = false) (bs : List UInt8)
    (hl : σ.mem.loadBytes addr (2 * k) = some bs) (hlow : MemLow σ.mem) :
    (Spec.Mem ((8 * (2 * k) : Nat) : Int) ⟨64, addr⟩ a).run σ =
      .ok (⟨8 * (2 * k), BitVec.ofNat (8 * (2 * k)) (Nat.ofBytes bs)⟩, σ) := by
  obtain ⟨g, hg⟩ := sca_run σ h addr (2 * k)
  have e1 : (AccessType.AccessType_GPR == AccessType.AccessType_ASIMD) = false := rfl
  have e2 : (AccessType.AccessType_GPR == AccessType.AccessType_SVE) = false := rfl
  have hz : (Asl.Int.slice 0 0 ((8 * (2 * k) : Nat) : Int) : M Bits).run σ =
      .ok (⟨8 * (2 * k), 0⟩, σ) := by
    simp only [Asl.Int.slice]; rw [ite_eq_left (by omega)]
    show Outcome.ok _ = _; congr 3 <;> simp
  have hk0 : 0 < k := by omega
  have hla : Low addr := low_of_mapped0 hlow (mapped_of_loadBytes hl) (by omega)
  have hmsL : σ.oracle_IsFeatureImplemented Feature.FEAT_LSE2 = true → g = true → ∀ al, _ :=
    fun hL hg' al => memSingle_run σ _ (2 * k) rfl addr a al bs hl h ha.el hla
      (singleCheck_run σ addr (2 * k) (by omega) (by omega) a
        (fun hf => absurd (hL.symm.trans hf) (by decide)) (fun _ => hg' ▸ hg))
  obtain ⟨b1, b2, rfl, hl1, hl2, hb1, hb2⟩ := loadBytes_split σ.mem addr k bs (by rw [← Nat.two_mul]; exact hl)
  simp only [Spec.Mem, bind_run, Outcome.ok_bind', hp, ha.exclusive, Bool.not_false, ite_true, div2_run, checkHalf k hk, div8_run, pure_run, isAligned_run σ addr k hk0,
    checkAlign_run σ h _ a ha, ha.acctype, e1, e2, Bool.false_and, Bool.and_false, IsFeatureImplemented,
    getThe_run, ite_run, hg, hz, Bool.false_eq_true, ite_false, Bool.and_true, hh]
  have hm1 : (addr.toNat % k == 0) = true → ∀ (acc : AccessDescriptor) al, acc.el = Bits.lit 2 0 →
      (AArch64_MemSingle ((8 * k : Nat) : Int) ⟨64, addr⟩ acc al).run σ =
        .ok (⟨8 * k, BitVec.ofNat (8 * k) (Nat.ofBytes b1)⟩, σ) :=
    fun hA acc al hel => memSingle_run σ _ k rfl addr acc al b1 hb1 h hel hla
      (singleCheck_aligned σ h addr k (by omega) (by simpa using hA) acc)
  have hm2 : (addr.toNat % k == 0) = true → ∀ (acc : AccessDescriptor) al, acc.el = Bits.lit 2 0 →
      (AArch64_MemSingle ((8 * k : Nat) : Int) ⟨64, addr + BitVec.ofNat 64 k⟩ acc al).run σ =
        .ok (⟨8 * k, BitVec.ofNat (8 * k) (Nat.ofBytes b2)⟩, σ) :=
    fun hA acc al hel => memSingle_run σ _ k rfl _ acc al b2 hb2 h hel
      (low_of_mapped0 hlow (mapped_of_loadBytes hb2) hk0)
      (singleCheck_aligned σ h _ k (by omega) (aligned_add addr k hk (by simpa using hA)) acc)
  have hai : ∀ (acc : AccessDescriptor), acc.el = Bits.lit 2 0 →
      (AddressIncrement ⟨64, addr⟩ (k : Int) acc).run σ = .ok (⟨64, addr + BitVec.ofNat 64 k⟩, σ) :=
    fun acc hel => addrInc_nat σ h addr k acc hel
  have hlo := setSlice_lo_run (ε := Exn) σ k b1 hl1
  have hhi := setSlice_hi_run (ε := Exn) σ k b1 b2 hl1 hl2
  have hel := ha.el
  have hb0 : σ.mem.get? addr = some ((b1 ++ b2).getD 0 0) := by
    have := (loadBytes_spec hl).2 0 (by omega)
    simp only [BitVec.add_zero] at this
    rw [this, List.getElem?_eq_getElem (by simp; omega)]
    simp [List.getD, List.getElem?_eq_getElem (show 0 < (b1 ++ b2).length by simp; omega)]
  have hss := setSlice_run (ε := Exn) σ ⟨8 * (2 * k), 0⟩ ⟨8, ((b1 ++ b2).getD 0 0).toBitVec⟩ 0
    ⟨Int.le_refl _, by simp; omega⟩
  have hloop := fun al (acc : AccessDescriptor) (hacc : acc.el = Bits.lit 2 0) =>
    read_loop σ h (2 * k) (by omega) addr (b1 ++ b2) hl al acc hacc hlow
  have c1 : (Constraint.Constraint_FAULT == Constraint.Constraint_NONE) = false := rfl
  have c2 : (Constraint.Constraint_FAULT == Constraint.Constraint_FAULT) = true := rfl
  have c3 : (Constraint.Constraint_NONE == Constraint.Constraint_NONE) = true := rfl
  rcases h.devpage2 with hc | hc <;>
  cases hL : σ.oracle_IsFeatureImplemented Feature.FEAT_LSE2 <;> cases g <;>
  by_cases hA : (addr.toNat % k == 0) = true <;>
  simp only [hA, ite_true, ite_false, Bool.false_eq_true, Outcome.ok_bind', bigEndian_run σ h,
    hL, hmsL, hm1, hm2, hai, hlo, hhi, hel, Asl.assert, show decide (((2 * k : Nat) : Int) > 1) = true by simp; omega,
    pure_run, memSingle8_run σ addr _ _ _ hb0 h hel hla, hss, ConstrainUnpredictable]
  all_goals (try simp only [bind_run, getThe_run, pure_run, Outcome.ok_bind', hc, c1, c2, c3, Bool.true_or,
    Bool.or_true, ite_true, ite_false, Bool.false_eq_true])
  all_goals (try (rw [hloop _ _ rfl]; simp only [Outcome.ok_bind', bigEndian_run σ h, Bool.false_eq_true, ite_false]))

/-! ## Writing a pair -/

theorem toBytes_add (a b v : Nat) :
    Nat.toBytes (a + b) v = Nat.toBytes a v ++ Nat.toBytes b (v / 256 ^ a) := by
  induction a generalizing v with
  | zero => simp [Nat.toBytes]
  | succ a ih =>
    rw [show a + 1 + b = (a + b) + 1 by omega]
    simp only [Nat.toBytes, ih, List.cons_append, Nat.div_div_eq_div_mul, Nat.pow_succ, Nat.mul_comm]

theorem toBytes_mod (k x : Nat) : Nat.toBytes k (x % 256 ^ k) = Nat.toBytes k x := by
  induction k generalizing x with
  | zero => rfl
  | succ k ih =>
    simp only [Nat.toBytes, Nat.take]
    have e1 : x % 256 ^ (k + 1) % 2 ^ 8 = x % 2 ^ 8 := by
      rw [Nat.pow_succ, show (2 : Nat) ^ 8 = 256 from rfl]
      exact Nat.mod_mod_of_dvd _ (Nat.dvd_mul_left _ _)
    have e2 : x % 256 ^ (k + 1) / 256 = x / 256 % 256 ^ k := by
      rw [Nat.pow_succ, Nat.mul_comm, Nat.mod_mul_right_div_self]
    rw [e1, e2, ih]

theorem bits_mk_eq {n m : Nat} (h : n = m) (x : BitVec n) (y : BitVec m) (hx : x.toNat = y.toNat) :
    (⟨n, x⟩ : Bits) = ⟨m, y⟩ := by
  subst h; congr; exact BitVec.eq_of_toNat_eq hx

theorem slice_lo_run {σ' ε} (s : σ') (k : Nat) (v : BitVec (8 * (2 * k))) :
    (Bits.slice ⟨8 * (2 * k), v⟩ 0 ((8 * k : Nat) : Int) : M σ' ε Bits).run s =
      .ok (⟨8 * k, BitVec.ofNat (8 * k) v.toNat⟩, s) := by
  simp only [Bits.slice]
  rw [ite_eq_left (by omega)]
  show Outcome.ok (_, s) = _
  congr 2
  apply bits_mk_eq (by omega)
  simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat, Int.toNat_zero, BitVec.ushiftRight_zero]
  rw [show ((8 * k : Nat) : Int).toNat = 8 * k by omega]

theorem slice_hi_run {σ' ε} (s : σ') (k : Nat) (v : BitVec (8 * (2 * k))) :
    (Bits.slice ⟨8 * (2 * k), v⟩ ((8 * k : Nat) : Int) ((8 * k : Nat) : Int) : M σ' ε Bits).run s =
      .ok (⟨8 * k, BitVec.ofNat (8 * k) (v.toNat / 256 ^ k)⟩, s) := by
  simp only [Bits.slice]
  rw [ite_eq_left (by omega)]
  show Outcome.ok (_, s) = _
  congr 2
  apply bits_mk_eq (by omega)
  simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  rw [show ((8 * k : Nat) : Int).toNat = 8 * k by omega, pow256]

/-- The two halves Kraken stores, one after the other, are the spec's whole value. -/
theorem stored_halves (σ : St) (addr : BitVec 64) (k : Nat) (hk : k ≤ 8) (x : Nat) :
    stored (stored σ addr (Nat.toBytes k (BitVec.ofNat (8 * k) x).toNat)) (addr + BitVec.ofNat 64 k)
      (Nat.toBytes k (BitVec.ofNat (8 * k) (x / 256 ^ k)).toNat) =
      stored σ addr (Nat.toBytes (2 * k) x) := by
  simp only [stored, BitVec.toNat_ofNat, ← pow256, toBytes_mod]
  rw [show 2 * k = k + k by omega, toBytes_add]
  rw [storeBytes_append _ _ _ _ (by simp only [Nat.toBytes_length]; omega), Nat.toBytes_length]

/-- A pair write of `2 * k` bytes, every one mapped, stores them little-endian. -/
theorem mem_write_pair (σ : St) (h : Inv σ) (k : Nat) (hk : k = 4 ∨ k = 8)
    (addr : BitVec 64) (a : AccessDescriptor) (ha : GprAcc a) (hp : a.ispair = true)
    (hh : a.highestaddressfirst = false) (v : BitVec (8 * (2 * k)))
    (hm : Asl.Mem.mapped σ.mem addr (2 * k) = true) (hlow : MemLow σ.mem) :
    («Mem-1» ((8 * (2 * k) : Nat) : Int) ⟨8 * (2 * k), v⟩ ⟨64, addr⟩ a).run σ =
      .ok ((), stored σ addr (Nat.toBytes (2 * k) v.toNat)) := by
  have hk0 : 0 < k := by omega
  have hla : Low addr := low_of_mapped0 hlow hm (by omega)
  obtain ⟨g, hg⟩ := sca_run σ h addr (2 * k)
  have e1 : (AccessType.AccessType_GPR == AccessType.AccessType_ASIMD) = false := rfl
  have e2 : (AccessType.AccessType_GPR == AccessType.AccessType_SVE) = false := rfl
  have hmsL : σ.oracle_IsFeatureImplemented Feature.FEAT_LSE2 = true → g = true → ∀ al, _ :=
    fun hL hg' al => memSingleW_run σ _ (2 * k) rfl addr a al v hm h ha.el hla
      (singleCheck_run σ addr (2 * k) (by omega) (by omega) a
        (fun hf => absurd (hL.symm.trans hf) (by decide)) (fun _ => hg' ▸ hg))
  obtain ⟨hm1, hm2⟩ := mapped_split σ.mem addr k k (by rw [← Nat.two_mul]; exact hm)
  have hel := ha.el
  have hlo := slice_lo_run (ε := Exn) σ k v
  have hhi := fun (s : St) => slice_hi_run (ε := Exn) s k v
  have hai : ∀ (acc : AccessDescriptor), acc.el = Bits.lit 2 0 →
      (AddressIncrement ⟨64, addr⟩ (k : Int) acc).run σ = .ok (⟨64, addr + BitVec.ofNat 64 k⟩, σ) :=
    fun acc hel => addrInc_nat σ h addr k acc hel
  simp only [«Mem-1», bind_run, Outcome.ok_bind', hp, ha.exclusive, Bool.not_false, ite_true, div2_run, checkHalf k hk, div8_run, pure_run, isAligned_run σ addr k hk0,
    checkAlign_run σ h _ a ha, ha.acctype, e1, e2, Bool.false_and, Bool.and_false, IsFeatureImplemented,
    getThe_run, ite_run, hg, Bool.false_eq_true, ite_false, bigEndian_run σ h, Bool.and_true, hh]
  have hm2' : Asl.Mem.mapped (stored σ addr (Nat.toBytes k (BitVec.ofNat (8 * k) v.toNat).toNat)).mem
      (addr + BitVec.ofNat 64 k) k = true :=
    mapped_storeBytes _ _ _ _ _ (by simp only [Nat.toBytes_length]; omega) hm2
  have hi' : Inv (stored σ addr (Nat.toBytes k (BitVec.ofNat (8 * k) v.toNat).toNat)) := h.of_fixed rfl
  by_cases hA : (addr.toNat % k == 0) = true
  · have hA' : addr.toNat % k = 0 := by simpa using hA
    have hw1 := fun (acc : AccessDescriptor) al (hacc : acc.el = Bits.lit 2 0) =>
      memSingleW_run σ _ k rfl addr acc al (BitVec.ofNat (8 * k) v.toNat) hm1 h hacc hla
        (singleCheck_aligned σ h addr k (by omega) hA' acc)
    cases hL : σ.oracle_IsFeatureImplemented Feature.FEAT_LSE2 <;> cases g <;>
      simp only [hA, ite_true, ite_false, Bool.false_eq_true, hL, hmsL]
    all_goals
      have hw2 : ∀ (acc : AccessDescriptor) al, acc.el = Bits.lit 2 0 →
          («AArch64_MemSingle-1» ((8 * k : Nat) : Int) ⟨8 * k, BitVec.ofNat (8 * k) (v.toNat / 256 ^ k)⟩
            ⟨64, addr + BitVec.ofNat 64 k⟩ acc al).run
            (stored σ addr (Nat.toBytes k (BitVec.ofNat (8 * k) v.toNat).toNat)) =
          .ok ((), stored σ addr (Nat.toBytes (2 * k) v.toNat)) := by
        intro acc al hacc
        rw [memSingleW_run _ _ k rfl _ _ _ _ hm2' hi' hacc (low_of_mapped0 hlow hm2 hk0)
            (singleCheck_aligned _ hi' _ k (by omega) (aligned_add addr k hk hA') acc),
          stored_halves σ addr k (by omega)]
      simp (disch := exact hel) only [hai, Outcome.ok_bind', hlo, hw1, hhi, hw2]
  · simp only [hA, Bool.false_eq_true, ite_false]
    have hk1 : 1 < 2 * k := by omega
    have hm0 : Asl.Mem.mapped σ.mem addr 1 = true := by
      simp only [Asl.Mem.mapped, List.all_eq_true, List.mem_range] at hm ⊢
      intro i hi; exact hm i (by omega)
    have hsl0 := slice_byte_run (ε := Exn) σ (2 * k) v 0 (by omega)
    simp only [Int.natCast_zero, Int.zero_mul, Nat.mul_zero, Nat.shiftRight_zero] at hsl0
    have hw0 := fun (acc : AccessDescriptor) al (hacc : acc.el = Bits.lit 2 0) =>
      memSingleW_run σ 8 1 rfl addr acc al (BitVec.ofNat 8 v.toNat) hm0 h hacc hla
        (singleCheck_byte σ h addr acc)
    have hb0 := toBytes_byte (2 * k) v 0 (by omega)
    simp only [Nat.mul_zero, Nat.shiftRight_zero] at hb0
    have h1 : [(Nat.toBytes (2 * k) v.toNat).getD 0 0] = (Nat.toBytes (2 * k) v.toNat).take 1 := by
      rw [show (1 : Nat) = 0 + 1 from rfl, take_succ_eq _ 0 (by simp [Nat.toBytes_length]; omega)]; rfl
    simp only [hb0, h1] at hw0
    have c1 : (Constraint.Constraint_FAULT == Constraint.Constraint_NONE) = false := rfl
    have c2 : (Constraint.Constraint_FAULT == Constraint.Constraint_FAULT) = true := rfl
    have c3 : (Constraint.Constraint_NONE == Constraint.Constraint_NONE) = true := rfl
    rcases h.devpage2 with hc | hc <;>
    cases hL : σ.oracle_IsFeatureImplemented Feature.FEAT_LSE2 <;> cases g <;>
    simp only [hc, hL, hmsL, getThe_run, pure_run, bind_run, Outcome.ok_bind', ite_true,
      ite_false, Bool.false_eq_true, Bool.true_or, Bool.or_true, Asl.assert, c1, c2, c3,
      ConstrainUnpredictable, hsl0, hw0 _ _ hel, show decide (((2 * k : Nat) : Int) > 1) = true by simp; omega,
      stored_cu] <;>
    first
    | rfl
    | (rw [store_loop σ h (2 * k) hk1 (by omega) addr v hm]
       · rfl
       · exact hel
       · exact hlow)

/-! ## Pairs touching unmapped memory fault -/

theorem mapped_false_split (m : Asl.Mem) (addr : BitVec 64) (k : Nat)
    (h : Asl.Mem.mapped m addr (2 * k) = false) :
    Asl.Mem.mapped m addr k = false ∨
      (Asl.Mem.mapped m addr k = true ∧ Asl.Mem.mapped m (addr + BitVec.ofNat 64 k) k = false) := by
  cases h1 : Asl.Mem.mapped m addr k
  · exact .inl rfl
  · right; refine ⟨rfl, ?_⟩
    cases h2 : Asl.Mem.mapped m (addr + BitVec.ofNat 64 k) k
    · rfl
    · exfalso
      have : Asl.Mem.mapped m addr (2 * k) = true := by
        simp only [Asl.Mem.mapped, List.all_eq_true, List.mem_range] at h1 h2 ⊢
        intro i hi
        by_cases hik : i < k
        · exact h1 i hik
        · have := h2 (i - k) (by omega)
          rwa [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.add_sub_cancel' (by omega)] at this
      rw [h] at this; cases this

/-- A pair read that touches an unmapped byte faults. -/
theorem mem_read_pair_bad (σ : St) (h : Inv σ) (k : Nat) (hk : k = 4 ∨ k = 8)
    (addr : BitVec 64) (a : AccessDescriptor) (ha : GprAcc a) (hp : a.ispair = true)
    (hh : a.highestaddressfirst = false)
    (hm : Asl.Mem.mapped σ.mem addr (2 * k) = false) (hlow : MemLow σ.mem) :
    ((Spec.Mem ((8 * (2 * k) : Nat) : Int) ⟨64, addr⟩ a).run σ).Bad := by
  obtain ⟨g, hg⟩ := sca_run σ h addr (2 * k)
  have e1 : (AccessType.AccessType_GPR == AccessType.AccessType_ASIMD) = false := rfl
  have e2 : (AccessType.AccessType_GPR == AccessType.AccessType_SVE) = false := rfl
  have hz : (Asl.Int.slice 0 0 ((8 * (2 * k) : Nat) : Int) : M Bits).run σ =
      .ok (⟨8 * (2 * k), 0⟩, σ) := by
    simp only [Asl.Int.slice]; rw [ite_eq_left (by omega)]
    show Outcome.ok _ = _; congr 3 <;> simp
  have hk0 : 0 < k := by omega
  have hel := ha.el
  have hms := fun al => memSingle_bad σ _ (2 * k) rfl addr a ha al hm h
  have hai : ∀ (acc : AccessDescriptor), acc.el = Bits.lit 2 0 →
      (AddressIncrement ⟨64, addr⟩ (k : Int) acc).run σ = .ok (⟨64, addr + BitVec.ofNat 64 k⟩, σ) :=
    fun acc hel => addrInc_nat σ h addr k acc hel
  simp only [Spec.Mem, bind_run, Outcome.ok_bind', hp, ha.exclusive, Bool.not_false, ite_true, div2_run, checkHalf k hk, div8_run, pure_run, isAligned_run σ addr k hk0,
    checkAlign_run σ h _ a ha, ha.acctype, e1, e2, Bool.false_and, Bool.and_false, IsFeatureImplemented,
    getThe_run, ite_run, hg, hz, Bool.false_eq_true, ite_false, Bool.and_true, hh]
  by_cases hA : (addr.toNat % k == 0) = true
  · have hhalf : ∀ (acc : AccessDescriptor), GprAcc acc →
        ∀ (f : Bits × St → Outcome (Exn × St) (Bits × St)),
        (((AArch64_MemSingle ((8 * k : Nat) : Int) ⟨64, addr⟩ acc true).run σ).bind (fun p =>
          ((Bits.setSlice ⟨8 * (2 * k), 0⟩ 0 ((8 * k : Nat) : Int) p.1 : Spec.M Bits).run p.2).bind (fun q =>
          ((AArch64_MemSingle ((8 * k : Nat) : Int) ⟨64, addr + BitVec.ofNat 64 k⟩ acc true).run q.2).bind
            (fun r => f (r.1, r.2))))).Bad := by
      intro acc hacc f
      rcases mapped_false_split σ.mem addr k hm with h1 | ⟨h1, h2⟩
      · exact Outcome.Bad_bind_left _ _ (memSingle_bad σ _ k rfl addr acc hacc true h1 h)
      · obtain ⟨b1, hb1⟩ := loadBytes_of_mapped h1
        rw [memSingle_run σ _ k rfl addr acc true b1 hb1 h hacc.el (low_of_mapped0 hlow h1 hk0)
            (singleCheck_aligned σ h addr k (by omega) (by simpa using hA) acc),
          Outcome.ok_bind']
        dsimp only
        rw [setSlice_lo_run σ k b1 (loadBytes_spec hb1).1, Outcome.ok_bind']
        exact Outcome.Bad_bind_left _ _ (memSingle_bad σ _ k rfl _ acc hacc true h2 h)
    cases hL : σ.oracle_IsFeatureImplemented Feature.FEAT_LSE2 <;> cases g <;>
      simp only [hA, ite_true, ite_false, Bool.false_eq_true]
    all_goals first
      | exact Outcome.Bad_bind_left _ _ (hms _)
      | (simp (disch := exact hel) only [hai, Outcome.ok_bind']
         rcases mapped_false_split σ.mem addr k hm with h1 | ⟨h1, h2⟩
         · refine Outcome.Bad_bind_left _ _ (memSingle_bad σ _ k rfl addr _ ?_ true h1 h)
           exact ⟨rfl, ha.el, rfl, ha.atomicop, ha.rcw, ha.ls64, ha.acqsc, ha.acqpc, ha.relsc, ha.lscp⟩
         · obtain ⟨b1, hb1⟩ := loadBytes_of_mapped h1
           rw [memSingle_run σ _ k rfl addr _ true b1 hb1 h ?hel (low_of_mapped0 hlow h1 hk0)
               (singleCheck_aligned σ h addr k (by omega) (by simpa using hA) _),
             Outcome.ok_bind']
           case hel => exact hel
           dsimp only
           rw [setSlice_lo_run σ k b1 (loadBytes_spec hb1).1, Outcome.ok_bind']
           refine Outcome.Bad_bind_left _ _ (memSingle_bad σ _ k rfl _ _ ?_ true h2 h)
           exact ⟨rfl, ha.el, rfl, ha.atomicop, ha.rcw, ha.ls64, ha.acqsc, ha.acqpc, ha.relsc, ha.lscp⟩)
  · simp only [hA, Bool.false_eq_true, ite_false]
    simp only [Asl.assert, show decide (((2 * k : Nat) : Int) > 1) = true by simp; omega, ite_true,
      pure_run, Outcome.ok_bind', ConstrainUnpredictable]
    have hsingle : ∀ al (f : Bits × St → Outcome (Exn × St) (Bits × St)),
        (((AArch64_MemSingle ((8 * (2 * k) : Nat) : Int) ⟨64, addr⟩ a al).run σ).bind f).Bad :=
      fun al f => Outcome.Bad_bind_left _ _ (hms al)
    have hgl : GprAcc { a with
        acctype := .AccessType_GPR, exclusive := false, ispair := true,
        highestaddressfirst := false, lowestaddress := false } :=
      ⟨rfl, ha.el, rfl, ha.atomicop, ha.rcw, ha.ls64, ha.acqsc, ha.acqpc, ha.relsc, ha.lscp⟩
    cases h0 : σ.mem.get? addr with
    | none =>
      have hb : ∀ al, ((AArch64_MemSingle 8 ⟨64, addr⟩ a al).run σ).Bad := fun al =>
        memSingle_bad σ 8 1 rfl addr a ha al (by rw [mapped_one, h0]; rfl) h
      cases hL : σ.oracle_IsFeatureImplemented Feature.FEAT_LSE2 <;> cases g <;>
        simp only [ite_true, ite_false, Bool.false_eq_true] <;>
        first | exact hsingle _ _ | exact Outcome.Bad_bind_left _ _ (hb _)
    | some b0 =>
      have hss := setSlice_run (ε := Exn) σ ⟨8 * (2 * k), 0⟩ ⟨8, b0.toBitVec⟩ 0
        ⟨Int.le_refl _, by simp; omega⟩
      simp only [memSingle8_run σ addr _ _ _ h0 h ha.el (low_of_isSome hlow (by rw [h0]; rfl)),
        Outcome.ok_bind', hss]
      have c1 : (Constraint.Constraint_FAULT == Constraint.Constraint_NONE) = false := rfl
      have c2 : (Constraint.Constraint_FAULT == Constraint.Constraint_FAULT) = true := rfl
      have c3 : (Constraint.Constraint_NONE == Constraint.Constraint_NONE) = true := rfl
      have hr : ((((2 * k : Nat) : Int) - 1 - 1 + 1).toNat) = 2 * k - 1 := by omega
      obtain ⟨i, hi, hn⟩ := (mapped_false_iff _ _ _).mp hm
      have hi0 : i ≠ 0 := by
        rintro rfl
        have e0 : addr + BitVec.ofNat 64 0 = addr := by simp
        rw [e0, h0] at hn; cases hn
      have hloop : ∀ al (acc : AccessDescriptor), GprAcc acc → ∀ (v : Bits), v.w = 8 * (2 * k) →
          ((forIn (List.map (fun k => 1 + Int.ofNat k) (List.range (2 * k - 1))) v
            (fun (l_i : Int) (r : Bits) => (do
              let x ← AddressIncrement ⟨64, addr⟩ l_i acc
              let y ← AArch64_MemSingle 8 x acc al
              let z ← Bits.setSlice r (l_i * 8) 8 y
              pure (ForInStep.yield z) : Spec.M (ForInStep Bits)))).run σ).Bad := by
        intro al acc hacc v hv
        refine forIn_bad (fun (r : Bits) (s : St) => σ = s ∧ r.w = 8 * (2 * k))
          (fun i : Int => (σ.mem.get? (addr + BitVec.ofInt 64 i)).isSome = true)
          (fun i r => setByte r (i * 8) ⟨8, ((σ.mem.get? (addr + BitVec.ofInt 64 i)).getD 0).toBitVec⟩)
          (fun _ s => s) _ _ v σ ⟨rfl, hv⟩ (fun _ _ _ _ hs _ => hs) ?_ ?_ ?_
        · intro i hi r s hs hP
          obtain ⟨rfl, hw⟩ := hs
          obtain ⟨i', hi', rfl⟩ := List.mem_map.mp hi
          simp only [List.mem_range] at hi'
          obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp hP
          simp only [bind_run]
          rw [addressIncrement_run σ h ⟨64, addr⟩ _ _ rfl hacc.el, Outcome.ok_bind']
          dsimp only
          rw [BitVec.setWidth_eq, memSingle8_run σ _ acc al b hb h hacc.el (low_of_isSome hlow hP),
            Outcome.ok_bind',
            setSlice_run σ r _ _ ⟨by simp only [Int.ofNat_eq_natCast]; omega,
              by rw [hw]; simp only [Int.ofNat_eq_natCast]; push_cast; omega⟩, Outcome.ok_bind', hb]
          rfl
        · intro i hi r s hs hP
          obtain ⟨rfl, -⟩ := hs
          simp only [bind_run]
          rw [addressIncrement_run σ h ⟨64, addr⟩ _ _ rfl hacc.el, Outcome.ok_bind']
          refine Outcome.Bad_bind_left _ _ (memSingle_bad σ 8 1 rfl _ acc hacc al ?_ h)
          cases hg : σ.mem.get? (addr + BitVec.ofInt 64 i) with
          | none => rw [mapped_one]; simp only [BitVec.setWidth_eq, hg]; rfl
          | some _ => rw [hg] at hP; exact absurd rfl hP
        · refine ⟨1 + Int.ofNat (i - 1), List.mem_map.mpr ⟨i - 1, by simp; omega, rfl⟩, ?_⟩
          rw [ofInt_idx, Nat.sub_add_cancel (by omega), hn]; simp
      rcases h.devpage2 with hc | hc <;>
      cases hL : σ.oracle_IsFeatureImplemented Feature.FEAT_LSE2 <;> cases g <;>
      simp only [hc, hr, getThe_run, pure_run, bind_run, Outcome.ok_bind', ite_true,
        ite_false, Bool.false_eq_true, Bool.true_or, Bool.or_true, c1, c2, c3] <;>
      first
      | exact hsingle _ _
      | exact Outcome.Bad_bind_left _ _ (hloop _ _ hgl _ rfl)

/-- Storing the low half leaves an unmapped high half unmapped. -/
theorem mapped_store_lo (m : Asl.Mem) (addr : BitVec 64) (k : Nat) (hk : k ≤ 8) (bs : List UInt8)
    (hb : bs.length = k) (h : Asl.Mem.mapped m (addr + BitVec.ofNat 64 k) k = false) :
    Asl.Mem.mapped (m.storeBytes addr bs) (addr + BitVec.ofNat 64 k) k = false := by
  obtain ⟨i, hi, hn⟩ := (mapped_false_iff _ _ _).mp h
  refine (mapped_false_iff _ _ _).mpr ⟨i, hi, ?_⟩
  rw [get?_storeBytes _ _ _ _ (by omega), hn]
  have e : (addr + BitVec.ofNat 64 k + BitVec.ofNat 64 i - addr).toNat = k + i := by
    have : addr + BitVec.ofNat 64 k + BitVec.ofNat 64 i - addr = BitVec.ofNat 64 (k + i) := by
      rw [BitVec.ofNat_add]; bv_omega
    rw [this, BitVec.toNat_ofNat]; omega
  rw [e, List.getElem?_eq_none (by omega)]; rfl

/-- A pair store that touches an unmapped byte faults. -/
theorem mem_write_pair_bad (σ : St) (h : Inv σ) (k : Nat) (hk : k = 4 ∨ k = 8)
    (addr : BitVec 64) (a : AccessDescriptor) (ha : GprAcc a) (hp : a.ispair = true)
    (hh : a.highestaddressfirst = false) (v : BitVec (8 * (2 * k)))
    (hm : Asl.Mem.mapped σ.mem addr (2 * k) = false) (hlow : MemLow σ.mem) :
    ((«Mem-1» ((8 * (2 * k) : Nat) : Int) ⟨8 * (2 * k), v⟩ ⟨64, addr⟩ a).run σ).Bad := by
  have hk0 : 0 < k := by omega
  obtain ⟨g, hg⟩ := sca_run σ h addr (2 * k)
  have e1 : (AccessType.AccessType_GPR == AccessType.AccessType_ASIMD) = false := rfl
  have e2 : (AccessType.AccessType_GPR == AccessType.AccessType_SVE) = false := rfl
  have hms := fun al => memSingleW_bad σ _ (2 * k) rfl addr a ha al ⟨8 * (2 * k), v⟩ hm h
  have hsingle : ∀ al (f : Unit × St → Outcome (Exn × St) (Unit × St)),
      (((«AArch64_MemSingle-1» ((8 * (2 * k) : Nat) : Int) ⟨8 * (2 * k), v⟩ ⟨64, addr⟩ a al).run σ).bind
        f).Bad :=
    fun al f => Outcome.Bad_bind_left _ _ (hms al)
  have hel := ha.el
  have hlo := slice_lo_run (ε := Exn) σ k v
  have hhi := fun (s : St) => slice_hi_run (ε := Exn) s k v
  have hai : ∀ (acc : AccessDescriptor), acc.el = Bits.lit 2 0 →
      (AddressIncrement ⟨64, addr⟩ (k : Int) acc).run σ = .ok (⟨64, addr + BitVec.ofNat 64 k⟩, σ) :=
    fun acc hel => addrInc_nat σ h addr k acc hel
  have hgs : GprAcc { a with
      acctype := .AccessType_GPR, exclusive := false, ispair := false,
      highestaddressfirst := false } := ⟨rfl, ha.el, rfl, ha.atomicop, ha.rcw, ha.ls64, ha.acqsc, ha.acqpc, ha.relsc, ha.lscp⟩
  have hgl : GprAcc { a with
      acctype := .AccessType_GPR, exclusive := false, ispair := true,
      highestaddressfirst := false, lowestaddress := false } := ⟨rfl, ha.el, rfl, ha.atomicop, ha.rcw, ha.ls64, ha.acqsc, ha.acqpc, ha.relsc, ha.lscp⟩
  simp only [«Mem-1», bind_run, Outcome.ok_bind', hp, ha.exclusive, Bool.not_false, ite_true, div2_run, checkHalf k hk, div8_run, pure_run, isAligned_run σ addr k hk0,
    checkAlign_run σ h _ a ha, ha.acctype, e1, e2, Bool.false_and, Bool.and_false, IsFeatureImplemented,
    getThe_run, ite_run, hg, Bool.false_eq_true, ite_false, bigEndian_run σ h, Bool.and_true, hh]
  by_cases hA : (addr.toNat % k == 0) = true
  · cases hL : σ.oracle_IsFeatureImplemented Feature.FEAT_LSE2 <;> cases g <;>
      simp only [hA, ite_true, ite_false, Bool.false_eq_true]
    all_goals first
      | exact hms _
      | exact hsingle _ _
      | (simp (disch := exact hel) only [hai, Outcome.ok_bind', hlo]
         rcases mapped_false_split σ.mem addr k hm with h1 | ⟨h1, h2⟩
         · exact Outcome.Bad_bind_left _ _ (memSingleW_bad σ _ k rfl addr _ hgs true _ h1 h)
         · rw [memSingleW_run σ _ k rfl addr _ true _ h1 h ?hel (low_of_mapped0 hlow h1 hk0)
               (singleCheck_aligned σ h addr k (by omega) (by simpa using hA) _),
             Outcome.ok_bind']
           case hel => exact hel
           dsimp only
           rw [hhi, Outcome.ok_bind']
           dsimp only
           first
           | exact memSingleW_bad _ _ k rfl _ _ hgs true _
               (mapped_store_lo _ _ k (by omega) _ (by simp [Nat.toBytes_length]) h2) (h.of_fixed rfl)
           | exact Outcome.Bad_bind_left _ _ (memSingleW_bad _ _ k rfl _ _ hgs true _
               (mapped_store_lo _ _ k (by omega) _ (by simp [Nat.toBytes_length]) h2) (h.of_fixed rfl)))
  · simp only [hA, Bool.false_eq_true, ite_false]
    have hsl0 := slice_byte_run (ε := Exn) σ (2 * k) v 0 (by omega)
    simp only [Int.natCast_zero, Int.zero_mul, Nat.mul_zero, Nat.shiftRight_zero] at hsl0
    have c1 : (Constraint.Constraint_FAULT == Constraint.Constraint_NONE) = false := rfl
    have c2 : (Constraint.Constraint_FAULT == Constraint.Constraint_FAULT) = true := rfl
    have c3 : (Constraint.Constraint_NONE == Constraint.Constraint_NONE) = true := rfl
    cases h0 : σ.mem.get? addr with
    | none =>
      have hb : ∀ al, ((«AArch64_MemSingle-1» 8 ⟨8, BitVec.ofNat 8 v.toNat⟩ ⟨64, addr⟩ a al).run σ).Bad :=
        fun al => memSingleW_bad σ 8 1 rfl addr a ha al _ (by rw [mapped_one, h0]; rfl) h
      rcases h.devpage2 with hc | hc <;>
      cases hL : σ.oracle_IsFeatureImplemented Feature.FEAT_LSE2 <;> cases g <;>
      simp only [getThe_run, pure_run, bind_run, Outcome.ok_bind', ite_true,
        ite_false, Bool.false_eq_true, Asl.assert, ConstrainUnpredictable, hsl0, show decide (((2 * k : Nat) : Int) > 1) = true by simp; omega] <;>
      first
      | exact hms _
      | exact hsingle _ _
      | exact hb _
      | exact Outcome.Bad_bind_left _ _ (hb _)
    | some b0 =>
      have hm0 : Asl.Mem.mapped σ.mem addr 1 = true := by rw [mapped_one, h0]; rfl
      have hw0 := fun al => memSingleW_run σ 8 1 rfl addr a al (BitVec.ofNat 8 v.toNat) hm0 h ha.el
        (low_of_isSome hlow (by rw [h0]; rfl)) (singleCheck_byte σ h addr a)
      obtain ⟨i, hi, hn⟩ := (mapped_false_iff _ _ _).mp hm
      have hi0 : i ≠ 0 := by
        rintro rfl
        have e0 : addr + BitVec.ofNat 64 0 = addr := by simp
        rw [e0, h0] at hn; cases hn
      have hl := fun al acc (hacc : GprAcc acc) => store_loop_bad σ (2 * k) addr v al acc hacc
        (stored σ addr (Nat.toBytes 1 (BitVec.ofNat 8 v.toNat).toNat)) (h.of_fixed rfl)
        (isSome_storeBytes1 σ.mem addr _ (Nat.toBytes_length _ _) (by rw [h0]; rfl)) i
        (by omega) hi hn
      rcases h.devpage2 with hc | hc <;>
      cases hL : σ.oracle_IsFeatureImplemented Feature.FEAT_LSE2 <;> cases g <;>
      simp only [hc, getThe_run, pure_run, bind_run, Outcome.ok_bind', ite_true,
        ite_false, Bool.false_eq_true, Bool.true_or, Bool.or_true, Asl.assert, c1, c2, c3,
        ConstrainUnpredictable, hsl0, hw0, show decide (((2 * k : Nat) : Int) > 1) = true by simp; omega,
        stored_cu] <;>
      first
      | exact hms _
      | exact hsingle _ _
      | exact hl _ _ hgl
      | exact Outcome.Bad_bind_left _ _ (hl _ _ hgl)

/-- The descriptor of a pair access: an ordinary one, flagged as a pair, lowest address first. -/
theorem createAcc2_all (σ : St) (h : Inv σ) (memop : MemOp) (tc : Bool) (rt rt2 : Int)
    (P : AccessDescriptor × St → Prop) (Q : Exn × St → Prop)
    (hP : ∀ a, GprAcc a → a.ispair = true → a.highestaddressfirst = false → P (a, σ)) :
    ((«CreateAccDescGPR-2» memop false false tc true rt rt2).run σ).All P Q := by
  obtain ⟨ss, hss⟩ := secState_run σ h
  have hel := h.el0
  simp only [«CreateAccDescGPR-2», NewAccDesc, GenMPAMCurEL, GenMPAMAtEL, «NewAccDesc-1»,
    bind_run, getThe_run, pure_run, hel, hss, Asl.arbEnum, Asl.arbBits, arbInteger_run,
    arbBitVec_run, Outcome.ok_bind', Outcome.All_bind, Outcome.All_chooseBits,
    Outcome.All_chooseInt, Outcome.All_ok, Bool.not_false, ite_true, Int.reduceLE]
  intros
  exact hP _ ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ rfl rfl

theorem createAcc2_ex (σ : St) (h : Inv σ) (memop : MemOp) (tc : Bool) (rt rt2 : Int)
    (P : AccessDescriptor × St → Prop)
    (hP : ∀ a, GprAcc a → a.ispair = true → a.highestaddressfirst = false → P (a, σ)) :
    ((«CreateAccDescGPR-2» memop false false tc true rt rt2).run σ).Ex P :=
  Outcome.Ex_of_All _ (createAcc2_all σ h memop tc rt rt2 P _ hP)

end KrakenASL.Proofs
