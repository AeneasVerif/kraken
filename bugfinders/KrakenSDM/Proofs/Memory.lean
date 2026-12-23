module

public import KrakenSDM.Statement
public import KrakenSDM.Proofs.Operands
import all Kraken.Mem

open Kraken.X64

/-!
# Memory and instruction fetch (layer L2)

The spec's own `Logical_Mem_Read` and `Logical_Mem_Write` (segmentation, canonicality with
linear-address masking, alignment checking, LASS) over the paging override of `Env.lean`, against
Kraken's data memory. Under the invariant and the relation, a read where Kraken's load succeeds
returns Kraken's value whatever the spec's `UNSPECIFIED` fields are (`Logical_Mem_Read_det_n`), a
read where it fails faults (`Logical_Mem_Read_fault_n`), and a write stores the bytes Kraken's
`Mem.storeInt` stores (`Logical_Mem_Write_det`, `wbytes_eq`). An instruction fetch inside a placed
instruction returns its bytes (`Mem_Fetch_run`). Every instruction's memory
proofs go through these lemmas.
-/

@[expose] public section

namespace KrakenSDM.Spec

theorem mapM_id_some {α} : ∀ (xs : List (Option α)) (ys : List α), xs.mapM id = some ys →
    ys.length = xs.length ∧ ∀ i (h : i < xs.length), (xs[i]).isSome
  | [], ys, h => by simp at h; subst h; simp
  | x :: xs, ys, h => by
    cases x with
    | none => simp at h
    | some a =>
      simp only [List.mapM_cons, id, Option.bind_eq_bind] at h
      cases hxs : xs.mapM id with
      | none => simp [hxs] at h
      | some zs =>
        simp [hxs] at h; subst h
        obtain ⟨hl, hs⟩ := mapM_id_some xs zs hxs
        refine ⟨by simp [hl], fun i hi => ?_⟩
        cases i with
        | zero => simp
        | succ i => simpa using hs i (by simpa using hi)

theorem mem_of_loadBytes (m : Mem 64) (a : BitVec 64) (n : Nat) (bs : List UInt8)
    (h : m.loadBytes a n = some bs) (i : Nat) (hi : i < n) : a + BitVec.ofNat 64 i ∈ m := by
  obtain ⟨-, hs⟩ := mapM_id_some _ _ h
  have := hs i (by simpa using hi)
  simp only [List.getElem_map, List.getElem_range] at this
  rw [Std.ExtHashMap.mem_iff_isSome_getElem?]
  simpa [Std.ExtHashMap.get?_eq_getElem?] using this

theorem foldr_bytes (bs : List UInt8) :
    (bs.foldr (fun b acc => b.toNat + 256 * acc) 0 : Nat) = Int.toNat (Int.ofBytes bs) := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    simp only [List.foldr, Int.ofBytes_cons, ih]
    have := Int.ofBytes_ge_zero bs
    omega

/-- Below 2^47, truncating to 48 or more bits and sign-extending back changes nothing. -/
theorem sext_low (a : BitVec 64) (n : Nat) (hn : 48 ≤ n) (hn' : n ≤ 64) (hl : a.toNat < 2 ^ 47) :
    (a.setWidth n).signExtend 64 = a := by
  have hmsb : (a.setWidth n).msb = false := by
    rw [BitVec.msb_eq_getLsbD_last, BitVec.getLsbD_setWidth]
    simp only [Bool.and_eq_false_iff]
    right
    apply Nat.testBit_lt_two_pow
    calc a.toNat < 2 ^ 47 := hl
      _ ≤ 2 ^ (n - 1) := Nat.pow_le_pow_right (by decide) (by omega)
  rw [BitVec.signExtend_eq_setWidth_of_msb_false hmsb]
  apply BitVec.eq_of_toNat_eq
  have h1 : a.toNat < 2 ^ n := Nat.lt_of_lt_of_le hl (Nat.pow_le_pow_right (by decide) (by omega))
  simp only [BitVec.toNat_setWidth, Nat.mod_eq_of_lt h1]
  exact Nat.mod_eq_of_lt (by omega)

set_option linter.deprecated false in
/-- Low addresses are canonical, whatever the paging mode. -/
theorem isCanonical_low (σ : St) (a : BitVec 64) (hl : Low a) :
    (isCanonical a).run σ = .ok (true, σ) := by
  have h48 := sext_low a 48 (by decide) (by decide) hl
  have h57 := sext_low a 57 (by decide) (by decide) hl
  simp only [isCanonical, run_bind, run_get, run_pure, Outcome.bind, CR4]
  by_cases hla : Isa.Is_All_Ones (CR4_Type.LA57 ⟨64, σ.cr4⟩) = true
  · simp only [Outcome.ok.injEq, Prod.mk.injEq, and_true]; rw [if_pos hla, h57]; simp
  · simp only [Outcome.ok.injEq, Prod.mk.injEq, and_true]; rw [if_neg hla, h48]; simp

theorem slice_bit {n} (x : BitVec n) (i : Nat) :
    Sliceable.slice (⟨n, x⟩ : Bits) (i : Int) 1 = ⟨1, BitVec.ofBool (x.getLsbD i)⟩ := by
  show (⟨1, (x >>> i).setWidth 1⟩ : Bits) = _
  rw [BitVec.setWidth_one_ushiftRight]

theorem allOnes_bit {n} (x : BitVec n) (i : Nat) :
    Isa.Is_All_Ones (Sliceable.slice (⟨n, x⟩ : Bits) (i : Int) 1) = x.getLsbD i := by
  rw [slice_bit]; cases x.getLsbD i <;> rfl

theorem zero_bit {n} (x : BitVec n) (i : Nat) :
    Isa.Is_Zero (Sliceable.slice (⟨n, x⟩ : Bits) (i : Int) 1) = !x.getLsbD i := by
  rw [slice_bit]; cases x.getLsbD i <;> rfl

theorem inMode64_run (σ : St) (h : Inv σ) : inMode64.run σ = .ok (true, σ) := by
  obtain ⟨d, hd, h44, h43, h53, h54⟩ := h.cs64
  have hlma := h.longMode.2
  simp only [inMode64, IA32_EFER, IA32_EFER_Type.LMA, run_bind, run_get, run_pure, Outcome.bind, hd]
  simp only [show ((10 : Int)) = ((10 : Nat) : Int) from rfl, show ((44 : Int)) = ((44 : Nat) : Int) from rfl,
    show ((43 : Int)) = ((43 : Nat) : Int) from rfl, show ((53 : Int)) = ((53 : Nat) : Int) from rfl,
    show ((54 : Int)) = ((54 : Nat) : Int) from rfl, allOnes_bit, zero_bit, hlma, h44, h43, h53]
  simpa using h54

theorem forIn_canonical (σ : St) (a : BitVec 64) :
    ∀ (l : List Nat), (∀ i ∈ l, Low (a + BitVec.ofNat 64 i)) →
    (forIn (m := M) l PUnit.unit (fun i _ => do
        let c ← isCanonical (a + BitVec.ofNat 64 i)
        if c = true then pure (ForInStep.yield PUnit.unit)
        else do
          liftM (Isa.raise 13 : Outcome Unit)
          pure (ForInStep.yield PUnit.unit))).run σ = .ok (PUnit.unit, σ)
  | [], _ => rfl
  | i :: l, h => by
    simp only [List.forIn_cons, run_bind, isCanonical_low σ _ (h i (by simp)), Outcome.bind, ite_true,
      run_pure]
    exact forIn_canonical σ a l (fun j hj => h j (by simp [hj]))

/-- An instruction fetch of `n` bytes at `a`, within 15 bytes of `RIP`, from low code addresses
where the bytes are present. -/
theorem Mem_Fetch_run (σ : St) (h : Inv σ) (a : BitVec 64) (size : Int) (bs : List UInt8)
    (h15 : ¬ Isa.Unsigned ((⟨64, a⟩ : Bits) - (⟨64, σ.rip⟩ : Bits) + ((size / 8).toNat : Int)) > 15)
    (hlow : ∀ i < (size / 8).toNat, Low (a + BitVec.ofNat 64 i))
    (hb : σ.code.loadBytes a (size / 8).toNat = some bs) :
    (Mem_Fetch ⟨64, a⟩ size).run σ =
      .ok (⟨8 * (size / 8).toNat, BitVec.ofNat _ (bs.foldr (fun b acc => b.toNat + 256 * acc) 0)⟩, σ) := by
  unfold Mem_Fetch
  simp only [run_bind, RIP, run_get, run_pure, Outcome.bind, h15, ite_false, inMode64_run σ h, ite_true,
    run_lift_ok, Bits.as_mk]
  have hrb : readBytes σ.code a (size / 8).toNat =
      .ok (BitVec.ofNat _ (bs.foldr (fun b acc => b.toNat + 256 * acc) 0)) := by simp [readBytes, hb]
  rw [forIn_canonical σ a _ (fun i hi => hlow i (List.mem_range.mp hi))]
  simp only [Outcome.bind, hrb]
  rfl

-- Displacements as the encoder writes them

theorem foldr_leBytes1 (v : Nat) : (leBytes 1 v).foldr (fun b acc => b.toNat + 256 * acc) 0 = v % 256 := by
  simp [leBytes, ]

theorem foldr_leBytes4 (v : Nat) : (leBytes 4 v).foldr (fun b acc => b.toNat + 256 * acc) 0 = v % 2 ^ 32 := by
  simp [leBytes, List.range_succ, Nat.shiftRight_eq_div_pow]
  omega

theorem ofNat_mod_eq_ofInt (w : Nat) (x : Int) :
    BitVec.ofNat w ((x % 2 ^ w).toNat % 2 ^ w) = BitVec.ofInt w x := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_ofNat, BitVec.toNat_ofInt, Nat.mod_mod]
  have hpos : (0 : Int) < 2 ^ w := Int.pow_pos (by decide)
  have h0 : 0 ≤ x % 2 ^ w := Int.emod_nonneg _ (by omega)
  have h1 : x % 2 ^ w < ((2 ^ w : Nat) : Int) := by
    have := Int.emod_lt_of_pos x hpos; push_cast; exact this
  exact Nat.mod_eq_of_lt ((Int.toNat_lt h0).mpr h1)

theorem sext (w : Nat) (hw : 0 < w) (hw64 : w ≤ 64) (d : Int64) (h : fitsSigned w d.toInt) :
    (BitVec.ofNat w ((d.toInt % 2 ^ w).toNat % 2 ^ w)).signExtend 64 = d.toBitVec := by
  simp [fitsSigned] at h
  apply BitVec.eq_of_toInt_eq
  rw [BitVec.toInt_signExtend_of_le hw64, ofNat_mod_eq_ofInt, BitVec.toInt_ofInt]
  have hp : ((2 ^ w : Nat) : Int) = 2 * 2 ^ (w - 1) := by
    rw [show w = (w - 1) + 1 by omega, Nat.pow_succ]; push_cast; simp [Int.mul_comm]
  have := @Int.bmod_eq_of_le d.toInt (2 ^ w) (by rw [hp]; omega) (by rw [hp]; omega)
  simpa using this

-- The step's resets, and placed instructions

/-- The state after the resets at the start of the spec's `Step`. -/
def resetStep (σ : St) : St := { σ with branchTaken := false, defaultErrorCode := 0 }

/-- The fields of the state that `Inv` reads, except `RFLAGS`, of which it reads only AC (bit 18). -/
def St.invFields (σ : St) := (σ.efer, σ.cr0, σ.cr4, σ.cs, σ.cpl, σ.ds, σ.ss, σ.dr7, σ.xcr0, σ.cpuidSha, σ.cpuidAdx, σ.cpuidBmi2,
  σ.cpuidBmi1, σ.cpuidLzcnt)

/-- `Inv` depends only on `St.invFields` and `RFLAGS.AC`. This is the only proof that lists `Inv`'s
fields: prove `Inv τ` from `Inv σ` with `h.congr rfl rfl` when `τ` changes neither (registers,
memory, `RIP`, ...), and `h.congr rfl hac` when `τ` changes `RFLAGS`. -/
theorem _root_.KrakenSDM.Inv.congr {F : Features} {σ τ : St} (h : Inv σ F) (hf : τ.invFields = σ.invFields)
    (hac : τ.rflags.getLsbD 18 = σ.rflags.getLsbD 18) : Inv τ F := by
  simp only [St.invFields, Prod.mk.injEq] at hf
  obtain ⟨he, h0, h4, hcs, hcpl, hds, hss, hdr, hx, hsha, hadx, hbmi, hbmi1, hlz⟩ := hf
  exact ⟨he ▸ h.longMode, h0 ▸ h4 ▸ h.paging, hcs ▸ h.cs64, hcpl ▸ h.user, hds ▸ hss ▸ h.dataSegs,
    hac ▸ h.noAlignmentCheck, h0 ▸ h4 ▸ h.sse, hdr ▸ h.noBreakpoints, h4 ▸ h.noCet, h4 ▸ hx ▸ h.avx512, hsha ▸ h.sha, hadx ▸ h.adx, hbmi ▸ h.bmi2,
    hbmi1 ▸ h.bmi1, hlz ▸ h.lzcnt⟩

/-- `Inv` without the feature clauses. -/
theorem _root_.KrakenSDM.Inv.base {F : Features} {σ : St} (h : Inv σ F) : Inv σ :=
  { h with
    avx512 := (nomatch ·), sha := (nomatch ·), adx := (nomatch ·), bmi2 := (nomatch ·)
    bmi1 := (nomatch ·), lzcnt := (nomatch ·) }

/-- A state that satisfies `Inv` and agrees with `σ` on `St.fixed` satisfies `Inv` with `σ`'s
features. -/
theorem _root_.KrakenSDM.Inv.lift {F : Features} {σ τ : St} (h : Inv σ F) (ht : Inv τ) (hf : τ.fixed = σ.fixed) :
    Inv τ F := by
  simp only [St.fixed, Prod.mk.injEq] at hf
  obtain ⟨_, h4, hx, hsha, hadx, hbmi, hbmi1, hlz⟩ := hf
  exact { ht with
    avx512 := h4 ▸ hx ▸ h.avx512, sha := hsha ▸ h.sha, adx := hadx ▸ h.adx, bmi2 := hbmi ▸ h.bmi2
    bmi1 := hbmi1 ▸ h.bmi1, lzcnt := hlz ▸ h.lzcnt }

theorem Inv_resetStep (σ : St) (h : Inv σ) : Inv (resetStep σ) := h.congr rfl rfl

/-- Build `Rel` with a structure instance naming only the clauses that change, as here or
`{ hrel with gpr := ?_, pc := rfl }`, never positionally, so that a new clause of `Rel` breaks only
the proofs whose step changes what it reads. -/
theorem Rel_resetStep (st : MachineState) (σ : St) (h : Rel st σ) : Rel st (resetStep σ) := { h with }

theorem mapM_id_map_some {α} : ∀ (bs : List α), (bs.map some).mapM id = some bs
  | [] => rfl
  | b :: bs => by simp [List.mapM_cons, mapM_id_map_some bs]

/-- Bytes of a placed instruction, as `Mem.loadBytes` reads them. -/
theorem loadBytes_placed (e : Enc) (p : Std.Rco Int64) (σ : St) (hp : Placed e p σ) (k n : Nat)
    (hk : k + n ≤ e.bytes.length) :
    σ.code.loadBytes (p.lower.toBitVec + BitVec.ofNat 64 k) n = some ((e.bytes.drop k).take n) := by
  unfold Mem.loadBytes
  have : (List.range n).map (fun i => σ.code.get? (p.lower.toBitVec + BitVec.ofNat 64 k + BitVec.ofNat 64 i)) =
      ((e.bytes.drop k).take n).map some := by
    apply List.ext_getElem
    · simp; omega
    · intro i h1 h2
      simp only [List.getElem_map, List.getElem_range, List.getElem_take, List.getElem_drop]
      rw [BitVec.add_assoc, show BitVec.ofNat 64 k + BitVec.ofNat 64 i = BitVec.ofNat 64 (k + i) by
        apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add]]
      simp at h1
      exact hp.bytes (k + i) (by omega)
  rw [this, mapM_id_map_some]

/-- Code addresses inside a placed instruction are low. -/
theorem low_placed (e : Enc) (p : Std.Rco Int64) (σ : St) (hp : Placed e p σ) (k : Nat) (hk : k < e.bytes.length) :
    Low (p.lower.toBitVec + BitVec.ofNat 64 k) := by
  have := hp.low
  simp only [Low, BitVec.toNat_add, BitVec.toNat_ofNat]
  have hk' : k < 2 ^ 64 := by omega
  rw [Nat.mod_eq_of_lt hk', Nat.mod_eq_of_lt (by omega)]
  omega

theorem fetch_placed (e : Enc) (p : Std.Rco Int64) (σ : St) (h : Inv σ) (hp : Placed e p σ)
    (hrip : σ.rip = p.lower.toBitVec) (k : Nat) (size : Int)
    (hk : k + (size / 8).toNat ≤ e.bytes.length) (h15 : k + (size / 8).toNat ≤ 15) :
    (Mem_Fetch ⟨64, p.lower.toBitVec + BitVec.ofNat 64 k⟩ size).run σ =
      .ok (⟨8 * (size / 8).toNat, BitVec.ofNat _
        (((e.bytes.drop k).take (size / 8).toNat).foldr (fun b acc => b.toNat + 256 * acc) 0)⟩, σ) := by
  apply Mem_Fetch_run σ h _ size _ ?_ ?_ (loadBytes_placed e p σ hp k _ hk)
  · rw [hrip]
    show ¬ ((p.lower.toBitVec + BitVec.ofNat 64 k - (p.lower.toBitVec).setWidth 64 +
      BitVec.ofInt 64 ((size / 8).toNat : Int)).toNat : Int) > 15
    have hs : p.lower.toBitVec + BitVec.ofNat 64 k - p.lower.toBitVec +
        BitVec.ofInt 64 ((size / 8).toNat : Int) = BitVec.ofNat 64 (k + (size / 8).toNat) := by
      rw [BitVec.add_comm p.lower.toBitVec, BitVec.add_sub_cancel]
      apply BitVec.eq_of_toNat_eq
      simp [BitVec.toNat_add, BitVec.toNat_ofInt]
      omega
    simp only [BitVec.setWidth_eq, hs, BitVec.toNat_ofNat]
    omega
  · intro i hi
    rw [BitVec.add_assoc, show BitVec.ofNat 64 k + BitVec.ofNat 64 i = BitVec.ofNat 64 (k + i) by
        apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add]]
    exact low_placed e p σ hp (k + i) (by omega)

-- Reads of any size, and writes

/-- Kraken's `Int.toBytes` of a natural number is the encoder's `leBytes`. -/
theorem toBytes_nat : ∀ (n N : Nat), Int.toBytes n (N : Int) = leBytes n N
  | 0, _ => rfl
  | n + 1, N => by
    simp only [Int.toBytes, leBytes, List.range_succ_eq_map, List.map_cons, List.map_map]
    rw [show ((N : Int) / 256) = ((N / 256 : Nat) : Int) by omega, toBytes_nat n (N / 256)]
    simp only [leBytes, Function.comp_def]
    congr 1
    · rw [show ((N : Int).take 8).toNat = N % 256 by simp only [Int.take]; omega]
      apply UInt8.toNat_inj.mp
      simp [Nat.toUInt8]
    · congr 1; funext i
      simp only [Nat.shiftRight_eq_div_pow, Nat.div_div_eq_div_mul]
      rw [show 8 * (i + 1) = 8 + 8 * i by omega, Nat.pow_add]

/-- The bytes the spec's `Logical_Mem_Write` stores for an `n`-byte value. -/
def wbytes (n : Nat) {w} (v : BitVec w) : List UInt8 := (List.range n).map fun j => (v >>> (8 * j)).toNat.toUInt8

/-- Kraken's `take` of a bit vector's signed value is its unsigned value. -/
theorem toInt_take {w} (v : BitVec w) : v.toInt.take w = (v.toNat : Int) := by
  have hlt := v.isLt
  simp only [Int.take, BitVec.toInt]
  have hP : ((2 ^ w : Nat) : Int) = (2 : Int) ^ w := by rw [Int.natCast_pow]; rfl
  rw [← hP]
  generalize (2 ^ w : Nat) = P at hlt ⊢
  split
  · exact Int.emod_eq_of_lt (by omega) (by omega)
  · rw [show (v.toNat : Int) - (P : Int) = (v.toNat : Int) + (-1) * P by omega, Int.add_mul_emod_self_right]
    exact Int.emod_eq_of_lt (by omega) (by omega)

theorem wbytes_eq (n : Nat) (v : BitVec (8 * n)) : wbytes n v = Int.toBytes n v.toInt := by
  rw [← Int.toBytes_emod, toInt_take, toBytes_nat]
  simp only [wbytes, leBytes]
  congr 1

/-- A store at addresses Kraken can load from keeps memory below 2^47. -/
theorem low_storeBytes (dmem : Mem 64) (hlow : ∀ a, a ∈ dmem → Low a) (a : BitVec 64) (n : Nat) (i : Int)
    (hload : Mem.loadInt dmem a n = some i) (bs : List UInt8) (hbs : bs.length = n) :
    ∀ k, k ∈ dmem.storeBytes a bs → Low k := by
  obtain ⟨cs, hcs, -⟩ : ∃ cs, dmem.loadBytes a n = some cs ∧ Int.ofBytes cs = i := by
    simp only [Mem.loadInt, Option.map_eq_some_iff] at hload; exact hload
  have hin := mem_of_loadBytes _ _ _ _ hcs
  intro k hk
  rw [Mem.storeBytes, Std.ExtHashMap.union_eq, Std.ExtHashMap.mem_union_iff, mem_At_iff] at hk
  rcases hk with hk | ⟨j, hj, rfl⟩
  · exact hlow k hk
  · exact hlow _ (hin j (by omega))

-- Canonical addresses

theorem high_zero (a : BitVec 64) (hl : Low a) (n w : Nat) (hn : 47 ≤ n) :
    (a >>> n).setWidth w = 0 := by
  apply BitVec.eq_of_toNat_eq
  have : a.toNat >>> n = 0 := by
    rw [Nat.shiftRight_eq_div_pow, Nat.div_eq_zero_iff_lt (Nat.two_pow_pos _)]
    exact Nat.lt_of_lt_of_le hl (Nat.pow_le_pow_right (by decide) hn)
  simp [BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, this]

theorem canonical48_low (a : BitVec 64) (hl : Low a) : Is_Canonical_Wrt_Position ⟨64, a⟩ 48 = true := by
  simp [Is_Canonical_Wrt_Position, Id.run, Sliceable.slice, Isa.bv, Isa.Is_Zero, checked,
    high_zero a hl 47 1 (by decide), high_zero a hl 48 16 (by decide)]; rfl

theorem canonical57_low (a : BitVec 64) (hl : Low a) : Is_Canonical_Wrt_Position ⟨64, a⟩ 57 = true := by
  simp [Is_Canonical_Wrt_Position, Id.run, Sliceable.slice, Isa.bv, Isa.Is_Zero, checked,
    high_zero a hl 56 1 (by decide), high_zero a hl 57 7 (by decide)]; rfl

theorem sext63_low (a : BitVec 64) (n : Nat) (hn : 48 ≤ n) (hn' : n ≤ 63) (hl : Low a) :
    (⟨1, 0#1⟩ ++ Isa.Sign_Extend ⟨n, (a >>> 0).setWidth n⟩ 63 : Bits) = ⟨64, a⟩ := by
  have hmsb : (a.setWidth n).msb = false := by
    rw [BitVec.msb_eq_getLsbD_last, BitVec.getLsbD_setWidth]
    simp only [Bool.and_eq_false_iff]; right
    apply Nat.testBit_lt_two_pow
    calc a.toNat < 2 ^ 47 := hl
      _ ≤ 2 ^ (n - 1) := Nat.pow_le_pow_right (by decide) (by omega)
  have h1 : a.toNat < 2 ^ n := Nat.lt_of_lt_of_le hl (Nat.pow_le_pow_right (by decide) (by omega))
  simp only [Isa.Sign_Extend, BitVec.ushiftRight_zero, HAppend.hAppend]
  show (⟨1 + (63 : Int).toNat, 0#1 ++ (a.setWidth n).signExtend (63 : Int).toNat⟩ : Bits) = ⟨64, a⟩
  rw [BitVec.signExtend_eq_setWidth_of_msb_false hmsb]
  apply Bits.ext' _ _ (by rfl)
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_cast, BitVec.toNat_append]
  simp only [BitVec.toNat_ofNat, Nat.zero_mod, Nat.zero_shiftLeft, Nat.zero_or, BitVec.toNat_setWidth,
    Nat.mod_eq_of_lt h1]
  show a.toNat % 2 ^ 63 = _
  exact Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le hl (by decide))

/-- Linear-address masking leaves a low address alone. -/
theorem lam_low (σ : St) (a : BitVec 64) (hl : Low a) :
    (Set_LAM_Canonical ⟨64, a⟩).run σ = .ok (⟨64, a⟩, σ) := by
  have h63 : a.getLsbD 63 = false := Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hl (by decide))
  have hb : IsaEq.eq (Sliceable.slice (⟨64, a⟩ : Bits) 63 1) (Isa.bv 1 1) = false := by
    have := (bit_eq_zero a 63).mpr (by rw [h63]; decide)
    simp only [IsaEq.eq_bits, decide_eq_false_iff_not]
    rw [show ((63 : Int)) = ((63 : Nat) : Int) from rfl, this]; decide
  have e48 := sext63_low a 48 (by decide) (by decide) hl
  have e57 := sext63_low a 57 (by decide) (by decide) hl
  simp only [Set_LAM_Canonical, hb, Bool.false_eq_true, ite_false]
  have e48' : Isa.bv 1 0 ++ Isa.Sign_Extend (Sliceable.slice (⟨64, a⟩ : Bits) 0 48) 63 = ⟨64, a⟩ := e48
  have e57' : Isa.bv 1 0 ++ Isa.Sign_Extend (Sliceable.slice (⟨64, a⟩ : Bits) 0 57) 63 = ⟨64, a⟩ := e57
  simp only [run_bind, CR3, run_get, run_pure, Outcome.bind, e48', e57', ite_self]
  split <;> rfl

theorem pg_bits (σ : St) (h : Inv σ) :
    CR0_Type.PG ⟨64, σ.cr0⟩ = Isa.bv 1 1 ∧ CR4_Type.PAE ⟨64, σ.cr4⟩ = Isa.bv 1 1 ∧
      IA32_EFER_Type.LME ⟨64, σ.efer⟩ = Isa.bv 1 1 := by
  refine ⟨?_, ?_, ?_⟩
  · simp only [CR0_Type.PG, show ((31 : Int)) = ((31 : Nat) : Int) from rfl, bit_eq_one]; exact h.paging.1
  · simp only [CR4_Type.PAE, show ((5 : Int)) = ((5 : Nat) : Int) from rfl, bit_eq_one]; exact h.paging.2.2
  · simp only [IA32_EFER_Type.LME, show ((8 : Int)) = ((8 : Nat) : Int) from rfl, bit_eq_one]; exact h.longMode.1

/-- A data access of `n` bytes from `a` is canonical when its first and last bytes are low,
whatever the paging mode and linear-address masking. -/
theorem canonical_data_low (σ : St) (h : Inv σ) (a : BitVec 64) (n : Nat) (hn : 0 < n)
    (hl : Low a) (hl' : Low (a + BitVec.ofNat 64 (n - 1))) :
    (Is_Canonical_Wrt_Paging_Mode ⟨64, a⟩ ((n : Int) * 8)).run σ = .ok (true, σ) := by
  obtain ⟨hpg, hpae, hlme⟩ := pg_bits σ h
  have hlast : (⟨64, a⟩ : Bits) + ((n : Int) * 8 / 8) - (1 : Int) = ⟨64, a + BitVec.ofNat 64 (n - 1)⟩ := by
    show (⟨64, a + BitVec.ofInt 64 ((n : Int) * 8 / 8) - BitVec.ofInt 64 1⟩ : Bits) = _
    congr 1
    rw [show (n : Int) * 8 / 8 = (n : Int) by omega, BitVec.sub_eq_iff_eq_add, BitVec.add_assoc]
    congr 1
    apply BitVec.eq_of_toNat_eq
    simp [BitVec.toNat_add]
    omega
  have hdiv : Isa.div ((n : Int) * 8) 8 = .ok ((n : Int) * 8 / 8) := by
    simp [Isa.div]; omega
  have hp : ((liftM (pure ()) : M Unit).run σ) = .ok ((), σ) := run_lift_ok σ ()
  have hd : ((liftM (Isa.div ((n : Int) * 8) 8) : M Int).run σ) = .ok ((n : Int) * 8 / 8, σ) := by
    rw [hdiv]; rfl
  have hn0 : ((n : Int) * 8 == 0) = false := by simp; omega
  have hn0' : ¬ ((n : Int) * 8 = 0) := by omega
  have hl0 := lam_low σ a hl
  have hl1 := lam_low σ _ hl'
  have c48 := canonical48_low a hl; have c48' := canonical48_low _ hl'
  have c57 := canonical57_low a hl; have c57' := canonical57_low _ hl'
  unfold Is_Canonical_Wrt_Paging_Mode
  simp only [run_bind, CR0, CR4, IA32_EFER, CPUID_LAM, run_get, run_pure, Outcome.bind, hpg, hpae, hlme,
    IsaEq.eq_decide, IsaEq.eq_bits, decide_true, Logic.and_bool, Bool.and_true, Isa.assert, ite_true, Logic.not,
    hp, Bool.not_false]
  rcases hlam : σ.cpuidLam with _ | _
  all_goals
    simp only [Bool.false_eq_true, ite_false, ite_true, run_bind, run_pure, hl0, Outcome.bind, hd, hlast,
      run_get, hlam, hl1, hn0', decide_false]
    simp only [c48, c48', c57, c57', Bool.and_self, ite_self]
    rfl

/-- `m` leaves the state alone whenever it returns normally. -/
def ReadOnly {α} (m : M α) : Prop := ∀ σ, (m.run σ).Ok (fun r => r.2 = σ)

theorem ReadOnly.pure' {α} (a : α) : ReadOnly (pure a : M α) := fun _ => rfl
theorem ReadOnly.get' : ReadOnly (get : M St) := fun _ => rfl
theorem ReadOnly.lift {α} (o : Outcome α) : ReadOnly (liftM o : M α) := by
  intro σ
  show ((o.bind fun a => Outcome.ok (a, σ))).Ok _
  induction o with
  | ok a => rfl
  | exc v => trivial
  | fail m => trivial
  | choose w k ih => exact fun v => ih v
theorem ReadOnly.bind' {α β} {x : M α} {f : α → M β} (hx : ReadOnly x) (hf : ∀ a, ReadOnly (f a)) :
    ReadOnly (x >>= f) := by
  intro σ
  rw [run_bind]
  exact (hx σ).bind fun r hr => by rw [← hr]; exact hf r.1 r.2
theorem ReadOnly.ite' {α} {c : Prop} [Decidable c] {x y : M α} (hx : ReadOnly x) (hy : ReadOnly y) :
    ReadOnly (if c then x else y) := by
  split <;> assumption

theorem canonical_ro (x : Bits) (size : Int) (b : Bool) : ReadOnly (Is_Canonical_Wrt_Paging_Mode x size b) := by
  unfold Is_Canonical_Wrt_Paging_Mode; simp only [CR0, CR4, IA32_EFER, CPUID_LAM, Isa.assert]
  -- The structural steps come first: trying `exact` with a leaf lemma against a large `bind`
  -- unfolds it before failing, and the elaborated `do` block repeats its tail on every branch.
  repeat' first
    | refine ReadOnly.bind' ?_ fun _ => ?_
    | refine ReadOnly.ite' ?_ ?_
    | exact ReadOnly.pure' _
    | exact ReadOnly.get'
    | exact ReadOnly.lift _
    | split

theorem Check_LASS_Violation_ro (lin : Address_Translation) : ReadOnly (Check_LASS_Violation lin) := by
  unfold Check_LASS_Violation
  simp only [CPUID_LASS, CR4, IA32_EFER, CPL, RFLAGS, Report_Stack_Fault, Report_General_Protection_Exception]
  repeat' first
    | exact ReadOnly.pure' _
    | exact ReadOnly.get'
    | exact ReadOnly.lift _
    | refine ReadOnly.bind' ?_ fun _ => ?_
    | apply ReadOnly.ite'
    | split

theorem Is_Task_Segment_ro (seg : Segment) : ReadOnly (Is_Task_Segment seg) := by
  unfold Is_Task_Segment Get_Segment_Type
  repeat' first
    | exact ReadOnly.pure' _
    | exact ReadOnly.get'
    | exact ReadOnly.lift _
    | refine ReadOnly.bind' ?_ fun _ => ?_
    | apply ReadOnly.ite'
    | split

-- Logical addresses

theorem Create_Logical_Address_all (σ : St) (seg : Segment) (off : Bits) (n : Nat) (hn : 0 < n) :
    ((Create_Logical_Address seg off ((n : Int) * 8)).run σ).All (fun r => r.2 = σ ∧ r.1.segment = seg ∧
      r.1.offset = off ∧ r.1.num_bytes = (n : Int) ∧ r.1.translation_cpl = σ.cpl) := by
  have h1 : decide ((n : Int) * 8 > 0) = true := by simp; omega
  have h2 : Isa.mod ((n : Int) * 8) 8 = .ok 0 := by simp [Isa.mod]; omega
  have h3 : Isa.div ((n : Int) * 8) 8 = .ok n := by simp [Isa.div]; omega
  simp only [Create_Logical_Address, Create_Translation, run_bind, Isa.assert, h1, ite_true, h2, h3, CPL]
  simp [StateT.run, liftM, monadLift, MonadLift.monadLift, StateT.lift, bind, pure, StateT.pure,
    Outcome.bind, Isa.unspec, Isa.unspecBool, Outcome.All, get, getThe, MonadStateOf.get, StateT.get]

/-- The segment a memory operand uses in 64-bit mode (`Get_Effective_Segment` without an override):
the null segment for `DS` or `SS`, which has no descriptor and is not `FS` or `GS`. -/
def NullData (s : Segment) : Prop := s.descriptor_valid = false ∧ s.is_64bit_mode_data_segment = false

/-- In 64-bit mode, without a segment prefix, the effective segment of `DS` or `SS` is `NullData`. -/
theorem nullData_eff (c : Instruction_Context) (hc : c.seg_prefix_present = false) (hm : c.is_mode64 = true)
    (s : Segment) (hs : s.is_64bit_mode_data_segment = false) : NullData (Get_Effective_Segment c s) := by
  simp only [Get_Effective_Segment, Id.run, hc, hm, Bool.false_eq_true, ite_false, ite_true]
  exact ⟨rfl, hs⟩

theorem Compute_Linear_Address_run (σ : St) (h : Inv σ) (seg : Segment) (hseg : NullData seg) (off : Bits) :
    (Compute_Linear_Address seg off (some σ.cs)).run σ = .ok (off, σ) := by
  obtain ⟨hv, hd⟩ := hseg
  have hcs : (Is_64Bit_Code_Segment σ.cs).run σ = .ok (true, σ) := In64 σ h.longMode.2 h.cs64
  simp only [Compute_Linear_Address, run_bind, run_pure, Outcome.bind, hcs, ite_true, Is_System_Segment, hv, hd,
    Logic.and_bool, Logic.or_bool, Bool.and_false, Bool.or_false]
  rfl

/-- A segment with no descriptor whose base is zero if it is used: `NullData`, or the null segment
`Null_Segment` makes of any segment (`ES` for a string store, whose `FS`/`GS` flag `Inv` leaves
open). -/
def ZeroData (s : Segment) : Prop :=
  s.descriptor_valid = false ∧ (s.is_64bit_mode_data_segment = false ∨ Get_Segment_Base s = ⟨64, 0⟩)

theorem NullData.zero {s : Segment} (h : NullData s) : ZeroData s := ⟨h.1, .inl h.2⟩

theorem zeroData_null (s : Segment) : ZeroData (Null_Segment s) := by
  have h : Get_Segment_Base (Null_Segment ⟨⟨16, 0⟩, ⟨64, 0⟩, ⟨64, 0⟩, false, false, false, false⟩) = ⟨64, 0⟩ := by
    decide
  exact ⟨rfl, .inr h⟩

theorem Compute_Linear_Address_run_zero (σ : St) (h : Inv σ) (seg : Segment) (hseg : ZeroData seg) (a : BitVec 64) :
    (Compute_Linear_Address seg ⟨64, a⟩ (some σ.cs)).run σ = .ok (⟨64, a⟩, σ) := by
  obtain ⟨hv, hd⟩ := hseg
  have hcs : (Is_64Bit_Code_Segment σ.cs).run σ = .ok (true, σ) := In64 σ h.longMode.2 h.cs64
  rcases hd with hd | hb
  · exact Compute_Linear_Address_run σ h seg ⟨hv, hd⟩ _
  · simp only [Compute_Linear_Address, run_bind, run_pure, Outcome.bind, hcs, ite_true, Is_System_Segment, hv,
      Logic.and_bool, Logic.or_bool, Bool.and_false, hb]
    split <;> simp

theorem Is_Alignment_Checking_Enabled_run (σ : St) (h : Inv σ) :
    Is_Alignment_Checking_Enabled.run σ = .ok (false, σ) := by
  have hac : RFLAGS_Type.AC ⟨64, σ.rflags⟩ = Isa.bv 1 0 := by
    simp only [RFLAGS_Type.AC, show ((18 : Int)) = ((18 : Nat) : Int) from rfl]
    exact (bit_eq_zero _ _).mpr h.noAlignmentCheck
  simp only [Is_Alignment_Checking_Enabled, run_bind, CPL, CR0, RFLAGS, run_get, run_pure, Outcome.bind, hac,
    IsaEq.eq_bits, Logic.and_bool]
  simp [Isa.bv]

theorem Check_LASS_Violation_run (σ : St) (h : Inv σ) (lin : Address_Translation)
    (hs : lin.is_implicit_supervisor_mode_access = false) (a : BitVec 64) (ha : lin.linear_address = ⟨64, a⟩)
    (hl : Low a) : (Check_LASS_Violation lin).run σ = .ok ((), σ) := by
  have h63 : a.getLsbD 63 = false := Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hl (by decide))
  have hb : Sliceable.slice (⟨64, a⟩ : Bits) 63 1 = Isa.bv 1 0 := by
    rw [show ((63 : Int)) = ((63 : Nat) : Int) from rfl]; exact (bit_eq_zero a 63).mpr (by rw [h63]; decide)
  simp only [Check_LASS_Violation, run_bind, CPUID_LASS, CR4, IA32_EFER, CPL, run_get, run_pure, Outcome.bind,
    hs, ha, hb, IsaEq.eq_bits, IsaEq.eq_decide, Logic.or_bool, Logic.and_bool, Logic.not_bool]
  split
  · rfl
  · have h01 : (Isa.bv 1 0 = Isa.bv 1 1) = False := by simp [Isa.bv]
    simp only [run_bind, run_get, run_pure, Outcome.bind, h.user, decide_true, Bool.not_false, Bool.and_true,
      ite_true, h01, decide_false, Bool.false_eq_true, ite_false]

/-- The linear address of a data access in a `NullData` segment is its offset, and when its first
and last bytes are low the translation succeeds, whatever the paging mode and linear-address
masking: alignment checking is off (`Inv`), and LASS allows user accesses to low addresses. -/
theorem Translate_Logical_To_Linear_low_zero (σ : St) (h : Inv σ) (lg : Address_Translation) (seg : Segment)
    (hseg : ZeroData seg) (a : BitVec 64) (n : Nat) (hn : 0 < n)
    (hlg : lg.segment = seg ∧ lg.offset = ⟨64, a⟩ ∧ lg.num_bytes = (n : Int) ∧ lg.translation_cpl = σ.cpl)
    (hl : Low a) (hl' : Low (a + BitVec.ofNat 64 (n - 1))) :
    ((Translate_Logical_To_Linear lg .Normal_Alignment).run σ).All
      (fun r => r.2 = σ ∧ r.1.linear_address = ⟨64, a⟩ ∧ r.1.num_bytes = (n : Int)) := by
  obtain ⟨hs, ho, hnb, -⟩ := hlg
  obtain ⟨hv, hd⟩ := hseg
  have hcs : (Is_64Bit_Code_Segment σ.cs).run σ = .ok (true, σ) := In64 σ h.longMode.2 h.cs64
  have hsys : Is_System_Segment seg = false := by simp [Is_System_Segment, hv]
  have hca := canonical_data_low σ h a n hn hl hl'
  have hcl := Compute_Linear_Address_run_zero σ h seg ⟨hv, hd⟩ a
  have hac := Is_Alignment_Checking_Enabled_run σ h
  unfold Translate_Logical_To_Linear
  simp only [run_bind, CS, run_get, run_pure, Outcome.bind, hs, ho, hcl, IsaEq.eq_decide, reduceCtorEq,
    decide_false, Bool.false_eq_true, ite_false, decide_true, ite_true, hac, Logic.and_bool, Bool.false_and,
    hcs, Address_Translation.set_linear_address, Address_Translation.set_is_implicit_supervisor_mode_access, hsys,
    hnb, Logic.not_bool]
  rw [hca]
  simp only [Outcome.bind, Bool.not_true, Bool.false_eq_true, ite_false, run_bind]
  rw [Check_LASS_Violation_run σ h _ rfl a rfl hl]
  exact ⟨rfl, rfl, rfl⟩

theorem Translate_Logical_To_Linear_low (σ : St) (h : Inv σ) (lg : Address_Translation) (seg : Segment)
    (hseg : NullData seg) (a : BitVec 64) (n : Nat) (hn : 0 < n)
    (hlg : lg.segment = seg ∧ lg.offset = ⟨64, a⟩ ∧ lg.num_bytes = (n : Int) ∧ lg.translation_cpl = σ.cpl)
    (hl : Low a) (hl' : Low (a + BitVec.ofNat 64 (n - 1))) :
    ((Translate_Logical_To_Linear lg .Normal_Alignment).run σ).All
      (fun r => r.2 = σ ∧ r.1.linear_address = ⟨64, a⟩ ∧ r.1.num_bytes = (n : Int)) :=
  Translate_Logical_To_Linear_low_zero σ h lg seg hseg.zero a n hn hlg hl hl'

/-- Whatever the address, a translation that returns leaves the state alone, with the offset as
its linear address. -/
theorem Translate_Logical_To_Linear_ok_zero (σ : St) (h : Inv σ) (lg : Address_Translation) (seg : Segment)
    (hseg : ZeroData seg) (a : BitVec 64) (n : Nat)
    (hlg : lg.segment = seg ∧ lg.offset = ⟨64, a⟩ ∧ lg.num_bytes = (n : Int)) :
    ((Translate_Logical_To_Linear lg .Normal_Alignment).run σ).Ok
      (fun r => r.2 = σ ∧ r.1.linear_address = ⟨64, a⟩ ∧ r.1.num_bytes = (n : Int)) := by
  obtain ⟨hs, ho, hnb⟩ := hlg
  obtain ⟨hv, hd⟩ := hseg
  have hcs : (Is_64Bit_Code_Segment σ.cs).run σ = .ok (true, σ) := In64 σ h.longMode.2 h.cs64
  have hsys : Is_System_Segment seg = false := by simp [Is_System_Segment, hv]
  have hcl := Compute_Linear_Address_run_zero σ h seg ⟨hv, hd⟩ a
  have hac := Is_Alignment_Checking_Enabled_run σ h
  unfold Translate_Logical_To_Linear
  simp only [run_bind, CS, run_get, run_pure, Outcome.bind, hs, ho, hcl, IsaEq.eq_decide, reduceCtorEq,
    decide_false, Bool.false_eq_true, ite_false, decide_true, ite_true, hac, Logic.and_bool, Bool.false_and,
    hcs, Address_Translation.set_linear_address, Address_Translation.set_is_implicit_supervisor_mode_access, hsys,
    hnb, Logic.not_bool]
  refine (canonical_ro _ _ _ σ).bind fun r hr => ?_
  obtain ⟨b, τ⟩ := r
  simp only at hr; subst hr
  cases b
  · simp only [Bool.not_false, ite_true, Report_Stack_Fault, Report_Invalid_TSS, Report_General_Protection_Exception]
    split
    · simp [Outcome.Ok, Isa.raise]
    · rw [run_bind]
      refine (Is_Task_Segment_ro seg _).bind fun r _ => ?_
      split <;> simp [Outcome.Ok, Isa.raise]
  · simp only [Bool.not_true, Bool.false_eq_true, ite_false, run_bind]
    exact (Check_LASS_Violation_ro _ _).bind fun r hr => by
      obtain ⟨u, τ'⟩ := r; simp only at hr; subst hr; exact ⟨rfl, rfl, rfl⟩

theorem Translate_Logical_To_Linear_ok (σ : St) (h : Inv σ) (lg : Address_Translation) (seg : Segment)
    (hseg : NullData seg) (a : BitVec 64) (n : Nat)
    (hlg : lg.segment = seg ∧ lg.offset = ⟨64, a⟩ ∧ lg.num_bytes = (n : Int)) :
    ((Translate_Logical_To_Linear lg .Normal_Alignment).run σ).Ok
      (fun r => r.2 = σ ∧ r.1.linear_address = ⟨64, a⟩ ∧ r.1.num_bytes = (n : Int)) :=
  Translate_Logical_To_Linear_ok_zero σ h lg seg hseg.zero a n hlg

-- Reads and writes

theorem Check_Read_Permission_run (σ : St) (h : Inv σ) (seg : Segment) :
    (Check_Read_Permission seg).run σ = .ok ((), σ) := by
  simp [Check_Read_Permission, In64 σ h.longMode.2 h.cs64]

theorem Check_Write_Permission_run (σ : St) (h : Inv σ) (seg : Segment) :
    (Check_Write_Permission seg).run σ = .ok ((), σ) := by
  simp [Check_Write_Permission, In64 σ h.longMode.2 h.cs64]

theorem breakpoint_read_run (σ : St) (h : Inv σ) (x : Bits) (n : Int) :
    (Check_Data_Read_Breakpoint x n).run σ = .ok ((), σ) := by
  have hb : σ.dr7 &&& 255#64 = 0#64 := h.noBreakpoints
  simp [Check_Data_Read_Breakpoint, breakpointsEnabled, hb]

theorem breakpoint_write_run (σ : St) (h : Inv σ) (x : Bits) (n : Int) :
    (Check_Data_Write_Breakpoint x n).run σ = .ok ((), σ) := by
  have hb : σ.dr7 &&& 255#64 = 0#64 := h.noBreakpoints
  simp [Check_Data_Write_Breakpoint, breakpointsEnabled, hb]
theorem readBytes_load (m : Mem 64) (a : BitVec 64) (n : Nat) (i : Int) (h : Mem.loadInt m a n = some i) :
    readBytes m a n = .ok (BitVec.ofInt (8 * n) i) := by
  obtain ⟨bs, hbs, rfl⟩ : ∃ bs, m.loadBytes a n = some bs ∧ Int.ofBytes bs = i := by
    simp only [Mem.loadInt, Option.map_eq_some_iff] at h; exact h
  have hlen : bs.length = n := by have := (mapM_id_some _ _ hbs).1; simpa using this
  simp only [readBytes, hbs, foldr_bytes, Outcome.ok.injEq]
  have hnn := Int.ofBytes_ge_zero bs
  have hlt := Int.ofBytes_lt bs
  rw [hlen] at hlt
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_ofNat, BitVec.toNat_ofInt]
  have h2 : ((2 ^ (8 * n) : Nat) : Int) = (256 : Int) ^ n := by rw [Nat.pow_mul, Int.natCast_pow]; rfl
  generalize (2 ^ (8 * n) : Nat) = P at h2 ⊢
  rw [← h2] at hlt
  rw [Nat.mod_eq_of_lt (by omega), Int.emod_eq_of_lt hnn hlt]

theorem readBytes_none (m : Mem 64) (a : BitVec 64) (n : Nat) (h : Mem.loadInt m a n = none) :
    readBytes m a n = .exc 14 := by
  have hnone : m.loadBytes a n = none := by simpa [Mem.loadInt] using h
  simp only [readBytes, hnone]; rfl

theorem Translate_Linear_To_Physical_run (σ : St) (lin : Address_Translation) (acc : Memory_Access_Type)
    (a : BitVec 64) (n : Nat) (hla : lin.linear_address = ⟨64, a⟩) (hnb : lin.num_bytes = (n : Int)) (i : Int)
    (hload : Mem.loadInt σ.mem a n = some i) :
    (Translate_Linear_To_Physical lin acc).run σ =
      .ok ({ lin with translation1 := { lin.translation1 with physical_address := ⟨64, a⟩ } }, σ) := by
  obtain ⟨x, hr⟩ : ∃ x, readBytes σ.mem a lin.num_bytes.toNat = .ok x := by
    rw [hnb, Int.toNat_natCast, readBytes_load _ _ _ _ hload]; exact ⟨_, rfl⟩
  simp only [Translate_Linear_To_Physical, run_bind, hla, Bits.as_mk, run_lift_ok, Outcome.bind, run_get]
  rw [hr]; rfl

theorem Translate_Linear_To_Physical_fault (σ : St) (lin : Address_Translation) (acc : Memory_Access_Type)
    (a : BitVec 64) (n : Nat) (hla : lin.linear_address = ⟨64, a⟩) (hnb : lin.num_bytes = (n : Int))
    (hload : Mem.loadInt σ.mem a n = none) :
    (Translate_Linear_To_Physical lin acc).run σ = .exc 14 := by
  have hr : readBytes σ.mem a lin.num_bytes.toNat = .exc 14 := by
    rw [hnb, Int.toNat_natCast]; exact readBytes_none _ _ _ hload
  simp only [Translate_Linear_To_Physical, run_bind, hla, Bits.as_mk, run_lift_ok, Outcome.bind, run_get]
  rw [hr]; rfl

theorem Physical_Mem_Read_run (σ : St) (phys : Address_Translation) (a : BitVec 64) (n : Nat)
    (ha : phys.translation1.physical_address = ⟨64, a⟩) (i : Int) (hload : Mem.loadInt σ.mem a n = some i) :
    (Physical_Mem_Read phys ((n : Int) * 8)).run σ = .ok (⟨8 * n, BitVec.ofInt (8 * n) i⟩, σ) := by
  have hn : ((n : Int) * 8 / 8).toNat = n := by omega
  have hr := readBytes_load _ _ _ _ hload
  simp only [Physical_Mem_Read, run_bind, ha, Bits.as_mk, run_lift_ok, Outcome.bind, run_get, run_pure]
  rw [hn, hr]; rfl

theorem Physical_Mem_Write_run (σ : St) (phys : Address_Translation) (a : BitVec 64) (n : Nat)
    (ha : phys.translation1.physical_address = ⟨64, a⟩) (v : BitVec (8 * n)) :
    (Physical_Mem_Write phys ((n : Int) * 8) ⟨8 * n, v⟩).run σ =
      .ok ((), { σ with mem := σ.mem.storeBytes a (wbytes n v) }) := by
  have hn : ((n : Int) * 8 / 8).toNat = n := by omega
  simp only [Physical_Mem_Write, run_bind, ha, Bits.as_mk, run_lift_ok, Outcome.bind, hn, run_modify]
  rfl

/-- A spec read of `n` bytes (1, 2, 4 or 8), of either access type, from a `NullData` segment,
where Kraken's load of `n` bytes succeeds, returns Kraken's value whatever the `UNSPECIFIED` fields
are, and leaves the state alone. -/
theorem Logical_Mem_Read_det (σ : St) (h : Inv σ) (seg : Segment) (hseg : NullData seg) (a : BitVec 64) (n : Nat)
    (hn : n = 1 ∨ n = 2 ∨ n = 4 ∨ n = 8) (acc : Memory_Access_Type)
    (hacc : (acc == .Memory_Read || acc == .Memory_Read_Modify_Write) = true) (i : Int)
    (hload : Mem.loadInt σ.mem a n = some i) (hl : Low a) (hl' : Low (a + BitVec.ofNat 64 (n - 1))) :
    ((Logical_Mem_Read seg ⟨64, a⟩ ((n : Int) * 8) acc).run σ).Det (⟨8 * n, BitVec.ofInt (8 * n) i⟩, σ) := by
  have hn0 : 0 < n := by omega
  have hsz : (IsaEq.eq ((n : Int) * 8) 8 || IsaEq.eq ((n : Int) * 8) 16 || IsaEq.eq ((n : Int) * 8) 32 ||
      IsaEq.eq ((n : Int) * 8) 64 || IsaEq.eq ((n : Int) * 8) 80 || IsaEq.eq ((n : Int) * 8) 112 ||
      IsaEq.eq ((n : Int) * 8) 128 || IsaEq.eq ((n : Int) * 8) 224 || IsaEq.eq ((n : Int) * 8) 256 ||
      IsaEq.eq ((n : Int) * 8) 384 || IsaEq.eq ((n : Int) * 8) 512 || IsaEq.eq ((n : Int) * 8) 1024) = true := by
    rcases hn with rfl | rfl | rfl | rfl <;> decide
  have hacc' : (IsaEq.eq acc .Memory_Read || IsaEq.eq acc .Memory_Read_Modify_Write) = true := by
    simpa [IsaEq.eq_decide] using hacc
  have hdiv : ∀ τ : St, ((liftM (Isa.div ((n : Int) * 8) 8) : M Int).run τ) = .ok ((n : Int), τ) := by
    intro τ
    simp only [Isa.div, show (0 ≤ (n : Int) * 8 ∧ (0 : Int) < 8) from ⟨by omega, by decide⟩,
      show (n : Int) * 8 / 8 = n by omega]; rfl
  have tail : ((Create_Logical_Address seg ⟨64, a⟩ ((n : Int) * 8)).run σ).All fun p =>
      ((Translate_Logical_To_Linear p.1 .Normal_Alignment).run p.2).All fun q =>
        q.2 = σ ∧ q.1.linear_address = ⟨64, a⟩ ∧ q.1.num_bytes = (n : Int) :=
    (Create_Logical_Address_all σ seg ⟨64, a⟩ n hn0).imp fun p ⟨hp, hs, ho, hnb, hcpl⟩ => by
      rw [hp]; exact Translate_Logical_To_Linear_low σ h p.1 seg hseg a n hn0 ⟨hs, ho, hnb, hcpl⟩ hl hl'
  unfold Logical_Mem_Read
  simp only [run_bind, Isa.assert, hsz, hacc', ite_true, Outcome.pure_eq, run_lift_ok, Outcome.bind_ok,
    Check_Read_Permission_run σ h]
  split
  all_goals
    try simp only [run_bind, Check_Write_Permission_run σ h, Outcome.bind_ok]
    refine tail.bind_of fun p hp => (Outcome.All_bind _ _ _).mpr (hp.imp fun q ⟨hq, hla, hnb⟩ => ?_)
    rw [hq] at *
    simp only [hdiv, Outcome.bind_ok, breakpoint_read_run σ h, Translate_Linear_To_Physical_run σ q.1 acc a n hla hnb i hload,
      Bool.false_eq_true, ite_false, run_bind]
    rw [Physical_Mem_Read_run σ _ a n rfl i hload]
    rfl


theorem ok_assert (σ : St) (c : Bool) (m : String) :
    ((liftM (Isa.assert c m) : M Unit).run σ).Ok (fun r => r.2 = σ) := by
  unfold Isa.assert; split <;> trivial

/-- Where Kraken's load of `n` bytes fails, a spec read of `n` bytes from a `NullData` segment
faults, at any address. -/
theorem Logical_Mem_Read_fault (σ : St) (h : Inv σ) (seg : Segment) (hseg : NullData seg) (a : BitVec 64) (n : Nat)
    (hn : 0 < n) (acc : Memory_Access_Type) (hload : Mem.loadInt σ.mem a n = none) (P : Bits × St → Prop) :
    ¬ ((Logical_Mem_Read seg ⟨64, a⟩ ((n : Int) * 8) acc).run σ).All P := by
  have hlin : ∀ (f : Address_Translation × St → Outcome (Bits × St)),
      (∀ q : Address_Translation × St, q.2 = σ → q.1.linear_address = ⟨64, a⟩ → q.1.num_bytes = (n : Int) →
        ¬ (f q).All P) →
      ¬ (((Create_Logical_Address seg ⟨64, a⟩ ((n : Int) * 8)).run σ).bind fun p =>
          (StateT.run (Translate_Logical_To_Linear p.1 .Normal_Alignment) p.2).bind f).All P := by
    intro f hf
    refine (Outcome.All.ok (Create_Logical_Address_all σ seg ⟨64, a⟩ n hn)).not_all_bind fun p ⟨hp, hs, ho, hnb, _⟩ => ?_
    rw [hp]
    exact (Translate_Logical_To_Linear_ok σ h p.1 seg hseg a n ⟨hs, ho, hnb⟩).not_all_bind
      fun q ⟨hq, hla, hnb'⟩ => hf q hq hla hnb'
  have hdiv : ∀ τ : St, ((liftM (Isa.div ((n : Int) * 8) 8) : M Int).run τ) = .ok ((n : Int), τ) := by
    intro τ
    simp only [Isa.div, show (0 ≤ (n : Int) * 8 ∧ (0 : Int) < 8) from ⟨by omega, by decide⟩,
      show (n : Int) * 8 / 8 = n by omega]; rfl
  unfold Logical_Mem_Read
  simp only [run_bind]
  refine (ok_assert σ _ _).not_all_bind fun r hr => ?_
  rw [hr]
  refine (ok_assert σ _ _).not_all_bind fun r hr => ?_
  rw [hr, Check_Read_Permission_run σ h, Outcome.bind_ok]
  split
  all_goals
    try simp only [run_bind, Check_Write_Permission_run σ h, Outcome.bind_ok]
    refine hlin _ fun q hq hla hnb => ?_
    rw [hq, hdiv, Outcome.bind_ok, breakpoint_read_run σ h, Outcome.bind_ok,
      Translate_Linear_To_Physical_fault σ q.1 acc a n hla hnb hload]
    exact id


/-- A spec write of `n` bytes to a `NullData` segment where Kraken's load of `n` bytes succeeds
stores `wbytes`, whatever the `UNSPECIFIED` fields are. -/
theorem Logical_Mem_Write_det_zero (σ : St) (h : Inv σ) (seg : Segment) (hseg : ZeroData seg) (a : BitVec 64) (n : Nat)
    (hn : 0 < n) (i : Int) (hload : Mem.loadInt σ.mem a n = some i) (hl : Low a)
    (hl' : Low (a + BitVec.ofNat 64 (n - 1))) (v : BitVec (8 * n)) :
    ((Logical_Mem_Write seg ⟨64, a⟩ ⟨8 * n, v⟩).run σ).Det ((), { σ with mem := σ.mem.storeBytes a (wbytes n v) }) := by
  have hdiv : ∀ τ : St, ((liftM (Isa.div ((n : Int) * 8) 8) : M Int).run τ) = .ok ((n : Int), τ) := by
    intro τ
    simp only [Isa.div, show (0 ≤ (n : Int) * 8 ∧ (0 : Int) < 8) from ⟨by omega, by decide⟩,
      show (n : Int) * 8 / 8 = n by omega]; rfl
  have tail : ((Create_Logical_Address seg ⟨64, a⟩ ((n : Int) * 8)).run σ).All fun p =>
      ((Translate_Logical_To_Linear p.1 .Normal_Alignment).run p.2).All fun q =>
        q.2 = σ ∧ q.1.linear_address = ⟨64, a⟩ ∧ q.1.num_bytes = (n : Int) :=
    (Create_Logical_Address_all σ seg ⟨64, a⟩ n hn).imp fun p ⟨hp, hs, ho, hnb, hcpl⟩ => by
      rw [hp]; exact Translate_Logical_To_Linear_low_zero σ h p.1 seg hseg a n hn ⟨hs, ho, hnb, hcpl⟩ hl hl'
  unfold Logical_Mem_Write
  simp only [run_bind, Check_Write_Permission_run σ h, Outcome.bind_ok]
  rw [show ((8 * n : Nat) : Int) = (n : Int) * 8 by omega]
  refine tail.bind_of fun p hp => (Outcome.All_bind _ _ _).mpr (hp.imp fun q ⟨hq, hla, hnb⟩ => ?_)
  rw [hq] at *
  simp only [hdiv, Outcome.bind_ok, breakpoint_write_run σ h, Translate_Linear_To_Physical_run σ q.1 _ a n hla hnb i hload,
    Bool.false_eq_true, ite_false]
  rw [Physical_Mem_Write_run σ _ a n rfl v]
  rfl


theorem Logical_Mem_Write_det (σ : St) (h : Inv σ) (seg : Segment) (hseg : NullData seg) (a : BitVec 64) (n : Nat)
    (hn : 0 < n) (i : Int) (hload : Mem.loadInt σ.mem a n = some i) (hl : Low a)
    (hl' : Low (a + BitVec.ofNat 64 (n - 1))) (v : BitVec (8 * n)) :
    ((Logical_Mem_Write seg ⟨64, a⟩ ⟨8 * n, v⟩).run σ).Det ((), { σ with mem := σ.mem.storeBytes a (wbytes n v) }) :=
  Logical_Mem_Write_det_zero σ h seg hseg.zero a n hn i hload hl hl' v

/-- Where Kraken's load of `n` bytes fails, a spec write of `n` bytes to a `NullData` segment
faults, at any address. -/
theorem Logical_Mem_Write_fault_zero (σ : St) (h : Inv σ) (seg : Segment) (hseg : ZeroData seg) (a : BitVec 64) (n : Nat)
    (hn : 0 < n) (hload : Mem.loadInt σ.mem a n = none) (v : BitVec (8 * n)) (P : Unit × St → Prop) :
    ¬ ((Logical_Mem_Write seg ⟨64, a⟩ ⟨8 * n, v⟩).run σ).All P := by
  have hdiv : ∀ τ : St, ((liftM (Isa.div ((n : Int) * 8) 8) : M Int).run τ) = .ok ((n : Int), τ) := by
    intro τ
    simp only [Isa.div, show (0 ≤ (n : Int) * 8 ∧ (0 : Int) < 8) from ⟨by omega, by decide⟩,
      show (n : Int) * 8 / 8 = n by omega]; rfl
  unfold Logical_Mem_Write
  simp only [run_bind, Check_Write_Permission_run σ h, Outcome.bind_ok]
  rw [show ((8 * n : Nat) : Int) = (n : Int) * 8 by omega]
  refine (Outcome.All.ok (Create_Logical_Address_all σ seg ⟨64, a⟩ n hn)).not_all_bind fun p ⟨hp, hs, ho, hnb, _⟩ => ?_
  rw [hp]
  refine (Translate_Logical_To_Linear_ok_zero σ h p.1 seg hseg a n ⟨hs, ho, hnb⟩).not_all_bind fun q ⟨hq, hla, hnb'⟩ => ?_
  rw [hq, hdiv, Outcome.bind_ok, breakpoint_write_run σ h, Outcome.bind_ok,
    Translate_Linear_To_Physical_fault σ q.1 _ a n hla hnb' hload]
  exact id


theorem Logical_Mem_Write_fault (σ : St) (h : Inv σ) (seg : Segment) (hseg : NullData seg) (a : BitVec 64) (n : Nat)
    (hn : 0 < n) (hload : Mem.loadInt σ.mem a n = none) (v : BitVec (8 * n)) (P : Unit × St → Prop) :
    ¬ ((Logical_Mem_Write seg ⟨64, a⟩ ⟨8 * n, v⟩).run σ).All P :=
  Logical_Mem_Write_fault_zero σ h seg hseg.zero a n hn hload v P

/-- The first and last bytes of an access where Kraken's load succeeds are low. -/
theorem low_of_load (dmem : Mem 64) (hlow : ∀ a, a ∈ dmem → Low a) (a : BitVec 64) (n : Nat) (hn : 0 < n)
    (i : Int) (hload : Mem.loadInt dmem a n = some i) : Low a ∧ Low (a + BitVec.ofNat 64 (n - 1)) := by
  obtain ⟨bs, hbs, -⟩ : ∃ bs, dmem.loadBytes a n = some bs ∧ Int.ofBytes bs = i := by
    simp only [Mem.loadInt, Option.map_eq_some_iff] at hload; exact hload
  have hin := mem_of_loadBytes _ _ _ _ hbs
  exact ⟨by simpa using hlow _ (hin 0 hn), hlow _ (hin (n - 1) (by omega))⟩

/-- `Logical_Mem_Read_det` at the size of a Kraken width, where Kraken's load succeeds. -/
theorem Logical_Mem_Read_det_w (w : Width) (st : MachineState) (σ : St) (h : Inv σ) (hr : Rel st σ)
    (seg : Segment) (hseg : NullData seg) (a : BitVec 64)
    (acc : Memory_Access_Type) (hacc : (acc == .Memory_Read || acc == .Memory_Read_Modify_Write) = true) (i : Int)
    (hload : Mem.loadInt st.data.dmem a w.bytes = some i) :
    ((Logical_Mem_Read seg ⟨64, a⟩ (w.bits : Int) acc).run σ).Det (⟨w.bits, BitVec.ofInt w.bits i⟩, σ) := by
  have hpos : 0 < w.bytes := by cases w <;> decide
  obtain ⟨hl0, hln⟩ := low_of_load _ hr.memLow a _ hpos i hload
  rw [← hr.mem] at hload
  cases w
  · exact Logical_Mem_Read_det σ h seg hseg a 1 (by decide) acc hacc i hload hl0 hln
  · exact Logical_Mem_Read_det σ h seg hseg a 2 (by decide) acc hacc i hload hl0 hln
  · exact Logical_Mem_Read_det σ h seg hseg a 4 (by decide) acc hacc i hload hl0 hln
  · exact Logical_Mem_Read_det σ h seg hseg a 8 (by decide) acc hacc i hload hl0 hln

/-- Where Kraken's load at a width fails, the spec's read of that size faults. -/
theorem Logical_Mem_Read_fault_w (w : Width) (st : MachineState) (σ : St) (h : Inv σ) (hr : Rel st σ)
    (seg : Segment) (hseg : NullData seg) (a : BitVec 64) (acc : Memory_Access_Type)
    (hload : Mem.loadInt st.data.dmem a w.bytes = none) (P : Bits × St → Prop) :
    ¬ ((Logical_Mem_Read seg ⟨64, a⟩ (w.bits : Int) acc).run σ).All P := by
  rw [← hr.mem] at hload
  cases w
  · exact Logical_Mem_Read_fault σ h seg hseg a 1 (by decide) acc hload P
  · exact Logical_Mem_Read_fault σ h seg hseg a 2 (by decide) acc hload P
  · exact Logical_Mem_Read_fault σ h seg hseg a 4 (by decide) acc hload P
  · exact Logical_Mem_Read_fault σ h seg hseg a 8 (by decide) acc hload P

/-- `Logical_Mem_Write_det` at the size of a Kraken width, into memory Kraken can load from. -/
theorem Logical_Mem_Write_det_w_zero (w : Width) (σ : St) (h : Inv σ) (dmem : Mem 64) (hm : σ.mem = dmem)
    (hlow : ∀ a, a ∈ dmem → Low a) (seg : Segment) (hseg : ZeroData seg)
    (a : BitVec 64) (i : Int) (hload : Mem.loadInt dmem a w.bytes = some i) (v : BitVec w.bits) :
    ((Logical_Mem_Write seg ⟨64, a⟩ ⟨w.bits, v⟩).run σ).Det
      ((), { σ with mem := σ.mem.storeBytes a (wbytes w.bytes v) }) := by
  have hpos : 0 < w.bytes := by cases w <;> decide
  obtain ⟨hl0, hln⟩ := low_of_load _ hlow a _ hpos i hload
  rw [← hm] at hload
  cases w
  · exact Logical_Mem_Write_det_zero σ h seg hseg a 1 (by decide) i hload hl0 hln v
  · exact Logical_Mem_Write_det_zero σ h seg hseg a 2 (by decide) i hload hl0 hln v
  · exact Logical_Mem_Write_det_zero σ h seg hseg a 4 (by decide) i hload hl0 hln v
  · exact Logical_Mem_Write_det_zero σ h seg hseg a 8 (by decide) i hload hl0 hln v

theorem Logical_Mem_Write_det_w (w : Width) (σ : St) (h : Inv σ) (dmem : Mem 64) (hm : σ.mem = dmem)
    (hlow : ∀ a, a ∈ dmem → Low a) (seg : Segment) (hseg : NullData seg)
    (a : BitVec 64) (i : Int) (hload : Mem.loadInt dmem a w.bytes = some i) (v : BitVec w.bits) :
    ((Logical_Mem_Write seg ⟨64, a⟩ ⟨w.bits, v⟩).run σ).Det
      ((), { σ with mem := σ.mem.storeBytes a (wbytes w.bytes v) }) :=
  Logical_Mem_Write_det_w_zero w σ h dmem hm hlow seg hseg.zero a i hload v

/-- Where Kraken's load at a width fails, the spec's write of that size faults. -/
theorem Logical_Mem_Write_fault_w_zero (w : Width) (σ : St) (h : Inv σ) (dmem : Mem 64) (hm : σ.mem = dmem)
    (seg : Segment) (hseg : ZeroData seg) (a : BitVec 64) (hload : Mem.loadInt dmem a w.bytes = none)
    (v : BitVec w.bits) (P : Unit × St → Prop) : ¬ ((Logical_Mem_Write seg ⟨64, a⟩ ⟨w.bits, v⟩).run σ).All P := by
  rw [← hm] at hload
  cases w
  · exact Logical_Mem_Write_fault_zero σ h seg hseg a 1 (by decide) hload v P
  · exact Logical_Mem_Write_fault_zero σ h seg hseg a 2 (by decide) hload v P
  · exact Logical_Mem_Write_fault_zero σ h seg hseg a 4 (by decide) hload v P
  · exact Logical_Mem_Write_fault_zero σ h seg hseg a 8 (by decide) hload v P

theorem Logical_Mem_Write_fault_w (w : Width) (σ : St) (h : Inv σ) (dmem : Mem 64) (hm : σ.mem = dmem)
    (seg : Segment) (hseg : NullData seg) (a : BitVec 64) (hload : Mem.loadInt dmem a w.bytes = none)
    (v : BitVec w.bits) (P : Unit × St → Prop) : ¬ ((Logical_Mem_Write seg ⟨64, a⟩ ⟨w.bits, v⟩).run σ).All P :=
  Logical_Mem_Write_fault_w_zero w σ h dmem hm seg hseg.zero a hload v P

theorem wbytes_eq_w (w : Width) (v : BitVec w.bits) : wbytes w.bytes v = Int.toBytes w.bytes v.toInt := by
  cases w
  · exact wbytes_eq 1 v
  · exact wbytes_eq 2 v
  · exact wbytes_eq 4 v
  · exact wbytes_eq 8 v

/-- Where Kraken's load of `n` bytes fails, a spec read of `n` bytes from a `NullData` segment
never returns normally. -/
theorem Logical_Mem_Read_noret (σ : St) (h : Inv σ) (seg : Segment) (hseg : NullData seg) (a : BitVec 64) (n : Nat)
    (hn : 0 < n) (acc : Memory_Access_Type) (hload : Mem.loadInt σ.mem a n = none) :
    ((Logical_Mem_Read seg ⟨64, a⟩ ((n : Int) * 8) acc).run σ).Ok (fun _ => False) := by
  have hlin : ∀ (f : Address_Translation × St → Outcome (Bits × St)),
      (∀ q : Address_Translation × St, q.2 = σ → q.1.linear_address = ⟨64, a⟩ → q.1.num_bytes = (n : Int) →
        (f q).Ok (fun _ => False)) →
      (((Create_Logical_Address seg ⟨64, a⟩ ((n : Int) * 8)).run σ).bind fun p =>
          (StateT.run (Translate_Logical_To_Linear p.1 .Normal_Alignment) p.2).bind f).Ok (fun _ => False) := by
    intro f hf
    refine (Outcome.All.ok (Create_Logical_Address_all σ seg ⟨64, a⟩ n hn)).bind fun p ⟨hp, hs, ho, hnb, _⟩ => ?_
    rw [hp]
    exact (Translate_Logical_To_Linear_ok σ h p.1 seg hseg a n ⟨hs, ho, hnb⟩).bind
      fun q ⟨hq, hla, hnb'⟩ => hf q hq hla hnb'
  have hdiv : ∀ τ : St, ((liftM (Isa.div ((n : Int) * 8) 8) : M Int).run τ) = .ok ((n : Int), τ) := by
    intro τ
    simp only [Isa.div, show (0 ≤ (n : Int) * 8 ∧ (0 : Int) < 8) from ⟨by omega, by decide⟩,
      show (n : Int) * 8 / 8 = n by omega]; rfl
  unfold Logical_Mem_Read
  simp only [run_bind]
  refine (ok_assert σ _ _).bind fun r hr => ?_
  rw [hr]
  refine (ok_assert σ _ _).bind fun r hr => ?_
  rw [hr, Check_Read_Permission_run σ h, Outcome.bind_ok]
  split
  all_goals
    try simp only [run_bind, Check_Write_Permission_run σ h, Outcome.bind_ok]
    refine hlin _ fun q hq hla hnb => ?_
    rw [hq, hdiv, Outcome.bind_ok, breakpoint_read_run σ h, Outcome.bind_ok,
      Translate_Linear_To_Physical_fault σ q.1 acc a n hla hnb hload]
    trivial

/-- Where Kraken's load of `n` bytes fails, a spec write of `n` bytes to a `ZeroData` segment never
returns normally. -/
theorem Logical_Mem_Write_noret (σ : St) (h : Inv σ) (seg : Segment) (hseg : ZeroData seg) (a : BitVec 64) (n : Nat)
    (hn : 0 < n) (hload : Mem.loadInt σ.mem a n = none) (v : BitVec (8 * n)) :
    ((Logical_Mem_Write seg ⟨64, a⟩ ⟨8 * n, v⟩).run σ).Ok (fun _ => False) := by
  have hdiv : ∀ τ : St, ((liftM (Isa.div ((n : Int) * 8) 8) : M Int).run τ) = .ok ((n : Int), τ) := by
    intro τ
    simp only [Isa.div, show (0 ≤ (n : Int) * 8 ∧ (0 : Int) < 8) from ⟨by omega, by decide⟩,
      show (n : Int) * 8 / 8 = n by omega]; rfl
  unfold Logical_Mem_Write
  simp only [run_bind, Check_Write_Permission_run σ h, Outcome.bind_ok]
  rw [show ((8 * n : Nat) : Int) = (n : Int) * 8 by omega]
  refine (Outcome.All.ok (Create_Logical_Address_all σ seg ⟨64, a⟩ n hn)).bind fun p ⟨hp, hs, ho, hnb, _⟩ => ?_
  rw [hp]
  refine (Translate_Logical_To_Linear_ok_zero σ h p.1 seg hseg a n ⟨hs, ho, hnb⟩).bind fun q ⟨hq, hla, hnb'⟩ => ?_
  rw [hq, hdiv, Outcome.bind_ok, breakpoint_write_run σ h, Outcome.bind_ok,
    Translate_Linear_To_Physical_fault σ q.1 _ a n hla hnb' hload]
  trivial

theorem Logical_Mem_Read_noret_w (w : Width) (st : MachineState) (σ : St) (h : Inv σ) (hr : Rel st σ)
    (seg : Segment) (hseg : NullData seg) (a : BitVec 64) (acc : Memory_Access_Type)
    (hload : Mem.loadInt st.data.dmem a w.bytes = none) :
    ((Logical_Mem_Read seg ⟨64, a⟩ (w.bits : Int) acc).run σ).Ok (fun _ => False) := by
  rw [← hr.mem] at hload
  cases w
  · exact Logical_Mem_Read_noret σ h seg hseg a 1 (by decide) acc hload
  · exact Logical_Mem_Read_noret σ h seg hseg a 2 (by decide) acc hload
  · exact Logical_Mem_Read_noret σ h seg hseg a 4 (by decide) acc hload
  · exact Logical_Mem_Read_noret σ h seg hseg a 8 (by decide) acc hload

theorem Logical_Mem_Write_noret_w (w : Width) (σ : St) (h : Inv σ) (dmem : Mem 64) (hm : σ.mem = dmem)
    (seg : Segment) (hseg : ZeroData seg) (a : BitVec 64) (hload : Mem.loadInt dmem a w.bytes = none)
    (v : BitVec w.bits) : ((Logical_Mem_Write seg ⟨64, a⟩ ⟨w.bits, v⟩).run σ).Ok (fun _ => False) := by
  rw [← hm] at hload
  cases w
  · exact Logical_Mem_Write_noret σ h seg hseg a 1 (by decide) hload v
  · exact Logical_Mem_Write_noret σ h seg hseg a 2 (by decide) hload v
  · exact Logical_Mem_Write_noret σ h seg hseg a 4 (by decide) hload v
  · exact Logical_Mem_Write_noret σ h seg hseg a 8 (by decide) hload v

end KrakenSDM.Spec
