import Kraken.X64.Sail.Run

/-!
# The Sail model's memory accesses

The model's `read_memory` and `write_memory` agree with Kraken's `Mem.loadInt` and `Mem.storeInt`
on related states, for accesses that do not wrap around the address space.
-/

open Sail.ArchSem (FreeM InstructionEffect interpretInstructionEffect interpretSailEffects readByte
  readBytes writeBytes)
open SailX86.Functions (read_memory write_memory from_bytes_le to_bytes_le)

namespace Kraken.X64.Sail

private theorem run_impure {α : Type} (eff : InstructionEffect) (k) (σ : State) :
    run (α := α) (FreeM.impure (.inl (.ok eff)) k) σ =
      match interpretInstructionEffect (ue := SailX86.exception) eff σ with
      | .ok r σ' => run (k r) σ'
      | .error e σ' => .error e σ' := by
  simp only [run, interpretSailEffects, FreeM.liftM, EStateM.run, bind, EStateM.bind]
  cases interpretInstructionEffect (ue := SailX86.exception) eff σ <;> rfl

/-- The model's `read_memory` reads bytes from its memory and reassembles them. -/
theorem run_read_memory (n : Nat) (a : BitVec 64) (acc : SailX86.AccessDescriptor) (σ : State) :
    run (read_memory n a acc) σ = match readBytes (ue := SailX86.exception) n a.toNat σ with
      | .ok v σ' => .ok (from_bytes_le (n := n) (_root_.Sail.bitvec_to_vecbytes v)) σ'
      | .error e σ' => .error e σ' := by
  simp only [read_memory, SailX86.ArchSem.sail_mem_read, Sail.ArchSem.PreSail.sail_mem_read, bind,
    FreeM.bind, run_impure, interpretInstructionEffect, Sail.ArchSem.Mem_request.toArchSem]
  simp only [Pure.pure, _root_.Sail.BitVec.truncate, BitVec.truncate_eq_setWidth,
    BitVec.setWidth_eq]
  cases h : readBytes (ue := SailX86.exception) n a.toNat σ <;> simp [h, EStateM.bind, run]
  rfl

/-- The model's `write_memory` splits a value into bytes and writes them to its memory. -/
theorem run_write_memory (n : Nat) (a : BitVec 64) (v : BitVec (8 * n))
    (acc : SailX86.AccessDescriptor) (σ : State) :
    run (write_memory n a v acc) σ =
      match writeBytes (ue := SailX86.exception) a.toNat
        (_root_.Sail.vecbytes_to_bitvec (to_bytes_le v)) σ with
      | .ok _ σ' => .ok () σ'
      | .error e σ' => .error e σ' := by
  simp only [write_memory, SailX86.ArchSem.sail_mem_write, Sail.ArchSem.PreSail.sail_mem_write,
    bind, FreeM.bind, run_impure, interpretInstructionEffect, Sail.ArchSem.Mem_request.toArchSem]
  simp only [Pure.pure, _root_.Sail.BitVec.truncate, BitVec.truncate_eq_setWidth,
    BitVec.setWidth_eq]
  cases h : writeBytes (ue := SailX86.exception) a.toNat
    (_root_.Sail.vecbytes_to_bitvec (to_bytes_le v)) σ <;> simp [h, EStateM.bind, run]
  rfl

private theorem loadBytes_succ (m : Mem 64) (a : BitVec 64) (n : Nat) :
    Mem.loadBytes m a (n + 1) =
      m[a]?.bind fun b => (Mem.loadBytes m (a + 1#64) n).map (b :: ·) := by
  simp [Mem.loadBytes, List.range_succ_eq_map, Function.comp_def, BitVec.add_assoc,
    BitVec.ofNat_add, BitVec.add_comm 1#64, Option.map_eq_bind]

private theorem ofInt_ofBytes_cons (n : Nat) (b : UInt8) (bs : List UInt8) :
    BitVec.ofInt (8 * (n + 1)) (Int.ofBytes (b :: bs)) =
      BitVec.ofInt (8 * n) (Int.ofBytes bs) ++ b.toBitVec := by
  apply BitVec.eq_of_toNat_eq
  rw [Int.ofBytes_cons, BitVec.toNat_append, BitVec.toNat_ofInt, BitVec.toNat_ofInt,
    ← Nat.shiftLeft_add_eq_or_of_lt b.toBitVec.isLt, Nat.shiftLeft_eq, Nat.mul_succ, Nat.pow_add]
  generalize Int.ofBytes bs = x
  have hM : (0 : Int) < 2 ^ (8 * n) := Int.pow_pos (by decide)
  have hx := Int.emod_nonneg x (Int.ne_of_gt hM)
  have hx' := Int.emod_lt_of_pos x hM
  have hb := b.toNat_lt
  simp only [Int.natCast_mul, Int.natCast_pow]
  generalize ((2 : Nat) : Int) ^ (8 * n) = M at *
  rw [show x * 256 + (b.toNat : Int) = x % M * 256 + b.toNat + M * ((2 : Nat) : Int) ^ 8 * (x / M)
    by grind [Int.mul_ediv_add_emod x M], Int.add_mul_emod_self_left,
    Int.emod_eq_of_lt (by omega) (by omega), UInt8.toNat_toBitVec]
  omega

private theorem readBytes_succ (n addr : Nat) (σ : State) :
    readBytes (ue := SailX86.exception) (n + 1) addr σ =
      match σ.mem[addr]? with
      | none => .error (.OutOfMemoryRange addr) σ
      | some b =>
        match readBytes (ue := SailX86.exception) n (addr + 1) σ with
        | .ok v σ' => .ok (v ++ b) σ'
        | .error e σ' => .error e σ' := by
  rcases n with _ | n <;> rcases hb : σ.mem[addr]? with _ | b <;>
    simp [readBytes, readByte, bind, EStateM.bind, get, getThe, MonadStateOf.get, EStateM.get,
      Pure.pure, EStateM.pure, throw, throwThe, MonadExceptOf.throw, EStateM.throw, hb]
  · exact BitVec.eq_of_toNat_eq (by simp [BitVec.toNat_append, BitVec.toNat_of_zero_length])
  · cases readBytes (ue := SailX86.exception) (n + 1) (addr + 1) σ <;> rfl

private theorem readBytes_rel {c : Bool} {m : MachineState} {σ : State} (h : Rel c m σ)
    (n addr : Nat) (hwrap : addr + n ≤ 2 ^ 64) :
    match Mem.loadBytes m.data.dmem (BitVec.ofNat 64 addr) n with
    | some bs => readBytes (ue := SailX86.exception) n addr σ =
        .ok (BitVec.ofInt (8 * n) (Int.ofBytes bs)) σ
    | none => ∃ e, readBytes (ue := SailX86.exception) n addr σ = .error e σ := by
  induction n generalizing addr with
  | zero => rfl
  | succ n ih =>
    have hm := h.mem (BitVec.ofNat 64 addr)
    have ih := ih (addr + 1) (by omega)
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Std.ExtHashMap.get?_eq_getElem?,
      Std.ExtHashMap.get?_eq_getElem?] at hm
    rw [loadBytes_succ, readBytes_succ, hm, ← BitVec.ofNat_add]
    rcases m.data.dmem[BitVec.ofNat 64 addr]? with _ | b
    · exact ⟨_, rfl⟩
    · split at ih
      · next hl => simp [hl, ih, ofInt_ofBytes_cons]
      · next hl =>
        obtain ⟨e, he⟩ := ih
        simp [hl, he]

private theorem from_bytes_le_bitvec_to_vecbytes (w : Width) (x : BitVec (8 * w.bytes)) :
    from_bytes_le (_root_.Sail.bitvec_to_vecbytes x) = x := by
  have key {n} (v : Vector (BitVec 8) n) (i : Int) (h : i.toNat < n) : v[i]'h = v[i.toNat]'h := rfl
  cases w <;> simp only [Width.bytes, Nat.reduceMul] at x <;>
    simp [from_bytes_le, _root_.Sail.bitvec_to_vecbytes, forIn, forIn', IntRange.forIn',
      IntRange.forIn'.loop, Membership.mem, key, _root_.Sail.BitVec.updateSubrange,
      _root_.Sail.BitVec.updateSubrange', _root_.Sail.BitVec.slice] <;>
    bv_decide

private theorem vecbytes_to_bitvec_to_bytes_le (w : Width) (x : BitVec (8 * w.bytes)) :
    _root_.Sail.vecbytes_to_bitvec (to_bytes_le x) = x := by
  cases w <;> simp only [Width.bytes, Nat.reduceMul] at x <;>
    simp [to_bytes_le, _root_.Sail.vecbytes_to_bitvec, forIn, forIn', IntRange.forIn',
      IntRange.forIn'.loop, Membership.mem, _root_.Sail.BitVec.extractLsb,
      _root_.Sail.vectorUpdate, _root_.Sail.vectorInit, Vector.foldl, Vector.set!,
      Vector.replicate, Array.replicate, List.replicate, Array.setIfInBounds] <;>
    bv_decide

private theorem writeBytes_eq {n : Nat} (addr : Nat) (v : BitVec (8 * n)) (σ : State) :
    writeBytes (ue := SailX86.exception) addr v σ =
      .ok ⟨⟩ { σ with
        mem := σ.mem.insertMany
          (List.ofFn fun (i : Fin n) => (addr + i.val, v.extractLsb' (8 * i.val) 8)) } := by
  simp only [writeBytes]
  generalize List.ofFn _ = l
  induction l generalizing σ with
  | nil => rfl
  | cons p l ih => exact (ih _).trans (by rw [Std.ExtHashMap.insertMany_cons])

private theorem toBytes_toInt (w : Width) (v : BitVec (8 * w.bytes)) :
    Int.toBytes w.bytes v.toInt =
      List.ofFn fun i : Fin w.bytes => ⟨v.extractLsb' (8 * i.val) 8⟩ := by
  have key : BitVec.ofInt (8 * w.bytes)
      (Int.ofBytes (List.ofFn fun i : Fin w.bytes => ⟨v.extractLsb' (8 * i.val) 8⟩)) = v := by
    cases w <;> simp only [Width.bytes, Nat.reduceMul] at v <;>
      simp only [Width.bytes, Nat.reduceMul, List.ofFn_succ, List.ofFn_zero, Int.ofBytes,
        List.foldr, BitVec.ofInt_add, BitVec.ofInt_mul, BitVec.ofInt_natCast, UInt8.toNat,
        BitVec.ofNat_toNat] <;>
      simp <;> bv_decide
  conv => lhs; rw [← key, BitVec.toInt_ofInt, Nat.pow_mul]
  exact Int.toBytes_bmod_ofBytes _ _ List.length_ofFn

/-- Where Kraken loads a value, the model reads the same value. -/
theorem run_read_memory_some {c : Bool} {m : MachineState} {σ : State} (h : Rel c m σ)
    (w : Width) (a : BitVec 64) (acc : SailX86.AccessDescriptor)
    (hwrap : a.toNat + w.bytes ≤ 2 ^ 64) {i : Int}
    (hi : Mem.loadInt m.data.dmem a w.bytes = some i) :
    run (read_memory w.bytes a acc) σ = .ok (BitVec.ofInt (8 * w.bytes) i) σ := by
  obtain ⟨bs, hbs, rfl⟩ := Option.map_eq_some_iff.mp hi
  have hr := readBytes_rel h w.bytes a.toNat hwrap
  rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, hbs] at hr
  simp only [run_read_memory, hr, from_bytes_le_bitvec_to_vecbytes]

/-- Where Kraken has no memory to load from, the model's read fails. -/
theorem run_read_memory_none {c : Bool} {m : MachineState} {σ : State} (h : Rel c m σ)
    (w : Width) (a : BitVec 64) (acc : SailX86.AccessDescriptor)
    (hwrap : a.toNat + w.bytes ≤ 2 ^ 64) (hi : Mem.loadInt m.data.dmem a w.bytes = none) :
    ∃ e, run (read_memory w.bytes a acc) σ = .error e σ := by
  have hr := readBytes_rel h w.bytes a.toNat hwrap
  rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, Option.map_eq_none_iff.mp hi] at hr
  obtain ⟨e, he⟩ := hr
  exact ⟨e, by rw [run_read_memory, he]⟩

/-- The model's write succeeds, and stores what Kraken's `Mem.storeInt` stores. -/
theorem run_write_memory_rel {c : Bool} {m : MachineState} {σ : State} (h : Rel c m σ)
    (w : Width) (a : BitVec 64) (v : BitVec (8 * w.bytes)) (acc : SailX86.AccessDescriptor)
    (hwrap : a.toNat + w.bytes ≤ 2 ^ 64) :
    ∃ σ', run (write_memory w.bytes a v acc) σ = .ok () σ' ∧
      Rel c ⟨{ m.data with dmem := Mem.storeInt m.data.dmem a w.bytes v.toInt }, m.pc⟩ σ' := by
  rw [run_write_memory, vecbytes_to_bitvec_to_bytes_le, writeBytes_eq]
  refine ⟨_, rfl, h.regs, h.flags, fun k => ?_, h.rip⟩
  simp only [Mem.storeInt, Mem.storeBytes, toBytes_toInt, Std.ExtHashMap.get?_eq_getElem?,
    Std.ExtHashMap.union_eq, Std.ExtHashMap.getElem?_union]
  rw [get?_At _ _ _ (by rw [List.length_ofFn]; omega), List.getElem?_ofFn]
  have hsub := BitVec.toNat_sub k a
  by_cases hk : (k - a).toNat < w.bytes <;>
    simp only [hk, ↓reduceDIte, Option.some_or, Option.none_or, Option.map_some]
  · exact Std.ExtHashMap.getElem?_insertMany_list_of_mem (k := a.toNat + (k - a).toNat)
      (beq_iff_eq.mpr (by omega)) (by simp [-Width.bytes, List.pairwise_iff_getElem]; omega)
      (List.mem_ofFn.mpr ⟨⟨_, hk⟩, rfl⟩)
  · refine (Std.ExtHashMap.getElem?_insertMany_list_of_contains_eq_false ?_).trans (h.mem k)
    simp [-Width.bytes]
    omega

end Kraken.X64.Sail
