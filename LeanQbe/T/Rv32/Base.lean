module

public import LeanQbe.T.Flat
public import LeanQbe.T.WP
public import LeanQbe.T.Rv32.Wp
public import Kraken.RISCV.Regs
public import Kraken.RISCV.Sep
public import Kraken.RISCV.Stack
public import Kraken.RISCV.RVABI
import LeanQbe.T.OpsLemmas
import LeanQbe.T.Logic.MemLemmas

/-!
# RV32IM Backend Foundation (`LeanQbe.T.Rv32.Base`)

Provides the core relational memory model, canonical 32-bit value representation,
supported type/opcode whitelists, ILP32 ABI definitions, and separation-logic stack
slot array (`SlotMem`) for the LeanQBE RV32IM backend.

* `MemEmb m32 m64`: relational embedding of 32-bit physical data memory into the
  64-bit address space of `LeanQbe.T.WP` (`m64` is `none` outside `[0, 2^32)`).
* `Rv32ValHolds`: canonical zero-extended representation of `.bool`, `i8`, `i16`,
  exact `i32`, and pointer-only `i64` (`v = reg.zeroExtend 64`).
* `rv32LegalTy` / `rv32SupportedOp`: explicit kernel-reducible whitelists.
* `SlotMem` & `frameBytes`: 16-byte aligned stack frames with 4-byte 32-bit slots.
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Rv32

open Kraken.RISCV
open Kraken.RISCV.Stack
open Std
open Std.ExtHashMap

/-! ## 1. Internal `List.mapM` & `BitVec` Helpers -/

private theorem mapM_id_eq_some_iff {α : Type} :
    ∀ {xs : List (Option α)} {ys : List α},
      xs.mapM id = some ys ↔
      ∃ hlen : ys.length = xs.length,
        ∀ i (hi : i < xs.length), xs[i] = some (ys[i]'(hlen ▸ hi))
  | [], [] => by simp
  | [], _ :: _ => by simp
  | none :: _, _ => by
    simp only [List.mapM_cons, id_eq, bind, Option.bind_none, reduceCtorEq, false_iff]
    rintro ⟨_, hget⟩
    have h0 := hget 0 (Nat.zero_lt_succ _)
    simp at h0
  | some x :: xs, ys => by
    simp only [List.mapM_cons, id_eq, pure, bind, Option.bind_some]
    cases hrest : xs.mapM id with
    | none =>
      simp only [Option.bind_none, reduceCtorEq, false_iff]
      rintro ⟨hlen, hget⟩
      have hsub : xs.mapM id = some ys.tail := by
        apply (@mapM_id_eq_some_iff α xs ys.tail).mpr
        refine ⟨by cases ys with | nil => simp at hlen | cons _ _ => simpa using hlen, ?_⟩
        intro i hi
        have h1 := hget (i + 1) (Nat.succ_lt_succ hi)
        cases ys with
        | nil => simp at hlen
        | cons y ys' => simpa using h1
      rw [hrest] at hsub
      cases hsub
    | some ys' =>
      simp only [Option.bind_some, Option.some.injEq]
      constructor
      · rintro rfl
        have ⟨hlen', hget'⟩ := (@mapM_id_eq_some_iff α xs ys').mp hrest
        refine ⟨by simp [hlen'], ?_⟩
        intro i hi
        cases i with
        | zero => rfl
        | succ i => simpa using hget' i (Nat.lt_of_succ_lt_succ hi)
      · rintro ⟨hlen, hget⟩
        cases ys with
        | nil => simp at hlen
        | cons y yt =>
          have hy : x = y := by
            have h0 := hget 0 (Nat.zero_lt_succ _)
            simpa using h0
          have hsub : xs.mapM id = some yt := by
            apply (@mapM_id_eq_some_iff α xs yt).mpr
            refine ⟨by simpa using hlen, ?_⟩
            intro i hi
            simpa using hget (i + 1) (Nat.succ_lt_succ hi)
          rw [hrest] at hsub
          cases hsub
          cases hy
          rfl

theorem loadBytes_eq_some_iff {w : Nat} {m : Mem w} {a : BitVec w} {n : Nat} {bs : List UInt8} :
    m.loadBytes a n = some bs ↔
    ∃ hlen : bs.length = n,
      ∀ i (hi : i < n), m[a + BitVec.ofNat w i]? = some (bs[i]'(hlen ▸ hi)) := by
  rw [mem_loadBytes_def]
  rw [mapM_id_eq_some_iff]
  constructor
  · rintro ⟨hlen, hget⟩
    have hlen' : bs.length = n := by simpa using hlen
    refine ⟨hlen', fun i hi => ?_⟩
    have h := hget i (by simpa using hi)
    simpa [List.getElem_map, List.getElem_range, ExtHashMap.get?_eq_getElem?] using h
  · rintro ⟨hlen, hget⟩
    refine ⟨by simpa using hlen, fun i hi => ?_⟩
    have hi' : i < n := by simpa using hi
    simpa [List.getElem_map, List.getElem_range, ExtHashMap.get?_eq_getElem?] using hget i hi'

private theorem setWidth32_add_ofNat (a : BitVec 64) (i : Nat) :
    (a + BitVec.ofNat 64 i).setWidth 32 = a.setWidth 32 + BitVec.ofNat 32 i := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_setWidth, BitVec.toNat_add, BitVec.toNat_ofNat]
  have hdvd : 2 ^ 32 ∣ 2 ^ 64 := ⟨2 ^ 32, by decide⟩
  rw [Nat.mod_mod_of_dvd _ hdvd, Nat.add_mod, Nat.mod_mod_of_dvd i hdvd, ← Nat.add_mod]

private theorem add_ofNat64_toNat_of_lt {a : BitVec 64} {i : Nat}
    (h : a.toNat + i < 2 ^ 64) :
    (a + BitVec.ofNat 64 i).toNat = a.toNat + i := by
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
  have hi : i < 2 ^ 64 := by omega
  rw [Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt h]

/-! ## 2. Relational 32→64 Memory Embedding (`MemEmb`) -/

/-- Relational embedding of 32-bit RV32 data memory `m32` into the 64-bit address space
`m64` of `LeanQbe.T.WP`. Every address `≥ 2^32` is unmapped (`none`) in `m64`. -/
@[expose] def MemEmb (m32 : Mem 32) (m64 : Mem 64) : Prop :=
  ∀ a : BitVec 64, m64[a]? = if a.toNat < 2 ^ 32 then m32[a.setWidth 32]? else none

theorem memEmb_get?_lt {m32 : Mem 32} {m64 : Mem 64} (hemb : MemEmb m32 m64)
    {a : BitVec 64} (hlt : a.toNat < 2 ^ 32) :
    m64[a]? = m32[a.setWidth 32]? := by
  rw [hemb a, ite_eq_left_iff]
  exact fun h => absurd hlt h

private theorem memEmb_lt_of_get?_eq_some {m32 : Mem 32} {m64 : Mem 64} (hemb : MemEmb m32 m64)
    {a : BitVec 64} {b : UInt8} (h : m64[a]? = some b) :
    a.toNat < 2 ^ 32 ∧ m32[a.setWidth 32]? = some b := by
  rw [hemb a] at h
  by_cases hlt : a.toNat < 2 ^ 32
  · rw [ite_eq_left hlt] at h
    exact ⟨hlt, h⟩
  · rw [ite_eq_right hlt] at h
    cases h

theorem memEmb_loadBytes {m32 : Mem 32} {m64 : Mem 64} (hemb : MemEmb m32 m64)
    {a : BitVec 64} {n : Nat} (hbound : a.toNat + n ≤ 2 ^ 32) :
    m64.loadBytes a n = m32.loadBytes (a.setWidth 32) n := by
  rw [mem_loadBytes_def, mem_loadBytes_def]
  congr 1
  apply List.map_congr_left
  intro i hi
  rw [List.mem_range] at hi
  rw [ExtHashMap.get?_eq_getElem?, ExtHashMap.get?_eq_getElem?]
  have hlt64 : a.toNat + i < 2 ^ 64 := by omega
  have hlt32 : (a + BitVec.ofNat 64 i).toNat < 2 ^ 32 := by
    rw [add_ofNat64_toNat_of_lt hlt64]; omega
  rw [memEmb_get?_lt hemb hlt32, setWidth32_add_ofNat]

private theorem memEmb_loadInt {m32 : Mem 32} {m64 : Mem 64} (hemb : MemEmb m32 m64)
    {a : BitVec 64} {n : Nat} (hbound : a.toNat + n ≤ 2 ^ 32) :
    m64.loadInt a n = m32.loadInt (a.setWidth 32) n := by
  simp only [mem_loadInt_def, memEmb_loadBytes hemb hbound]

/-- A non-empty `loadBytes` succeeding in `m64` automatically implies `a.toNat + n ≤ 2^32`
and that the exact same bytes are present in `m32` at `a.setWidth 32`. -/
private theorem memEmb_bound_of_loadBytes {m32 : Mem 32} {m64 : Mem 64} (hemb : MemEmb m32 m64)
    {a : BitVec 64} {n : Nat} {bs : List UInt8}
    (hn : 0 < n) (hn32 : n ≤ 2 ^ 32)
    (hload : m64.loadBytes a n = some bs) :
    a.toNat + n ≤ 2 ^ 32 ∧ m32.loadBytes (a.setWidth 32) n = some bs := by
  obtain ⟨hlen, hget⟩ := loadBytes_eq_some_iff.mp hload
  have h0 : a.toNat < 2 ^ 32 := by
    have hg := hget 0 hn
    simp only [BitVec.add_zero] at hg
    exact (memEmb_lt_of_get?_eq_some hemb hg).1
  have hlast : a.toNat + (n - 1) < 2 ^ 32 := by
    have hg := hget (n - 1) (by omega)
    have hlt := (memEmb_lt_of_get?_eq_some hemb hg).1
    rw [add_ofNat64_toNat_of_lt (by omega)] at hlt
    exact hlt
  have hbound : a.toNat + n ≤ 2 ^ 32 := by omega
  exact ⟨hbound, (memEmb_loadBytes hemb hbound).symm.trans hload⟩

private theorem memEmb_bound_of_loadInt {m32 : Mem 32} {m64 : Mem 64} (hemb : MemEmb m32 m64)
    {a : BitVec 64} {n : Nat} {i : Int}
    (hn : 0 < n) (hn32 : n ≤ 2 ^ 32)
    (hload : m64.loadInt a n = some i) :
    a.toNat + n ≤ 2 ^ 32 ∧ m32.loadInt (a.setWidth 32) n = some i := by
  rw [mem_loadInt_def] at hload ⊢
  cases hlb : m64.loadBytes a n with
  | none => simp [hlb] at hload
  | some bs =>
    simp only [hlb, Option.map_some, Option.some.injEq] at hload
    have ⟨hbound, hm32⟩ := memEmb_bound_of_loadBytes hemb hn hn32 hlb
    exact ⟨hbound, by simp [hm32, hload]⟩

/-- Relation between the raw little-endian bytes loaded from memory and a decoded scalar value. -/
@[expose] def BytesDecodeVal : (t : Ty) → Val t → List UInt8 → Prop
  | .bool, b, bs => Int.ofBytes bs = b.toNat
  | .bits n, x, bs => BitVec.ofInt n (Int.ofBytes bs) = x
  | _, _, _ => False

/-- For any byte-addressed scalar type `t ∈ {.bool, .bits 8, .bits 16, .bits 32}`, a defined
`loadVal m64 t a = some v` under `MemEmb m32 m64` implies `a.toNat + t.bytes ≤ 2^32` and that
`m32.loadBytes (a.setWidth 32) t.bytes` returns bytes decoding to `v`. -/
theorem memEmb_loadVal_of_bits {m32 : Mem 32} {m64 : Mem 64} (hemb : MemEmb m32 m64)
    {t : Ty} (ht : t = .bool ∨ t = .bits 8 ∨ t = .bits 16 ∨ t = .bits 32)
    {a : BitVec 64} {v : Val t} (hload : loadVal m64 t a = some v) :
    a.toNat + t.bytes ≤ 2 ^ 32 ∧
    ∃ bs : List UInt8,
      m32.loadBytes (a.setWidth 32) t.bytes = some bs ∧
      bs.length = t.bytes ∧
      BytesDecodeVal t v bs := by
  have hpos : 0 < t.bytes := by rcases ht with rfl | rfl | rfl | rfl <;> decide
  have hle : t.bytes ≤ 2 ^ 32 := by rcases ht with rfl | rfl | rfl | rfl <;> decide
  rcases ht with rfl | rfl | rfl | rfl
  · unfold loadVal at hload
    cases hli : m64.loadInt a Ty.bool.bytes with
    | none => rw [hli] at hload; cases hload
    | some z =>
      rw [hli] at hload
      simp only [Option.bind_some] at hload
      obtain ⟨hbound, hm32_int⟩ := memEmb_bound_of_loadInt hemb hpos hle hli
      rw [mem_loadInt_def] at hm32_int
      cases hlb : m32.loadBytes (a.setWidth 32) Ty.bool.bytes with
      | none => rw [hlb] at hm32_int; cases hm32_int
      | some bs =>
        rw [hlb] at hm32_int
        simp only [Option.map_some, Option.some.injEq] at hm32_int
        have hlen := (loadBytes_eq_some_iff.mp hlb).1
        refine ⟨hbound, bs, rfl, hlen, ?_⟩
        dsimp only [BytesDecodeVal]
        cases hcond : (z == 0 || z == 1) with
        | false => rw [hcond] at hload; cases hload
        | true =>
          rw [hcond] at hload
          simp only [↓reduceIte, Option.some.injEq] at hload
          subst hload
          simp only [Bool.or_eq_true, beq_iff_eq] at hcond
          rcases hcond with rfl | rfl <;> simpa using hm32_int
  · unfold loadVal at hload
    cases hli : m64.loadInt a (Ty.bits 8).bytes with
    | none => rw [hli] at hload; cases hload
    | some z =>
      rw [hli] at hload
      simp only [Option.bind_some, ofBits, Option.some.injEq] at hload
      obtain ⟨hbound, hm32_int⟩ := memEmb_bound_of_loadInt hemb hpos hle hli
      rw [mem_loadInt_def] at hm32_int
      cases hlb : m32.loadBytes (a.setWidth 32) (Ty.bits 8).bytes with
      | none => rw [hlb] at hm32_int; cases hm32_int
      | some bs =>
        rw [hlb] at hm32_int
        simp only [Option.map_some, Option.some.injEq] at hm32_int
        exact ⟨hbound, bs, rfl, (loadBytes_eq_some_iff.mp hlb).1,
          by dsimp only [BytesDecodeVal]; rw [hm32_int, hload]⟩
  · unfold loadVal at hload
    cases hli : m64.loadInt a (Ty.bits 16).bytes with
    | none => rw [hli] at hload; cases hload
    | some z =>
      rw [hli] at hload
      simp only [Option.bind_some, ofBits, Option.some.injEq] at hload
      obtain ⟨hbound, hm32_int⟩ := memEmb_bound_of_loadInt hemb hpos hle hli
      rw [mem_loadInt_def] at hm32_int
      cases hlb : m32.loadBytes (a.setWidth 32) (Ty.bits 16).bytes with
      | none => rw [hlb] at hm32_int; cases hm32_int
      | some bs =>
        rw [hlb] at hm32_int
        simp only [Option.map_some, Option.some.injEq] at hm32_int
        exact ⟨hbound, bs, rfl, (loadBytes_eq_some_iff.mp hlb).1,
          by dsimp only [BytesDecodeVal]; rw [hm32_int, hload]⟩
  · unfold loadVal at hload
    cases hli : m64.loadInt a (Ty.bits 32).bytes with
    | none => rw [hli] at hload; cases hload
    | some z =>
      rw [hli] at hload
      simp only [Option.bind_some, ofBits, Option.some.injEq] at hload
      obtain ⟨hbound, hm32_int⟩ := memEmb_bound_of_loadInt hemb hpos hle hli
      rw [mem_loadInt_def] at hm32_int
      cases hlb : m32.loadBytes (a.setWidth 32) (Ty.bits 32).bytes with
      | none => rw [hlb] at hm32_int; cases hm32_int
      | some bs =>
        rw [hlb] at hm32_int
        simp only [Option.map_some, Option.some.injEq] at hm32_int
        exact ⟨hbound, bs, rfl, (loadBytes_eq_some_iff.mp hlb).1,
          by dsimp only [BytesDecodeVal]; rw [hm32_int, hload]⟩

private theorem memEmb_storeBytes {m32 : Mem 32} {m64 : Mem 64} (hemb : MemEmb m32 m64)
    {a : BitVec 64} {bs : List UInt8} (hbound : a.toNat + bs.length ≤ 2 ^ 32) :
    MemEmb (m32.storeBytes (a.setWidth 32) bs) (m64.storeBytes a bs) := by
  cases bs with
  | nil =>
    intro k
    rw [mem_storeBytes_def, mem_storeBytes_def, list_At_nil_eq_empty, list_At_nil_eq_empty]
    simpa [ExtHashMap.union_eq, ExtHashMap.getElem?_union] using hemb k
  | cons b bs' =>
    let bs := b :: bs'
    have ha_lt : a.toNat < 2 ^ 32 := by simp at hbound; omega
    intro k
    rw [mem_storeBytes_def, mem_storeBytes_def]
    simp only [ExtHashMap.union_eq, ExtHashMap.getElem?_union]
    have hlen32 : bs.length ≤ 2 ^ 32 := by simp [bs] at hbound ⊢; omega
    have hlen64 : bs.length ≤ 2 ^ 64 := by omega
    by_cases hk : k.toNat < 2 ^ 32
    · rw [ite_eq_left_iff.mpr (fun h => absurd hk h), hemb k,
          ite_eq_left_iff.mpr (fun h => absurd hk h)]
      have hat : (bs.At a)[k]? = (bs.At (a.setWidth 32))[k.setWidth 32]? := by
        rw [get?_At bs a k hlen64, get?_At bs (a.setWidth 32) (k.setWidth 32) hlen32]
        have ha32 : (a.setWidth 32).toNat = a.toNat := by
          simp [BitVec.toNat_setWidth, Nat.mod_eq_of_lt ha_lt]
        have hk32 : (k.setWidth 32).toNat = k.toNat := by
          simp [BitVec.toNat_setWidth, Nat.mod_eq_of_lt hk]
        by_cases hak : a.toNat ≤ k.toNat
        · have h64 : (k - a).toNat = k.toNat - a.toNat := by
            rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr hak)]
          have h32 : (k.setWidth 32 - a.setWidth 32).toNat = k.toNat - a.toNat := by
            rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by omega)), hk32, ha32]
          rw [h64, h32]
        · have h64 : bs.length ≤ (k - a).toNat := by
            rw [BitVec.toNat_sub]
            have : k.toNat < a.toNat := by omega
            omega
          have h32 : bs.length ≤ (k.setWidth 32 - a.setWidth 32).toNat := by
            rw [BitVec.toNat_sub, hk32, ha32]
            simp [bs] at hbound ⊢
            omega
          rw [List.getElem?_eq_none h64, List.getElem?_eq_none h32]
      exact congrArg (Option.or · m32[k.setWidth 32]?) hat
    · rw [ite_eq_right_iff.mpr (fun h => absurd h hk), hemb k,
          ite_eq_right_iff.mpr (fun h => absurd h hk)]
      have hnot : ¬ k ∈ bs.At a := by
        rw [mem_At_iff]
        rintro ⟨i, hi, rfl⟩
        have hlt64 : a.toNat + i < 2 ^ 64 := by simp [bs] at hi hbound; omega
        have : (a + BitVec.ofNat 64 i).toNat = a.toNat + i := add_ofNat64_toNat_of_lt hlt64
        simp [bs] at hi hbound
        omega
      rw [ExtHashMap.getElem?_eq_none hnot]
      rfl

theorem memEmb_storeInt {m32 : Mem 32} {m64 : Mem 64} (hemb : MemEmb m32 m64)
    {a : BitVec 64} {n : Nat} {v : Int} (hbound : a.toNat + n ≤ 2 ^ 32) :
    MemEmb (m32.storeInt (a.setWidth 32) n v) (m64.storeInt a n v) := by
  rw [mem_storeInt_def, mem_storeInt_def]
  exact memEmb_storeBytes hemb (by rw [Int.toBytes_length]; exact hbound)

private theorem memEmb_storeMem_word32 {m32 : Mem 32} {m64 : Mem 64} (hemb : MemEmb m32 m64)
    {a : BitVec 64} {v : BitVec 32} (hbound : a.toNat + 4 ≤ 2 ^ 32) :
    MemEmb (m32.storeInt (a.setWidth 32) 4 v.toInt) (storeMem m64 (.bits 32) a v) := by
  unfold storeMem
  simpa [Ty.bytes, Ty.size, toBits] using memEmb_storeInt hemb (n := 4) (v := v.toInt) hbound

theorem memEmb_storeMem_word32_of_storeOk {m32 : Mem 32} {m64 : Mem 64} (hemb : MemEmb m32 m64)
    {a : BitVec 64} {v : BitVec 32} (hok : storeOk m64 (.bits 32) a) :
    a.toNat + 4 ≤ 2 ^ 32 ∧
    (∃ i, m32.loadInt (a.setWidth 32) 4 = some i) ∧
    MemEmb (m32.storeInt (a.setWidth 32) 4 v.toInt) (storeMem m64 (.bits 32) a v) := by
  obtain ⟨i, hi⟩ := hok
  have ⟨hbound, hm32⟩ := memEmb_bound_of_loadInt hemb (by decide) (by decide) hi
  exact ⟨hbound, ⟨i, hm32⟩, memEmb_storeMem_word32 hemb hbound⟩

/-! ## 3. Separation-Logic Lifting from `m32` into Framed `dmem` -/

theorem mem32_get?_of_union {m32 dmem : Mem 32} {R : Mem 32 → Prop}
    {a : BitVec 32} {b : UInt8}
    (hget : m32[a]? = some b) (hsep : dmem =⋆ Eq m32 ⋆ R) :
    dmem[a]? = some b := by
  obtain ⟨m1, m2, hu, hd, rfl, _⟩ := sep_iff.mp hsep
  rw [← hu, union_comm_of_disjoint m32 m2 hd]
  simp only [ExtHashMap.union_eq, ExtHashMap.getElem?_union, hget, Option.some_or]

theorem mem32_loadBytes_of_union {m32 dmem : Mem 32} {R : Mem 32 → Prop}
    {a : BitVec 32} {n : Nat} {bs : List UInt8}
    (hload : m32.loadBytes a n = some bs) (hsep : dmem =⋆ Eq m32 ⋆ R) :
    dmem.loadBytes a n = some bs ∧
    ∀ v : Int, dmem.storeInt a n v =⋆ Eq (m32.storeInt a n v) ⋆ R := by
  obtain ⟨hlen, hget⟩ := loadBytes_eq_some_iff.mp hload
  constructor
  · apply loadBytes_eq_some_iff.mpr
    exact ⟨hlen, fun i hi => mem32_get?_of_union (hget i hi) hsep⟩
  · intro v
    obtain ⟨m1, m2, hu, hd, rfl, hR⟩ := sep_iff.mp hsep
    let patch : Mem 32 := (Int.toBytes n v).At a
    have hsub : ∀ k, k ∈ patch → k ∈ m32 := by
      intro k hk
      rw [mem_At_iff, Int.toBytes_length] at hk
      obtain ⟨i, hi, rfl⟩ := hk
      have hg := hget i hi
      exact ExtHashMap.mem_iff_isSome_getElem?.mpr (by simp [hg])
    have hpatch_disj : patch.inter m2 = ∅ := by
      rw [ExtHashMap.eq_empty_iff_forall_not_mem]
      intro k hk
      rw [ExtHashMap.inter_eq, ExtHashMap.mem_inter_iff] at hk
      have hdisj := ExtHashMap.eq_empty_iff_forall_not_mem.mp hd k
      rw [ExtHashMap.inter_eq, ExtHashMap.mem_inter_iff] at hdisj
      exact hdisj ⟨hsub k hk.1, hk.2⟩
    have hunion_eq : (m32.storeInt a n v).union m2 = dmem.storeInt a n v := by
      rw [mem_storeInt_def, mem_storeInt_def, mem_storeBytes_def, mem_storeBytes_def]
      rw [← hu]
      apply ExtHashMap.ext_getElem?
      intro k
      simp only [ExtHashMap.union_eq, ExtHashMap.getElem?_union]
      have hpd := ExtHashMap.eq_empty_iff_forall_not_mem.mp hpatch_disj k
      simp only [ExtHashMap.inter_eq, ExtHashMap.mem_inter_iff] at hpd
      cases hp : patch[k]? <;> cases h2 : m2[k]? <;> simp
      exact absurd ⟨ExtHashMap.mem_iff_isSome_getElem?.mpr (by simp [hp]),
                    ExtHashMap.mem_iff_isSome_getElem?.mpr (by simp [h2])⟩ hpd
    have hinter_eq : (m32.storeInt a n v).inter m2 = ∅ := by
      rw [mem_storeInt_def, mem_storeBytes_def]
      rw [ExtHashMap.eq_empty_iff_forall_not_mem]
      intro k hk
      rw [ExtHashMap.inter_eq, ExtHashMap.mem_inter_iff,
          ExtHashMap.union_eq, ExtHashMap.mem_union_iff] at hk
      have hdisj := ExtHashMap.eq_empty_iff_forall_not_mem.mp hd k
      rw [ExtHashMap.inter_eq, ExtHashMap.mem_inter_iff] at hdisj
      rcases hk.1 with hm1 | hp
      · exact hdisj ⟨hm1, hk.2⟩
      · exact hdisj ⟨hsub k hp, hk.2⟩
    exact sep_iff.mpr ⟨m32.storeInt a n v, m2, hunion_eq, hinter_eq, rfl, hR⟩

theorem mem32_loadInt_of_union {m32 dmem : Mem 32} {R : Mem 32 → Prop}
    {a : BitVec 32} {n : Nat} {i : Int}
    (hload : m32.loadInt a n = some i) (hsep : dmem =⋆ Eq m32 ⋆ R) :
    dmem.loadInt a n = some i ∧
    ∀ v : Int, dmem.storeInt a n v =⋆ Eq (m32.storeInt a n v) ⋆ R := by
  rw [mem_loadInt_def] at hload ⊢
  cases hlb : m32.loadBytes a n with
  | none => simp [hlb] at hload
  | some bs =>
    simp only [hlb, Option.map_some, Option.some.injEq] at hload
    have ⟨hd, hst⟩ := mem32_loadBytes_of_union hlb hsep
    exact ⟨by simp [hd, hload], hst⟩

/-! ## 4. RV32 Canonical Value Representation (`Rv32ValHolds`) -/

/-- Canonical RV32 register/slot representation of a typed IR value:
* `.bool`, `i8`, `i16`: zero-extended to 32 bits (`reg = v.zeroExtend 32`).
* `i32`: exact 32-bit word (`reg = v`).
* `i64`: pointer-only (`v = reg.zeroExtend 64`, so `v.toNat < 2^32` by construction). -/
@[expose] def Rv32ValHolds (reg : BitVec 32) : (t : Ty) → Val t → Prop
  | .bool, b => reg = BitVec.ofNat 32 b.toNat
  | .bits 8, v => reg = v.zeroExtend 32
  | .bits 16, v => reg = v.zeroExtend 32
  | .bits 32, v => reg = v
  | .bits 64, v => v = reg.zeroExtend 64
  | _, _ => False

/-- Convert an immediate value of a legal RV32 type into its canonical 32-bit word.
Rejects `i64` immediates `≥ 2^32` and illegal types. -/
@[expose] def rv32ValToWord : (t : Ty) → Val t → Option (BitVec 32)
  | .bool, b => some (BitVec.ofNat 32 b.toNat)
  | .bits 8, v => some (v.zeroExtend 32)
  | .bits 16, v => some (v.zeroExtend 32)
  | .bits 32, v => some v
  | .bits 64, v => if v.toNat < 2 ^ 32 then some (v.setWidth 32) else none
  | _, _ => none

theorem rv32ValToWord_eq_some_iff {t : Ty} {v : Val t} {w : BitVec 32} :
    rv32ValToWord t v = some w ↔ Rv32ValHolds w t v := by
  cases t with
  | bool =>
    change some (BitVec.ofNat 32 v.toNat) = some w ↔ w = BitVec.ofNat 32 v.toNat
    rw [Option.some.injEq, eq_comm]
  | bits n =>
    match n with
    | 8 =>
      change some (v.zeroExtend 32) = some w ↔ w = v.zeroExtend 32
      rw [Option.some.injEq, eq_comm]
    | 16 =>
      change some (v.zeroExtend 32) = some w ↔ w = v.zeroExtend 32
      rw [Option.some.injEq, eq_comm]
    | 32 =>
      change some v = some w ↔ w = v
      rw [Option.some.injEq, eq_comm]
    | 64 =>
      change (if v.toNat < 2 ^ 32 then some (v.setWidth 32) else none) = some w ↔
        v = w.zeroExtend 64
      constructor
      · intro h
        by_cases hlt : v.toNat < 2 ^ 32
        · rw [ite_eq_left hlt] at h
          injection h with h
          subst h
          apply BitVec.eq_of_toNat_eq
          simp only [BitVec.zeroExtend, BitVec.toNat_setWidth]
          rw [Nat.mod_eq_of_lt hlt, Nat.mod_eq_of_lt (by omega)]
        · rw [ite_eq_right hlt] at h
          cases h
      · intro h
        subst h
        have hlt : (w.zeroExtend 64).toNat < 2 ^ 32 := by
          simp only [BitVec.zeroExtend, BitVec.toNat_setWidth]
          exact Nat.lt_of_le_of_lt (Nat.mod_le _ _) w.isLt
        rw [ite_eq_left hlt]
        congr 1
        apply BitVec.eq_of_toNat_eq
        simp only [BitVec.zeroExtend, BitVec.toNat_setWidth]
        have hlt64 : w.toNat < 2 ^ 64 := Nat.lt_trans w.isLt (by decide)
        rw [Nat.mod_eq_of_lt hlt64, Nat.mod_eq_of_lt w.isLt]
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7
    | 9 | 10 | 11 | 12 | 13 | 14 | 15
    | 17 | 18 | 19 | 20 | 21 | 22 | 23 | 24 | 25 | 26 | 27 | 28 | 29 | 30 | 31
    | 33 | 34 | 35 | 36 | 37 | 38 | 39 | 40 | 41 | 42 | 43 | 44 | 45 | 46 | 47
    | 48 | 49 | 50 | 51 | 52 | 53 | 54 | 55 | 56 | 57 | 58 | 59 | 60 | 61 | 62 | 63
    | _ + 65 =>
      exact ⟨(fun h => by cases h), False.elim⟩
  | float _ =>
    exact ⟨(fun h => by cases h), False.elim⟩
  | pair _ _ =>
    exact ⟨(fun h => by cases h), False.elim⟩

/-! ## 5. Explicit RV32 Type and Opcode Whitelists -/

/-- Legal scalar types supported by the RV32IM backend
(`.bool`, `i8`, `i16`, `i32`, pointer `i64`). -/
@[expose] def rv32LegalTy : Ty → Bool
  | .bool => true
  | .bits n => n == 8 || n == 16 || n == 32 || n == 64
  | _ => false

/-- Legal heap-load types (`.bool`, `i8`, `i16`, `i32` — all byte-safe via `LBU`). -/
@[expose] def rv32LoadLegalTy : Ty → Bool
  | .bool => true
  | .bits n => n == 8 || n == 16 || n == 32
  | _ => false

/-- Legal heap-store types (ONLY `i32` via full-word `SW`, compatible with Bao1x RDW). -/
@[expose] def rv32StoreLegalTy : Ty → Bool
  | .bits n => n == 32
  | _ => false

private theorem rv32ValHolds_legalTy {w : BitVec 32} {t : Ty} {v : Val t}
    (h : Rv32ValHolds w t v) : rv32LegalTy t = true := by
  cases t with
  | bool => rfl
  | bits n =>
    match n with
    | 8 | 16 | 32 | 64 => rfl
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7
    | 9 | 10 | 11 | 12 | 13 | 14 | 15
    | 17 | 18 | 19 | 20 | 21 | 22 | 23 | 24 | 25 | 26 | 27 | 28 | 29 | 30 | 31
    | 33 | 34 | 35 | 36 | 37 | 38 | 39 | 40 | 41 | 42 | 43 | 44 | 45 | 46 | 47
    | 48 | 49 | 50 | 51 | 52 | 53 | 54 | 55 | 56 | 57 | 58 | 59 | 60 | 61 | 62 | 63
    | _ + 65 => exact h.elim
  | float _ => exact h.elim
  | pair _ _ => exact h.elim

/-- Explicit kernel-reducible whitelist of `OpCode`s supported by the RV32IM backend.
Note: `i64` is pointer-only (`copy`, `select`, `zext _ 64`, `trunc 64 _`); arithmetic,
comparisons, and `sext _ 64` are intentionally rejected. -/
@[expose] def rv32SupportedOp {sig rs : List Ty} : OpCode sig rs → Bool
  | .copy t => rv32LegalTy t
  | .add (.bits n) => n == 8 || n == 16 || n == 32
  | .sub (.bits n) => n == 8 || n == 16 || n == 32
  | .mul (.bits n) => n == 8 || n == 16 || n == 32
  | .neg (.bits n) => n == 8 || n == 16 || n == 32
  | .and .bool | .or .bool | .xor .bool => true
  | .not .bool => true
  | .and (.bits n) | .or (.bits n) | .xor (.bits n) => n == 8 || n == 16 || n == 32
  | .not (.bits n) => n == 8 || n == 16 || n == 32
  | .shl (.bits n) => n == 8 || n == 16 || n == 32
  | .lshr (.bits n) => n == 8 || n == 16 || n == 32
  | .ashr (.bits n) => n == 8 || n == 16 || n == 32
  | .udiv n | .sdiv n | .urem n | .srem n => n == 8 || n == 16 || n == 32
  | .cmp _ (.bits n) _ _ => n == 8 || n == 16 || n == 32
  | .select t => rv32LegalTy t
  | .ofBool n => n == 8 || n == 16 || n == 32
  | .zext m n =>
    (m == 8 && (n == 16 || n == 32 || n == 64)) ||
    (m == 16 && (n == 32 || n == 64)) ||
    (m == 32 && n == 64)
  | .sext m n =>
    (m == 8 && n == 16) || (m == 8 && n == 32) || (m == 16 && n == 32)
  | .trunc m n =>
    (m == 64 && (n == 32 || n == 16 || n == 8)) ||
    (m == 32 && (n == 16 || n == 8)) ||
    (m == 16 && n == 8)
  | _ => false

/-! ## 6. RV32 ILP32 ABI & Register Framing -/

/-- Argument-passing registers `a0`–`a7` (`x10`–`x17`). -/
@[expose] def argRegs : List Reg := [.a0, .a1, .a2, .a3, .a4, .a5, .a6, .a7]

/-- Return-value registers `a0`–`a7` (`x10`–`x17`). -/
@[expose] def retRegs : List Reg := [.a0, .a1, .a2, .a3, .a4, .a5, .a6, .a7]

/-- Callee-saved registers `s0`–`s11` (`x8`, `x9`, `x18`–`x27`). -/
@[expose] def calleeSaved : List Reg :=
  [.s0, .s1, .s2, .s3, .s4, .s5, .s6, .s7, .s8, .s9, .s10, .s11]

/-- Caller-saved scratch registers used by slot-backed RV32 instruction selection. -/
@[expose] def scratchRegs : List Reg := [.t0, .t1, .t2, .t3]

/-- Predicate asserting a tuple of typed values is held canonically in register list `rs`. -/
@[expose] def Rv32ValsInRegs (regs : RegFile 32) : List Reg → {ts : List Ty} → Tup Val ts → Prop
  | _, [], () => True
  | r :: rs, t :: _, (v, vs) => Rv32ValHolds (regs.get r) t v ∧ Rv32ValsInRegs regs rs vs
  | [], _ :: _, _ => False

/-- Incoming arguments held canonically in `argRegs`. -/
@[expose] def Rv32ArgsIn (regs : RegFile 32) {as : List Ty} (xs : Tup Val as) : Prop :=
  Rv32ValsInRegs regs argRegs xs

/-- Return values held canonically in `retRegs`. -/
@[expose] def Rv32RetsIn (regs : RegFile 32) {rs : List Ty} (ys : Tup Val rs) : Prop :=
  Rv32ValsInRegs regs retRegs ys

/-- Callee-saved register restoration (`sp` and `s0`–`s11`). -/
@[expose] def Rv32Restored (init final : RegFile 32) : Prop :=
  final.get .sp = init.get .sp ∧ ∀ r ∈ calleeSaved, final.get r = init.get r

private theorem rv32Restored_iff_savedRegs (t s : MachineData 32) :
    Rv32Restored t.regs s.regs ↔ s.regs.get .sp = t.regs.get .sp ∧ RVABI.SavedRegs t s := by
  dsimp only [Rv32Restored, calleeSaved, RVABI.SavedRegs]
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
  rfl

/-- Two register files agree on every register outside `S`. -/
@[expose] def RegsEqOutside (S : List Reg) (r₁ r₂ : RegFile 32) : Prop :=
  ∀ r : Reg, r ∉ S → r₂.get r = r₁.get r

/-- Only the four isel scratch registers `{t0, t1, t2, t3}` may differ between `r₁` and `r₂`. -/
abbrev ScratchOnly (r₁ r₂ : RegFile 32) : Prop :=
  RegsEqOutside scratchRegs r₁ r₂

theorem regsEqOutside_refl (S : List Reg) (r : RegFile 32) : RegsEqOutside S r r :=
  fun _ _ => rfl

theorem regsEqOutside_trans {S : List Reg} {r₁ r₂ r₃ : RegFile 32}
    (h12 : RegsEqOutside S r₁ r₂) (h23 : RegsEqOutside S r₂ r₃) :
    RegsEqOutside S r₁ r₃ :=
  fun r hr => (h23 r hr).trans (h12 r hr)

theorem regsEqOutside_mono {S₁ S₂ : List Reg} {r₁ r₂ : RegFile 32}
    (hsub : ∀ r, r ∈ S₁ → r ∈ S₂) (h : RegsEqOutside S₁ r₁ r₂) :
    RegsEqOutside S₂ r₁ r₂ :=
  fun r hr => h r (fun hm => hr (hsub r hm))

theorem regsEqOutside_set {S : List Reg} {r₁ r₂ : RegFile 32} {rd : Reg} {v : BitVec 32}
    (h : RegsEqOutside S r₁ r₂) (hrd : rd ∈ S) :
    RegsEqOutside S r₁ (r₂.set rd v) := by
  intro r hr
  have hne : rd ≠ r := fun e => hr (e ▸ hrd)
  rw [RegFile.get_set_of_ne _ hne, h r hr]

private theorem scratchOnly_restored {r₁ r₂ : RegFile 32} (h : ScratchOnly r₁ r₂) :
    Rv32Restored r₁ r₂ := by
  refine ⟨h .sp (by simp [scratchRegs]), fun r hr => h r ?_⟩
  simp only [calleeSaved, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [scratchRegs]

private theorem scratchOnly_ra {r₁ r₂ : RegFile 32} (h : ScratchOnly r₁ r₂) :
    r₂.get .ra = r₁.get .ra :=
  h .ra (by simp [scratchRegs])

theorem scratchOnly_sp {r₁ r₂ : RegFile 32} (h : ScratchOnly r₁ r₂) :
    r₂.get .sp = r₁.get .sp :=
  h .sp (by simp [scratchRegs])

/-! ## 7. Alignment, Stack Frame Layout, and `SlotMem` Separation Logic -/

/-- 16-byte aligned stack frame size holding `numSlots` 4-byte local slots plus 4 bytes for `ra`. -/
@[expose] def frameBytes (numSlots : Nat) : Nat :=
  ((4 * numSlots + 4 + 15) / 16) * 16

theorem frameBytes_mod_16 (numSlots : Nat) : frameBytes numSlots % 16 = 0 := by
  unfold frameBytes; omega

theorem frameBytes_ge (numSlots : Nat) : 4 * numSlots + 4 ≤ frameBytes numSlots := by
  unfold frameBytes; omega

theorem frameBytes_pos (numSlots : Nat) : 0 < frameBytes numSlots := by
  have := frameBytes_ge numSlots; omega

theorem isAligned_W32_iff (a : BitVec 32) :
    isAligned .W32 a = true ↔ a.toNat % 4 = 0 := by
  simp only [isAligned, beq_iff_eq]
  constructor
  · intro h
    have h1 := congrArg BitVec.toNat h
    simp only [BitVec.extractLsb'_toNat, Nat.shiftRight_zero, BitVec.toNat_ofNat] at h1
    simpa using h1
  · intro h
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.extractLsb'_toNat, Nat.shiftRight_zero, BitVec.toNat_ofNat]
    simpa using h

theorem mod4_of_mod16 {sp : BitVec 32} (h : sp.toNat % 16 = 0) : sp.toNat % 4 = 0 := by
  omega

theorem isAligned_W32_add_mul4 {sp : BitVec 32} (hsp : sp.toNat % 4 = 0) (idx : Nat) :
    isAligned .W32 (sp + BitVec.ofNat 32 (4 * idx)) = true := by
  rw [isAligned_W32_iff]
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
  have hdvd : 4 ∣ 2 ^ 32 := ⟨2 ^ 30, by decide⟩
  rw [Nat.mod_mod_of_dvd _ hdvd, Nat.add_mod, Nat.mod_mod_of_dvd (4 * idx) hdvd]
  omega

private def slotBytes (v : BitVec 32) : List UInt8 :=
  Int.toBytes 4 v.toInt

private theorem slotBytes_length (v : BitVec 32) : (slotBytes v).length = 4 :=
  Int.toBytes_length 4 v.toInt

private theorem ofInt_ofBytes_slotBytes (v : BitVec 32) :
    BitVec.ofInt 32 (Int.ofBytes (slotBytes v)) = v :=
  BitVec.ofInt_ofBytes_toBytes 32 4 rfl v

/-- Byte address of stack slot `idx` relative to stack pointer `sp`. -/
abbrev slotAddr (sp : BitVec 32) (idx : Nat) : BitVec 32 :=
  sp + BitVec.ofNat 32 (4 * idx)

/-- Separation-logic predicate for a contiguous array of 4-byte little-endian 32-bit stack
slots `[sp + 4*0, sp + 4*1, ...]` holding `vals`. -/
def SlotMem : BitVec 32 → List (BitVec 32) → Mem 32 → Prop
  | _, [] => emp
  | sp, v :: vs => Eq ((slotBytes v).At sp) ⋆ SlotMem (sp + 4#32) vs

private theorem slotMem_split (sp : BitVec 32) (vals : List (BitVec 32)) (i : Nat)
    (hi : i < vals.length) :
    SlotMem sp vals =
      Eq ((slotBytes vals[i]).At (slotAddr sp i)) ⋆
        (SlotMem sp (vals.take i) ⋆ SlotMem (slotAddr sp (i + 1)) (vals.drop (i + 1))) := by
  induction vals generalizing sp i with
  | nil => simp at hi
  | cons v vs ih =>
    cases i with
    | zero =>
      simp only [List.getElem_cons_zero, slotAddr, Nat.mul_zero,
        BitVec.add_zero, List.take_zero, List.drop_succ_cons, List.drop_zero]
      change Eq ((slotBytes v).At sp) ⋆ SlotMem (sp + 4#32) vs =
        Eq ((slotBytes v).At sp) ⋆ (emp ⋆ SlotMem (sp + 4#32) vs)
      rw [emp_sep]
    | succ i =>
      have hi' : i < vs.length := Nat.lt_of_succ_lt_succ hi
      have hsub := ih (sp + 4#32) i hi'
      have haddr : slotAddr (sp + 4#32) i = slotAddr sp (i + 1) := by
        simp only [slotAddr, BitVec.add_assoc, ← BitVec.ofNat_add]
        congr 2; omega
      have haddr2 : slotAddr (sp + 4#32) (i + 1) = slotAddr sp (i + 2) := by
        simp only [slotAddr, BitVec.add_assoc, ← BitVec.ofNat_add]
        congr 2; omega
      rw [haddr, haddr2] at hsub
      simp only [List.getElem_cons_succ, List.take_succ_cons, List.drop_succ_cons]
      change Eq ((slotBytes v).At sp) ⋆ SlotMem (sp + 4#32) vs =
        Eq ((slotBytes vs[i]).At (slotAddr sp (i + 1))) ⋆
          ((Eq ((slotBytes v).At sp) ⋆ SlotMem (sp + 4#32) (List.take i vs)) ⋆
            SlotMem (slotAddr sp (i + 1 + 1)) (List.drop (i + 1) vs))
      rw [hsub]
      rw [sep_comm_l (Eq ((slotBytes v).At sp)) (Eq ((slotBytes vs[i]).At (slotAddr sp (i + 1))))]
      rw [sep_assoc]

theorem slotMem_load {m : Mem 32} {sp : BitVec 32} {vals : List (BitVec 32)} {R : Mem 32 → Prop}
    (hmem : m =⋆ SlotMem sp vals ⋆ R) {i : Nat} (hi : i < vals.length) :
    ∃ z : Int, m.loadInt (slotAddr sp i) 4 = some z ∧ BitVec.ofInt 32 z = vals[i] := by
  rw [slotMem_split sp vals i hi, sep_assoc] at hmem
  refine ⟨Int.ofBytes (slotBytes vals[i]), ?_, ofInt_ofBytes_slotBytes vals[i]⟩
  exact Mem.loadInt_sep (slotBytes vals[i]) (slotAddr sp i) 4 _ m hmem
    (slotBytes_length vals[i]) (by decide)

theorem slotMem_store {m : Mem 32} {sp : BitVec 32} {vals : List (BitVec 32)} {R : Mem 32 → Prop}
    (hmem : m =⋆ SlotMem sp vals ⋆ R) {i : Nat} (hi : i < vals.length) (v : BitVec 32) :
    (∃ z : Int, m.loadInt (slotAddr sp i) 4 = some z) ∧
    m.storeInt (slotAddr sp i) 4 v.toInt =⋆ SlotMem sp (vals.set i v) ⋆ R := by
  have ⟨z, hz, _⟩ := slotMem_load hmem hi
  refine ⟨⟨z, hz⟩, ?_⟩
  rw [slotMem_split sp vals i hi, sep_assoc] at hmem
  have hst := Mem.storeInt_sep (slotAddr sp i) 4 (slotBytes vals[i]) _ m
    ⟨hmem, slotBytes_length vals[i]⟩ v.toInt
  have hi' : i < (vals.set i v).length := by simpa using hi
  rw [slotMem_split sp (vals.set i v) i hi', sep_assoc]
  have htake : (vals.set i v).take i = vals.take i := by
    apply List.ext_getElem
    · simp
    · intro j hj1 hj2
      simp only [List.getElem_take, List.getElem_set]
      have hne : i ≠ j := by simp at hj1; omega
      simp [hne]
  have hdrop : (vals.set i v).drop (i + 1) = vals.drop (i + 1) := by
    apply List.ext_getElem
    · simp
    · intro j hj1 hj2
      simp only [List.getElem_drop, List.getElem_set]
      have hne : i ≠ i + 1 + j := by omega
      simp [hne]
  have hget : (vals.set i v)[i] = v := by simp
  rw [htake, hdrop, hget]
  exact hst

theorem owned_of_slotMem {sp : BitVec 32} {vals : List (BitVec 32)}
    (hbound : 4 * vals.length ≤ 2 ^ 32) {m : Mem 32} (h : SlotMem sp vals m) :
    Owned (4 * vals.length) sp m := by
  induction vals generalizing sp m with
  | nil => change emp m at h; simpa [Owned.zero] using h
  | cons v vs ih =>
    simp only [List.length_cons] at hbound ⊢
    have hmul : 4 * (vs.length + 1) = 4 + 4 * vs.length := by omega
    rw [hmul, Owned.split 4 (4 * vs.length) sp (by omega)]
    obtain ⟨a, b, hu, hd, ha, hb⟩ := sep_iff.mp h
    exact sep_iff.mpr ⟨a, b, hu, hd, ⟨slotBytes v, slotBytes_length v, ha⟩, ih (by omega) hb⟩

theorem slotMem_of_owned {sp : BitVec 32} {n : Nat}
    (hbound : 4 * n ≤ 2 ^ 32) {m : Mem 32} (h : Owned (4 * n) sp m) :
    ∃ vals : List (BitVec 32), vals.length = n ∧ SlotMem sp vals m := by
  induction n generalizing sp m with
  | zero =>
    exact ⟨[], rfl, by change emp m; simpa [Owned.zero] using h⟩
  | succ n ih =>
    have hmul : 4 * (n + 1) = 4 + 4 * n := by omega
    rw [hmul, Owned.split 4 (4 * n) sp (by omega)] at h
    obtain ⟨a, b, hu, hd, ⟨bs, hlen, rfl⟩, hb⟩ := sep_iff.mp h
    obtain ⟨vals, hvlen, hvs⟩ := ih (by omega) hb
    let w : BitVec 32 := BitVec.ofInt 32 (Int.ofBytes bs)
    have hbs : slotBytes w = bs := by
      have h1 := Int.toBytes_ofBytes_all bs
      rw [hlen] at h1
      have h2 := Int.toBytes_bmod_ofBytes 4 bs hlen
      unfold slotBytes w
      rw [BitVec.toInt_ofInt]
      simpa using h2
    refine ⟨w :: vals, by simp [hvlen], ?_⟩
    exact sep_iff.mpr ⟨bs.At sp, b, hu, hd, by rw [hbs], hvs⟩

/-! ## 8. Operand-to-Slot Agreement (`ArgHolds` / `ArgsHolds`) -/

/-- A first-order IR operand `a : Arg K t` matches concrete value `v : Val t` against stack
slots `slots` under slot mapping `slotOf`. -/
@[expose] def ArgHolds (slots : List (BitVec 32)) (slotOf : Nat → Nat) :
    {t : Ty} → Arg K t → Val t → Prop
  | t, .var idx, v => ∃ h : slotOf idx < slots.length, Rv32ValHolds (slots[slotOf idx]) t v
  | _, .imm c, v => v = c

/-- Pointwise `ArgHolds` over an operand tuple `Tup (Arg K) sig` and
concrete value tuple `Tup Val sig`. -/
@[expose] def ArgsHolds (slots : List (BitVec 32)) (slotOf : Nat → Nat) :
    {sig : List Ty} → Tup (Arg K) sig → Tup Val sig → Prop
  | [], (), () => True
  | _ :: _, (a, as), (v, vs) => ArgHolds slots slotOf a v ∧ ArgsHolds slots slotOf as vs

/-- info:
'LeanQbe.T.Rv32.memEmb_loadBytes' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms memEmb_loadBytes

/-- info:
'LeanQbe.T.Rv32.memEmb_storeInt' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms memEmb_storeInt

/-- info:
'LeanQbe.T.Rv32.mem32_loadBytes_of_union' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms mem32_loadBytes_of_union

/-- info:
'LeanQbe.T.Rv32.slotMem_load' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms slotMem_load

/-- info:
'LeanQbe.T.Rv32.slotMem_store' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms slotMem_store

end LeanQbe.T.Rv32
