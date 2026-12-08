module

public import AnnealQbe.SliceV2
public import AnnealQbe.CompileV1Sound
import LeanQbe.T.OpsLemmas
meta import LeanQbe.T.Native.Std3Guard

/-!
# Profile v2 Slice Memory Refinement & Expression Bridge (`AnnealQbe.SliceV2Mem`)

End-to-end semantic soundness for `compileSliceProgV2`:
- Byte-level memory refinement `MemRefinesV2` connecting Anneal Profile v2's `MemoryState`
  allocations to Kraken's flat `Mem 64` address space via `AllocLayout`;
- Little-endian byte codec equivalence between Anneal's `natOfLeBytes`/`leBytesOfNat` and
  Kraken's `Int.ofBytes`/`Int.toBytes`, plus `loadVal` / `storeOk` / `storeMem` preservation;
- Value & environment refinement `ValRelV2`, `SlotRelV2`, `EnvRelV2`, `ValsRelV2` reusing
  `CompileV1EvalSound.compileRvalueV1_wp` and `CompileV1Sound.emitSwitchInt_*_wp`;
- Main theorem **`compileSliceProgV2_sound`**:
  `compileSliceProgV2 p = .ok M → ModuleOk (annealEnvV2 p) M` (`<= std3`),
  plus **`annealSpecV2_of_wellFormed_not_diverges`** bridging Anneal's `WellFormedV2` +
  `¬ DivergesV2` into `annealEnvV2 p`.
-/

set_option autoImplicit false

namespace AnnealQbe

open Trusted.MirAst Trusted.MirSemantics LeanQbe.T

/-! ## 1. Allocation Layout, Byte-Level Memory Refinement & Value Relations -/

/-- Mapping from Anneal `AllocId`s to 64-bit base addresses in Kraken `Mem 64`. -/
public abbrev AllocLayout := AllocId → Option (BitVec 64)

/-- A single Anneal allocation `a` refines Kraken memory `km` under `layout`:
if `a` is live, it sits at `[base, base + a.bytes.length)` without 64-bit wraparound,
every byte in range is mapped in `km`, and every initialized byte matches `km`. -/
@[expose] public def AllocRefines (layout : AllocLayout) (a : Allocation) (km : Mem 64) : Prop :=
  a.live = true →
    ∃ base : BitVec 64,
      layout a.allocId = some base ∧
      base.toNat + a.bytes.length < 2 ^ 64 ∧
      ∀ i (hi : i < a.bytes.length),
        (∃ b : UInt8, km.get? (base + BitVec.ofNat 64 i) = some b) ∧
        (∀ b prov, a.bytes[i] = .init b prov →
          km.get? (base + BitVec.ofNat 64 i) = some b)

/-- Distinct live allocations occupy disjoint address intervals under `layout`. -/
@[expose] public def LayoutDisjoint (layout : AllocLayout) (allocs : List Allocation) : Prop :=
  ∀ a₁ a₂ b₁ b₂,
    a₁ ∈ allocs → a₂ ∈ allocs →
    a₁.live = true → a₂.live = true →
    a₁.allocId ≠ a₂.allocId →
    layout a₁.allocId = some b₁ → layout a₂.allocId = some b₂ →
    b₁.toNat + a₁.bytes.length ≤ b₂.toNat ∨ b₂.toNat + a₂.bytes.length ≤ b₁.toNat

/-- Full Profile v2 memory refinement between Anneal `MemoryState` and Kraken `Mem 64`. -/
@[expose] public def MemRefinesV2 (layout : AllocLayout) (am : MemoryState) (km : Mem 64) : Prop :=
  (am.allocations.map Allocation.allocId).Nodup ∧
  (∀ a ∈ am.allocations, AllocRefines layout a km) ∧
  LayoutDisjoint layout am.allocations

/-- Value refinement between Anneal Profile v2 `MVal` and flat `QVal` tuple under `layout`. -/
@[expose] public def ValRelV2 (layout : AllocLayout) :
    (a : ATy) → MVal → Tup QVal a.flatTys → Prop
  | .sliceRef _ _ _ _, v, (ptr, len, ()) =>
      ∃ (p : PtrVal) (ulen : UInt64) (aid : AllocId) (base : BitVec 64),
        v = .slicePtr p ulen ∧
        p.allocId = some aid ∧
        layout aid = some base ∧
        ptr = base + BitVec.ofNat 64 p.offsetBytes.toNat ∧
        len = BitVec.ofNat 64 ulen.toNat
  | a, v, t => ValRelV1 a v t

/-- Value relation directly on an `AVal QVal a`. -/
public abbrev AValRelV2 (layout : AllocLayout) (a : ATy) (v : MVal) (av : AVal QVal a) : Prop :=
  ValRelV2 layout a v av.eval

/-- Profile v2 slot refinement: every local is dead or immediate (never indirect/partial). -/
@[expose] public def SlotRelV2 (layout : AllocLayout) (a : ATy)
    (slot : LocalSlot) (av : AVal QVal a) : Prop :=
  match slot with
  | .dead => True
  | .immediate none => True
  | .immediate (some v) => AValRelV2 layout a v av
  | _ => False

/-- Pointwise environment refinement between Anneal `List LocalSlot` and `AEnv QVal locals`. -/
@[expose] public def EnvRelV2 (layout : AllocLayout) :
    (locals : List ATy) → List LocalSlot → AEnv QVal locals → Prop
  | [], [], () => True
  | a :: as, s :: ss, (av, env) => SlotRelV2 layout a s av ∧ EnvRelV2 layout as ss env
  | _, _, _ => False

/-- Pointwise argument refinement between `List MVal` and flattened `Tup QVal (flatTysList ps)`. -/
@[expose] public def ValsRelV2 (layout : AllocLayout) :
    (ps : List ATy) → List MVal → Tup QVal (flatTysList ps) → Prop
  | [], [], () => True
  | a :: as, v :: vs, t =>
      let (hd, tl) := tupSplit a.flatTys t
      ValRelV2 layout a v hd ∧ ValsRelV2 layout as vs tl
  | _, _, _ => False

/-! ## 2. Little-Endian Byte Codec & Kraken `loadVal` / `storeMem` Lemmas -/

private theorem intOfBytes_eq_natOfLeBytes :
    ∀ (bs : List UInt8), Int.ofBytes bs = (natOfLeBytes bs : Int)
  | [] => rfl
  | b :: rest => by
    rw [Int.ofBytes_cons, intOfBytes_eq_natOfLeBytes rest]
    dsimp only [natOfLeBytes]
    omega

private theorem leBytesOfNat_length : ∀ (k v : Nat), (leBytesOfNat k v).length = k
  | 0, _ => rfl
  | k + 1, v => by simp [leBytesOfNat, leBytesOfNat_length k]

private theorem intToBytes_eq_leBytesOfNat :
    ∀ (k : Nat) (z : Int) (v : Nat),
      z % (2 : Int) ^ (8 * k) = ((v % 2 ^ (8 * k) : Nat) : Int) →
      Int.toBytes k z = leBytesOfNat k v
  | 0, _, _, _ => rfl
  | k + 1, z, v, hmod => by
    dsimp only [Int.toBytes, leBytesOfNat, Int.take]
    have hpow : (2 : Int) ^ (8 * (k + 1)) = (2 : Int) ^ (8 * k) * 256 := by
      rw [show 8 * (k + 1) = 8 * k + 8 by omega, Int.pow_add]; rfl
    have hpowN : 2 ^ (8 * (k + 1)) = 2 ^ (8 * k) * 256 := by
      rw [show 8 * (k + 1) = 8 * k + 8 by omega, Nat.pow_add]
    have hhead : z % 256 = ((v % 256 : Nat) : Int) := by
      have h1 : (z % ((2 : Int) ^ (8 * k) * 256)) % 256 = z % 256 := by
        rw [Int.mul_comm, Int.emod_emod_of_dvd]
        exact ⟨(2 : Int) ^ (8 * k), rfl⟩
      have h2 : (((v % (2 ^ (8 * k) * 256) : Nat) : Int)) % 256 = ((v % 256 : Nat) : Int) := by
        have : (v % (2 ^ (8 * k) * 256)) % 256 = v % 256 := by
          rw [Nat.mul_comm, Nat.mod_mod_of_dvd _ ⟨2 ^ (8 * k), rfl⟩]
        omega
      rw [← h1, ← hpow, hmod, hpowN, h2]
    have hbyte : (z % 256).toNat.toUInt8 = UInt8.ofNat (v % 256) := by
      rw [hhead]; rfl
    have htail : (z / 256) % (2 : Int) ^ (8 * k) = (((v / 256) % 2 ^ (8 * k) : Nat) : Int) := by
      have hz1 : z = ((2 : Int) ^ (8 * k) * 256) * (z / ((2 : Int) ^ (8 * k) * 256)) +
          z % ((2 : Int) ^ (8 * k) * 256) := (Int.mul_ediv_add_emod z _).symm
      have hzdiv : z / 256 =
          (2 : Int) ^ (8 * k) * (z / ((2 : Int) ^ (8 * k) * 256)) +
          (z % ((2 : Int) ^ (8 * k) * 256)) / 256 := by
        have hq := congrArg (· / 256) hz1
        have hmul : (2 : Int) ^ (8 * k) * 256 * (z / ((2 : Int) ^ (8 * k) * 256)) =
            256 * ((2 : Int) ^ (8 * k) * (z / ((2 : Int) ^ (8 * k) * 256))) := by
          rw [Int.mul_assoc, Int.mul_left_comm, ← Int.mul_assoc]
        rw [hmul, Int.mul_add_ediv_left _ _ (by omega : (256 : Int) ≠ 0)] at hq
        exact hq
      rw [hzdiv, Int.mul_add_emod_self_left, ← hpow, hmod, hpowN]
      have hdivN : v % (2 ^ (8 * k) * 256) / 256 = (v / 256) % 2 ^ (8 * k) := by
        rw [Nat.mul_comm, Nat.mod_mul_right_div_self]
      have hcastDiv : ((v % (2 ^ (8 * k) * 256) : Nat) : Int) / (256 : Int) =
          (((v % (2 ^ (8 * k) * 256)) / 256 : Nat) : Int) := by omega
      rw [hcastDiv, hdivN]
      have hltN : (v / 256) % 2 ^ (8 * k) < 2 ^ (8 * k) :=
        Nat.mod_lt _ (Nat.pow_pos (by decide))
      have hltI : (((v / 256) % 2 ^ (8 * k) : Nat) : Int) < (2 : Int) ^ (8 * k) := by
        have hpowC : ((2 ^ (8 * k) : Nat) : Int) = (2 : Int) ^ (8 * k) := by simp
        rw [← hpowC]; exact Int.ofNat_lt.mpr hltN
      exact Int.emod_eq_of_lt (Int.natCast_nonneg _) hltI
    change ((z % 256).toNat.toUInt8) :: Int.toBytes k (z / 256) =
      UInt8.ofNat (v % 256) :: leBytesOfNat k (v / 256)
    rw [hbyte, intToBytes_eq_leBytesOfNat k (z / 256) (v / 256) htail]

private theorem intToBytes_bv_eq_leBytesOfNat (k : Nat) (x : BitVec (8 * k)) :
    Int.toBytes k x.toInt = leBytesOfNat k x.toNat := by
  apply intToBytes_eq_leBytesOfNat
  have hlt : x.toNat < 2 ^ (8 * k) := x.isLt
  rw [Nat.mod_eq_of_lt hlt]
  have hpowC : ((2 ^ (8 * k) : Nat) : Int) = (2 : Int) ^ (8 * k) := by simp
  have hltI : (x.toNat : Int) < (2 : Int) ^ (8 * k) := by
    rw [← hpowC]; exact Int.ofNat_lt.mpr hlt
  have htoInt := BitVec.toInt_eq_toNat_cond x
  split at htoInt
  · rw [htoInt]
    exact Int.emod_eq_of_lt (Int.natCast_nonneg _) hltI
  · rw [htoInt, hpowC]
    have hsub : ((x.toNat : Int) - (2 : Int) ^ (8 * k)) % (2 : Int) ^ (8 * k) =
        (x.toNat : Int) % (2 : Int) ^ (8 * k) := by
      rw [show (x.toNat : Int) - (2 : Int) ^ (8 * k) =
          (x.toNat : Int) + (2 : Int) ^ (8 * k) * (-1) by omega,
        Int.add_mul_emod_self_left]
    rw [hsub, Int.emod_eq_of_lt (Int.natCast_nonneg _) hltI]

private theorem natOfLeBytes_lt : ∀ (bs : List UInt8), natOfLeBytes bs < 2 ^ (8 * bs.length)
  | [] => by decide
  | b :: rest => by
    dsimp only [natOfLeBytes, List.length]
    have ih := natOfLeBytes_lt rest
    have hb : b.toNat < 256 := b.toFin.isLt
    have hpow : 2 ^ (8 * (rest.length + 1)) = 256 * 2 ^ (8 * rest.length) := by
      rw [show 8 * (rest.length + 1) = 8 + 8 * rest.length by omega, Nat.pow_add]
    rw [hpow]
    omega

private theorem mapM_id_range_eq {α : Type} :
    ∀ (n : Nat) (f : Nat → Option α) (bs : List α) (hlen : bs.length = n),
      (∀ i (hi : i < n), f i = some (bs[i]'(hlen ▸ hi))) →
      ((List.range n).map f).mapM id = some bs := by
  intro n
  induction n with
  | zero =>
    intro f bs hlen _
    cases bs with
    | nil => rfl
    | cons _ _ => cases hlen
  | succ k ih =>
    intro f bs hlen hget
    cases bs with
    | nil => cases hlen
    | cons b rest =>
      have hlen' : rest.length = k := by simpa using hlen
      rw [List.range_succ_eq_map, List.map_cons, List.map_map]
      have h0 : f 0 = some b := hget 0 (Nat.zero_lt_succ k)
      have hrest : ((List.range k).map (f ∘ Nat.succ)).mapM id = some rest :=
        ih (f ∘ Nat.succ) rest hlen' (fun i hi => hget (i + 1) (Nat.succ_lt_succ hi))
      simp only [List.mapM_cons, id_eq, h0, hrest]
      rfl

private theorem mapM_id_range_exists {α : Type} :
    ∀ (n : Nat) (f : Nat → Option α),
      (∀ i, i < n → ∃ x, f i = some x) →
      ∃ bs : List α, ((List.range n).map f).mapM id = some bs := by
  intro n
  induction n with
  | zero => intro f _; exact ⟨[], rfl⟩
  | succ k ih =>
    intro f hget
    obtain ⟨b, hb⟩ := hget 0 (Nat.zero_lt_succ k)
    obtain ⟨rest, hrest⟩ := ih (f ∘ Nat.succ) (fun i hi => hget (i + 1) (Nat.succ_lt_succ hi))
    refine ⟨b :: rest, ?_⟩
    rw [List.range_succ_eq_map, List.map_cons, List.map_map]
    simp only [List.mapM_cons, id_eq, hb, hrest]
    rfl

private theorem initBytes?_length :
    ∀ {abs : List AllocByte} {raw : List UInt8},
      initBytes? abs = some raw → raw.length = abs.length
  | [], raw, h => by simp [initBytes?] at h; subst h; rfl
  | .uninit :: _, _, h => by simp [initBytes?] at h
  | .init b _ :: rest, raw, h => by
    dsimp only [initBytes?] at h
    cases hr : initBytes? rest with
    | none => rw [hr] at h; cases h
    | some rs =>
      rw [hr] at h; cases h
      simp [initBytes?_length hr]

private theorem initBytes?_getElem :
    ∀ {abs : List AllocByte} {raw : List UInt8},
      (h : initBytes? abs = some raw) →
      ∀ (i : Nat) (hi : i < raw.length),
        ∃ prov, abs[i]'(by rw [← initBytes?_length h]; exact hi) = .init raw[i] prov
  | [], _, h, i, hi => by simp [initBytes?] at h; subst h; cases hi
  | .uninit :: _, _, h, _, _ => by simp [initBytes?] at h
  | .init b prov :: rest, raw, h, i, hi => by
    dsimp only [initBytes?] at h
    cases hr : initBytes? rest with
    | none => rw [hr] at h; cases h
    | some rs =>
      rw [hr] at h; cases h
      cases i with
      | zero => exact ⟨prov, rfl⟩
      | succ j => exact initBytes?_getElem hr j (Nat.lt_of_succ_lt_succ hi)

private theorem findAllocation_mem :
    ∀ {id : AllocId} {allocs : List Allocation} {a : Allocation},
      findAllocation id allocs = some a → a ∈ allocs ∧ a.allocId = id
  | _, [], _, h => by cases h
  | id, a0 :: rest, a, h => by
    dsimp only [findAllocation] at h
    by_cases heq : Nat.beq a0.allocId id = true
    · rw [ite_eq_left heq] at h; cases h
      exact ⟨List.mem_cons_self .., Nat.beq_eq.mp heq⟩
    · rw [ite_eq_right heq] at h
      have ⟨hm, hid⟩ := findAllocation_mem h
      exact ⟨List.mem_cons_of_mem _ hm, hid⟩

private theorem replaceAllocation_allocIds :
    ∀ (a' : Allocation) (allocs : List Allocation),
      (replaceAllocation a' allocs).map Allocation.allocId =
        allocs.map Allocation.allocId
  | _, [] => rfl
  | a', a0 :: rest => by
    dsimp only [replaceAllocation]
    by_cases heq : Nat.beq a0.allocId a'.allocId = true
    · rw [ite_eq_left heq]
      simp only [List.map_cons, Nat.beq_eq.mp heq]
    · rw [ite_eq_right heq]
      simp only [List.map_cons, replaceAllocation_allocIds a' rest]

private theorem mem_replaceAllocation :
    ∀ {a' x : Allocation} {allocs : List Allocation},
      (allocs.map Allocation.allocId).Nodup →
      x ∈ replaceAllocation a' allocs →
      x = a' ∨ (x ∈ allocs ∧ x.allocId ≠ a'.allocId)
  | _, _, [], _, h => by cases h
  | a', x, a0 :: rest, hnd, h => by
    dsimp only [replaceAllocation] at h
    rw [List.map_cons, List.nodup_cons] at hnd
    by_cases heq : Nat.beq a0.allocId a'.allocId = true
    · rw [ite_eq_left heq] at h
      cases List.mem_cons.mp h with
      | inl hx => exact Or.inl hx
      | inr hx =>
        have hne : x.allocId ≠ a'.allocId := by
          intro hEq
          apply hnd.1
          rw [Nat.beq_eq.mp heq, ← hEq]
          exact List.mem_map_of_mem hx
        exact Or.inr ⟨List.mem_cons_of_mem _ hx, hne⟩
    · rw [ite_eq_right heq] at h
      cases List.mem_cons.mp h with
      | inl hx =>
        subst hx
        exact Or.inr ⟨List.mem_cons_self .., fun hEq => heq (Nat.beq_eq.mpr hEq)⟩
      | inr hx =>
        rcases mem_replaceAllocation hnd.2 hx with rfl | ⟨hm, hne⟩
        · exact Or.inl rfl
        · exact Or.inr ⟨List.mem_cons_of_mem _ hm, hne⟩

public theorem intWidth_bitWidth_eq_8_mul_byteSize (w : IntWidth) (eb : Nat)
    (heb : w.byteSize = eb) (_hcases : eb = 1 ∨ eb = 2 ∨ eb = 4 ∨ eb = 8) :
    w.bitWidth = 8 * eb ∧ (intLayout w).size = eb := by
  cases w <;> simp [IntWidth.byteSize, IntWidth.bitWidth, intLayout] at heb ⊢ <;> omega

private theorem natBeq_zero_false {n : Nat} (h : 0 < n) : Nat.beq n 0 = false := by
  cases hb : Nat.beq n 0
  · rfl
  · have := Nat.beq_eq.mp hb; omega

private theorem ty_bytes_bits_8_mul (eb : Nat) : (Ty.bits (8 * eb)).bytes = eb := by
  dsimp only [Ty.bytes, Ty.size]
  omega

/-- Reading an integer slice element via Anneal `loadIndirectV2` agrees with Kraken `loadVal`. -/
public theorem memRefinesV2_loadVal {layout : AllocLayout} {am : MemoryState} {km : Mem 64}
    (href : MemRefinesV2 layout am km)
    {ew : IntWidth} {es : Bool} {eb : Nat}
    (heb : ew.byteSize = eb) (hcases : eb = 1 ∨ eb = 2 ∨ eb = 4 ∨ eb = 8)
    {aid : AllocId} {base : BitVec 64} {off : Nat} {v : MVal}
    (hlay : layout aid = some base)
    (hload : loadIndirectV2 am (.int ew es) ⟨aid, off⟩ = .ok (some v)) :
    ∃ loaded : BitVec (8 * eb),
      loadVal km (.bits (8 * eb)) (base + BitVec.ofNat 64 off) = some loaded ∧
      ValRelV2 layout (.int ew es (8 * eb)) v (loaded, ()) := by
  have ⟨hbw, hsz⟩ := intWidth_bitWidth_eq_8_mul_byteSize ew eb heb hcases
  have hpos : 0 < eb := by omega
  unfold loadIndirectV2 at hload
  have hlt : layoutOfTyV2 (.int ew es) = some (intLayout ew) := rfl
  rw [hlt] at hload; dsimp only at hload
  cases hrb : readBytes am ⟨aid, off⟩ (intLayout ew).size (intLayout ew).alignLog2 with
  | error _ => rw [hrb] at hload; cases hload
  | ok allocBytes =>
    rw [hrb] at hload; dsimp only at hload
    unfold readBytes at hrb
    cases hfa : findAllocation aid am.allocations with
    | none => rw [hfa] at hrb; cases hrb
    | some a =>
      rw [hfa] at hrb; dsimp only at hrb
      have hsz0 : Nat.beq (intLayout ew).size 0 = false := by
        rw [hsz]; exact natBeq_zero_false hpos
      rw [hsz0] at hrb
      simp only [Bool.false_eq_true, ↓reduceIte] at hrb
      split at hrb
      · cases hrb
      · rename_i hok
        simp only [Bool.or_eq_true, Bool.not_eq_true', not_or] at hok
        have hlive : a.live = true := by cases h : a.live <;> simp [h] at hok; rfl
        have hib : off + eb ≤ a.bytes.length := by
          have hb : isInBounds a off (intLayout ew).size = true := by
            cases h : isInBounds a off (intLayout ew).size <;> simp [h] at hok; rfl
          unfold isInBounds at hb
          rw [hsz] at hb
          exact Nat.ble_eq.mp hb
        cases hrb
        have ⟨hamem, haid⟩ := findAllocation_mem hfa
        obtain ⟨base', hlay', hwrap, hbytes⟩ := href.2.1 a hamem hlive
        rw [haid, hlay] at hlay'; cases hlay'
        have hdec : decodeVal .little (.int ew es) ((a.bytes.drop off).take (intLayout ew).size) =
            .ok (some v) := hload
        unfold decodeVal at hdec
        dsimp only [layoutOfTy] at hdec
        have htakeLen : ((a.bytes.drop off).take (intLayout ew).size).length = eb := by
          rw [hsz, List.length_take, List.length_drop]; omega
        have hlenEq : Nat.beq ((a.bytes.drop off).take (intLayout ew).size).length
            (intLayout ew).size = true := by
          rw [htakeLen, hsz]; exact Nat.beq_eq.mpr rfl
        rw [hlenEq, hsz0] at hdec
        simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hdec
        cases hibs : initBytes? ((a.bytes.drop off).take (intLayout ew).size) with
        | none => rw [hibs] at hdec; cases hdec
        | some raw =>
          rw [hibs] at hdec; dsimp only at hdec
          have hrawLen : raw.length = eb := (initBytes?_length hibs).trans htakeLen
          have hltRaw : natOfLeBytes raw < 2 ^ (8 * eb) := by
            have := natOfLeBytes_lt raw; rw [hrawLen] at this; exact this
          have hlt128 : natOfLeBytes raw < 2 ^ 128 := by
            have : 2 ^ (8 * eb) ≤ 2 ^ 128 := Nat.pow_le_pow_right (by decide) (by omega)
            omega
          have htrunc : truncateBits ew (BitVec.ofNat 128 (natOfLeBytes raw)) =
              BitVec.ofNat 128 (natOfLeBytes raw) := by
            apply BitVec.eq_of_toNat_eq
            rw [truncateBits_toNat hbw (by omega) (by omega),
              BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt128, Nat.mod_eq_of_lt hltRaw]
          unfold evalConstLit at hdec
          dsimp only [decodeUInt] at hdec
          rw [htrunc, bne_self_eq_false] at hdec
          simp only [Bool.false_eq_true, ↓reduceIte] at hdec
          cases hdec
          have hlb : km.loadBytes (base + BitVec.ofNat 64 off) eb = some raw := by
            rw [mem_loadBytes_def]
            refine mapM_id_range_eq eb _ raw hrawLen (fun j hj => ?_)
            have ⟨prov, hget⟩ := initBytes?_getElem hibs j (by omega)
            have hdropGet : a.bytes[off + j]'(by omega) = .init (raw[j]'(by omega)) prov := by
              have h1 := hget
              rw [List.getElem_take, List.getElem_drop] at h1
              exact h1
            have hkm := (hbytes (off + j) (by omega)).2 (raw[j]'(by omega)) prov hdropGet
            have haddr : base + BitVec.ofNat 64 off + BitVec.ofNat 64 j =
                base + BitVec.ofNat 64 (off + j) := by
              rw [BitVec.add_assoc, ← BitVec.ofNat_add]
            rw [haddr]
            exact hkm
          refine ⟨BitVec.ofNat (8 * eb) (natOfLeBytes raw), ?_, ?_⟩
          · rw [loadVal, mem_loadInt_def, ty_bytes_bits_8_mul eb, hlb, Option.map_some,
              Option.bind_some, intOfBytes_eq_natOfLeBytes]
            dsimp only [ofBits]
            apply congrArg some
            apply BitVec.eq_of_toNat_eq
            rw [BitVec.toNat_ofInt, BitVec.toNat_ofNat]
            rw [Int.emod_eq_of_lt (Int.natCast_nonneg _) (Int.ofNat_lt.mpr hltRaw),
              Nat.mod_eq_of_lt hltRaw]
            rfl
          · dsimp only [ValRelV2, ValRelV1]
            refine ⟨⟨ew, es, BitVec.ofNat 128 (natOfLeBytes raw)⟩, rfl, rfl, rfl, ?_, ?_⟩
            · unfold ScalarVal.wf
              rw [htrunc]; exact beq_self_eq_true _
            · rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt128]

/-- Writing an integer slice element via Anneal `storeIndirectV2` guarantees `storeOk` and
preserves `MemRefinesV2` under Kraken `storeMem`. -/
public theorem memRefinesV2_storeMem {layout : AllocLayout} {am am' : MemoryState} {km : Mem 64}
    (href : MemRefinesV2 layout am km)
    {ew : IntWidth} {es : Bool} {eb : Nat}
    (heb : ew.byteSize = eb) (hcases : eb = 1 ∨ eb = 2 ∨ eb = 4 ∨ eb = 8)
    {aid : AllocId} {base : BitVec 64} {off : Nat} {v : MVal} {x : BitVec (8 * eb)}
    (hlay : layout aid = some base)
    (hval : ValRelV2 layout (.int ew es (8 * eb)) v (x, ()))
    (hstore : storeIndirectV2 am (.int ew es) ⟨aid, off⟩ v = .ok am') :
    storeOk km (.bits (8 * eb)) (base + BitVec.ofNat 64 off) ∧
    MemRefinesV2 layout am' (storeMem km (.bits (8 * eb)) (base + BitVec.ofNat 64 off) x) := by
  have ⟨hbw, hsz⟩ := intWidth_bitWidth_eq_8_mul_byteSize ew eb heb hcases
  dsimp only [ValRelV2, ValRelV1] at hval
  rcases hval with ⟨sv, rfl, hew, hes, hwfSv, rfl⟩
  subst hew; subst hes
  have hwb : writeBytes am ⟨aid, off⟩ (intLayout sv.width).alignLog2
      ((leBytesOfNat eb sv.bits.toNat).map (fun b => AllocByte.init b none)) = .ok am' := by
    unfold storeIndirectV2 at hstore
    have hlt : layoutOfTyV2 (.int sv.width sv.signed) = some (intLayout sv.width) := rfl
    rw [hlt] at hstore; dsimp only at hstore
    rw [show profileV2TargetEndian = .little from rfl] at hstore
    have hencEq : encodeValV2 .little (.int sv.width sv.signed) (.scalar sv) =
        if !checkValV2 (.scalar sv) (.int sv.width sv.signed) then .error .unsupported
        else encodeVal .little (.int sv.width sv.signed) (.scalar sv) := by
      unfold encodeValV2; rfl
    rw [hencEq] at hstore
    by_cases hcv : (!checkValV2 (.scalar sv) (.int sv.width sv.signed)) = true
    · rw [ite_eq_left hcv] at hstore; cases hstore
    · rw [ite_eq_right hcv] at hstore
      unfold encodeVal at hstore
      by_cases hcv1 : (!checkVal (.scalar sv) (.int sv.width sv.signed)) = true
      · rw [ite_eq_left hcv1] at hstore; cases hstore
      · rw [ite_eq_right hcv1] at hstore
        dsimp only [encodeUInt] at hstore
        rw [heb] at hstore
        exact hstore
  unfold writeBytes at hwb
  cases hfa : findAllocation aid am.allocations with
  | none => rw [hfa] at hwb; cases hwb
  | some a =>
    rw [hfa] at hwb; dsimp only at hwb
    let raw := leBytesOfNat eb sv.bits.toNat
    let enc := raw.map (fun b => AllocByte.init b none)
    have hrawLen : raw.length = eb := leBytesOfNat_length eb _
    have hencLen : enc.length = eb := by simp [enc, hrawLen]
    have hlen0 : Nat.beq enc.length 0 = false := by
      rw [hencLen]; exact natBeq_zero_false (by omega)
    change (if Nat.beq enc.length 0 then _ else
      if !a.live || !isInBounds a off enc.length ||
          !isAligned a off (intLayout sv.width).alignLog2 then
        Except.error FaultKind.undefined
      else _) = Except.ok am' at hwb
    rw [hlen0] at hwb
    simp only [Bool.false_eq_true, ↓reduceIte] at hwb
    split at hwb
    · cases hwb
    · rename_i hok
      simp only [Bool.or_eq_true, Bool.not_eq_true', not_or] at hok
      have hlive : a.live = true := by
        cases h : a.live
        · simp [h] at hok
        · rfl
      have hib : off + eb ≤ a.bytes.length := by
        have hb : isInBounds a off enc.length = true := by
          cases h : isInBounds a off enc.length
          · simp [h] at hok
          · rfl
        unfold isInBounds at hb
        rw [hencLen] at hb
        exact Nat.ble_eq.mp hb
      cases hmut : a.mutability with
      | shared => rw [hmut] at hwb; cases hwb
      | «mut» =>
        rw [hmut] at hwb; dsimp only at hwb
        cases hwb
        have ⟨hamem, haid⟩ := findAllocation_mem hfa
        obtain ⟨base', hlay', hwrap, hbytes⟩ := href.2.1 a hamem hlive
        rw [haid, hlay] at hlay'; cases hlay'
        have hstoreOk : storeOk km (.bits (8 * eb)) (base + BitVec.ofNat 64 off) := by
          rw [storeOk, mem_loadInt_def, mem_loadBytes_def, ty_bytes_bits_8_mul eb]
          obtain ⟨bs, hbs⟩ := mapM_id_range_exists eb
            (fun j => km.get? (base + BitVec.ofNat 64 off + BitVec.ofNat 64 j)) (fun j hj => by
              have haddr : base + BitVec.ofNat 64 off + BitVec.ofNat 64 j =
                  base + BitVec.ofNat 64 (off + j) := by
                rw [BitVec.add_assoc, ← BitVec.ofNat_add]
              rw [haddr]
              exact (hbytes (off + j) (by omega)).1)
          exact ⟨Int.ofBytes bs, congrArg (Option.map Int.ofBytes) hbs⟩
        -- Show `storeMem` writes the exact `raw` bytes at `addr = base + off`
        let addr : BitVec 64 := base + BitVec.ofNat 64 off
        have hsvLt : sv.bits.toNat < 2 ^ (8 * eb) := by
          have hwfEq : truncateBits sv.width sv.bits = sv.bits := beq_iff_eq.mp hwfSv
          have h1 := congrArg BitVec.toNat hwfEq
          rw [truncateBits_toNat hbw (by omega) (by omega)] at h1
          have : sv.bits.toNat % 2 ^ (8 * eb) < 2 ^ (8 * eb) :=
            Nat.mod_lt _ (Nat.pow_pos (by decide))
          omega
        have hbvToNat : (BitVec.ofNat (8 * eb) sv.bits.toNat).toNat = sv.bits.toNat := by
          rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hsvLt]
        have hstoreEq : storeMem km (.bits (8 * eb)) addr (BitVec.ofNat (8 * eb) sv.bits.toNat) =
            km.union (raw.At addr) := by
          have hbv : ((toBits (.bits (8 * eb)) (BitVec.ofNat (8 * eb) sv.bits.toNat)).setWidth
              (8 * (Ty.bits (8 * eb)).bytes)).toInt =
              (BitVec.ofNat (8 * eb) sv.bits.toNat).toInt := by
            rw [ty_bytes_bits_8_mul eb]; dsimp only [toBits]; rw [BitVec.setWidth_eq]
          rw [storeMem, mem_storeInt_def, mem_storeBytes_def, hbv, ty_bytes_bits_8_mul eb,
            intToBytes_bv_eq_leBytesOfNat eb, hbvToNat]
        refine ⟨hstoreOk, ?_⟩
        rw [hstoreEq]
        let a' : Allocation := {
          allocId := a.allocId, alignLog2 := a.alignLog2, mutability := .mut,
          bytes := a.bytes.take off ++ enc ++ a.bytes.drop (off + enc.length),
          live := a.live
        }
        have ha'Len : a'.bytes.length = a.bytes.length := by
          simp only [a', List.length_append, List.length_take, List.length_drop, hencLen]
          omega
        have hrawLe64 : raw.length ≤ 2 ^ 64 := by rw [hrawLen]; omega
        have hnodup' : ((replaceAllocation a' am.allocations).map Allocation.allocId).Nodup := by
          rw [replaceAllocation_allocIds]
          exact href.1
        have href' : ∀ x ∈ replaceAllocation a' am.allocations,
            AllocRefines layout x (km.union (raw.At addr)) := by
          intro x hx hxlive
          rcases mem_replaceAllocation href.1 hx with rfl | ⟨hxmem, hxne⟩
          · -- Updated allocation `a'`
            refine ⟨base, haid.symm ▸ hlay, by rw [ha'Len]; exact hwrap, fun i hi => ?_⟩
            have hi' : i < a.bytes.length := by omega
            let p := base + BitVec.ofNat 64 i
            have hunion : (km.union (raw.At addr)).get? p = (raw.At addr)[p]?.or (km.get? p) := by
              rw [Std.ExtHashMap.get?_eq_getElem?, Std.ExtHashMap.get?_eq_getElem?,
                Std.ExtHashMap.union_eq, Std.ExtHashMap.getElem?_union]
            rw [hunion, get?_At raw addr p hrawLe64]
            have hdiff : (p - addr).toNat =
                if off ≤ i then i - off else 2 ^ 64 - (off - i) := by
              have hp : p.toNat = base.toNat + i := by
                rw [BitVec.toNat_add, BitVec.toNat_ofNat,
                  Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
              have haN : addr.toNat = base.toNat + off := by
                rw [BitVec.toNat_add, BitVec.toNat_ofNat,
                  Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
              rw [BitVec.toNat_sub, hp, haN]
              split <;> omega
            by_cases hrange : off ≤ i ∧ i < off + eb
            · -- Inside the overwritten slice element `[off, off + eb)`
              have hd : (p - addr).toNat = i - off := by rw [hdiff, ite_eq_left hrange.1]
              have hlt : i - off < raw.length := by omega
              rw [hd, List.getElem?_eq_getElem hlt, Option.some_or]
              refine ⟨⟨raw[i - off], rfl⟩, fun b prov hget => ?_⟩
              have hbyteEq : a'.bytes[i] = enc[i - off]'(by omega) := by
                dsimp only [a']
                rw [List.getElem_append_left (by simp [List.length_take, hencLen]; omega)]
                rw [List.getElem_append_right (by simp [List.length_take]; omega)]
                simp [List.length_take, Nat.min_eq_left (by omega : off ≤ a.bytes.length)]
              rw [hbyteEq] at hget
              simp only [enc, List.getElem_map, AllocByte.init.injEq] at hget
              rw [hget.1]
            · -- Outside `[off, off + eb)` within `a`: untouched by `raw.At addr`
              have hge : raw.length ≤ (p - addr).toNat := by
                rw [hdiff, hrawLen]
                split <;> omega
              rw [List.getElem?_eq_none hge, Option.none_or]
              refine ⟨(hbytes i hi').1, fun b prov hget => ?_⟩
              have hbyteEq : a'.bytes[i] = a.bytes[i] := by
                dsimp only [a']
                by_cases hltOff : i < off
                · rw [List.getElem_append_left (by simp [List.length_take, hencLen]; omega),
                    List.getElem_append_left (by simp [List.length_take]; omega),
                    List.getElem_take]
                · rw [List.getElem_append_right (by simp [List.length_take, hencLen]; omega),
                    List.getElem_drop]
                  congr 1
                  simp only [List.length_append, List.length_take, hencLen]
                  omega
              rw [hbyteEq] at hget
              exact (hbytes i hi').2 b prov hget
          · -- Different live allocation `x` (`x.allocId ≠ a.allocId`)
            obtain ⟨bx, hlayX, hwrapX, hbytesX⟩ := href.2.1 x hxmem hxlive
            have hdisj := href.2.2 a x base bx hamem hxmem hlive hxlive
              (fun h => hxne h.symm) (haid.symm ▸ hlay) hlayX
            refine ⟨bx, hlayX, hwrapX, fun i hi => ?_⟩
            let p := bx + BitVec.ofNat 64 i
            have hunion : (km.union (raw.At addr)).get? p = (raw.At addr)[p]?.or (km.get? p) := by
              rw [Std.ExtHashMap.get?_eq_getElem?, Std.ExtHashMap.get?_eq_getElem?,
                Std.ExtHashMap.union_eq, Std.ExtHashMap.getElem?_union]
            rw [hunion, get?_At raw addr p hrawLe64]
            have hpN : p.toNat = bx.toNat + i := by
              rw [BitVec.toNat_add, BitVec.toNat_ofNat,
                Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
            have haN : addr.toNat = base.toNat + off := by
              rw [BitVec.toNat_add, BitVec.toNat_ofNat,
                Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
            have hge : raw.length ≤ (p - addr).toNat := by
              rw [BitVec.toNat_sub, hpN, haN, hrawLen]
              rcases hdisj with hle | hle <;> omega
            rw [List.getElem?_eq_none hge, Option.none_or]
            exact hbytesX i hi
        have hdisj' : LayoutDisjoint layout (replaceAllocation a' am.allocations) := by
          intro x₁ x₂ b₁ b₂ hx₁ hx₂ hl₁ hl₂ hne hlb₁ hlb₂
          rcases mem_replaceAllocation href.1 hx₁ with rfl | ⟨hm₁, _⟩ <;>
          rcases mem_replaceAllocation href.1 hx₂ with rfl | ⟨hm₂, _⟩
          · exact absurd rfl hne
          · rw [ha'Len]
            exact href.2.2 a x₂ b₁ b₂ hamem hm₂ hlive hl₂ hne hlb₁ hlb₂
          · rw [ha'Len]
            exact href.2.2 x₁ a b₁ b₂ hm₁ hamem hl₁ hlive hne hlb₁ hlb₂
          · exact href.2.2 x₁ x₂ b₁ b₂ hm₁ hm₂ hl₁ hl₂ hne hlb₁ hlb₂
        exact ⟨hnodup', href', hdisj'⟩

/-- Every caller allocation id is present in Anneal `MemoryState`. -/
@[expose] public def CallerIdsInMem (cm : CallerMemory) (am : MemoryState) : Prop :=
  ∀ c ∈ cm.allocations, ∃ a, findAllocation c.allocId am.allocations = some a

public theorem callerIdsInMem_entry (cm : CallerMemory) (paramTys : List MirTy)
    (args : List MVal) :
    CallerIdsInMem cm (entryMemoryForArgsV2 cm paramTys args) := by
  have hallocEq : (entryMemoryForArgsV2 cm paramTys args).allocations = cm.allocations := by
    unfold entryMemoryForArgsV2 entryMemoryWithCaller
    by_cases h : (!tyListHasRawPtrV2 paramTys) = true
    · rw [ite_eq_left h]
    · rw [ite_eq_right h]
  intro c hc
  rw [hallocEq]
  have hgo : ∀ (as : List Allocation), c ∈ as →
      ∃ a, findAllocation c.allocId as = some a := by
    intro as
    induction as with
    | nil => intro h; cases h
    | cons x xs ih =>
      intro h
      dsimp only [findAllocation]
      by_cases heq : Nat.beq x.allocId c.allocId = true
      · rw [ite_eq_left heq]; exact ⟨x, rfl⟩
      · rw [ite_eq_right heq]
        cases List.mem_cons.mp h with
        | inl hxc => subst hxc; exact absurd (Nat.beq_refl _) heq
        | inr hxs => exact ih hxs
  exact hgo cm.allocations hc

public theorem callerIdsInMem_of_store {cm : CallerMemory} {am am' : MemoryState}
    {ew : IntWidth} {es : Bool} {aid : AllocId} {off : Nat} {v : MVal}
    (hcm : CallerIdsInMem cm am)
    (hstore : storeIndirectV2 am (.int ew es) ⟨aid, off⟩ v = .ok am') :
    CallerIdsInMem cm am' := by
  unfold storeIndirectV2 at hstore
  have hlt : layoutOfTyV2 (.int ew es) = some (intLayout ew) := rfl
  rw [hlt] at hstore; dsimp only at hstore
  cases he : encodeValV2 profileV2TargetEndian (.int ew es) v with
  | error _ => rw [he] at hstore; cases hstore
  | ok bs =>
    rw [he] at hstore; dsimp only at hstore
    unfold writeBytes at hstore
    cases hfa : findAllocation aid am.allocations with
    | none => rw [hfa] at hstore; cases hstore
    | some a =>
      rw [hfa] at hstore; dsimp only at hstore
      by_cases h0 : Nat.beq bs.length 0 = true
      · rw [ite_eq_left h0] at hstore
        by_cases ha : (!isAligned a off (intLayout ew).alignLog2) = true
        · rw [ite_eq_left ha] at hstore; cases hstore
        · rw [ite_eq_right ha] at hstore; cases hstore; exact hcm
      · rw [ite_eq_right h0] at hstore
        by_cases hbad : (!a.live || !isInBounds a off bs.length ||
            !isAligned a off (intLayout ew).alignLog2) = true
        · rw [ite_eq_left hbad] at hstore; cases hstore
        · rw [ite_eq_right hbad] at hstore
          cases hmut : a.mutability with
          | shared => rw [hmut] at hstore; cases hstore
          | «mut» =>
            rw [hmut] at hstore; cases hstore
            intro c hc
            obtain ⟨found, hfound⟩ := hcm c hc
            have hgo : ∀ (a' : Allocation) (as : List Allocation),
                (∃ f, findAllocation c.allocId as = some f) →
                ∃ f', findAllocation c.allocId (replaceAllocation a' as) = some f' := by
              intro a' as
              induction as with
              | nil => rintro ⟨_, h⟩; cases h
              | cons x xs ih =>
                rintro ⟨f, hf⟩
                dsimp only [replaceAllocation]
                by_cases hxa : Nat.beq x.allocId a'.allocId = true
                · rw [ite_eq_left hxa]; dsimp only [findAllocation] at hf ⊢
                  by_cases hxc : Nat.beq x.allocId c.allocId = true
                  · have hac : Nat.beq a'.allocId c.allocId = true := by
                      rw [← Nat.beq_eq.mp hxa]; exact hxc
                    rw [ite_eq_left hac]; exact ⟨a', rfl⟩
                  · have hac : ¬ Nat.beq a'.allocId c.allocId = true := by
                      rw [← Nat.beq_eq.mp hxa]; exact hxc
                    rw [ite_eq_right hxc] at hf; rw [ite_eq_right hac]; exact ⟨f, hf⟩
                · rw [ite_eq_right hxa]; dsimp only [findAllocation] at hf ⊢
                  by_cases hxc : Nat.beq x.allocId c.allocId = true
                  · rw [ite_eq_left hxc]; exact ⟨x, rfl⟩
                  · rw [ite_eq_right hxc] at hf ⊢; exact ih ⟨f, hf⟩
            exact hgo _ am.allocations ⟨found, hfound⟩

public theorem memRefinesV2_extractReturn {layout : AllocLayout} {am : MemoryState} {km : Mem 64}
    (href : MemRefinesV2 layout am km) {cm : CallerMemory} (hcm : CallerIdsInMem cm am)
    (locals : List LocalSlot) :
    ∀ a ∈ (extractReturnMemoryV2 cm am locals).allocations, AllocRefines layout a km := by
  intro a ha
  unfold extractReturnMemoryV2 at ha
  cases List.mem_append.mp ha with
  | inl hcmMem =>
    unfold extractCallerMemory at hcmMem
    have hgo : ∀ (cs : List Allocation),
        (∀ c ∈ cs, ∃ found, findAllocation c.allocId am.allocations = some found) →
        a ∈ extractCallerAllocations am cs → AllocRefines layout a km := by
      intro cs
      induction cs with
      | nil => intro _ h; cases h
      | cons c rest ih =>
        intro hall h
        dsimp only [extractCallerAllocations] at h
        obtain ⟨found, hfa⟩ := hall c (List.mem_cons_self ..)
        rw [hfa] at h
        cases List.mem_cons.mp h with
        | inl heq =>
          rw [heq]
          exact href.2.1 found (findAllocation_mem hfa).1
        | inr hr => exact ih (fun x hx => hall x (List.mem_cons_of_mem _ hx)) hr
    exact hgo cm.allocations hcm hcmMem
  | inr hcal =>
    have hgo : ∀ (as : List Allocation),
        a ∈ calleeLiveAllocations (allocIdsOf cm.allocations) (frameLocalAllocIds locals) as →
        (∀ x ∈ as, AllocRefines layout x km) →
        AllocRefines layout a km := by
      intro as
      induction as with
      | nil => intro h _; cases h
      | cons x rest ih =>
        intro h hall
        dsimp only [calleeLiveAllocations] at h
        split at h
        · cases List.mem_cons.mp h with
          | inl heq => rw [heq]; exact hall x (List.mem_cons_self ..)
          | inr hr => exact ih hr (fun y hy => hall y (List.mem_cons_of_mem _ hy))
        · exact ih h (fun y hy => hall y (List.mem_cons_of_mem _ hy))
    exact hgo am.allocations hcal href.2.1

/-! ## 3. Profile v2 Environment, `stripSlices` Bridge & Operand Lemmas -/

public theorem valRelV2_eq_valRelV1 {layout : AllocLayout} {a : ATy} (hv1 : a.isV1 = true) :
    ValRelV2 layout a = ValRelV1 a := by
  cases a <;> first | rfl | cases hv1

public theorem aValRelV2_eq_aValRelV1 {layout : AllocLayout} {a : ATy} (hv1 : a.isV1 = true) :
    AValRelV2 layout a = AValRelV1 a := by
  funext v av
  simp only [AValRelV2, AValRelV1, valRelV2_eq_valRelV1 hv1]

private theorem vals_tupAppend_v2 :
    ∀ {xs ys : List Ty} (a : Tup (Arg QVal) xs) (b : Tup (Arg QVal) ys),
      vals (tupAppend a b) = tupAppend (vals a) (vals b)
  | [], _, (), _ => rfl
  | _ :: _, _, (_, rest), b => congrArg (Prod.mk _) (vals_tupAppend_v2 rest b)

public theorem envRelV2_unpack_pack {layout : AllocLayout} :
    ∀ (locals : List ATy) (slots : List LocalSlot) (env : AEnv QVal locals),
      EnvRelV2 layout locals slots env →
      EnvRelV2 layout locals slots (AEnv.unpack locals (vals (AEnv.pack env)))
  | [], [], (), _ => trivial
  | a :: as, s :: ss, (av, env), ⟨hs, hrest⟩ => by
    dsimp only [AEnv.pack, AEnv.unpack]
    rw [vals_tupAppend_v2, tupSplit_tupAppend]
    refine ⟨?_, envRelV2_unpack_pack as ss env hrest⟩
    cases s with
    | dead => trivial
    | immediate optV =>
      cases optV with
      | none => trivial
      | some v =>
        dsimp only [SlotRelV2, AValRelV2] at hs ⊢
        rw [AVal.eval_ofTup]
        exact hs
    | indirect _ | partialTuple _ | movedEnumDiscr _ => exact hs

public theorem envRelV2_get? {layout : AllocLayout} :
    ∀ {locals : List ATy} {slots : List LocalSlot} {env : AEnv QVal locals} (idx : Nat),
      EnvRelV2 layout locals slots env →
      match Trusted.MirSemantics.getElem? (locals.map ATy.toMirTy) idx,
            Trusted.MirSemantics.getElem? slots idx, AEnv.get? env idx with
      | some ty, some s, some ⟨a, av⟩ =>
          ty = a.toMirTy ∧ a ∈ locals ∧ SlotRelV2 layout a s av
      | none, none, none => True
      | _, _, _ => False
  | [], [], (), _, _ => trivial
  | a :: _, s :: _, (av, _), 0, ⟨hs, _⟩ => ⟨rfl, List.mem_cons_self .., hs⟩
  | _ :: as, _ :: ss, (_, env), n + 1, ⟨_, hrest⟩ => by
    have ih := envRelV2_get? (locals := as) (slots := ss) (env := env) n hrest
    change match Trusted.MirSemantics.getElem? (as.map ATy.toMirTy) n,
          Trusted.MirSemantics.getElem? ss n, AEnv.get? env n with
      | some ty, some s, some ⟨a, av⟩ =>
          ty = a.toMirTy ∧ a ∈ _ :: as ∧ SlotRelV2 layout a s av
      | none, none, none => True
      | _, _, _ => False
    cases h1 : Trusted.MirSemantics.getElem? (as.map ATy.toMirTy) n with
    | none =>
      rw [h1] at ih
      cases h2 : Trusted.MirSemantics.getElem? ss n with
      | none =>
        rw [h2] at ih
        cases h3 : AEnv.get? env n with
        | none => trivial
        | some _ => rw [h3] at ih; exact ih
      | some _ =>
        rw [h2] at ih
        cases h3 : AEnv.get? env n <;> rw [h3] at ih <;> exact ih
    | some ty =>
      rw [h1] at ih
      cases h2 : Trusted.MirSemantics.getElem? ss n with
      | none =>
        rw [h2] at ih
        cases h3 : AEnv.get? env n <;> rw [h3] at ih <;> exact ih
      | some s =>
        rw [h2] at ih
        cases h3 : AEnv.get? env n with
        | none => rw [h3] at ih; exact ih
        | some p =>
          rw [h3] at ih
          rcases p with ⟨a, av⟩
          rcases ih with ⟨h1', h2', h3'⟩
          exact ⟨h1', List.mem_cons_of_mem _ h2', h3'⟩

public theorem envRelV2_set? {layout : AllocLayout} {locals : List ATy} :
    ∀ {slots slots' : List LocalSlot} {env : AEnv QVal locals}
      (idx : Nat) {a : ATy} {s : LocalSlot} {av : AVal QVal a},
      EnvRelV2 layout locals slots env →
      Trusted.MirSemantics.setElem? slots idx s = some slots' →
      AEnv.get? env idx = some ⟨a, av⟩ →
      ∀ (av' : AVal QVal a), SlotRelV2 layout a s av' →
      ∃ env', AEnv.set? env idx a av' = some env' ∧ EnvRelV2 layout locals slots' env' := by
  induction locals with
  | nil =>
    intro slots slots' env idx a s av henv hset _ _ _
    cases slots with
    | nil => cases hset
    | cons _ _ => cases henv
  | cons a0 as ih =>
    intro slots slots' env idx a s av henv hset hget av' hs'
    cases slots with
    | nil => cases henv
    | cons s0 ss =>
      rcases env with ⟨av0, envRest⟩
      rcases henv with ⟨hs0, hrest⟩
      cases idx with
      | zero =>
        cases hset
        dsimp only [AEnv.get?] at hget
        simp only [Option.some.injEq, Sigma.mk.injEq] at hget
        rcases hget with ⟨rfl, _⟩
        refine ⟨(av', envRest), ?_, hs', hrest⟩
        dsimp only [AEnv.set?]
        rw [dite_eq_left (ATy.beq_iff.mpr rfl)]
      | succ n =>
        dsimp only [Trusted.MirSemantics.setElem?] at hset
        cases hs1 : Trusted.MirSemantics.setElem? ss n s with
        | none => rw [hs1] at hset; cases hset
        | some ss' =>
          rw [hs1] at hset; cases hset
          obtain ⟨env', hsetE, hrel'⟩ := ih n hrest hs1 hget av' hs'
          refine ⟨(av0, env'), ?_, hs0, hrel'⟩
          dsimp only [AEnv.set?]
          rw [hsetE]; rfl

public theorem envRelV2_deinit_slot {layout : AllocLayout} :
    ∀ {locals : List ATy} {slots slots' : List LocalSlot} {env : AEnv QVal locals}
      (idx : Nat) {s : LocalSlot},
      EnvRelV2 layout locals slots env →
      Trusted.MirSemantics.setElem? slots idx s = some slots' →
      (∀ (a : ATy) (av : AVal QVal a), AEnv.get? env idx = some ⟨a, av⟩ → SlotRelV2 layout a s av) →
      EnvRelV2 layout locals slots' env
  | [], [], _, (), _, _, _, hset, _ => by cases hset
  | a0 :: as, s0 :: ss, slots', (av0, env), 0, s, ⟨_, hrest⟩, hset, hs => by
    cases hset
    exact ⟨hs a0 av0 rfl, hrest⟩
  | a0 :: as, s0 :: ss, slots', (av0, env), n + 1, s, ⟨hs0, hrest⟩, hset, hs => by
    dsimp only [Trusted.MirSemantics.setElem?] at hset
    cases hs1 : Trusted.MirSemantics.setElem? ss n s with
    | none => rw [hs1] at hset; cases hset
    | some ss' =>
      rw [hs1] at hset; cases hset
      exact ⟨hs0, envRelV2_deinit_slot n hrest hs1 (fun a av hg => hs a av hg)⟩

public theorem slotRelV2_liveUninit {layout : AllocLayout} {a : ATy} (hawf : a.wf)
    (av : AVal QVal a) : SlotRelV2 layout a (liveUninitSlot a.toMirTy) av := by
  cases a with
  | sliceRef _ _ _ _ => trivial
  | _ =>
    have h1 := slotRelV1_liveUninit _ hawf av
    cases hs : liveUninitSlot _ with
    | dead => trivial
    | immediate ov =>
      rw [hs] at h1
      cases ov with
      | none => trivial
      | some v =>
        dsimp only [SlotRelV2]
        rw [aValRelV2_eq_aValRelV1 rfl]
        exact h1
    | indirect _ | partialTuple _ | movedEnumDiscr _ => rw [hs] at h1; exact False.elim h1

/-- Replace every `.sliceRef` slot with `.dead` so `EnvRelV2` projects cleanly to `EnvRelV1`. -/
private def stripSlices : List ATy → List LocalSlot → List LocalSlot
  | [], _ => []
  | .sliceRef _ _ _ _ :: as, _ :: ss => .dead :: stripSlices as ss
  | _ :: as, s :: ss => s :: stripSlices as ss
  | _ :: _, [] => []

private theorem slotRelV1_of_slotRelV2 {layout : AllocLayout} {a : ATy} (hv1 : a.isV1 = true)
    {s : LocalSlot} {av : AVal QVal a} (h : SlotRelV2 layout a s av) : SlotRelV1 a s av := by
  cases s with
  | dead => trivial
  | immediate ov =>
    cases ov with
    | none => trivial
    | some v =>
      dsimp only [SlotRelV2, SlotRelV1] at h ⊢
      rw [aValRelV2_eq_aValRelV1 hv1] at h
      exact h
  | indirect _ | partialTuple _ | movedEnumDiscr _ => exact False.elim h

private theorem envRelV1_of_stripSlices {layout : AllocLayout} :
    ∀ {locals : List ATy} {slots : List LocalSlot} {env : AEnv QVal locals},
      EnvRelV2 layout locals slots env →
      EnvRelV1 locals (stripSlices locals slots) env
  | [], [], (), _ => trivial
  | .sliceRef _ _ _ _ :: _, _ :: _, (_, _), ⟨_, hr⟩ =>
      ⟨trivial, envRelV1_of_stripSlices hr⟩
  | .unit :: _, _ :: _, (_, _), ⟨hs, hr⟩ =>
      ⟨slotRelV1_of_slotRelV2 rfl hs, envRelV1_of_stripSlices hr⟩
  | .bool :: _, _ :: _, (_, _), ⟨hs, hr⟩ =>
      ⟨slotRelV1_of_slotRelV2 rfl hs, envRelV1_of_stripSlices hr⟩
  | .int _ _ _ :: _, _ :: _, (_, _), ⟨hs, hr⟩ =>
      ⟨slotRelV1_of_slotRelV2 rfl hs, envRelV1_of_stripSlices hr⟩
  | .char :: _, _ :: _, (_, _), ⟨hs, hr⟩ =>
      ⟨slotRelV1_of_slotRelV2 rfl hs, envRelV1_of_stripSlices hr⟩
  | .ordering :: _, _ :: _, (_, _), ⟨hs, hr⟩ =>
      ⟨slotRelV1_of_slotRelV2 rfl hs, envRelV1_of_stripSlices hr⟩
  | .enumZst _ _ _ :: _, _ :: _, (_, _), ⟨hs, hr⟩ =>
      ⟨slotRelV1_of_slotRelV2 rfl hs, envRelV1_of_stripSlices hr⟩
  | .enumScalar _ _ :: _, _ :: _, (_, _), ⟨hs, hr⟩ =>
      ⟨slotRelV1_of_slotRelV2 rfl hs, envRelV1_of_stripSlices hr⟩
  | .ovPair _ _ _ :: _, _ :: _, (_, _), ⟨hs, hr⟩ =>
      ⟨slotRelV1_of_slotRelV2 rfl hs, envRelV1_of_stripSlices hr⟩

private theorem getElem?_stripSlices_of_isV1 :
    ∀ {locals : List ATy} {slots : List LocalSlot} (idx : Nat) {a : ATy},
      locals.length = slots.length →
      Trusted.MirSemantics.getElem? locals idx = some a →
      a.isV1 = true →
      Trusted.MirSemantics.getElem? (stripSlices locals slots) idx =
        Trusted.MirSemantics.getElem? slots idx
  | [], [], _, _, _, h, _ => by cases h
  | a0 :: as, s0 :: ss, 0, a, _, h, hv1 => by
    cases h
    cases a0 <;> first | rfl | cases hv1
  | a0 :: as, s0 :: ss, n + 1, a, hlen, h, hv1 => by
    cases a0 <;> exact getElem?_stripSlices_of_isV1 n (by simpa using hlen) h hv1

private theorem envRelV2_len {layout : AllocLayout} :
    ∀ {locals : List ATy} {slots : List LocalSlot} {env : AEnv QVal locals},
      EnvRelV2 layout locals slots env → locals.length = slots.length
  | [], [], (), _ => rfl
  | _ :: as, _ :: ss, (_, env), ⟨_, hr⟩ => by simp [envRelV2_len hr]

private theorem setElem?_stripSlices_of_isV1 :
    ∀ {locals : List ATy} {slots slots' : List LocalSlot} (idx : Nat) {a : ATy} (s : LocalSlot),
      locals.length = slots.length →
      Trusted.MirSemantics.getElem? locals idx = some a →
      a.isV1 = true →
      Trusted.MirSemantics.setElem? slots idx s = some slots' →
      Trusted.MirSemantics.setElem? (stripSlices locals slots) idx s =
        some (stripSlices locals slots')
  | [], [], _, _, _, _, _, h, _, _ => by cases h
  | a0 :: as, s0 :: ss, slots', 0, a, s, _, h, hv1, hset => by
    cases h; cases hset
    cases a0 <;> first | rfl | cases hv1
  | a0 :: as, s0 :: ss, slots', n + 1, a, s, hlen, h, hv1, hset => by
    dsimp only [Trusted.MirSemantics.setElem?] at hset
    cases hs1 : Trusted.MirSemantics.setElem? ss n s with
    | none => rw [hs1] at hset; cases hset
    | some ss' =>
      rw [hs1] at hset; cases hset
      have ih := setElem?_stripSlices_of_isV1 n s (by simpa using hlen) h hv1 hs1
      cases a0 <;> simp [stripSlices, Trusted.MirSemantics.setElem?, ih]

public theorem parseLocalsV2_sound :
    ∀ {mirs : List MirTy} {as : List ATy},
      parseLocalsV2 mirs = some as →
      mirs = as.map ATy.toMirTy ∧ (∀ a, a ∈ as → a.wf ∧ a.isV2Slice = true)
  | [], as, h => by cases h; exact ⟨rfl, fun _ hm => by cases hm⟩
  | ty :: rest, as, h => by
    dsimp only [parseLocalsV2] at h
    cases ho : ATy.ofMirTy ty with
    | none => rw [ho] at h; cases h
    | some a =>
      cases hp : parseLocalsV2 rest with
      | none => rw [ho, hp] at h; cases h
      | some tl =>
        rw [ho, hp] at h; dsimp only at h
        by_cases hv : a.isV2Slice = true
        · rw [ite_eq_left hv] at h; cases h
          have ⟨htm, hwf⟩ := ATy.ofMirTy_sound ho
          have ⟨hrestM, hrestW⟩ := parseLocalsV2_sound hp
          refine ⟨by simp [htm, hrestM], fun x hx => ?_⟩
          cases List.mem_cons.mp hx with
          | inl hx => subst hx; exact ⟨hwf, hv⟩
          | inr hx => exact hrestW x hx
        · rw [ite_eq_right hv] at h; cases h

private theorem evalConstScalarV2_eq_V1 {bodyLocals : List MirTy} (a : ATy) (bits : BitVec 128)
    (slots : List LocalSlot) (mem : MemoryState) :
    evalOperandToSlotV2 bodyLocals slots mem (.constant ⟨a.toMirTy, .scalar bits⟩) =
    (match evalConstLit a.toMirTy (.scalar bits) with
      | .ok v => .ok (a.toMirTy, some v, slots, mem)
      | .error k => .error k) := by
  cases a <;> rfl

private theorem evalConstZeroSizedV2_eq_V1 {bodyLocals : List MirTy} (a : ATy)
    (slots : List LocalSlot) (mem : MemoryState) :
    evalOperandToSlotV2 bodyLocals slots mem (.constant ⟨a.toMirTy, .zeroSized⟩) =
    (match evalConstLit a.toMirTy .zeroSized with
      | .ok v => .ok (a.toMirTy, some v, slots, mem)
      | .error k => .error k) := by
  cases a <;> rfl

public theorem evalOperandAVal_soundV2 {layout : AllocLayout} {locals : List ATy}
    (hwfLocs : ∀ a, a ∈ locals → a.wf)
    {slots slots' : List LocalSlot} {mem mem' : MemoryState}
    {env : AEnv QVal locals} (henv : EnvRelV2 layout locals slots env)
    {opnd : Operand} (hsupp : opndSupportedV2 opnd = true)
    {srcTy : MirTy} {optV : Option MVal}
    (heval : evalOperandToSlotV2 (locals.map ATy.toMirTy) slots mem opnd =
      .ok (srcTy, optV, slots', mem')) :
    ∃ (a : ATy) (av : AVal QVal a),
      a.wf ∧ srcTy = a.toMirTy ∧
      evalOperandAVal env opnd = some ⟨a, av⟩ ∧
      (∀ v, optV = some v → AValRelV2 layout a v av) ∧
      EnvRelV2 layout locals slots' env ∧
      mem' = mem := by
  cases opnd with
  | copy p =>
    dsimp only [opndSupportedV2] at hsupp
    have hpEmpty : p.projection = [] := List.isEmpty_iff.mp hsupp
    dsimp only [evalOperandToSlotV2, readPlaceV2] at heval
    have hg := envRelV2_get? p.localId henv
    cases h1 : Trusted.MirSemantics.getElem? (locals.map ATy.toMirTy) p.localId <;>
    cases h2 : Trusted.MirSemantics.getElem? slots p.localId <;>
    cases h3 : AEnv.get? env p.localId <;>
    simp only [h1, h2, h3] at hg heval <;>
    first | (cases heval; done) | (cases hg; done) | skip
    · rename_i ty s pair
      rcases pair with ⟨a, av⟩
      rcases hg with ⟨rfl, hamem, hsrel⟩
      have hawf := hwfLocs a hamem
      rw [hpEmpty] at heval
      cases s with
      | dead => dsimp only at heval; cases heval
      | indirect _ | partialTuple _ | movedEnumDiscr _ => exact False.elim hsrel
      | immediate ov =>
        dsimp only at heval
        by_cases hsup : (!isSupportedV2LocalTy a.toMirTy) = true
        · rw [ite_eq_left hsup] at heval; cases heval
        · rw [ite_eq_right hsup] at heval
          dsimp only [evalOperandAVal]
          rw [hpEmpty]; simp only [List.isEmpty_nil, ↓reduceIte, h3]
          simp only [Bool.false_eq_true, ↓reduceIte, Except.ok.injEq, Prod.mk.injEq] at heval
          rcases heval with ⟨rfl, rfl, rfl, rfl⟩
          refine ⟨a, av, hawf, rfl, rfl, fun v hv => ?_, henv, rfl⟩
          subst hv; exact hsrel
  | move p =>
    dsimp only [opndSupportedV2] at hsupp
    have hpEmpty : p.projection = [] := List.isEmpty_iff.mp hsupp
    dsimp only [evalOperandToSlotV2, readPlaceV2] at heval
    have hg := envRelV2_get? p.localId henv
    cases h1 : Trusted.MirSemantics.getElem? (locals.map ATy.toMirTy) p.localId <;>
    cases h2 : Trusted.MirSemantics.getElem? slots p.localId <;>
    cases h3 : AEnv.get? env p.localId <;>
    simp only [h1, h2, h3] at hg heval <;>
    first | (cases heval; done) | (cases hg; done) | skip
    · rename_i ty s pair
      rcases pair with ⟨a, av⟩
      rcases hg with ⟨rfl, hamem, hsrel⟩
      have hawf := hwfLocs a hamem
      rw [hpEmpty] at heval
      cases s with
      | dead => dsimp only at heval; cases heval
      | indirect _ | partialTuple _ | movedEnumDiscr _ => exact False.elim hsrel
      | immediate ov =>
        dsimp only at heval
        by_cases hsup : (!isSupportedV2LocalTy a.toMirTy) = true
        · rw [ite_eq_left hsup] at heval; cases heval
        · rw [ite_eq_right hsup] at heval
          dsimp only [evalOperandAVal]
          rw [hpEmpty]; simp only [List.isEmpty_nil, ↓reduceIte, h3]
          simp only [↓reduceIte] at heval
          cases hset : Trusted.MirSemantics.setElem? slots p.localId
              (liveUninitSlot a.toMirTy) with
          | none => rw [hset] at heval; cases heval
          | some sl1 =>
            rw [hset] at heval
            simp only [Except.ok.injEq, Prod.mk.injEq] at heval
            rcases heval with ⟨rfl, rfl, rfl, rfl⟩
            refine ⟨a, av, hawf, rfl, rfl, fun v hv => ?_, ?_, rfl⟩
            · subst hv; exact hsrel
            · refine envRelV2_deinit_slot p.localId henv hset (fun a' av' hg' => ?_)
              rw [h3] at hg'; cases hg'
              exact slotRelV2_liveUninit hawf av
  | constant c =>
    rcases c with ⟨cty, clit⟩
    dsimp only [opndSupportedV2] at hsupp
    dsimp only [evalOperandToSlotV2] at heval
    cases hct : ATy.ofMirTy cty with
    | none =>
      cases clit <;> rw [hct] at hsupp <;> cases hsupp
    | some a =>
      have ⟨htm, hawf⟩ := ATy.ofMirTy_sound hct
      have hv1 : a.isV1 = true := by
        cases clit <;> rw [hct] at hsupp <;> first | exact hsupp | cases hsupp
      have hc1 : evalConstLit cty clit = .ok (match optV with | some v => v | none => .unit) ∧
          optV.isSome = true ∧ cty = srcTy ∧ slots' = slots ∧ mem' = mem := by
        cases clit with
        | rodataBytes _ | rodataRef _ _ _ _ => rw [hct] at hsupp; cases hsupp
        | scalar bits =>
          have hs := evalConstScalarV2_eq_V1 (bodyLocals := locals.map ATy.toMirTy) a bits slots mem
          change evalOperandToSlotV2 (locals.map ATy.toMirTy) slots mem
              (.constant ⟨cty, .scalar bits⟩) = _ at heval
          rw [← htm, hs] at heval
          cases hc : evalConstLit a.toMirTy (.scalar bits) with
          | error _ => rw [hc] at heval; cases heval
          | ok v =>
            rw [hc] at heval; simp only [Except.ok.injEq, Prod.mk.injEq] at heval
            rcases heval with ⟨rfl, rfl, rfl, rfl⟩
            exact ⟨htm ▸ hc, rfl, htm.symm, rfl, rfl⟩
        | zeroSized =>
          have hz := evalConstZeroSizedV2_eq_V1 (bodyLocals := locals.map ATy.toMirTy) a slots mem
          change evalOperandToSlotV2 (locals.map ATy.toMirTy) slots mem
              (.constant ⟨cty, .zeroSized⟩) = _ at heval
          rw [← htm, hz] at heval
          cases hc : evalConstLit a.toMirTy .zeroSized with
          | error _ => rw [hc] at heval; cases heval
          | ok v =>
            rw [hc] at heval
            simp only [Except.ok.injEq, Prod.mk.injEq] at heval
            rcases heval with ⟨rfl, rfl, rfl, rfl⟩
            exact ⟨htm ▸ hc, rfl, htm.symm, rfl, rfl⟩
      rcases hc1 with ⟨hcl, hsome, htyEq, rfl, rfl⟩
      cases optV with
      | none => cases hsome
      | some v =>
        dsimp only at hcl
        obtain ⟨av, hev, hrel⟩ := evalConstAVal_sound (c := ⟨cty, clit⟩) hct hv1 hcl
        refine ⟨a, av, hawf, htyEq.symm.trans htm.symm, hev, fun v' hv' => ?_, henv, rfl⟩
        cases hv'
        rw [aValRelV2_eq_aValRelV1 hv1]
        exact hrel

/-- Bridge `evalOperandToSlotV2` on a non-slice operand to V1's `evalOperandToSlot`
over `stripSlices locals slots`. -/
private theorem evalOperandToSlotV2_to_V1 {layout : AllocLayout} {locals : List ATy}
    (hwfLocs : ∀ a, a ∈ locals → a.wf)
    {slots slots' : List LocalSlot} {mem mem' : MemoryState}
    {env : AEnv QVal locals} (henv : EnvRelV2 layout locals slots env)
    {opnd : Operand} (hsupp : opndSupportedV2 opnd = true)
    (pred : MirTy → Bool)
    {srcTy : MirTy} {optV : Option MVal}
    (hpred : pred srcTy = true)
    (hnoSlice : ∀ m ew es, srcTy ≠ .ref m (.slice (.int ew es)))
    (heval : evalOperandToSlotV2 (locals.map ATy.toMirTy) slots mem opnd =
      .ok (srcTy, optV, slots', mem')) :
    evalOperandToSlot (locals.map ATy.toMirTy) (stripSlices locals slots) mem pred opnd =
      .ok (srcTy, optV, stripSlices locals slots', mem') ∧
    EnvRelV2 layout locals slots' env ∧ mem' = mem := by
  have hlen : locals.length = slots.length := envRelV2_len henv
  cases opnd with
  | copy p =>
    dsimp only [opndSupportedV2] at hsupp
    have hpEmpty : p.projection = [] := List.isEmpty_iff.mp hsupp
    dsimp only [evalOperandToSlotV2, readPlaceV2] at heval
    have hg := envRelV2_get? p.localId henv
    cases h1 : Trusted.MirSemantics.getElem? (locals.map ATy.toMirTy) p.localId <;>
    cases h2 : Trusted.MirSemantics.getElem? slots p.localId <;>
    cases h3 : AEnv.get? env p.localId <;>
    simp only [h1, h2, h3] at hg heval <;>
    first | (cases heval; done) | (cases hg; done) | skip
    · rename_i ty s pair
      rcases pair with ⟨a, av⟩
      rcases hg with ⟨rfl, _, hsrel⟩
      rw [hpEmpty] at heval
      cases s with
      | dead => dsimp only at heval; cases heval
      | indirect _ | partialTuple _ | movedEnumDiscr _ => exact False.elim hsrel
      | immediate ov =>
        dsimp only at heval
        by_cases hsup : (!isSupportedV2LocalTy a.toMirTy) = true
        · rw [ite_eq_left hsup] at heval; cases heval
        · rw [ite_eq_right hsup] at heval
          have hgetL : Trusted.MirSemantics.getElem? locals p.localId = some a := by
            have hgo : ∀ {ls : List ATy} {e : AEnv QVal ls} {i : Nat},
                AEnv.get? e i = some ⟨a, av⟩ → Trusted.MirSemantics.getElem? ls i = some a := by
              intro ls
              induction ls with
              | nil => intro _ _ h; cases h
              | cons b bs ih =>
                intro (_, er) i h
                cases i with | zero => cases h; rfl | succ k => exact ih h
            exact hgo h3
          simp only [Bool.false_eq_true, ↓reduceIte, Except.ok.injEq, Prod.mk.injEq] at heval
          rcases heval with ⟨rfl, rfl, rfl, rfl⟩
          have hv1 : a.isV1 = true := by
            cases a with
            | sliceRef m ew es _ => exact absurd rfl (hnoSlice m ew es)
            | _ => rfl
          have hstrip := getElem?_stripSlices_of_isV1 p.localId hlen hgetL hv1
          refine ⟨?_, henv, rfl⟩
          dsimp only [evalOperandToSlot]
          rw [hpEmpty]; dsimp only [List.isEmpty]
          rw [h1, hstrip, h2]; simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  | move p =>
    dsimp only [opndSupportedV2] at hsupp
    have hpEmpty : p.projection = [] := List.isEmpty_iff.mp hsupp
    dsimp only [evalOperandToSlotV2, readPlaceV2] at heval
    have hg := envRelV2_get? p.localId henv
    cases h1 : Trusted.MirSemantics.getElem? (locals.map ATy.toMirTy) p.localId <;>
    cases h2 : Trusted.MirSemantics.getElem? slots p.localId <;>
    cases h3 : AEnv.get? env p.localId <;>
    simp only [h1, h2, h3] at hg heval <;>
    first | (cases heval; done) | (cases hg; done) | skip
    · rename_i ty s pair
      rcases pair with ⟨a, av⟩
      rcases hg with ⟨rfl, hamem, hsrel⟩
      rw [hpEmpty] at heval
      cases s with
      | dead => dsimp only at heval; cases heval
      | indirect _ | partialTuple _ | movedEnumDiscr _ => exact False.elim hsrel
      | immediate ov =>
        dsimp only at heval
        by_cases hsup : (!isSupportedV2LocalTy a.toMirTy) = true
        · rw [ite_eq_left hsup] at heval; cases heval
        · rw [ite_eq_right hsup] at heval
          have hgetL : Trusted.MirSemantics.getElem? locals p.localId = some a := by
            have hgo : ∀ {ls : List ATy} {e : AEnv QVal ls} {i : Nat},
                AEnv.get? e i = some ⟨a, av⟩ → Trusted.MirSemantics.getElem? ls i = some a := by
              intro ls
              induction ls with
              | nil => intro _ _ h; cases h
              | cons b bs ih =>
                intro (_, er) i h
                cases i with | zero => cases h; rfl | succ k => exact ih h
            exact hgo h3
          simp only [↓reduceIte] at heval
          cases hset : Trusted.MirSemantics.setElem? slots p.localId
              (liveUninitSlot a.toMirTy) with
          | none => rw [hset] at heval; cases heval
          | some sl1 =>
            rw [hset] at heval
            simp only [Except.ok.injEq, Prod.mk.injEq] at heval
            rcases heval with ⟨rfl, rfl, rfl, rfl⟩
            have hv1 : a.isV1 = true := by
              cases a with
              | sliceRef m ew es _ => exact absurd rfl (hnoSlice m ew es)
              | _ => rfl
            have hstrip := getElem?_stripSlices_of_isV1 p.localId hlen hgetL hv1
            have hsetS := setElem?_stripSlices_of_isV1 p.localId
              (liveUninitSlot a.toMirTy) hlen hgetL hv1 hset
            refine ⟨?_, ?_, rfl⟩
            · dsimp only [evalOperandToSlot]
              rw [hpEmpty]; dsimp only [List.isEmpty]
              rw [h1, hstrip, h2]; simp only [Bool.not_true, Bool.false_eq_true,
                ↓reduceIte, hsetS]
            · refine envRelV2_deinit_slot p.localId henv hset (fun a' av' hg' => ?_)
              rw [h3] at hg'; cases hg'
              exact slotRelV2_liveUninit (hwfLocs a hamem) av
  | constant c =>
    rcases c with ⟨cty, clit⟩
    dsimp only [opndSupportedV2] at hsupp
    dsimp only [evalOperandToSlotV2] at heval
    cases hct : ATy.ofMirTy cty with
    | none =>
      cases clit <;> rw [hct] at hsupp <;> cases hsupp
    | some a =>
      have ⟨htm, _⟩ := ATy.ofMirTy_sound hct
      have hc1 : evalConstLit cty clit = .ok (match optV with | some v => v | none => .unit) ∧
          optV.isSome = true ∧ cty = srcTy ∧ slots' = slots ∧ mem' = mem := by
        cases clit with
        | rodataBytes _ | rodataRef _ _ _ _ => rw [hct] at hsupp; cases hsupp
        | scalar bits =>
          have hs := evalConstScalarV2_eq_V1 (bodyLocals := locals.map ATy.toMirTy) a bits slots mem
          change evalOperandToSlotV2 (locals.map ATy.toMirTy) slots mem
              (.constant ⟨cty, .scalar bits⟩) = _ at heval
          rw [← htm, hs] at heval
          cases hc : evalConstLit a.toMirTy (.scalar bits) with
          | error _ => rw [hc] at heval; cases heval
          | ok v =>
            rw [hc] at heval; simp only [Except.ok.injEq, Prod.mk.injEq] at heval
            rcases heval with ⟨rfl, rfl, rfl, rfl⟩
            exact ⟨htm ▸ hc, rfl, htm.symm, rfl, rfl⟩
        | zeroSized =>
          have hz := evalConstZeroSizedV2_eq_V1 (bodyLocals := locals.map ATy.toMirTy) a slots mem
          change evalOperandToSlotV2 (locals.map ATy.toMirTy) slots mem
              (.constant ⟨cty, .zeroSized⟩) = _ at heval
          rw [← htm, hz] at heval
          cases hc : evalConstLit a.toMirTy .zeroSized with
          | error _ => rw [hc] at heval; cases heval
          | ok v =>
            rw [hc] at heval
            simp only [Except.ok.injEq, Prod.mk.injEq] at heval
            rcases heval with ⟨rfl, rfl, rfl, rfl⟩
            exact ⟨htm ▸ hc, rfl, htm.symm, rfl, rfl⟩
      rcases hc1 with ⟨hcl, hsome, htyEq, rfl, rfl⟩
      cases optV with
      | none => cases hsome
      | some v =>
        dsimp only at hcl
        refine ⟨?_, henv, rfl⟩
        dsimp only [evalOperandToSlot]
        subst htyEq
        rw [hcl]

private theorem evalPrimitiveOperandV2_to_V1 {layout : AllocLayout} {locals : List ATy}
    (hwfLocs : ∀ a, a ∈ locals → a.wf)
    {slots slots' : List LocalSlot} {mem mem' : MemoryState}
    {env : AEnv QVal locals} (henv : EnvRelV2 layout locals slots env)
    {opnd : Operand} (hsupp : opndSupportedV2 opnd = true)
    {v : MVal}
    (heval : evalPrimitiveOperandV2 (locals.map ATy.toMirTy) slots mem opnd =
      .ok (v, slots', mem')) :
    evalPrimitiveOperand (locals.map ATy.toMirTy) (stripSlices locals slots) mem opnd =
      .ok (v, stripSlices locals slots', mem') ∧
    EnvRelV2 layout locals slots' env ∧ mem' = mem := by
  dsimp only [evalPrimitiveOperandV2] at heval
  cases hs : evalOperandToSlotV2 (locals.map ATy.toMirTy) slots mem opnd with
  | error _ => rw [hs] at heval; cases heval
  | ok tup =>
    rcases tup with ⟨ty, optV, sl1, mem1⟩
    rw [hs] at heval; dsimp only at heval
    by_cases hp : isPrimitiveReadableTy ty = true
    · simp only [hp, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at heval
      cases optV with
      | none => cases heval
      | some v0 =>
        simp only [Except.ok.injEq, Prod.mk.injEq] at heval
        rcases heval with ⟨rfl, rfl, rfl⟩
        have hnoS : ∀ m ew es, ty ≠ .ref m (.slice (.int ew es)) := by
          intro m ew es h; subst h; cases hp
        obtain ⟨hs1, henv1, hmem1⟩ :=
          evalOperandToSlotV2_to_V1 hwfLocs henv hsupp isPrimitiveReadableTy hp hnoS hs
        refine ⟨?_, henv1, hmem1⟩
        dsimp only [evalPrimitiveOperand]
        rw [hs1]; simp only [hp, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    · simp only [hp, Bool.not_false, ↓reduceIte] at heval; cases heval

/-! ## 4. Profile v2 Statement, Terminator & Body Soundness (`<= std3`) -/

public theorem emitSliceAddr_wp {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {base : BitVec 64} {pOff idx eb : Nat}
    {ptr idxV : Arg QVal i64}
    (hptr : ptr.val = base + BitVec.ofNat 64 pOff)
    (hidx : idxV.val = BitVec.ofNat 64 idx)
    {k : Arg QVal i64 → Expr QVal Cont rs}
    (hk : ∀ addr : Arg QVal i64,
      addr.val = base + BitVec.ofNat 64 (pOff + idx * eb) → wp Γ Q X (k addr) m) :
    wp Γ Q X (emitSliceAddr ptr eb idxV k) m := by
  unfold emitSliceAddr letOp2
  dsimp only [wp, Op.wp, OpCode.wp, vals]
  refine hk _ ?_
  change ptr.val + idxV.val * BitVec.ofNat 64 eb = _
  rw [hptr, hidx, ← BitVec.ofNat_mul, BitVec.add_assoc, ← BitVec.ofNat_add]

private theorem checkValV2_implies_checkVal {a : ATy} (hv1 : a.isV1 = true)
    {v : MVal} (h : checkValV2 v a.toMirTy = true) :
    checkVal v a.toMirTy = true := by
  cases a with
  | sliceRef _ _ _ _ => cases hv1
  | unit =>
    cases v <;> simp only [ATy.toMirTy, checkValV2, checkVal] at h ⊢ <;>
      first | rfl | cases h
  | bool =>
    cases v <;> simp only [ATy.toMirTy, checkValV2, checkVal] at h ⊢ <;>
      first | rfl | exact h | cases h
  | int _ _ _ =>
    cases v <;> simp only [ATy.toMirTy, checkValV2, checkVal] at h ⊢ <;>
      first | exact h | cases h
  | char =>
    cases v <;> simp only [ATy.toMirTy, checkValV2, checkVal] at h ⊢ <;>
      first | rfl | exact h | cases h
  | ordering =>
    cases v <;> simp only [ATy.toMirTy, checkValV2, checkVal] at h ⊢ <;>
      first | rfl | exact h | cases h
  | enumZst _ _ _ =>
    cases v <;> simp only [ATy.toMirTy, checkValV2, checkVal] at h ⊢ <;>
      first | exact h | cases h
  | enumScalar _ _ =>
    cases v <;> simp only [ATy.toMirTy, checkValV2, checkVal] at h ⊢ <;>
      first | exact h | cases h
  | ovPair w s _ =>
    dsimp only [ATy.toMirTy] at h ⊢
    cases v with
    | tuple vs =>
      cases vs with
      | nil => simp [checkValV2, checkValV2List] at h
      | cons v0 rest =>
        cases rest with
        | nil => simp [checkValV2, checkValV2List] at h
        | cons v1 rest2 =>
          cases rest2 with
          | cons _ _ => simp [checkValV2, checkValV2List] at h
          | nil =>
            simp only [checkValV2, checkValV2List, Bool.and_eq_true] at h
            cases v0 with
            | scalar sv =>
              cases v1 with
              | bool b =>
                dsimp only [checkValV2, checkVal, Val.ty?] at h ⊢
                by_cases hwf : sv.wf = true
                · rw [ite_eq_left hwf] at h ⊢
                  have hbw : sv.width = w ∧ sv.signed = s := by
                    have hb := h.1
                    dsimp only [MirTy.beq] at hb
                    simp only [Bool.and_eq_true, ← intWidthEq_eq_beq, intWidthEq_iff,
                      beq_iff_eq] at hb
                    exact hb
                  rcases hbw with ⟨rfl, rfl⟩
                  dsimp only [MirTy.beq, MirTy.beqList]
                  cases sv.width <;> cases sv.signed <;> rfl
                · rw [ite_eq_right hwf] at h; cases h.1
              | _ => simp only [checkValV2] at h; cases h.2.1
            | _ => simp only [checkValV2] at h; cases h.1
    | _ => simp [checkValV2] at h

private theorem ite_eq_ok_slicePtr {c : Bool} {a b : Except FaultKind MVal} {p : PtrVal}
    {u : UInt64} (h : (if c = true then a else b) = .ok (.slicePtr p u))
    (ha : a ≠ .ok (.slicePtr p u)) (hb : b ≠ .ok (.slicePtr p u)) : False := by
  by_cases hc : c = true
  · rw [ite_eq_left hc] at h; exact ha h
  · rw [ite_eq_right hc] at h; exact hb h

private theorem checkValV2_sliceRef_eq {r : MVal} {m : Mutability} {ew : IntWidth} {es : Bool}
    (hchk : checkValV2 r (.ref m (.slice (.int ew es))) = true) :
    ∃ p u, r = .slicePtr p u := by
  cases r with
  | slicePtr p u => exact ⟨p, u, rfl⟩
  | _ => simp [checkValV2, isUnsizedTy] at hchk

private theorem evalUnOp_not_sliceRef {op : UnOp} {v r : MVal} {m : Mutability}
    {ew : IntWidth} {es : Bool}
    (hu : evalUnOp op v = .ok r)
    (hchk : checkValV2 r (.ref m (.slice (.int ew es))) = true) : False := by
  obtain ⟨p, u, rfl⟩ := checkValV2_sliceRef_eq hchk
  cases op with
  | not =>
    cases v with
    | scalar sv =>
      dsimp only [evalUnOp] at hu
      cases ht : truncateScalar sv.width sv.signed (intNot (decodeScalar sv)) with
      | error _ => rw [ht] at hu; cases hu
      | ok pair => rw [ht] at hu; cases hu
    | _ => dsimp only [evalUnOp] at hu; cases hu
  | ptrMetadata => cases v <;> dsimp only [evalUnOp] at hu <;> cases hu
  | neg =>
    cases v with
    | scalar sv =>
      dsimp only [evalUnOp] at hu
      by_cases hs : sv.signed = true
      · rw [ite_eq_left hs] at hu
        cases ht : truncateScalar sv.width sv.signed (-decodeScalar sv) with
        | error _ => rw [ht] at hu; cases hu
        | ok pair => rw [ht] at hu; cases hu
      · rw [ite_eq_right hs] at hu; cases hu
    | _ => dsimp only [evalUnOp] at hu; cases hu

private theorem evalArithOp_not_slicePtr {op : BinOp} {w : IntWidth} {s : Bool} {l r : Int}
    {p : PtrVal} {u : UInt64} (h : evalArithOp op w s l r = .ok (.slicePtr p u)) : False := by
  unfold evalArithOp at h
  refine ite_eq_ok_slicePtr h (fun h1 => by cases h1) ?_
  intro h2
  refine ite_eq_ok_slicePtr h2 (fun h3 => by cases h3) ?_
  intro h4
  have htrunc : ∀ result : Int,
      ((match truncateScalar w s result with
      | .error k => .error k
      | .ok (val, lossy) =>
        let hostOverflow : Bool :=
          if s then decide (result < -(2 : Int) ^ 127) || decide (result ≥ (2 : Int) ^ 127)
          else decide (result < 0) || decide (result ≥ (2 : Int) ^ 128)
        if (hostOverflow || lossy) && op.isUnchecked then .error .undefined
        else if op.isOverflowing then .ok (.tuple [.scalar val, .bool (hostOverflow || lossy)])
        else .ok (.scalar val)) : Except FaultKind MVal) ≠ .ok (.slicePtr p u) := by
    intro result htr
    cases ht : truncateScalar w s result with
    | error _ => rw [ht] at htr; cases htr
    | ok pair =>
      rw [ht] at htr; dsimp only at htr
      refine ite_eq_ok_slicePtr htr (fun h5 => by cases h5) ?_
      intro h6
      exact ite_eq_ok_slicePtr h6 (fun h7 => by cases h7) (fun h8 => by cases h8)
  cases op <;> dsimp only at h4 <;> first | cases h4 | exact htrunc _ h4

private theorem evalShiftOp_not_slicePtr {op : BinOp} {w : IntWidth} {s : Bool} {l r : Int}
    {p : PtrVal} {u : UInt64} (h : evalShiftOp op w s l r = .ok (.slicePtr p u)) : False := by
  unfold evalShiftOp at h
  cases op <;> dsimp only at h <;> try cases h
  all_goals
    cases ht : truncateScalar w s _ with
    | error _ => rw [ht] at h; cases h
    | ok pair =>
      rw [ht] at h; dsimp only at h
      exact ite_eq_ok_slicePtr h (fun h1 => by cases h1) (fun h2 => by cases h2)

private theorem evalBinOp_not_sliceRef {op : BinOp} {vl vr r : MVal} {m : Mutability}
    {ew : IntWidth} {es : Bool}
    (hb : evalBinOp op vl vr = .ok r)
    (hchk : checkValV2 r (.ref m (.slice (.int ew es))) = true) : False := by
  obtain ⟨p, u, rfl⟩ := checkValV2_sliceRef_eq hchk
  cases vl with
  | scalar l =>
    cases vr with
    | scalar r =>
      dsimp only [evalBinOp] at hb
      by_cases hsh : op.isShift = true
      · rw [ite_eq_left hsh] at hb
        exact evalShiftOp_not_slicePtr hb
      · rw [ite_eq_right hsh] at hb
        by_cases hne : (!(IntWidth.beq l.width r.width && (l.signed == r.signed))) = true
        · rw [ite_eq_left hne] at hb; cases hb
        · rw [ite_eq_right hne] at hb
          cases op <;> dsimp only at hb <;> try cases hb
          all_goals exact evalArithOp_not_slicePtr hb
    | _ => dsimp only [evalBinOp] at hb; cases hb
  | bool _ =>
    cases vr with
    | bool _ => dsimp only [evalBinOp] at hb; cases op <;> dsimp only at hb <;> cases hb
    | _ => dsimp only [evalBinOp] at hb; cases hb
  | char _ =>
    cases vr with
    | char _ => dsimp only [evalBinOp] at hb; cases op <;> dsimp only at hb <;> cases hb
    | _ => dsimp only [evalBinOp] at hb; cases hb
  | _ => dsimp only [evalBinOp] at hb; cases hb

public theorem compileRvalueV2_fallback_wp {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {km : Mem 64} {layout : AllocLayout} {locals : List ATy}
    (hwfLocs : ∀ a, a ∈ locals → a.wf)
    {slots slots' : List LocalSlot} {am am' : MemoryState}
    {env : AEnv QVal locals} (henv : EnvRelV2 layout locals slots env)
    {dstTy : ATy} (hdwf : dstTy.wf) {rv : Rvalue}
    (hrv : (match rv with
      | .use o => opndSupportedV2 o
      | .binaryOp _ l r => opndSupportedV2 l && opndSupportedV2 r
      | .unaryOp .not o | .unaryOp .neg o => opndSupportedV2 o
      | .cast .intToInt o castTy =>
          opndSupportedV2 o && match ATy.ofMirTy castTy with | some a => a.isV1 | none => false
      | .discriminant p => p.projection.isEmpty
      | _ => false) = true)
    {val : MVal}
    (heval : evalRvalueV2 (locals.map ATy.toMirTy) slots am dstTy.toMirTy rv =
      .ok (val, slots', am'))
    (hchk : checkValV2 val dstTy.toMirTy = true)
    {k : AVal QVal dstTy → Expr QVal Cont rs}
    (hk : ∀ av', AValRelV2 layout dstTy val av' → wp Γ Q X (k av') km) :
    wp Γ Q X (compileRvalueV1 env dstTy rv k) km ∧
    EnvRelV2 layout locals slots' env ∧ am' = am := by
  have henv1 : EnvRelV1 locals (stripSlices locals slots) env := envRelV1_of_stripSlices henv
  cases rv with
  | use opnd =>
    dsimp only [evalRvalueV2] at heval
    cases hs : evalOperandToSlotV2 (locals.map ATy.toMirTy) slots am opnd with
    | error _ => rw [hs] at heval; cases heval
    | ok tup =>
      rcases tup with ⟨srcTy, optV, sl1, am1⟩
      rw [hs] at heval; dsimp only at heval
      by_cases hbeq : MirTy.beq srcTy dstTy.toMirTy = true
      · simp only [hbeq, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at heval
        cases optV with
        | none => cases heval
        | some v0 =>
          simp only [Except.ok.injEq, Prod.mk.injEq] at heval
          rcases heval with ⟨rfl, rfl, rfl⟩
          obtain ⟨a, av, hawf, htm, hevO, hrel, henv', hamEq⟩ :=
            evalOperandAVal_soundV2 hwfLocs henv hrv hs
          have haEq : a = dstTy := aty_eq_of_mirTy_beq hawf hdwf (htm ▸ hbeq)
          subst haEq
          refine ⟨?_, henv', hamEq⟩
          dsimp only [compileRvalueV1]
          rw [hevO]; dsimp only
          rw [dite_eq_left (ATy.beq_iff.mpr rfl)]
          exact hk av (hrel v0 rfl)
      · simp only [hbeq, Bool.not_false, ↓reduceIte] at heval; cases heval
  | unaryOp uop opnd =>
    cases uop with
    | ptrMetadata => cases hrv
    | not =>
      dsimp only [evalRvalueV2] at heval
      cases hp : evalPrimitiveOperandV2 (locals.map ATy.toMirTy) slots am opnd with
      | error _ => rw [hp] at heval; cases heval
      | ok tup =>
        rcases tup with ⟨v0, sl1, am1⟩
        rw [hp] at heval; dsimp only at heval
        cases hu : evalUnOp .not v0 with
        | error _ => rw [hu] at heval; cases heval
        | ok r0 =>
          rw [hu] at heval; simp only [Except.ok.injEq, Prod.mk.injEq] at heval
          rcases heval with ⟨rfl, rfl, rfl⟩
          have hv1 : dstTy.isV1 = true := by
            cases dstTy with
            | sliceRef _ _ _ _ => exact False.elim (evalUnOp_not_sliceRef hu hchk)
            | _ => rfl
          obtain ⟨hp1, henv1', hamEq⟩ := evalPrimitiveOperandV2_to_V1 hwfLocs henv hrv hp
          have hevV1 : evalRvalue (locals.map ATy.toMirTy) (stripSlices locals slots) am
              dstTy.toMirTy (.unaryOp .not opnd) = .ok (r0, stripSlices locals sl1, am1) := by
            dsimp only [evalRvalue]; rw [hp1]; dsimp only; rw [hu]
          have ⟨hwp, _, _⟩ := compileRvalueV1_wp hwfLocs henv1 hdwf (opndSupportedV2_implies_V1 hrv)
            hevV1 (checkValV2_implies_checkVal hv1 hchk)
            (fun av' hr' => hk av' (by rw [aValRelV2_eq_aValRelV1 hv1]; exact hr'))
          exact ⟨hwp, henv1', hamEq⟩
    | neg =>
      dsimp only [evalRvalueV2] at heval
      cases hp : evalPrimitiveOperandV2 (locals.map ATy.toMirTy) slots am opnd with
      | error _ => rw [hp] at heval; cases heval
      | ok tup =>
        rcases tup with ⟨v0, sl1, am1⟩
        rw [hp] at heval; dsimp only at heval
        cases hu : evalUnOp .neg v0 with
        | error _ => rw [hu] at heval; cases heval
        | ok r0 =>
          rw [hu] at heval; simp only [Except.ok.injEq, Prod.mk.injEq] at heval
          rcases heval with ⟨rfl, rfl, rfl⟩
          have hv1 : dstTy.isV1 = true := by
            cases dstTy with
            | sliceRef _ _ _ _ => exact False.elim (evalUnOp_not_sliceRef hu hchk)
            | _ => rfl
          obtain ⟨hp1, henv1', hamEq⟩ := evalPrimitiveOperandV2_to_V1 hwfLocs henv hrv hp
          have hevV1 : evalRvalue (locals.map ATy.toMirTy) (stripSlices locals slots) am
              dstTy.toMirTy (.unaryOp .neg opnd) = .ok (r0, stripSlices locals sl1, am1) := by
            dsimp only [evalRvalue]; rw [hp1]; dsimp only; rw [hu]
          have ⟨hwp, _, _⟩ := compileRvalueV1_wp hwfLocs henv1 hdwf (opndSupportedV2_implies_V1 hrv)
            hevV1 (checkValV2_implies_checkVal hv1 hchk)
            (fun av' hr' => hk av' (by rw [aValRelV2_eq_aValRelV1 hv1]; exact hr'))
          exact ⟨hwp, henv1', hamEq⟩
  | binaryOp op lhs rhs =>
    simp only [Bool.and_eq_true] at hrv
    by_cases hoff : op = .offset
    · subst hoff
      -- `.offset` requires a raw pointer operand; our fragment has no raw pointers.
      dsimp only [evalRvalueV2] at heval
      cases hs : evalOperandToSlotV2 (locals.map ATy.toMirTy) slots am lhs with
      | error _ => rw [hs] at heval; cases heval
      | ok tup =>
        rcases tup with ⟨lTy, optL, sl1, am1⟩
        rw [hs] at heval; dsimp only at heval
        obtain ⟨a, _, _, htm, _, _, _, _⟩ := evalOperandAVal_soundV2 hwfLocs henv hrv.1 hs
        cases optL with
        | none => cases heval
        | some vL =>
          cases vL <;> dsimp only at heval <;> try cases heval
          cases a <;> cases htm <;> cases heval
    · have hevBin : evalRvalueV2 (locals.map ATy.toMirTy) slots am dstTy.toMirTy
          (.binaryOp op lhs rhs) =
          (match evalPrimitiveOperandV2 (locals.map ATy.toMirTy) slots am lhs with
          | .error k => .error k
          | .ok (lVal, locals1, mem1) =>
            match evalPrimitiveOperandV2 (locals.map ATy.toMirTy) locals1 mem1 rhs with
            | .error k => .error k
            | .ok (rVal, locals2, mem2) =>
              match evalBinOp op lVal rVal with
              | .error k => .error k
              | .ok res => .ok (res, locals2, mem2)) := by
        cases op <;> first | exact absurd rfl hoff | rfl
      rw [hevBin] at heval
      cases hl : evalPrimitiveOperandV2 (locals.map ATy.toMirTy) slots am lhs with
      | error _ => rw [hl] at heval; cases heval
      | ok tupl =>
        rcases tupl with ⟨vl, sl1, am1⟩
        rw [hl] at heval; dsimp only at heval
        cases hr : evalPrimitiveOperandV2 (locals.map ATy.toMirTy) sl1 am1 rhs with
        | error _ => rw [hr] at heval; cases heval
        | ok tupr =>
          rcases tupr with ⟨vr, sl2, am2⟩
          rw [hr] at heval; dsimp only at heval
          cases hb : evalBinOp op vl vr with
          | error _ => rw [hb] at heval; cases heval
          | ok r0 =>
            rw [hb] at heval; simp only [Except.ok.injEq, Prod.mk.injEq] at heval
            rcases heval with ⟨rfl, rfl, rfl⟩
            have hv1 : dstTy.isV1 = true := by
              cases dstTy with
              | sliceRef _ _ _ _ => exact False.elim (evalBinOp_not_sliceRef hb hchk)
              | _ => rfl
            obtain ⟨hl1, henv1', ham1⟩ := evalPrimitiveOperandV2_to_V1 hwfLocs henv hrv.1 hl
            obtain ⟨hr1, henv2', ham2⟩ := evalPrimitiveOperandV2_to_V1 hwfLocs henv1' hrv.2 hr
            have hevV1 : evalRvalue (locals.map ATy.toMirTy) (stripSlices locals slots) am
                dstTy.toMirTy (.binaryOp op lhs rhs) = .ok (r0, stripSlices locals sl2, am2) := by
              dsimp only [evalRvalue]; rw [hl1]; dsimp only; rw [hr1]; dsimp only; rw [hb]
            have ⟨hwp, _, _⟩ := compileRvalueV1_wp hwfLocs henv1 hdwf
              (by exact ⟨opndSupportedV2_implies_V1 hrv.1, opndSupportedV2_implies_V1 hrv.2⟩) hevV1
              (checkValV2_implies_checkVal hv1 hchk)
              (fun av' hr' => hk av' (by rw [aValRelV2_eq_aValRelV1 hv1]; exact hr'))
            exact ⟨hwp, henv2', ham2.trans ham1⟩
  | cast ck opnd castTy =>
    cases ck with
    | intToInt =>
      simp only [Bool.and_eq_true] at hrv
      cases hct : ATy.ofMirTy castTy with
      | none => rw [hct] at hrv; cases hrv.2
      | some cTy =>
        rw [hct] at hrv
        have ⟨hctm, hctwf⟩ := ATy.ofMirTy_sound hct
        dsimp only [evalRvalueV2] at heval
        cases hs : evalOperandToSlotV2 (locals.map ATy.toMirTy) slots am opnd with
        | error _ => rw [hs] at heval; cases heval
        | ok tup =>
          rcases tup with ⟨srcTy, optV, sl1, am1⟩
          rw [hs] at heval; dsimp only at heval
          by_cases hok : (!isIntLikeTy srcTy || !MirTy.beq dstTy.toMirTy castTy) = true
          · rw [ite_eq_left hok] at heval; cases heval
          · rw [ite_eq_right hok] at heval
            simp only [Bool.or_eq_true, Bool.not_eq_true', not_or] at hok
            have hil : isIntLikeTy srcTy = true := by
              cases h : isIntLikeTy srcTy <;> simp [h] at hok; rfl
            have hdb : MirTy.beq dstTy.toMirTy castTy = true := by
              cases h : MirTy.beq dstTy.toMirTy castTy <;> simp [h] at hok; rfl
            have hcEq : dstTy = cTy := aty_eq_of_mirTy_beq hdwf hctwf (hctm ▸ hdb)
            subst hcEq
            cases optV with
            | none => cases heval
            | some v0 =>
              dsimp only at heval
              cases hc : evalIntToIntCast v0 castTy with
              | error _ => rw [hc] at heval; cases heval
              | ok r0 =>
                rw [hc] at heval; simp only [Except.ok.injEq, Prod.mk.injEq] at heval
                rcases heval with ⟨rfl, rfl, rfl⟩
                have hnoS : ∀ m ew es, srcTy ≠ .ref m (.slice (.int ew es)) := by
                  intro m ew es h; subst h; cases hil
                obtain ⟨hs1, henv1', ham1⟩ :=
                  evalOperandToSlotV2_to_V1 hwfLocs henv hrv.1 isIntLikeTy hil hnoS hs
                have hevV1 : evalRvalue (locals.map ATy.toMirTy) (stripSlices locals slots) am
                    dstTy.toMirTy (.cast .intToInt opnd castTy) =
                    .ok (r0, stripSlices locals sl1, am1) := by
                  dsimp only [evalRvalue]; rw [hs1]; dsimp only
                  simp only [hil, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hc]
                have ⟨hwp, _, _⟩ := compileRvalueV1_wp hwfLocs henv1 hdwf
                  (by exact ⟨opndSupportedV2_implies_V1 hrv.1, dstTy, hct, hrv.2⟩) hevV1
                  (checkValV2_implies_checkVal hrv.2 hchk)
                  (fun av' hr' => hk av' (by rw [aValRelV2_eq_aValRelV1 hrv.2]; exact hr'))
                exact ⟨hwp, henv1', ham1⟩
    | _ => cases hrv
  | discriminant place =>
    have hpEmpty : place.projection = [] := List.isEmpty_iff.mp hrv
    dsimp only [evalRvalueV2] at heval
    rw [hpEmpty] at heval; simp only [List.isEmpty_nil, Bool.not_true, Bool.false_eq_true,
      ↓reduceIte] at heval
    have hg := envRelV2_get? place.localId henv
    cases h1 : Trusted.MirSemantics.getElem? (locals.map ATy.toMirTy) place.localId <;>
    cases h2 : Trusted.MirSemantics.getElem? slots place.localId <;>
    cases h3 : AEnv.get? env place.localId <;>
    simp only [h1, h2, h3] at hg heval <;>
    first | (cases heval; done) | (cases hg; done) | skip
    · rename_i srcTy s pair
      rcases pair with ⟨a, av⟩
      rcases hg with ⟨rfl, _, hsrel⟩
      cases s with
      | dead | indirect _ | partialTuple _ | movedEnumDiscr _ =>
        first | cases heval | cases hsrel
      | immediate optV =>
        have hgetL : Trusted.MirSemantics.getElem? locals place.localId = some a := by
          have hgo : ∀ {ls : List ATy} {e : AEnv QVal ls} {i : Nat},
              AEnv.get? e i = some ⟨a, av⟩ →
              Trusted.MirSemantics.getElem? ls i = some a := by
            intro ls
            induction ls with
            | nil => intro _ _ h; cases h
            | cons b bs ih =>
              intro (_, er) i h
              cases i with | zero => cases h; rfl | succ k => exact ih h
          exact hgo h3
        have hv1Src : a.isV1 = true := by
          cases a <;> first | rfl | (dsimp only [ATy.toMirTy] at heval; cases heval)
        have hstrip := getElem?_stripSlices_of_isV1 place.localId (envRelV2_len henv) hgetL hv1Src
        have hdiscr : dstTy.isV1 = true ∧ slots' = slots ∧ am' = am ∧
            evalRvalue (locals.map ATy.toMirTy) (stripSlices locals slots) am
              dstTy.toMirTy (.discriminant place) =
              .ok (val, stripSlices locals slots, am) := by
          cases a with
          | ordering =>
            change (if (!dstTy.toMirTy.beq (.int .i8 true)) = true then .error .unsupported
              else evalOrderingDiscriminantOfVal optV slots am) = .ok (val, slots', am') at heval
            by_cases hmb : (!MirTy.beq dstTy.toMirTy (.int .i8 true)) = true
            · rw [ite_eq_left hmb] at heval; cases heval
            · rw [ite_eq_right hmb] at heval
              have hdst1 : dstTy.isV1 = true := by
                cases dstTy with
                | sliceRef _ _ _ _ => exact absurd rfl hmb
                | _ => rfl
              cases optV with
              | none => cases heval
              | some ov =>
                cases ov with
                | ordering ord =>
                  dsimp only [evalOrderingDiscriminantOfVal] at heval
                  cases heval
                  refine ⟨hdst1, rfl, rfl, ?_⟩
                  dsimp only [evalRvalue]
                  rw [hpEmpty]; simp only [List.isEmpty_nil, Bool.not_true, Bool.false_eq_true,
                    ↓reduceIte, h1, hstrip, h2]
                  rfl
                | _ => dsimp only [evalOrderingDiscriminantOfVal] at heval; cases heval
          | enumZst ety _ _ | enumScalar ety _ =>
            change (if (!dstTy.toMirTy.beq (.int ety.discrWidth ety.discrSigned)) = true then
                .error .unsupported
              else evalDiscriminantOfVal ety optV slots am) = .ok (val, slots', am') at heval
            by_cases hmb : (!MirTy.beq dstTy.toMirTy (.int ety.discrWidth ety.discrSigned)) = true
            · rw [ite_eq_left hmb] at heval; cases heval
            · rw [ite_eq_right hmb] at heval
              have hdst1 : dstTy.isV1 = true := by
                cases dstTy with
                | sliceRef _ _ _ _ => exact absurd rfl hmb
                | _ => rfl
              have hdiscRes : slots' = slots ∧ am' = am ∧
                  evalDiscriminantOfVal ety optV (stripSlices locals slots) am =
                    .ok (val, stripSlices locals slots, am) := by
                have hgo : ∀ (tr : EnumTagRepr) (ov : Option MVal),
                    ((match tr, ov with
                    | .zeroSized, none =>
                      match Trusted.MirSemantics.getElem? ety.discriminants 0 with
                      | some disc =>
                        .ok (.scalar ⟨ety.discrWidth, ety.discrSigned,
                          truncateBits ety.discrWidth (BitVec.ofNat 128 disc)⟩, slots, am)
                      | none => .error .unsupported
                    | .zeroSized, some (.enumVal ety' v) =>
                      if EnumTy.beq ety ety' && Nat.beq v 0 then
                        match Trusted.MirSemantics.getElem? ety.discriminants 0 with
                        | some disc =>
                          .ok (.scalar ⟨ety.discrWidth, ety.discrSigned,
                            truncateBits ety.discrWidth (BitVec.ofNat 128 disc)⟩, slots, am)
                        | none => .error .unsupported
                      else .error .unsupported
                    | .zeroSized, some _ => .error .unsupported
                    | .scalar _ _, none => .error .undefined
                    | .scalar _ _, some (.enumVal ety' v) =>
                      if EnumTy.beq ety ety' && Nat.blt v ety.discriminants.length then
                        match Trusted.MirSemantics.getElem? ety.discriminants v with
                        | some disc =>
                          .ok (.scalar ⟨ety.discrWidth, ety.discrSigned,
                            truncateBits ety.discrWidth (BitVec.ofNat 128 disc)⟩, slots, am)
                        | none => .error .unsupported
                      else .error .unsupported
                    | .scalar _ _, some _ => .error .unsupported) :
                      Except FaultKind (MVal × List LocalSlot × MemoryState)) =
                      .ok (val, slots', am') →
                    slots' = slots ∧ am' = am ∧
                    ((match tr, ov with
                    | .zeroSized, none =>
                      match Trusted.MirSemantics.getElem? ety.discriminants 0 with
                      | some disc =>
                        .ok (.scalar ⟨ety.discrWidth, ety.discrSigned,
                          truncateBits ety.discrWidth (BitVec.ofNat 128 disc)⟩,
                          stripSlices locals slots, am)
                      | none => .error .unsupported
                    | .zeroSized, some (.enumVal ety' v) =>
                      if EnumTy.beq ety ety' && Nat.beq v 0 then
                        match Trusted.MirSemantics.getElem? ety.discriminants 0 with
                        | some disc =>
                          .ok (.scalar ⟨ety.discrWidth, ety.discrSigned,
                            truncateBits ety.discrWidth (BitVec.ofNat 128 disc)⟩,
                            stripSlices locals slots, am)
                        | none => .error .unsupported
                      else .error .unsupported
                    | .zeroSized, some _ => .error .unsupported
                    | .scalar _ _, none => .error .undefined
                    | .scalar _ _, some (.enumVal ety' v) =>
                      if EnumTy.beq ety ety' && Nat.blt v ety.discriminants.length then
                        match Trusted.MirSemantics.getElem? ety.discriminants v with
                        | some disc =>
                          .ok (.scalar ⟨ety.discrWidth, ety.discrSigned,
                            truncateBits ety.discrWidth (BitVec.ofNat 128 disc)⟩,
                            stripSlices locals slots, am)
                        | none => .error .unsupported
                      else .error .unsupported
                    | .scalar _ _, some _ => .error .unsupported) :
                      Except FaultKind (MVal × List LocalSlot × MemoryState)) =
                      .ok (val, stripSlices locals slots, am) := by
                  intro tr ov h
                  cases tr with
                  | zeroSized =>
                    cases ov with
                    | none =>
                      dsimp only at h ⊢
                      cases hgd : Trusted.MirSemantics.getElem? ety.discriminants 0 with
                      | none => rw [hgd] at h; cases h
                      | some d => rw [hgd] at h; cases h; exact ⟨rfl, rfl, rfl⟩
                    | some v =>
                      cases v with
                      | enumVal ety' idx =>
                        dsimp only at h ⊢
                        by_cases hc : (ety.beq ety' && idx.beq 0) = true
                        · rw [ite_eq_left hc] at h ⊢
                          cases hgd : Trusted.MirSemantics.getElem? ety.discriminants 0 with
                          | none => rw [hgd] at h; cases h
                          | some d => rw [hgd] at h; cases h; exact ⟨rfl, rfl, rfl⟩
                        · rw [ite_eq_right hc] at h; cases h
                      | _ => dsimp only at h; cases h
                  | scalar _ _ =>
                    cases ov with
                    | none => dsimp only at h; cases h
                    | some v =>
                      cases v with
                      | enumVal ety' idx =>
                        dsimp only at h ⊢
                        by_cases hc : (ety.beq ety' && idx.blt ety.discriminants.length) = true
                        · rw [ite_eq_left hc] at h ⊢
                          cases hgd : Trusted.MirSemantics.getElem? ety.discriminants idx with
                          | none => rw [hgd] at h; cases h
                          | some d => rw [hgd] at h; cases h; exact ⟨rfl, rfl, rfl⟩
                        · rw [ite_eq_right hc] at h; cases h
                      | _ => dsimp only at h; cases h
                dsimp only [evalDiscriminantOfVal] at heval ⊢
                by_cases hadm : (!enumAdmitted ety) = true
                · rw [ite_eq_left hadm] at heval; cases heval
                · rw [ite_eq_right hadm] at heval ⊢
                  exact hgo ety.tagRepr optV heval
              rcases hdiscRes with ⟨rfl, rfl, hdiscStrip⟩
              refine ⟨hdst1, rfl, rfl, ?_⟩
              dsimp only [evalRvalue]
              rw [hpEmpty]; simp only [List.isEmpty_nil, Bool.not_true, Bool.false_eq_true,
                ↓reduceIte, h1, hstrip, h2]
              exact hdiscStrip
          | _ => dsimp only [ATy.toMirTy] at heval; cases heval
        rcases hdiscr with ⟨hv1Dst, rfl, rfl, hevV1⟩
        have ⟨hwp, _, _⟩ := compileRvalueV1_wp hwfLocs henv1 hdwf hrv hevV1
          (checkValV2_implies_checkVal hv1Dst hchk)
          (fun av' hr' => hk av' (by rw [aValRelV2_eq_aValRelV1 hv1Dst]; exact hr'))
        exact ⟨hwp, henv, rfl⟩
  | _ => cases hrv


#assert_std3 memRefinesV2_loadVal
#assert_std3 memRefinesV2_storeMem
#assert_std3 compileRvalueV2_fallback_wp

end AnnealQbe
