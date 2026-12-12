/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.Boot0.Boot0WordTree4
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.Boot0.Boot0VerifierCore
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.Boot0.Boot0Ed25519Spec
public import Kraken.RISCV.Sep
public import Kraken.RISCV.Regs

/-!
# Scalable Phase-2B Symbolic Execution & Arithmetic Kit (`Boot0CryptoSymV2`)

Strictly `<= std3`, zero-`sorry`, zero-`native_decide`, zero-`bv_decide` RV32IMC symbolic executor
over `Boot0Steps` on `bao1x-boot0.img`: `WordTree4` (`Boot0WordTree4`), depth-3 `CryptoRegsV2`,
6-region `CryptoMemV2` (+ 3-region `CryptoMem` bridge), chunked reflective `cryptoSymRunV2`,
`CryptoCallSpec`, `cryptoLoop_ind`, `boot0Step_*`, and 64-bit / radix-`25.5` mod-`p25519` lemmas.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.Boot0

open Kraken.RISCV
open LeanQbe.T.Examples.Crypto.Ed25519

/-! ## 1. Trace Predicates & 3-Region Spec Types -/

public inductive CryptoRegion where
  | word (base : BitVec 32) (nWords : Nat) (words : Nat → BitVec 32)
  | byte (base : BitVec 32) (nBytes : Nat) (bytes : Nat → UInt8)

@[expose] public def CryptoRegion.base : CryptoRegion → BitVec 32
  | .word b _ _ | .byte b _ _ => b

@[expose] public def CryptoRegion.size : CryptoRegion → Nat
  | .word _ n _ => 4 * n | .byte _ n _ => n

@[expose] public def CryptoRegion.toBytes : CryptoRegion → List UInt8
  | .word _ n words => (List.range n).flatMap (fun i => Int.toBytes 4 (words i).toInt)
  | .byte _ n bytes => (List.range n).map bytes

@[expose] public def CryptoRegion.asSep (r : CryptoRegion) : Mem 32 → Prop :=
  Eq (r.toBytes.At r.base)

@[expose] public def CryptoRegion.Valid : CryptoRegion → Prop
  | .word b n _ => b.toNat % 4 = 0 ∧ b.toNat + 4 * n ≤ 2 ^ 32 | .byte b n _ => b.toNat + n ≤ 2 ^ 32

@[expose] public section
structure CryptoMem where
  (r0 r1 r2 : CryptoRegion)
end

@[expose] public def CryptoMem.baseOf (m : CryptoMem) : Nat → BitVec 32
  | 0 => m.r0.base | 1 => m.r1.base | 2 => m.r2.base | _ => 0#32

@[expose] public def CryptoMem.Matches (m : CryptoMem) (frame : Mem 32 → Prop)
    (dmem : Mem 32) : Prop :=
  m.r0.Valid ∧ m.r1.Valid ∧ m.r2.Valid ∧
  (dmem =⋆ m.r0.asSep ⋆ m.r1.asSep ⋆ m.r2.asSep ⋆ frame)

@[expose] public def RVal.Valid (m : CryptoMem) : RVal → Prop
  | .val _ => True
  | .ptr tag base _ => base = m.baseOf tag

@[expose] public def boot0CheckTrace : List (BitVec 32 × Nat × Operation) → Prop
  | [] => True
  | (pc, sz, op) :: rest =>
    boot0FetchDecode pc = some (sz, ⟨op⟩) ∧ boot0CheckTrace rest

public instance instDecidableBoot0CheckTrace : ∀ tr, Decidable (boot0CheckTrace tr)
  | [] => isTrue trivial
  | (pc, sz, op) :: rest =>
    haveI := instDecidableBoot0CheckTrace rest
    inferInstanceAs (Decidable (boot0FetchDecode pc = some (sz, ⟨op⟩) ∧ boot0CheckTrace rest))

/-! ## 2. `CryptoRegsV2`: Depth-3 `2 × 4 × 4` Strict-CPS Register Tree (Max 4 Arms) -/

@[expose] public section
structure RQuad where (r0 r1 r2 r3 : RVal)
end

@[expose] public def RQuad.get (q : RQuad) (i : Nat) : RVal :=
  match i with | 0 => q.r0 | 1 => q.r1 | 2 => q.r2 | _ => q.r3

@[expose] public def RQuad.withSet {α : Type} (q : RQuad) (i : Nat) (v : RVal)
    (k : RQuad → α) : α :=
  match q with
  | ⟨a, b, c, d⟩ =>
    match i with
    | 0 => k ⟨v, b, c, d⟩ | 1 => k ⟨a, v, c, d⟩ | 2 => k ⟨a, b, v, d⟩ | _ => k ⟨a, b, c, v⟩

@[expose] public def RQuad.set (q : RQuad) (i : Nat) (v : RVal) : RQuad := q.withSet i v id

@[expose] public section
structure RBank16 where (q0 q1 q2 q3 : RQuad)
end

@[expose] public def RBank16.get (b : RBank16) (i : Nat) : RVal :=
  let q := i / 4
  if q == 0 then b.q0.get (i % 4)
  else if q == 1 then b.q1.get (i % 4)
  else if q == 2 then b.q2.get (i % 4)
  else b.q3.get (i % 4)

@[expose] public def RBank16.withSet {α : Type} (b : RBank16) (i : Nat) (v : RVal)
    (k : RBank16 → α) : α :=
  match b with
  | ⟨q0, q1, q2, q3⟩ =>
    let q := i / 4
    if q == 0 then q0.withSet (i % 4) v fun q0' => k ⟨q0', q1, q2, q3⟩
    else if q == 1 then q1.withSet (i % 4) v fun q1' => k ⟨q0, q1', q2, q3⟩
    else if q == 2 then q2.withSet (i % 4) v fun q2' => k ⟨q0, q1, q2', q3⟩
    else q3.withSet (i % 4) v fun q3' => k ⟨q0, q1, q2, q3'⟩

@[expose] public def RBank16.set (b : RBank16) (i : Nat) (v : RVal) : RBank16 :=
  b.withSet i v id

@[expose] public section
structure CryptoRegsV2 where (lo hi : RBank16)
end

@[expose] public def CryptoRegsV2.get (cr : CryptoRegsV2) (r : Reg) : RVal :=
  let i := r.toFin.val
  if i == 0 then .val 0#32 else if i < 16 then cr.lo.get i else cr.hi.get (i - 16)

@[expose] public def CryptoRegsV2.withSet {α : Type} (cr : CryptoRegsV2) (r : Reg) (v : RVal)
    (k : CryptoRegsV2 → α) : α :=
  let i := r.toFin.val
  if i == 0 then k cr
  else match cr with
    | ⟨lo, hi⟩ =>
      if i < 16 then lo.withSet i v fun lo' => k ⟨lo', hi⟩
      else hi.withSet (i - 16) v fun hi' => k ⟨lo, hi'⟩

@[expose] public def CryptoRegsV2.set (cr : CryptoRegsV2) (r : Reg) (v : RVal) : CryptoRegsV2 :=
  cr.withSet r v id

@[expose] public def CryptoRegsV2.ofRegFile (rf : RegFile 32) : CryptoRegsV2 :=
  { lo := { q0 := ⟨.val 0#32, .val rf.X1, .val rf.X2, .val rf.X3⟩,
            q1 := ⟨.val rf.X4, .val rf.X5, .val rf.X6, .val rf.X7⟩,
            q2 := ⟨.val rf.X8, .val rf.X9, .val rf.X10, .val rf.X11⟩,
            q3 := ⟨.val rf.X12, .val rf.X13, .val rf.X14, .val rf.X15⟩ },
    hi := { q0 := ⟨.val rf.X16, .val rf.X17, .val rf.X18, .val rf.X19⟩,
            q1 := ⟨.val rf.X20, .val rf.X21, .val rf.X22, .val rf.X23⟩,
            q2 := ⟨.val rf.X24, .val rf.X25, .val rf.X26, .val rf.X27⟩,
            q3 := ⟨.val rf.X28, .val rf.X29, .val rf.X30, .val rf.X31⟩ } }

private theorem RQuad.withSet_eq {α : Type} (q : RQuad) (i : Nat) (v : RVal) (k : RQuad → α) :
    q.withSet i v k = k (q.set i v) := by
  cases q; match i with | 0 | 1 | 2 | _ + 3 => rfl

private theorem RQuad.get_set (q : RQuad) (i j : Nat) (v : RVal) (hi : i < 4) (hj : j < 4) :
    (q.set i v).get j = if j = i then v else q.get j := by
  cases q
  have h1 : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
  have h2 : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by omega
  rcases h1 with rfl | rfl | rfl | rfl <;> rcases h2 with rfl | rfl | rfl | rfl <;> rfl

private theorem RBank16.withSet_eq {α : Type} (b : RBank16) (i : Nat) (v : RVal)
    (k : RBank16 → α) : b.withSet i v k = k (b.set i v) := by
  cases b; dsimp only [RBank16.withSet, RBank16.set]
  split
  · rw [RQuad.withSet_eq, RQuad.withSet_eq]; rfl
  · split
    · rw [RQuad.withSet_eq, RQuad.withSet_eq]; rfl
    · split
      · rw [RQuad.withSet_eq, RQuad.withSet_eq]; rfl
      · rw [RQuad.withSet_eq, RQuad.withSet_eq]; rfl

private theorem RBank16.get_set (b : RBank16) (i j : Nat) (v : RVal)
    (hi : i < 16) (hj : j < 16) :
    (b.set i v).get j = if j = i then v else b.get j := by
  cases b with
  | mk q0 q1 q2 q3 =>
    dsimp only [RBank16.set, RBank16.withSet, RBank16.get]
    have h1 : i / 4 = 0 ∨ i / 4 = 1 ∨ i / 4 = 2 ∨ i / 4 = 3 := by omega
    have h2 : j / 4 = 0 ∨ j / 4 = 1 ∨ j / 4 = 2 ∨ j / 4 = 3 := by omega
    rcases h1 with hi4 | hi4 | hi4 | hi4 <;> rcases h2 with hj4 | hj4 | hj4 | hj4 <;>
      (simp only [hi4, hj4, beq_self_eq_true, ↓reduceIte,
        show (1 == 0) = false from rfl, show (2 == 0) = false from rfl,
        show (2 == 1) = false from rfl, show (3 == 0) = false from rfl,
        show (3 == 1) = false from rfl, show (3 == 2) = false from rfl, Bool.false_eq_true];
       rw [RQuad.withSet_eq]; dsimp only [id])
    all_goals first
      | exact (ite_eq_right (fun h => absurd h (by omega))).symm
      | (rw [RQuad.get_set _ _ _ _ (by omega) (by omega)]
         by_cases h : j = i
         · subst h; rw [ite_eq_left rfl, ite_eq_left rfl]
         · have hne : j % 4 ≠ i % 4 := by omega
           rw [ite_eq_right (fun h' => absurd h' hne), ite_eq_right (fun h' => absurd h' h)])

public theorem CryptoRegsV2.withSet_eq {α : Type} (cr : CryptoRegsV2) (r : Reg) (v : RVal)
    (k : CryptoRegsV2 → α) : cr.withSet r v k = k (cr.set r v) := by
  dsimp only [CryptoRegsV2.withSet, CryptoRegsV2.set]
  split
  · rfl
  · cases cr; split <;> rw [RBank16.withSet_eq, RBank16.withSet_eq] <;> rfl

public theorem CryptoRegsV2.get_set (cr : CryptoRegsV2) (r r' : Reg) (v : RVal) :
    (cr.set r v).get r' = if r = r' ∧ r ≠ .x0 then v else cr.get r' := by
  have hiLt : r.toFin.val < 32 := r.toFin.isLt
  have hjLt : r'.toFin.val < 32 := r'.toFin.isLt
  have hx0 : ∀ reg : Reg, (reg.toFin.val == 0) = true ↔ reg = .x0 := fun reg => by
    rw [beq_iff_eq]; constructor
    · intro h; exact Reg.toFin_inj.mp (Fin.ext h)
    · intro h; subst h; rfl
  cases cr with
  | mk lo hi =>
    dsimp only [CryptoRegsV2.set, CryptoRegsV2.withSet, CryptoRegsV2.get]
    by_cases hr0 : r.toFin.val = 0
    · have hrx : r = .x0 := (hx0 r).mp (beq_iff_eq.mpr hr0)
      subst hrx
      have h0 : (Reg.x0.toFin.val == 0) = true := rfl
      simp only [h0, ↓reduceIte, ne_eq, not_true_eq_false, and_false, id]
    · have hr0b : (r.toFin.val == 0) = false := beq_false_of_ne hr0
      have hrne : r ≠ .x0 := fun h => hr0 (by subst h; rfl)
      simp only [hr0b, Bool.false_eq_true, ↓reduceIte]
      by_cases hj0 : r'.toFin.val = 0
      · have hjx : r' = .x0 := (hx0 r').mp (beq_iff_eq.mpr hj0)
        subst hjx
        have h0 : (Reg.x0.toFin.val == 0) = true := rfl
        simp only [h0, ↓reduceIte, hrne, false_and]
      · have hj0b : (r'.toFin.val == 0) = false := beq_false_of_ne hj0
        have heqIff : r'.toFin.val = r.toFin.val ↔ r = r' := by
          constructor
          · intro h; exact (Reg.toFin_inj.mp (Fin.ext h)).symm
          · intro h; subst h; rfl
        by_cases h1 : r.toFin.val < 16 <;> by_cases h2 : r'.toFin.val < 16
        · simp only [h1, h2, ↓reduceIte, RBank16.withSet_eq, id, hj0b]
          rw [RBank16.get_set _ _ _ _ h1 h2]
          by_cases he : r = r'
          · subst he; simp [hrne]
          · simp [he, show r'.toFin.val ≠ r.toFin.val from fun h => he (heqIff.mp h)]
        · simp only [h1, h2, ↓reduceIte, RBank16.withSet_eq, id, hj0b]
          have hne : r ≠ r' := fun h => by subst h; omega
          simp [hne]
        · simp only [h1, h2, ↓reduceIte, RBank16.withSet_eq, id, hj0b]
          have hne : r ≠ r' := fun h => by subst h; omega
          simp [hne]
        · simp only [h1, h2, ↓reduceIte, RBank16.withSet_eq, id, hj0b]
          rw [RBank16.get_set _ _ _ _ (by omega) (by omega)]
          by_cases he : r = r'
          · subst he; simp [hrne]
          · have hne0 : r'.toFin.val ≠ r.toFin.val := fun h => he (heqIff.mp h)
            have hne : r'.toFin.val - 16 ≠ r.toFin.val - 16 := by omega
            simp [he, hne]

/-! ## 3. Flat 6-Region `CryptoMemV2` (SRAM + `WordTree4` + Read-Only `.rodata`) -/

public inductive CryptoRegionV2 where
  | empty
  | word     (base : BitVec 32) (nWords : Nat) (words : Nat → BitVec 32)
  | wordTree (base : BitVec 32) (depth nWords : Nat) (tree : WordTree4)
  | byte     (base : BitVec 32) (nBytes : Nat) (bytes : Nat → UInt8)
  | rodata   (off len : Nat)

@[expose] public def CryptoRegionV2.base : CryptoRegionV2 → BitVec 32
  | .empty => 0#32 | .word b _ _ | .wordTree b _ _ _ | .byte b _ _ => b
  | .rodata off _ => BOOT0_START + BitVec.ofNat 32 off

@[expose] public def CryptoRegionV2.size : CryptoRegionV2 → Nat
  | .empty => 0 | .word _ n _ | .wordTree _ _ n _ => 4 * n | .byte _ n _ => n
  | .rodata _ len => len

@[expose] public def CryptoRegionV2.toBytes : CryptoRegionV2 → List UInt8
  | .empty               => []
  | .word _ n words      => (List.range n).flatMap (fun i => Int.toBytes 4 (words i).toInt)
  | .wordTree _ d n tree => (List.range n).flatMap (fun i => Int.toBytes 4 (tree.get d i).toInt)
  | .byte _ n bytes      => (List.range n).map bytes
  | .rodata off len      => (List.range len).map (fun i => boot0ByteAt (off + i))

@[expose] public def CryptoRegionV2.asSep : CryptoRegionV2 → (Mem 32 → Prop)
  | .empty => Std.ExtHashMap.emp | r => Eq (r.toBytes.At r.base)

@[expose] public def CryptoRegionV2.Valid : CryptoRegionV2 → Prop
  | .empty               => True
  | .word b n _          => b.toNat % 4 = 0 ∧ b.toNat + 4 * n ≤ 2 ^ 32
  | .wordTree b d n tree => b.toNat % 4 = 0 ∧ b.toNat + 4 * n ≤ 2 ^ 32 ∧ n ≤ 4 ^ d ∧ tree.Wf d
  | .byte b n _          => b.toNat + n ≤ 2 ^ 32
  | .rodata off len      => off % 4 = 0 ∧ off + len ≤ bao1xBoot0Size

@[expose] public section
structure CryptoMemV2 where (r0 r1 r2 r3 r4 r5 : CryptoRegionV2)
end

@[expose] public def CryptoMemV2.get (m : CryptoMemV2) : Nat → Option CryptoRegionV2
  | 0 => some m.r0 | 1 => some m.r1 | 2 => some m.r2
  | 3 => some m.r3 | 4 => some m.r4 | 5 => some m.r5 | _ => none

@[expose] public def CryptoMemV2.baseOf (m : CryptoMemV2) : Nat → BitVec 32
  | 0 => m.r0.base | 1 => m.r1.base | 2 => m.r2.base
  | 3 => m.r3.base | 4 => m.r4.base | 5 => m.r5.base | _ => 0#32

@[expose] public def CryptoMemV2.withSet {α : Type} (m : CryptoMemV2) (tag : Nat)
    (r : CryptoRegionV2) (k : CryptoMemV2 → α) : α :=
  match m with
  | ⟨r0, r1, r2, r3, r4, r5⟩ =>
    match tag with
    | 0 => k ⟨r, r1, r2, r3, r4, r5⟩ | 1 => k ⟨r0, r, r2, r3, r4, r5⟩
    | 2 => k ⟨r0, r1, r, r3, r4, r5⟩ | 3 => k ⟨r0, r1, r2, r, r4, r5⟩
    | 4 => k ⟨r0, r1, r2, r3, r, r5⟩ | 5 => k ⟨r0, r1, r2, r3, r4, r⟩
    | _ => k ⟨r0, r1, r2, r3, r4, r5⟩

@[expose] public def CryptoMemV2.set (m : CryptoMemV2) (tag : Nat)
    (r : CryptoRegionV2) : CryptoMemV2 :=
  m.withSet tag r id

@[expose] public def CryptoMemV2.asSep (m : CryptoMemV2) : Mem 32 → Prop :=
  m.r0.asSep ⋆ m.r1.asSep ⋆ m.r2.asSep ⋆ m.r3.asSep ⋆ m.r4.asSep ⋆ m.r5.asSep

@[expose] public def CryptoMemV2.Matches (m : CryptoMemV2) (frame : Mem 32 → Prop)
    (dmem : Mem 32) : Prop :=
  m.r0.Valid ∧ m.r1.Valid ∧ m.r2.Valid ∧ m.r3.Valid ∧ m.r4.Valid ∧ m.r5.Valid ∧
  (dmem =⋆ m.asSep ⋆ frame)

@[expose] public def RVal.ValidV2 (m : CryptoMemV2) : RVal → Prop
  | .val _            => True
  | .ptr tag base _   => base = m.baseOf tag

@[expose] public def CryptoRegsV2.agrees (m : CryptoMemV2) (cr : CryptoRegsV2)
    (rf : RegFile 32) : Prop :=
  ∀ r : Reg, rf.get r = (cr.get r).eval ∧ (cr.get r).ValidV2 m

@[expose] public def mkCryptoRegsV2 (rf : RegFile 32) : List (Reg × RVal) → CryptoRegsV2
  | []                => CryptoRegsV2.ofRegFile rf
  | (reg, rv) :: rest => (mkCryptoRegsV2 rf rest).set reg rv

public theorem CryptoRegsV2.ofRegFile_agrees (m : CryptoMemV2) (rf : RegFile 32) :
    (CryptoRegsV2.ofRegFile rf).agrees m rf := by
  intro r; cases r <;> exact ⟨rfl, trivial⟩

public theorem CryptoRegsV2.set_agrees {m : CryptoMemV2} {cr : CryptoRegsV2} {rf : RegFile 32}
    (hA : cr.agrees m rf) (r : Reg) (v : RVal) (hV : v.ValidV2 m) :
    (cr.set r v).agrees m (rf.set r v.eval) := by
  intro r'
  rw [CryptoRegsV2.get_set, RegFile.get_set]
  split
  · exact ⟨rfl, hV⟩
  · exact hA r'

public theorem mkCryptoRegsV2_agrees (m : CryptoMemV2) (rf : RegFile 32) :
    ∀ (ovs : List (Reg × RVal)),
      (∀ p ∈ ovs, p.1 ≠ .x0 ∧ rf.get p.1 = p.2.eval ∧ p.2.ValidV2 m) →
      (mkCryptoRegsV2 rf ovs).agrees m rf
  | [], _ => CryptoRegsV2.ofRegFile_agrees m rf
  | (reg, rv) :: rest, hOvs => by
    have ih := mkCryptoRegsV2_agrees m rf rest (fun p hp => hOvs p (List.mem_cons_of_mem _ hp))
    have hHead := hOvs (reg, rv) (List.mem_cons_self ..)
    have hRfEq : rf.set reg rv.eval = rf := by
      ext r'
      rw [RegFile.get_set]
      by_cases h : reg = r'
      · subst h; simp [hHead.1, hHead.2.1]
      · simp [h]
    have hSet := CryptoRegsV2.set_agrees ih reg rv hHead.2.2
    rwa [hRfEq] at hSet

/-! ## 4. Strict-CPS Symbolic Execution `CryptoSymV2` & Soundness (`<= std3`) -/

@[expose] public section
structure CryptoSymStateV2 where (pc : BitVec 32) (regs : CryptoRegsV2) (mem : CryptoMemV2)
end

@[expose] public def CryptoSymStateV2.Matches (cs : CryptoSymStateV2) (frame : Mem 32 → Prop)
    (st : MmioState 32) : Prop :=
  st.mach.pc = pc64 cs.pc ∧ cs.regs.agrees cs.mem st.mach.data.regs ∧
  cs.mem.Matches frame st.mach.data.dmem

@[expose] public def cryptoSymAluV2 (sz : Nat) (op : Operation) (cs : CryptoSymStateV2) :
    Option CryptoSymStateV2 :=
  match cs with
  | ⟨cpc, regs, mem⟩ =>
    let npc := cpc + BitVec.ofNat 32 sz
    let setVal (rd : Reg) (v : BitVec 32) := regs.withSet rd (.val v) fun r' => some ⟨npc, r', mem⟩
    match op with
    | .LUI rd (.int64 imm) => setVal rd ((imm.toBitVec.setWidth 32) <<< 12)
    | .AUIPC rd (.int64 imm) => setVal rd (cpc + ((imm.toBitVec.setWidth 32) <<< 12))
    | .ADDI rd rs1 (.int64 imm) =>
      match regs.get rs1 with
      | .ptr t b o => regs.withSet rd (.ptr t b (o + imm.toBitVec.setWidth 32)) fun r' =>
          some ⟨npc, r', mem⟩
      | .val v => setVal rd (v + imm.toBitVec.setWidth 32)
    | .SLTI rd rs1 (.int64 imm) =>
      withVal1 (regs.get rs1) fun v1 =>
        setVal rd (if v1.slt (imm.toBitVec.setWidth 32) then 1#32 else 0#32)
    | .SLTIU rd rs1 (.int64 imm) =>
      withVal1 (regs.get rs1) fun v1 =>
        setVal rd (if v1.ult (imm.toBitVec.setWidth 32) then 1#32 else 0#32)
    | .XORI rd rs1 (.int64 imm) =>
      withVal1 (regs.get rs1) fun v1 => setVal rd (v1 ^^^ imm.toBitVec.setWidth 32)
    | .ORI rd rs1 (.int64 imm) =>
      withVal1 (regs.get rs1) fun v1 => setVal rd (v1 ||| imm.toBitVec.setWidth 32)
    | .ANDI rd rs1 (.int64 imm) =>
      withVal1 (regs.get rs1) fun v1 => setVal rd (v1 &&& imm.toBitVec.setWidth 32)
    | .SLLI rd rs1 sh =>
      if Nat.blt sh 32 then withVal1 (regs.get rs1) fun v1 => setVal rd (v1 <<< sh) else none
    | .SRLI rd rs1 sh =>
      if Nat.blt sh 32 then withVal1 (regs.get rs1) fun v1 => setVal rd (v1.ushiftRight sh)
      else none
    | .SRAI rd rs1 sh =>
      if Nat.blt sh 32 then withVal1 (regs.get rs1) fun v1 => setVal rd (v1.sshiftRight sh)
      else none
    | .ADD rd rs1 rs2 =>
      match regs.get rs1, regs.get rs2 with
      | .ptr t b o, .val v | .val v, .ptr t b o =>
        regs.withSet rd (.ptr t b (o + v)) fun r' => some ⟨npc, r', mem⟩
      | .val v1, .val v2 => setVal rd (v1 + v2)
      | .ptr _ b1 o1, .ptr _ b2 o2 => setVal rd ((b1 + o1) + (b2 + o2))
    | .SUB rd rs1 rs2 => withVal2 (regs.get rs1) (regs.get rs2) fun v1 v2 => setVal rd (v1 - v2)
    | .SLL rd rs1 rs2 =>
      withVal2 (regs.get rs1) (regs.get rs2) fun v1 v2 => setVal rd (v1 <<< (v2.toNat % 32))
    | .SLT rd rs1 rs2 =>
      withVal2 (regs.get rs1) (regs.get rs2) fun v1 v2 =>
        setVal rd (if v1.slt v2 then 1#32 else 0#32)
    | .SLTU rd rs1 rs2 =>
      withVal2 (regs.get rs1) (regs.get rs2) fun v1 v2 =>
        setVal rd (if v1.ult v2 then 1#32 else 0#32)
    | .XOR rd rs1 rs2 => withVal2 (regs.get rs1) (regs.get rs2) fun v1 v2 => setVal rd (v1 ^^^ v2)
    | .SRL rd rs1 rs2 =>
      withVal2 (regs.get rs1) (regs.get rs2) fun v1 v2 =>
        setVal rd (v1.ushiftRight (v2.toNat % 32))
    | .SRA rd rs1 rs2 =>
      withVal2 (regs.get rs1) (regs.get rs2) fun v1 v2 =>
        setVal rd (v1.sshiftRight (v2.toNat % 32))
    | .OR rd rs1 rs2 => withVal2 (regs.get rs1) (regs.get rs2) fun v1 v2 => setVal rd (v1 ||| v2)
    | .AND rd rs1 rs2 => withVal2 (regs.get rs1) (regs.get rs2) fun v1 v2 => setVal rd (v1 &&& v2)
    | .MUL rd rs1 rs2 => withVal2 (regs.get rs1) (regs.get rs2) fun v1 v2 => setVal rd (v1 * v2)
    | .MULHU rd rs1 rs2 =>
      withVal2 (regs.get rs1) (regs.get rs2) fun v1 v2 => setVal rd (rvMulhu v1 v2)
    | .JAL rd (.int64 imm) =>
      let dst := cpc + imm.toBitVec.setWidth 32
      if dst.toNat % 2 == 0 then regs.withSet rd (.val npc) fun r' => some ⟨dst, r', mem⟩ else none
    | .JALR rd rs1 (.int64 imm) =>
      match regs.get rs1 with
      | .val base =>
        let dst := (base + imm.toBitVec.setWidth 32) &&& ~~~1#32
        if dst.toNat % 2 == 0 then regs.withSet rd (.val npc) fun r' => some ⟨dst, r', mem⟩
        else none
      | .ptr _ _ _ => none
    | _ => none

@[expose] public def cryptoSymMemV2 (sz : Nat) (op : Operation) (cs : CryptoSymStateV2) :
    Option CryptoSymStateV2 :=
  match cs with
  | ⟨cpc, regs, mem⟩ =>
    let npc := cpc + BitVec.ofNat 32 sz
    match op with
    | .LW rd { base := breg, offset := .int64 imm } =>
      match regs.get breg with
      | .ptr tag _ off =>
        let eff := off + imm.toBitVec.setWidth 32
        match mem.get tag with
        | some (.word _ nWords words) =>
          if (eff.toNat % 4 == 0) && Nat.ble (eff.toNat + 4) (4 * nWords) then
            regs.withSet rd (.val (words (eff.toNat / 4))) fun r' => some ⟨npc, r', mem⟩
          else none
        | some (.wordTree _ depth nWords tree) =>
          if (eff.toNat % 4 == 0) && Nat.ble (eff.toNat + 4) (4 * nWords) then
            regs.withSet rd (.val (tree.get depth (eff.toNat / 4))) fun r' => some ⟨npc, r', mem⟩
          else none
        | some (.rodata roOff roLen) =>
          if (eff.toNat % 4 == 0) && Nat.ble (eff.toNat + 4) roLen then
            regs.withSet rd (.val (boot0U32At (roOff + eff.toNat))) fun r' => some ⟨npc, r', mem⟩
          else none
        | _ => none
      | _ => none
    | .SW rs2 { base := breg, offset := .int64 imm } =>
      match regs.get breg with
      | .ptr tag _ off =>
        let eff := off + imm.toBitVec.setWidth 32
        match mem.get tag with
        | some (.word base nWords words) =>
          if (eff.toNat % 4 == 0) && Nat.ble (eff.toNat + 4) (4 * nWords) then
            let idx := eff.toNat / 4
            withVal1 (regs.get rs2) fun v =>
              let r' := CryptoRegionV2.word base nWords (fun j => if j == idx then v else words j)
              mem.withSet tag r' fun mem' => some ⟨npc, regs, mem'⟩
          else none
        | some (.wordTree base depth nWords tree) =>
          if (eff.toNat % 4 == 0) && Nat.ble (eff.toNat + 4) (4 * nWords) then
            let idx := eff.toNat / 4
            withVal1 (regs.get rs2) fun v =>
              tree.withSet depth idx v fun tree' =>
                mem.withSet tag (.wordTree base depth nWords tree') fun mem' =>
                  some ⟨npc, regs, mem'⟩
          else none
        | _ => none
      | _ => none
    | .LBU rd { base := breg, offset := .int64 imm } =>
      match regs.get breg with
      | .ptr tag _ off =>
        let eff := off + imm.toBitVec.setWidth 32
        match mem.get tag with
        | some (.byte _ nBytes bytes) =>
          if Nat.blt eff.toNat nBytes then
            regs.withSet rd (.val ((bytes eff.toNat).toBitVec.zeroExtend 32)) fun r' =>
              some ⟨npc, r', mem⟩
          else none
        | some (.rodata roOff roLen) =>
          if Nat.blt eff.toNat roLen then
            regs.withSet rd (.val ((boot0ByteAt (roOff + eff.toNat)).toBitVec.zeroExtend 32))
              fun r' => some ⟨npc, r', mem⟩
          else none
        | _ => none
      | _ => none
    | .LB rd { base := breg, offset := .int64 imm } =>
      match regs.get breg with
      | .ptr tag _ off =>
        let eff := off + imm.toBitVec.setWidth 32
        match mem.get tag with
        | some (.byte _ nBytes bytes) =>
          if Nat.blt eff.toNat nBytes then
            regs.withSet rd (.val ((bytes eff.toNat).toBitVec.signExtend 32)) fun r' =>
              some ⟨npc, r', mem⟩
          else none
        | some (.rodata roOff roLen) =>
          if Nat.blt eff.toNat roLen then
            regs.withSet rd (.val ((boot0ByteAt (roOff + eff.toNat)).toBitVec.signExtend 32))
              fun r' => some ⟨npc, r', mem⟩
          else none
        | _ => none
      | _ => none
    | .SB rs2 { base := breg, offset := .int64 imm } =>
      match regs.get breg with
      | .ptr tag _ off =>
        let eff := off + imm.toBitVec.setWidth 32
        match mem.get tag with
        | some (.byte base nBytes bytes) =>
          if Nat.blt eff.toNat nBytes then
            let idx := eff.toNat
            withVal1 (regs.get rs2) fun v =>
              let b := UInt8.ofBitVec (v.setWidth 8)
              let r' := CryptoRegionV2.byte base nBytes (fun j => if j == idx then b else bytes j)
              mem.withSet tag r' fun mem' => some ⟨npc, regs, mem'⟩
          else none
        | _ => none
      | _ => none
    | _ => none

@[expose] public def cryptoSymOpV2 (sz : Nat) (op : Operation) (cs : CryptoSymStateV2) :
    Option CryptoSymStateV2 :=
  match cryptoSymAluV2 sz op cs with
  | some s => some s
  | none   => cryptoSymMemV2 sz op cs

@[expose] public def cryptoSymTraceV2 :
    List (BitVec 32 × Nat × Operation) → CryptoSymStateV2 → Option CryptoSymStateV2
  | [], cs => some cs
  | (pc, sz, op) :: rest, ⟨cpc, regs, mem⟩ =>
    if cpc == pc then
      match cryptoSymOpV2 sz op ⟨cpc, regs, mem⟩ with
      | none     => none
      | some cs' => cryptoSymTraceV2 rest cs'
    else none

/-! ### Private Soundness Helpers for `CryptoSymV2` -/

private theorem bv32_signExtend_self_v2 (x : BitVec 32) : x.signExtend 32 = x := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi; simp [hi]

private theorem bv32_setWidth_self_v2 (x : BitVec 32) : x.setWidth 32 = x := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi; simp [hi]

private theorem bv32_ofNat_toNat_v2 (x : BitVec 32) : BitVec.ofNat 32 x.toNat = x := by
  apply BitVec.eq_of_toNat_eq; simp

private theorem pc64_add_nat_v2 (a : BitVec 32) (sz : Nat) :
    Int64.ofBitVec (((pc64 a).toBitVec.setWidth 32 + BitVec.ofNat 32 sz).zeroExtend 64) =
      pc64 (a + BitVec.ofNat 32 sz) := by
  rw [pc32_pc64]; rfl

private theorem pc64_add_int64_setWidth32_v2 (a : BitVec 32) (imm : Int64) :
    (pc64 a + imm).toBitVec.setWidth 32 = a + imm.toBitVec.setWidth 32 := by
  unfold pc64
  apply BitVec.eq_of_toNat_eq
  change ((a.setWidth 64 + imm.toBitVec).setWidth 32).toNat = (a + imm.toBitVec.setWidth 32).toNat
  simp only [BitVec.toNat_setWidth, BitVec.toNat_add]
  have h1 := a.isLt
  have h2 : a.toNat % 2 ^ 64 = a.toNat := Nat.mod_eq_of_lt (Nat.lt_trans h1 (by decide))
  rw [h2, Nat.mod_mod_of_dvd _ (by decide : 2 ^ 32 ∣ 2 ^ 64), Nat.add_mod, Nat.mod_eq_of_lt h1]

private theorem pcInImage_of_boot0FetchDecode_v2 {pc : BitVec 32} {p : Nat × Kraken.RISCV.Instr}
    (hDec : boot0FetchDecode pc = some p) :
    pcInImage BOOT0_START bao1xBoot0Bytes.size (pc64 pc) := by
  unfold boot0FetchDecode fetchDecodeFast at hDec
  split at hDec
  · rename_i hCond
    unfold pcInImage
    rw [pc64_toUInt64_toNat, bao1xBoot0Bytes_size]
    have hSz : bao1xBoot0Size = 93296 := rfl
    rw [hSz] at hCond; exact ⟨by decide, hCond.1, hCond.2.1⟩
  · cases hDec

private theorem require_access_evalMmio_v2 (env : MmioEnv 32)
    (orig : MachineState 32) (tick : Nat) (log : List (MmioEvent 32))
    (access : Std.Rco (Kraken.AddressBound 32) → (Unit → Effects 32) → Effects 32)
    {uCause : Nat}
    (hAcc : ∀ span ok, evalEffectsMmio bao1xCfg.priv env orig tick log (access span ok) uCause =
      evalEffectsMmio bao1xCfg.priv env orig tick log (ok ()) uCause)
    (addr bytes : BitVec 32) (ok : Unit → Effects 32) :
    evalEffectsMmio bao1xCfg.priv env orig tick log
        (Kraken.require_access access addr bytes ok) uCause =
      evalEffectsMmio bao1xCfg.priv env orig tick log (ok ()) uCause := by
  unfold Kraken.require_access; dsimp only; split
  · exact hAcc _ _
  · rw [hAcc, hAcc]

private theorem withVal1_eq_v2 {α : Type} (r : RVal) (f : BitVec 32 → α) :
    withVal1 r f = f r.eval := by
  cases r <;> rfl

private theorem withVal2_eq_v2 {α : Type} (r1 r2 : RVal) (f : BitVec 32 → BitVec 32 → α) :
    withVal2 r1 r2 f = f r1.eval r2.eval := by
  cases r1 <;> cases r2 <;> rfl

public theorem CryptoMemV2.withSet_eq {α : Type} (m : CryptoMemV2) (tag : Nat)
    (r : CryptoRegionV2) (k : CryptoMemV2 → α) : m.withSet tag r k = k (m.set tag r) := by
  cases m; match tag with | 0 | 1 | 2 | 3 | 4 | 5 | _ + 6 => rfl

private theorem CryptoMemV2.baseOf_eq_of_get {m : CryptoMemV2} {tag : Nat} {r : CryptoRegionV2}
    (h : m.get tag = some r) : m.baseOf tag = r.base := by
  match tag with
  | 0 | 1 | 2 | 3 | 4 | 5 => simp only [CryptoMemV2.get, Option.some.injEq] at h; rw [← h]; rfl
  | _ + 6 => simp [CryptoMemV2.get] at h

private theorem CryptoMemV2.baseOf_set {m : CryptoMemV2} {tag : Nat} {r r' : CryptoRegionV2}
    (hGet : m.get tag = some r) (hBase : r'.base = r.base) (t : Nat) :
    (m.set tag r').baseOf t = m.baseOf t := by
  cases m
  match tag with
  | 0 =>
    simp only [CryptoMemV2.get, Option.some.injEq] at hGet; subst hGet
    match t with | 0 => exact hBase | 1 | 2 | 3 | 4 | 5 | _ + 6 => rfl
  | 1 =>
    simp only [CryptoMemV2.get, Option.some.injEq] at hGet; subst hGet
    match t with | 1 => exact hBase | 0 | 2 | 3 | 4 | 5 | _ + 6 => rfl
  | 2 =>
    simp only [CryptoMemV2.get, Option.some.injEq] at hGet; subst hGet
    match t with | 2 => exact hBase | 0 | 1 | 3 | 4 | 5 | _ + 6 => rfl
  | 3 =>
    simp only [CryptoMemV2.get, Option.some.injEq] at hGet; subst hGet
    match t with | 3 => exact hBase | 0 | 1 | 2 | 4 | 5 | _ + 6 => rfl
  | 4 =>
    simp only [CryptoMemV2.get, Option.some.injEq] at hGet; subst hGet
    match t with | 4 => exact hBase | 0 | 1 | 2 | 3 | 5 | _ + 6 => rfl
  | 5 =>
    simp only [CryptoMemV2.get, Option.some.injEq] at hGet; subst hGet
    match t with | 5 => exact hBase | 0 | 1 | 2 | 3 | 4 | _ + 6 => rfl
  | _ + 6 => simp [CryptoMemV2.get] at hGet

private theorem CryptoRegsV2.agrees_set_mem {m : CryptoMemV2} {tag : Nat} {r r' : CryptoRegionV2}
    {cr : CryptoRegsV2} {rf : RegFile 32}
    (hGet : m.get tag = some r) (hBase : r'.base = r.base)
    (hA : cr.agrees m rf) : cr.agrees (m.set tag r') rf := by
  intro reg; rcases hA reg with ⟨hEq, hVal⟩; refine ⟨hEq, ?_⟩
  cases hG : cr.get reg with
  | val _ => trivial
  | ptr t base off =>
    rw [hG] at hVal; dsimp only [RVal.ValidV2] at hVal ⊢
    rw [CryptoMemV2.baseOf_set hGet hBase t]; exact hVal

private theorem u8Bytes_eq_toBytes_v2 (b : UInt8) : [b] = Int.toBytes 1 b.toBitVec.toInt := by
  simp only [Int.toBytes, Int.take, List.cons.injEq, and_true]
  apply UInt8.eq_of_toBitVec_eq; apply BitVec.eq_of_toNat_eq
  change b.toNat = ((b.toBitVec.toInt % 256).toNat) % 256
  have hbt : b.toBitVec.toNat = b.toNat := rfl
  have h1 : b.toBitVec.toInt = (b.toNat : Int) - if b.toNat < 128 then 0 else 256 := by
    rw [BitVec.toInt_eq_toNat_cond, hbt]; split <;> omega
  have hlt : b.toNat < 256 := b.toNat_lt
  rw [h1]; split <;> omega

private theorem bv8_ofInt_ofBytes_v2 (b : UInt8) :
    BitVec.ofInt 8 (Int.ofBytes [b]) = b.toBitVec := by
  rw [u8Bytes_eq_toBytes_v2 b]; exact BitVec.ofInt_ofBytes_toBytes 8 1 rfl b.toBitVec

private theorem isAligned_w32_add_v2 (base eff : BitVec 32)
    (hb : base.toNat % 4 = 0) (he : eff.toNat % 4 = 0)
    (hNoWrap : base.toNat + eff.toNat < 2 ^ 32) :
    isAligned .W32 (base + eff) = true := by
  rw [isAligned_iff_mod]; dsimp only [MemWidth.bytes]
  rw [BitVec.toNat_add, Nat.mod_eq_of_lt hNoWrap]; omega

private theorem range_split_at_v2 (n idx : Nat) (h : idx < n) :
    List.range n = List.range idx ++ idx :: (List.range (n - idx - 1)).map (· + (idx + 1)) := by
  have h1 : n = idx + (1 + (n - idx - 1)) := by omega
  conv => lhs; rw [h1]
  rw [List.range_add, List.range_add]
  simp only [List.range_one, List.map_cons, List.cons_append, List.nil_append, List.map_map]
  congr 2; rw [Nat.add_comm]
  apply List.map_congr_left; intro x _; simp only [Function.comp_apply]; omega

private theorem range_split_4 (n idx : Nat) (h : idx + 4 ≤ n) :
    List.range n = List.range idx ++
      [idx, idx + 1, idx + 2, idx + 3] ++ (List.range (n - (idx + 4))).map (· + (idx + 4)) := by
  have h1 : n = idx + (4 + (n - (idx + 4))) := by omega
  conv => lhs; rw [h1]
  rw [List.range_add, List.range_add, List.append_assoc]
  have h4 : List.range 4 = [0, 1, 2, 3] := rfl
  simp only [List.map_append, h4, List.map_cons, List.map_nil, List.map_map, Nat.add_zero]
  congr 2; apply List.map_congr_left; intro x _; simp only [Function.comp_apply]; omega

private theorem flatMap_length_const4_v2 {α : Type} (l : List α) (f : α → List UInt8)
    (hf : ∀ x, (f x).length = 4) : (l.flatMap f).length = 4 * l.length := by
  induction l with | nil => rfl | cons a t ih => simp [List.flatMap_cons, hf a, ih]; omega

private theorem flatMap_congr_v2 {α β : Type} {l : List α} {f g : α → List β}
    (h : ∀ x ∈ l, f x = g x) : l.flatMap f = l.flatMap g := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    simp only [List.flatMap_cons]
    rw [h a (List.mem_cons_self ..), ih (fun x hx => h x (List.mem_cons_of_mem a hx))]

private theorem wordWords_sep_split (base : BitVec 32) (nWords idx : Nat)
    (words : Nat → BitVec 32) (hIdx : idx < nWords) (hSz : 4 * nWords ≤ 2 ^ 32) :
    let pfx := (List.range idx).flatMap (fun i => Int.toBytes 4 (words i).toInt)
    let sfx := ((List.range (nWords - idx - 1)).map (· + (idx + 1))).flatMap
      (fun i => Int.toBytes 4 (words i).toInt)
    let R : Mem 32 → Prop := Eq (pfx.At base) ⋆ Eq (sfx.At (base + BitVec.ofNat 32 (4 * idx + 4)))
    Eq (((List.range nWords).flatMap (fun i => Int.toBytes 4 (words i).toInt)).At base) =
      Eq ((Int.toBytes 4 (words idx).toInt).At (base + BitVec.ofNat 32 (4 * idx))) ⋆ R := by
  intro pfx sfx R
  have hPfxLen : pfx.length = 4 * idx := by
    rw [flatMap_length_const4_v2 _ _ (fun _ => Int.toBytes_length 4 _), List.length_range]
  have hSfxLen : sfx.length = 4 * (nWords - idx - 1) := by
    rw [flatMap_length_const4_v2 _ _ (fun _ => Int.toBytes_length 4 _),
        List.length_map, List.length_range]
  have hCurLen : (Int.toBytes 4 (words idx).toInt).length = 4 := Int.toBytes_length 4 _
  have hBytesEq :
      (List.range nWords).flatMap (fun i => Int.toBytes 4 (words i).toInt) =
      pfx ++ (Int.toBytes 4 (words idx).toInt ++ sfx) := by
    rw [range_split_at_v2 nWords idx hIdx, List.flatMap_append, List.flatMap_cons]
  rw [hBytesEq]
  rw [Mem.At_append_sep pfx _ base
        (by rw [hPfxLen, List.length_append, hCurLen, hSfxLen]; omega)]
  rw [Mem.At_append_sep (Int.toBytes 4 (words idx).toInt) sfx _
        (by rw [hCurLen, hSfxLen]; omega)]
  rw [hPfxLen, hCurLen, BitVec.add_assoc, ← BitVec.ofNat_add]
  rw [Std.ExtHashMap.sep_comm (Eq (pfx.At base)), Std.ExtHashMap.sep_assoc]
  rw [Std.ExtHashMap.sep_comm (Eq (sfx.At _)) (Eq (pfx.At base))]

private theorem wordWords_update_eq (base : BitVec 32) (nWords idx : Nat)
    (words words' : Nat → BitVec 32) (v : BitVec 32) (hIdx : idx < nWords)
    (hSz : 4 * nWords ≤ 2 ^ 32)
    (hUpd : ∀ j < nWords, words' j = if j == idx then v else words j) :
    let pfx := (List.range idx).flatMap (fun i => Int.toBytes 4 (words i).toInt)
    let sfx := ((List.range (nWords - idx - 1)).map (· + (idx + 1))).flatMap
      (fun i => Int.toBytes 4 (words i).toInt)
    let R : Mem 32 → Prop := Eq (pfx.At base) ⋆ Eq (sfx.At (base + BitVec.ofNat 32 (4 * idx + 4)))
    Eq (((List.range nWords).flatMap (fun i => Int.toBytes 4 (words' i).toInt)).At base) =
      Eq ((Int.toBytes 4 v.toInt).At (base + BitVec.ofNat 32 (4 * idx))) ⋆ R := by
  intro pfx sfx R
  have hSp := wordWords_sep_split base nWords idx words' hIdx hSz; dsimp only at hSp
  have hCur : words' idx = v := by rw [hUpd idx hIdx]; simp
  have hPfxEq : (List.range idx).flatMap (fun i => Int.toBytes 4 (words' i).toInt) = pfx := by
    apply flatMap_congr_v2; intro i hi; rw [List.mem_range] at hi
    rw [hUpd i (by omega), beq_false_of_ne (by omega)]; rfl
  have hSfxEq :
      ((List.range (nWords - idx - 1)).map (· + (idx + 1))).flatMap
        (fun i => Int.toBytes 4 (words' i).toInt) = sfx := by
    apply flatMap_congr_v2; intro i hi; rcases List.mem_map.mp hi with ⟨x, hx, rfl⟩
    rw [List.mem_range] at hx
    rw [hUpd (x + (idx + 1)) (by omega), beq_false_of_ne (by omega)]; rfl
  rw [hCur, hPfxEq, hSfxEq] at hSp; exact hSp

private theorem byteSlice_sep_split (base : BitVec 32) (nBytes idx : Nat)
    (bytes : Nat → UInt8) (hIdx : idx < nBytes) (hSz : nBytes ≤ 2 ^ 32) :
    let pfx := (List.range idx).map bytes
    let sfx := ((List.range (nBytes - idx - 1)).map (· + (idx + 1))).map bytes
    let R : Mem 32 → Prop := Eq (pfx.At base) ⋆ Eq (sfx.At (base + BitVec.ofNat 32 (idx + 1)))
    Eq (((List.range nBytes).map bytes).At base) =
      Eq (([bytes idx]).At (base + BitVec.ofNat 32 idx)) ⋆ R := by
  intro pfx sfx R
  have hPfxLen : pfx.length = idx := by simp [pfx]
  have hSfxLen : sfx.length = nBytes - idx - 1 := by simp [sfx]
  have hBytesEq : (List.range nBytes).map bytes = pfx ++ ([bytes idx] ++ sfx) := by
    rw [range_split_at_v2 nBytes idx hIdx, List.map_append, List.map_cons]; rfl
  rw [hBytesEq]
  rw [Mem.At_append_sep pfx _ base
        (by rw [hPfxLen, List.length_append, List.length_singleton, hSfxLen]; omega)]
  rw [Mem.At_append_sep [bytes idx] sfx _ (by rw [List.length_singleton, hSfxLen]; omega)]
  rw [hPfxLen, List.length_singleton, BitVec.add_assoc, ← BitVec.ofNat_add]
  rw [Std.ExtHashMap.sep_comm (Eq (pfx.At base)), Std.ExtHashMap.sep_assoc]
  rw [Std.ExtHashMap.sep_comm (Eq (sfx.At _)) (Eq (pfx.At base))]

private theorem byteSlice_update_eq (base : BitVec 32) (nBytes idx : Nat)
    (bytes : Nat → UInt8) (b : UInt8) (hIdx : idx < nBytes) (hSz : nBytes ≤ 2 ^ 32) :
    let bytes' := fun j => if j == idx then b else bytes j
    let pfx := (List.range idx).map bytes
    let sfx := ((List.range (nBytes - idx - 1)).map (· + (idx + 1))).map bytes
    let R : Mem 32 → Prop := Eq (pfx.At base) ⋆ Eq (sfx.At (base + BitVec.ofNat 32 (idx + 1)))
    Eq (((List.range nBytes).map bytes').At base) =
      Eq (([b]).At (base + BitVec.ofNat 32 idx)) ⋆ R := by
  intro bytes' pfx sfx R
  have hSp := byteSlice_sep_split base nBytes idx bytes' hIdx hSz; dsimp only at hSp
  have hCur : bytes' idx = b := by simp [bytes']
  have hPfxEq : (List.range idx).map bytes' = pfx := by
    apply List.map_congr_left; intro i hi; rw [List.mem_range] at hi
    dsimp only [bytes']; rw [show (i == idx) = false from beq_false_of_ne (by omega)]; rfl
  have hSfxEq : ((List.range (nBytes - idx - 1)).map (· + (idx + 1))).map bytes' = sfx := by
    apply List.map_congr_left; intro i hi; rcases List.mem_map.mp hi with ⟨x, _, rfl⟩
    dsimp only [bytes']; rw [show (x + (idx + 1) == idx) = false from beq_false_of_ne (by omega)]
    rfl
  rw [hCur, hPfxEq, hSfxEq] at hSp; exact hSp

private theorem byteSlice_sep_split4 (base : BitVec 32) (nBytes idx : Nat)
    (bytes : Nat → UInt8) (hIdx : idx + 4 ≤ nBytes) (hSz : nBytes ≤ 2 ^ 32) :
    let pfx := (List.range idx).map bytes
    let mid := [bytes idx, bytes (idx + 1), bytes (idx + 2), bytes (idx + 3)]
    let sfx := ((List.range (nBytes - (idx + 4))).map (· + (idx + 4))).map bytes
    let R : Mem 32 → Prop := Eq (pfx.At base) ⋆ Eq (sfx.At (base + BitVec.ofNat 32 (idx + 4)))
    Eq (((List.range nBytes).map bytes).At base) =
      Eq (mid.At (base + BitVec.ofNat 32 idx)) ⋆ R := by
  intro pfx mid sfx R
  have hPfxLen : pfx.length = idx := by simp [pfx]
  have hSfxLen : sfx.length = nBytes - (idx + 4) := by simp [sfx]
  have hMidLen : mid.length = 4 := rfl
  have hBytesEq : (List.range nBytes).map bytes = pfx ++ (mid ++ sfx) := by
    rw [range_split_4 nBytes idx hIdx, List.append_assoc, List.map_append, List.map_append]; rfl
  rw [hBytesEq]
  rw [Mem.At_append_sep pfx _ base (by rw [hPfxLen, List.length_append, hMidLen, hSfxLen]; omega)]
  rw [Mem.At_append_sep mid sfx _ (by rw [hMidLen, hSfxLen]; omega)]
  rw [hPfxLen, hMidLen, BitVec.add_assoc, ← BitVec.ofNat_add]
  rw [Std.ExtHashMap.sep_comm (Eq (pfx.At base)), Std.ExtHashMap.sep_assoc]
  rw [Std.ExtHashMap.sep_comm (Eq (sfx.At _)) (Eq (pfx.At base))]

private theorem ofBytes4_eq_append (u0 u1 u2 u3 : UInt8) :
    BitVec.ofInt 32 (Int.ofBytes [u0, u1, u2, u3]) =
      u3.toBitVec ++ (u2.toBitVec ++ (u1.toBitVec ++ u0.toBitVec)) := by
  apply BitVec.eq_of_toNat_eq
  unfold Int.ofBytes
  have h0 : u0.toBitVec.toNat < 256 := u0.toBitVec.isLt
  have h1 : u1.toBitVec.toNat < 256 := u1.toBitVec.isLt
  have h2 : u2.toBitVec.toNat < 256 := u2.toBitVec.isLt
  have h3 : u3.toBitVec.toNat < 256 := u3.toBitVec.isLt
  have hOrAdd : ∀ (a b w : Nat), b < 2 ^ w → (a <<< w ||| b) = a * 2 ^ w + b := by
    intro a b w hb
    rw [← Nat.shiftLeft_add_eq_or_of_lt hb, Nat.shiftLeft_eq]
  simp only [BitVec.toNat_ofInt, BitVec.toNat_append]
  rw [hOrAdd _ _ 8 h0,
      hOrAdd _ _ 16 (by omega : u1.toBitVec.toNat * 2 ^ 8 + u0.toBitVec.toNat < 2 ^ 16),
      hOrAdd _ _ 24 (by omega :
        u2.toBitVec.toNat * 2 ^ 16 + (u1.toBitVec.toNat * 2 ^ 8 + u0.toBitVec.toNat) < 2 ^ 24)]
  change ((((((0 * 256 + (u3.toBitVec.toNat : Int)) * 256 + (u2.toBitVec.toNat : Int)) * 256 +
      (u1.toBitVec.toNat : Int)) * 256 + (u0.toBitVec.toNat : Int)) % (2 ^ 32 : Int)).toNat) = _
  omega

private theorem ofBytes4_boot0U32At (o : Nat) :
    BitVec.ofInt 32 (Int.ofBytes [boot0ByteAt o, boot0ByteAt (o + 1),
      boot0ByteAt (o + 2), boot0ByteAt (o + 3)]) = boot0U32At o :=
  ofBytes4_eq_append _ _ _ _

private theorem cryptoMemV2_focus {m : CryptoMemV2} {tag : Nat} {r : CryptoRegionV2}
    {frame : Mem 32 → Prop} {dmem : Mem 32}
    (hM : m.Matches frame dmem) (hGet : m.get tag = some r) :
    ∃ Rest : Mem 32 → Prop, r.Valid ∧ (dmem =⋆ r.asSep ⋆ Rest) ∧
      ∀ (r' : CryptoRegionV2) (dmem' : Mem 32),
        r'.Valid → (dmem' =⋆ r'.asSep ⋆ Rest) → (m.set tag r').Matches frame dmem' := by
  rcases hM with ⟨hv0, hv1, hv2, hv3, hv4, hv5, hsep⟩
  unfold CryptoMemV2.asSep at hsep
  -- Normalize left-associated `r0 ⋆ r1 ⋆ r2 ⋆ r3 ⋆ r4 ⋆ r5 ⋆ frame` to right-associated
  have hRot : ∀ (A B C D E F G : Mem 32 → Prop),
      (A ⋆ B ⋆ C ⋆ D ⋆ E ⋆ F ⋆ G) = (A ⋆ (B ⋆ (C ⋆ (D ⋆ (E ⋆ (F ⋆ G)))))) := by
    intro A B C D E F G
    rw [Std.ExtHashMap.sep_assoc, Std.ExtHashMap.sep_assoc, Std.ExtHashMap.sep_assoc,
        Std.ExtHashMap.sep_assoc, Std.ExtHashMap.sep_assoc]
  rw [hRot] at hsep
  match tag with
  | 0 =>
    simp only [CryptoMemV2.get, Option.some.injEq] at hGet; subst hGet
    refine ⟨_, hv0, hsep, fun r' dmem' hv' hsep' => ⟨hv', hv1, hv2, hv3, hv4, hv5, ?_⟩⟩
    change (r'.asSep ⋆ m.r1.asSep ⋆ m.r2.asSep ⋆ m.r3.asSep ⋆ m.r4.asSep ⋆ m.r5.asSep ⋆ frame) dmem'
    rwa [hRot]
  | 1 =>
    simp only [CryptoMemV2.get, Option.some.injEq] at hGet; subst hGet
    rw [Std.ExtHashMap.sep_comm_l m.r0.asSep m.r1.asSep] at hsep
    refine ⟨_, hv1, hsep, fun r' dmem' hv' hsep' => ⟨hv0, hv', hv2, hv3, hv4, hv5, ?_⟩⟩
    change (m.r0.asSep ⋆ r'.asSep ⋆ m.r2.asSep ⋆ m.r3.asSep ⋆ m.r4.asSep ⋆ m.r5.asSep ⋆ frame) dmem'
    rw [hRot, Std.ExtHashMap.sep_comm_l m.r0.asSep r'.asSep]; exact hsep'
  | 2 =>
    simp only [CryptoMemV2.get, Option.some.injEq] at hGet; subst hGet
    rw [Std.ExtHashMap.sep_comm_l m.r1.asSep m.r2.asSep,
        Std.ExtHashMap.sep_comm_l m.r0.asSep m.r2.asSep] at hsep
    refine ⟨_, hv2, hsep, fun r' dmem' hv' hsep' => ⟨hv0, hv1, hv', hv3, hv4, hv5, ?_⟩⟩
    change (m.r0.asSep ⋆ m.r1.asSep ⋆ r'.asSep ⋆ m.r3.asSep ⋆ m.r4.asSep ⋆ m.r5.asSep ⋆ frame) dmem'
    rw [hRot, Std.ExtHashMap.sep_comm_l m.r1.asSep r'.asSep,
        Std.ExtHashMap.sep_comm_l m.r0.asSep r'.asSep]; exact hsep'
  | 3 =>
    simp only [CryptoMemV2.get, Option.some.injEq] at hGet; subst hGet
    rw [Std.ExtHashMap.sep_comm_l m.r2.asSep m.r3.asSep,
        Std.ExtHashMap.sep_comm_l m.r1.asSep m.r3.asSep,
        Std.ExtHashMap.sep_comm_l m.r0.asSep m.r3.asSep] at hsep
    refine ⟨_, hv3, hsep, fun r' dmem' hv' hsep' => ⟨hv0, hv1, hv2, hv', hv4, hv5, ?_⟩⟩
    change (m.r0.asSep ⋆ m.r1.asSep ⋆ m.r2.asSep ⋆ r'.asSep ⋆ m.r4.asSep ⋆ m.r5.asSep ⋆ frame) dmem'
    rw [hRot, Std.ExtHashMap.sep_comm_l m.r2.asSep r'.asSep,
        Std.ExtHashMap.sep_comm_l m.r1.asSep r'.asSep,
        Std.ExtHashMap.sep_comm_l m.r0.asSep r'.asSep]; exact hsep'
  | 4 =>
    simp only [CryptoMemV2.get, Option.some.injEq] at hGet; subst hGet
    rw [Std.ExtHashMap.sep_comm_l m.r3.asSep m.r4.asSep,
        Std.ExtHashMap.sep_comm_l m.r2.asSep m.r4.asSep,
        Std.ExtHashMap.sep_comm_l m.r1.asSep m.r4.asSep,
        Std.ExtHashMap.sep_comm_l m.r0.asSep m.r4.asSep] at hsep
    refine ⟨_, hv4, hsep, fun r' dmem' hv' hsep' => ⟨hv0, hv1, hv2, hv3, hv', hv5, ?_⟩⟩
    change (m.r0.asSep ⋆ m.r1.asSep ⋆ m.r2.asSep ⋆ m.r3.asSep ⋆ r'.asSep ⋆ m.r5.asSep ⋆ frame) dmem'
    rw [hRot, Std.ExtHashMap.sep_comm_l m.r3.asSep r'.asSep,
        Std.ExtHashMap.sep_comm_l m.r2.asSep r'.asSep,
        Std.ExtHashMap.sep_comm_l m.r1.asSep r'.asSep,
        Std.ExtHashMap.sep_comm_l m.r0.asSep r'.asSep]; exact hsep'
  | 5 =>
    simp only [CryptoMemV2.get, Option.some.injEq] at hGet; subst hGet
    rw [Std.ExtHashMap.sep_comm_l m.r4.asSep m.r5.asSep,
        Std.ExtHashMap.sep_comm_l m.r3.asSep m.r5.asSep,
        Std.ExtHashMap.sep_comm_l m.r2.asSep m.r5.asSep,
        Std.ExtHashMap.sep_comm_l m.r1.asSep m.r5.asSep,
        Std.ExtHashMap.sep_comm_l m.r0.asSep m.r5.asSep] at hsep
    refine ⟨_, hv5, hsep, fun r' dmem' hv' hsep' => ⟨hv0, hv1, hv2, hv3, hv4, hv', ?_⟩⟩
    change (m.r0.asSep ⋆ m.r1.asSep ⋆ m.r2.asSep ⋆ m.r3.asSep ⋆ m.r4.asSep ⋆ r'.asSep ⋆ frame) dmem'
    rw [hRot, Std.ExtHashMap.sep_comm_l m.r4.asSep r'.asSep,
        Std.ExtHashMap.sep_comm_l m.r3.asSep r'.asSep,
        Std.ExtHashMap.sep_comm_l m.r2.asSep r'.asSep,
        Std.ExtHashMap.sep_comm_l m.r1.asSep r'.asSep,
        Std.ExtHashMap.sep_comm_l m.r0.asSep r'.asSep]; exact hsep'
  | _ + 6 => simp [CryptoMemV2.get] at hGet

private theorem cryptoSymAluV2_sound (env : MmioEnv 32) {sz : Nat} {op : Operation}
    {cs cs' : CryptoSymStateV2} {frame : Mem 32 → Prop}
    {stIn : MachineState 32} {tick : Nat} {log : List (MmioEvent 32)}
    (hPc : stIn.pc = pc64 cs.pc)
    (hRegs : cs.regs.agrees cs.mem stIn.data.regs)
    (hMem : cs.mem.Matches frame stIn.data.dmem)
    (hStep : cryptoSymAluV2 sz op cs = some cs') {uCause : Nat} :
    ∃ mach',
      evalEffectsMmio bao1xCfg.priv env stIn tick log
        (execDecoded bao1xCfg stIn sz ⟨op⟩ .done) uCause = some (mach', log) ∧
      cs'.Matches frame { mach := mach', mmioLog := log, tick := tick + 1 } := by
  rcases cs with ⟨cpc, regs, mem⟩; dsimp only at hPc hRegs hMem
  have hReg : ∀ (rd : Reg) (rv : RVal),
      cs' = ⟨cpc + BitVec.ofNat 32 sz, regs.set rd rv, mem⟩ → rv.ValidV2 mem →
      evalEffectsMmio bao1xCfg.priv env stIn tick log
        (execDecoded bao1xCfg stIn sz ⟨op⟩ .done) uCause =
        some (⟨{ stIn.data with regs := stIn.data.regs.set rd rv.eval },
               pc64 (cpc + BitVec.ofNat 32 sz)⟩, log) →
      ∃ mach',
        evalEffectsMmio bao1xCfg.priv env stIn tick log
          (execDecoded bao1xCfg stIn sz ⟨op⟩ .done) uCause = some (mach', log) ∧
        cs'.Matches frame { mach := mach', mmioLog := log, tick := tick + 1 } := by
    intro rd rv hEq hV hEv; subst hEq
    exact ⟨_, hEv, rfl, CryptoRegsV2.set_agrees hRegs rd rv hV, hMem⟩
  unfold cryptoSymAluV2 at hStep
  cases op with
  | LUI rd imm =>
    cases imm with
    | int64 i =>
      dsimp only at hStep; rw [CryptoRegsV2.withSet_eq] at hStep; injection hStep with hEq
      refine hReg rd _ hEq.symm trivial ?_
      unfold execDecoded Instr.interp Operation.interp MachineData.setReg
      dsimp only [evalEffectsMmio, ConstExpr.interp!, Config.bits, Xlen.bits, bao1xCfg, RVal.eval]
      rw [bv32_signExtend_self_v2, hPc, pc64_add_nat_v2]
    | _ => cases hStep
  | AUIPC rd imm =>
    cases imm with
    | int64 i =>
      dsimp only at hStep; rw [CryptoRegsV2.withSet_eq] at hStep; injection hStep with hEq
      refine hReg rd _ hEq.symm trivial ?_
      unfold execDecoded Instr.interp Operation.interp MachineData.setReg
      dsimp only [evalEffectsMmio, ConstExpr.interp!, Config.bits, Xlen.bits, bao1xCfg, RVal.eval]
      rw [hPc, pc64_add_nat_v2, pc32_pc64, bv32_signExtend_self_v2]
    | _ => cases hStep
  | ADDI rd rs1 imm =>
    cases imm with
    | int64 i =>
      dsimp only at hStep
      cases hR1 : regs.get rs1 with
      | ptr tag base off =>
        rw [hR1] at hStep; dsimp only at hStep; rw [CryptoRegsV2.withSet_eq] at hStep
        injection hStep with hEq
        have hV1 : RVal.ValidV2 mem (.ptr tag base (off + i.toBitVec.setWidth 32)) := by
          have := (hRegs rs1).2; rw [hR1] at this; exact this
        refine hReg rd _ hEq.symm hV1 ?_
        unfold execDecoded Instr.interp Operation.interp MachineData.setReg
        dsimp only [evalEffectsMmio, ConstExpr.interp!, Config.bits, Xlen.bits, bao1xCfg, RVal.eval]
        rw [(hRegs rs1).1, hR1]; dsimp only [RVal.eval]
        rw [hPc, pc64_add_nat_v2, BitVec.add_assoc]
      | val v =>
        rw [hR1] at hStep; dsimp only at hStep; rw [CryptoRegsV2.withSet_eq] at hStep
        injection hStep with hEq; refine hReg rd _ hEq.symm trivial ?_
        unfold execDecoded Instr.interp Operation.interp MachineData.setReg
        dsimp only [evalEffectsMmio, ConstExpr.interp!, Config.bits, Xlen.bits, bao1xCfg, RVal.eval]
        rw [(hRegs rs1).1, hR1]; dsimp only [RVal.eval]; rw [hPc, pc64_add_nat_v2]
    | _ => cases hStep
  | SLTI rd rs1 imm =>
    cases imm with
    | int64 i =>
      dsimp only at hStep; rw [withVal1_eq_v2, CryptoRegsV2.withSet_eq] at hStep
      injection hStep with hEq; refine hReg rd _ hEq.symm trivial ?_
      unfold execDecoded Instr.interp Operation.interp MachineData.setReg
      dsimp only [evalEffectsMmio, ConstExpr.interp!, Config.bits, Xlen.bits, bao1xCfg]
      rw [(hRegs rs1).1, hPc, pc64_add_nat_v2]
      by_cases hlt : (regs.get rs1).eval.slt (i.toBitVec.setWidth 32) = true
      · simp only [hlt, ↓reduceIte]; rfl
      · simp only [hlt, Bool.false_eq_true, ↓reduceIte]; rfl
    | _ => cases hStep
  | SLTIU rd rs1 imm =>
    cases imm with
    | int64 i =>
      dsimp only at hStep; rw [withVal1_eq_v2, CryptoRegsV2.withSet_eq] at hStep
      injection hStep with hEq; refine hReg rd _ hEq.symm trivial ?_
      unfold execDecoded Instr.interp Operation.interp MachineData.setReg
      dsimp only [evalEffectsMmio, ConstExpr.interp!, Config.bits, Xlen.bits, bao1xCfg]
      rw [(hRegs rs1).1, hPc, pc64_add_nat_v2]
      by_cases hlt : (regs.get rs1).eval.ult (i.toBitVec.setWidth 32) = true
      · simp only [hlt, ↓reduceIte]; rfl
      · simp only [hlt, Bool.false_eq_true, ↓reduceIte]; rfl
    | _ => cases hStep
  | XORI rd rs1 imm | ORI rd rs1 imm | ANDI rd rs1 imm =>
    cases imm with
    | int64 i =>
      dsimp only at hStep; rw [withVal1_eq_v2, CryptoRegsV2.withSet_eq] at hStep
      injection hStep with hEq; refine hReg rd _ hEq.symm trivial ?_
      unfold execDecoded Instr.interp Operation.interp MachineData.setReg
      dsimp only [evalEffectsMmio, ConstExpr.interp!, Config.bits, Xlen.bits, bao1xCfg]
      rw [(hRegs rs1).1, hPc, pc64_add_nat_v2]; rfl
    | _ => cases hStep
  | SLLI rd rs1 sh | SRLI rd rs1 sh | SRAI rd rs1 sh =>
    dsimp only at hStep; split at hStep
    · rename_i hShB; have hSh : sh < 32 := Nat.blt_eq.mp hShB
      rw [withVal1_eq_v2, CryptoRegsV2.withSet_eq] at hStep
      injection hStep with hEq; refine hReg rd _ hEq.symm trivial ?_
      unfold execDecoded Instr.interp Operation.interp MachineData.setReg
      dsimp only [evalEffectsMmio, Config.bits, Xlen.bits, bao1xCfg]
      rw [decide_eq_true hSh]; dsimp only [evalEffectsMmio]
      rw [(hRegs rs1).1, hPc, pc64_add_nat_v2]; rfl
    · cases hStep
  | ADD rd rs1 rs2 =>
    dsimp only at hStep
    cases h1 : regs.get rs1 with
    | val v1 =>
      cases h2 : regs.get rs2 with
      | val v2 =>
        rw [h1, h2] at hStep; dsimp only at hStep; rw [CryptoRegsV2.withSet_eq] at hStep
        injection hStep with hEq; refine hReg rd _ hEq.symm trivial ?_
        unfold execDecoded Instr.interp Operation.interp MachineData.setReg
        dsimp only [evalEffectsMmio, Config.bits, Xlen.bits, bao1xCfg, RVal.eval]
        rw [(hRegs rs1).1, (hRegs rs2).1, h1, h2]; dsimp only [RVal.eval]; rw [hPc, pc64_add_nat_v2]
      | ptr tag base off =>
        rw [h1, h2] at hStep; dsimp only at hStep; rw [CryptoRegsV2.withSet_eq] at hStep
        injection hStep with hEq
        have hV2 : RVal.ValidV2 mem (.ptr tag base (off + v1)) := by
          have := (hRegs rs2).2; rw [h2] at this; exact this
        refine hReg rd _ hEq.symm hV2 ?_
        unfold execDecoded Instr.interp Operation.interp MachineData.setReg
        dsimp only [evalEffectsMmio, Config.bits, Xlen.bits, bao1xCfg, RVal.eval]
        rw [(hRegs rs1).1, (hRegs rs2).1, h1, h2]; dsimp only [RVal.eval]
        rw [hPc, pc64_add_nat_v2, BitVec.add_comm v1 (base + off), BitVec.add_assoc]
    | ptr tag base off =>
      cases h2 : regs.get rs2 with
      | val v2 =>
        rw [h1, h2] at hStep; dsimp only at hStep; rw [CryptoRegsV2.withSet_eq] at hStep
        injection hStep with hEq
        have hV1 : RVal.ValidV2 mem (.ptr tag base (off + v2)) := by
          have := (hRegs rs1).2; rw [h1] at this; exact this
        refine hReg rd _ hEq.symm hV1 ?_
        unfold execDecoded Instr.interp Operation.interp MachineData.setReg
        dsimp only [evalEffectsMmio, Config.bits, Xlen.bits, bao1xCfg, RVal.eval]
        rw [(hRegs rs1).1, (hRegs rs2).1, h1, h2]; dsimp only [RVal.eval]
        rw [hPc, pc64_add_nat_v2, BitVec.add_assoc]
      | ptr _ _ _ =>
        rw [h1, h2] at hStep; dsimp only at hStep; rw [CryptoRegsV2.withSet_eq] at hStep
        injection hStep with hEq; refine hReg rd _ hEq.symm trivial ?_
        unfold execDecoded Instr.interp Operation.interp MachineData.setReg
        dsimp only [evalEffectsMmio, Config.bits, Xlen.bits, bao1xCfg, RVal.eval]
        rw [(hRegs rs1).1, (hRegs rs2).1, h1, h2]; dsimp only [RVal.eval]; rw [hPc, pc64_add_nat_v2]
  | SUB rd rs1 rs2 | SLL rd rs1 rs2 | XOR rd rs1 rs2 | SRL rd rs1 rs2 | SRA rd rs1 rs2
  | OR rd rs1 rs2 | AND rd rs1 rs2 | MUL rd rs1 rs2 | MULHU rd rs1 rs2 =>
    dsimp only at hStep; rw [withVal2_eq_v2, CryptoRegsV2.withSet_eq] at hStep
    injection hStep with hEq; refine hReg rd _ hEq.symm trivial ?_
    unfold execDecoded Instr.interp Operation.interp MachineData.setReg
    dsimp only [evalEffectsMmio, Config.bits, Xlen.bits, bao1xCfg]
    rw [(hRegs rs1).1, (hRegs rs2).1, hPc, pc64_add_nat_v2]; rfl
  | SLT rd rs1 rs2 =>
    dsimp only at hStep; rw [withVal2_eq_v2, CryptoRegsV2.withSet_eq] at hStep
    injection hStep with hEq; refine hReg rd _ hEq.symm trivial ?_
    unfold execDecoded Instr.interp Operation.interp MachineData.setReg
    dsimp only [evalEffectsMmio, Config.bits, Xlen.bits, bao1xCfg]
    rw [(hRegs rs1).1, (hRegs rs2).1, hPc, pc64_add_nat_v2]
    by_cases hlt : (regs.get rs1).eval.slt (regs.get rs2).eval = true
    · simp only [hlt, ↓reduceIte]; rfl
    · simp only [hlt, Bool.false_eq_true, ↓reduceIte]; rfl
  | SLTU rd rs1 rs2 =>
    dsimp only at hStep; rw [withVal2_eq_v2, CryptoRegsV2.withSet_eq] at hStep
    injection hStep with hEq; refine hReg rd _ hEq.symm trivial ?_
    unfold execDecoded Instr.interp Operation.interp MachineData.setReg
    dsimp only [evalEffectsMmio, Config.bits, Xlen.bits, bao1xCfg]
    rw [(hRegs rs1).1, (hRegs rs2).1, hPc, pc64_add_nat_v2]
    by_cases hlt : (regs.get rs1).eval.ult (regs.get rs2).eval = true
    · simp only [hlt, ↓reduceIte]; rfl
    · simp only [hlt, Bool.false_eq_true, ↓reduceIte]; rfl
  | JAL rd target =>
    cases target with
    | int64 imm =>
      dsimp only at hStep; split at hStep
      · rename_i hAlB
        have hAl : (cpc + imm.toBitVec.setWidth 32).toNat % 2 = 0 := beq_iff_eq.mp hAlB
        rw [CryptoRegsV2.withSet_eq] at hStep; injection hStep with hEq; subst hEq
        refine ⟨⟨{ stIn.data with regs := stIn.data.regs.set rd (cpc + BitVec.ofNat 32 sz) },
          pc64 (cpc + imm.toBitVec.setWidth 32)⟩, ?_,
          rfl, CryptoRegsV2.set_agrees hRegs rd (.val (cpc + BitVec.ofNat 32 sz)) trivial, hMem⟩
        unfold execDecoded Instr.interp Operation.interp ConstExpr.evalBranchTarget
          MachineData.setReg
        dsimp only [evalEffectsMmio, Config.bits, Config.ialign, Xlen.bits, bao1xCfg]
        rw [hPc, pc64_add_nat_v2, pc32_pc64, pc64_add_int64_setWidth32_v2]
        simp only [hAl, ↓reduceIte]; rfl
      · cases hStep
    | _ => cases hStep
  | JALR rd rs1 off =>
    cases off with
    | int64 imm =>
      dsimp only at hStep
      cases hRs1 : regs.get rs1 with
      | ptr _ _ _ => rw [hRs1] at hStep; cases hStep
      | val base =>
        rw [hRs1] at hStep; dsimp only at hStep; split at hStep
        · rename_i hAlB
          have hAl : ((base + imm.toBitVec.setWidth 32) &&& ~~~1#32).toNat % 2 = 0 :=
            beq_iff_eq.mp hAlB
          rw [CryptoRegsV2.withSet_eq] at hStep; injection hStep with hEq; subst hEq
          have hr : stIn.data.regs.get rs1 = base := by rw [(hRegs rs1).1, hRs1]; rfl
          refine ⟨⟨{ stIn.data with regs := stIn.data.regs.set rd (cpc + BitVec.ofNat 32 sz) },
            pc64 ((base + imm.toBitVec.setWidth 32) &&& ~~~1#32)⟩, ?_,
            rfl, CryptoRegsV2.set_agrees hRegs rd (.val (cpc + BitVec.ofNat 32 sz)) trivial, hMem⟩
          unfold execDecoded Instr.interp Operation.interp MachineData.setReg
          dsimp only [evalEffectsMmio, ConstExpr.interp!, Config.bits, Config.ialign, Xlen.bits,
                      bao1xCfg]
          rw [hr, hPc, pc64_add_nat_v2, pc32_pc64]
          have hTgt : (Int64.ofBitVec
              ((base + imm.toBitVec.setWidth 32 &&& ~~~1#32).zeroExtend 64)).toBitVec.setWidth 32 =
              (base + imm.toBitVec.setWidth 32) &&& ~~~1#32 := pc32_pc64 _
          simp only [hTgt, hAl, ↓reduceIte]; rfl
        · cases hStep
    | _ => cases hStep
  | _ => cases hStep

private theorem eval_lw_ok (env : MmioEnv 32) {sz : Nat} {rd breg : Reg} {imm : Int64}
    {cpc addr val : BitVec 32} {stIn : MachineState 32} {tick : Nat} {log : List (MmioEvent 32)}
    {uCause : Nat} (hPc : stIn.pc = pc64 cpc)
    (hAddr : stIn.data.regs.get breg + imm.toBitVec.setWidth 32 = addr)
    (hAl : isAligned MemWidth.W32 addr = true)
    (hLoad : ∃ bs : List UInt8, Mem.loadInt stIn.data.dmem addr 4 = some (Int.ofBytes bs) ∧
        BitVec.ofInt 32 (Int.ofBytes bs) = val) :
    evalEffectsMmio bao1xCfg.priv env stIn tick log
      (execDecoded bao1xCfg stIn sz ⟨.LW rd ⟨breg, .int64 imm⟩⟩ .done) uCause =
      some (⟨{ stIn.data with regs := stIn.data.regs.set rd val },
             pc64 (cpc + BitVec.ofNat 32 sz)⟩, log) := by
  unfold execDecoded Instr.interp Operation.interp MemExpr.eval MachineData.load MachineData.setReg
  dsimp only [evalEffectsMmio, ConstExpr.interp!, Config.bits, Xlen.bits,
              MemWidth.bytes, MemWidth.bits, bao1xCfg]
  simp only [hAddr, hAl, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  rw [require_access_evalMmio_v2 env stIn tick log .require_read_access (fun _ _ => rfl)]
  rcases hLoad with ⟨bs, hL, hV⟩
  rw [hL]; dsimp only [evalEffectsMmio]
  rw [hV, bv32_signExtend_self_v2, hPc, pc64_add_nat_v2]

private theorem eval_sw_ok (env : MmioEnv 32) {sz : Nat} {rs2 breg : Reg} {imm : Int64}
    {cpc addr v : BitVec 32} {old : Int} {stIn : MachineState 32} {tick : Nat}
    {log : List (MmioEvent 32)} {uCause : Nat} (hPc : stIn.pc = pc64 cpc)
    (hAddr : stIn.data.regs.get breg + imm.toBitVec.setWidth 32 = addr)
    (hAl : isAligned MemWidth.W32 addr = true)
    (hLoad : Mem.loadInt stIn.data.dmem addr 4 = some old)
    (hVal : (stIn.data.regs.get rs2).setWidth 32 = v) :
    evalEffectsMmio bao1xCfg.priv env stIn tick log
      (execDecoded bao1xCfg stIn sz ⟨.SW rs2 ⟨breg, .int64 imm⟩⟩ .done) uCause =
      some (⟨{ stIn.data with dmem := Mem.storeInt stIn.data.dmem addr 4 v.toInt },
             pc64 (cpc + BitVec.ofNat 32 sz)⟩, log) := by
  unfold execDecoded Instr.interp Operation.interp MemExpr.eval MachineData.store
  dsimp only [evalEffectsMmio, ConstExpr.interp!, Config.bits, Xlen.bits, MemWidth.bytes, bao1xCfg]
  simp only [hAddr, hAl, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  rw [require_access_evalMmio_v2 env stIn tick log .require_write_access (fun _ _ => rfl),
      hLoad, hVal]
  dsimp only [evalEffectsMmio]; rw [hPc, pc64_add_nat_v2]

private theorem cryptoSymMemV2_sound (env : MmioEnv 32) {sz : Nat} {op : Operation}
    {cs cs' : CryptoSymStateV2} {frame : Mem 32 → Prop}
    {stIn : MachineState 32} {tick : Nat} {log : List (MmioEvent 32)}
    (hPc : stIn.pc = pc64 cs.pc)
    (hRegs : cs.regs.agrees cs.mem stIn.data.regs)
    (hMem : cs.mem.Matches frame stIn.data.dmem)
    (hStep : cryptoSymMemV2 sz op cs = some cs') {uCause : Nat} :
    ∃ mach',
      evalEffectsMmio bao1xCfg.priv env stIn tick log
        (execDecoded bao1xCfg stIn sz ⟨op⟩ .done) uCause = some (mach', log) ∧
      cs'.Matches frame { mach := mach', mmioLog := log, tick := tick + 1 } := by
  rcases cs with ⟨cpc, regs, mem⟩; dsimp only at hPc hRegs hMem
  have hReg : ∀ (rd : Reg) (rv : RVal),
      cs' = ⟨cpc + BitVec.ofNat 32 sz, regs.set rd rv, mem⟩ → rv.ValidV2 mem →
      evalEffectsMmio bao1xCfg.priv env stIn tick log
        (execDecoded bao1xCfg stIn sz ⟨op⟩ .done) uCause =
        some (⟨{ stIn.data with regs := stIn.data.regs.set rd rv.eval },
               pc64 (cpc + BitVec.ofNat 32 sz)⟩, log) →
      ∃ mach',
        evalEffectsMmio bao1xCfg.priv env stIn tick log
          (execDecoded bao1xCfg stIn sz ⟨op⟩ .done) uCause = some (mach', log) ∧
        cs'.Matches frame { mach := mach', mmioLog := log, tick := tick + 1 } := by
    intro rd rv hEq hV hEv; subst hEq
    exact ⟨_, hEv, rfl, CryptoRegsV2.set_agrees hRegs rd rv hV, hMem⟩
  unfold cryptoSymMemV2 at hStep
  cases op with
  | LW rd me =>
    rcases me with ⟨breg, offset⟩; cases offset with
    | int64 imm =>
      dsimp only at hStep
      cases hB : regs.get breg with
      | val _ => rw [hB] at hStep; cases hStep
      | ptr tag pbase off =>
        rw [hB] at hStep; dsimp only at hStep
        cases hG : mem.get tag with
        | none => rw [hG] at hStep; cases hStep
        | some reg =>
          rw [hG] at hStep
          have hBaseEq : pbase = reg.base := by
            have hv := (hRegs breg).2; rw [hB] at hv
            exact hv.trans (CryptoMemV2.baseOf_eq_of_get hG)
          let eff := off + imm.toBitVec.setWidth 32
          have hAddrEq : stIn.data.regs.get breg + imm.toBitVec.setWidth 32 = reg.base + eff := by
            rw [(hRegs breg).1, hB]; dsimp only [RVal.eval, eff]
            rw [hBaseEq]; exact BitVec.add_assoc reg.base off _
          cases reg with
          | empty | byte _ _ _ => cases hStep
          | word base nWords words =>
            dsimp only at hStep; split at hStep
            · rename_i hCond; rw [CryptoRegsV2.withSet_eq] at hStep; injection hStep with hEq
              simp only [Bool.and_eq_true, beq_iff_eq, Nat.ble_eq] at hCond
              have hAl0 : eff.toNat % 4 = 0 := hCond.1
              have hBnd0 : eff.toNat + 4 ≤ 4 * nWords := hCond.2
              obtain ⟨Rest, ⟨hb4, hbWrap⟩, hSep, _⟩ := cryptoMemV2_focus hMem hG
              have hSp := wordWords_sep_split base nWords (eff.toNat / 4) words
                (by omega) (by omega)
              rw [show 4 * (eff.toNat / 4) = eff.toNat by omega, bv32_ofNat_toNat_v2] at hSp
              dsimp only [CryptoRegionV2.asSep, CryptoRegionV2.toBytes, CryptoRegionV2.base] at hSep
              rw [hSp, Std.ExtHashMap.sep_assoc] at hSep
              have hLoad := Mem.loadInt_sep (Int.toBytes 4 (words (eff.toNat / 4)).toInt)
                (base + eff) 4 _ stIn.data.dmem hSep (Int.toBytes_length 4 _) (by decide)
              exact hReg rd _ hEq.symm trivial (eval_lw_ok env hPc hAddrEq
                (isAligned_w32_add_v2 base eff hb4 hAl0 (by omega))
                ⟨_, hLoad, BitVec.ofInt_ofBytes_toBytes 32 4 rfl _⟩)
            · cases hStep
          | wordTree base depth nWords tree =>
            dsimp only at hStep; split at hStep
            · rename_i hCond; rw [CryptoRegsV2.withSet_eq] at hStep; injection hStep with hEq
              simp only [Bool.and_eq_true, beq_iff_eq, Nat.ble_eq] at hCond
              have hAl0 : eff.toNat % 4 = 0 := hCond.1
              have hBnd0 : eff.toNat + 4 ≤ 4 * nWords := hCond.2
              obtain ⟨Rest, ⟨hb4, hbWrap, _, _⟩, hSep, _⟩ := cryptoMemV2_focus hMem hG
              have hSp := wordWords_sep_split base nWords (eff.toNat / 4)
                (fun i => tree.get depth i) (by omega) (by omega)
              rw [show 4 * (eff.toNat / 4) = eff.toNat by omega, bv32_ofNat_toNat_v2] at hSp
              dsimp only [CryptoRegionV2.asSep, CryptoRegionV2.toBytes, CryptoRegionV2.base] at hSep
              rw [hSp, Std.ExtHashMap.sep_assoc] at hSep
              have hLoad := Mem.loadInt_sep (Int.toBytes 4 (tree.get depth (eff.toNat / 4)).toInt)
                (base + eff) 4 _ stIn.data.dmem hSep (Int.toBytes_length 4 _) (by decide)
              exact hReg rd _ hEq.symm trivial (eval_lw_ok env hPc hAddrEq
                (isAligned_w32_add_v2 base eff hb4 hAl0 (by omega))
                ⟨_, hLoad, BitVec.ofInt_ofBytes_toBytes 32 4 rfl _⟩)
            · cases hStep
          | rodata roOff roLen =>
            dsimp only at hStep; split at hStep
            · rename_i hCond; rw [CryptoRegsV2.withSet_eq] at hStep; injection hStep with hEq
              simp only [Bool.and_eq_true, beq_iff_eq, Nat.ble_eq] at hCond
              have hAl0 : eff.toNat % 4 = 0 := hCond.1
              have hBnd0 : eff.toNat + 4 ≤ roLen := hCond.2
              obtain ⟨Rest, ⟨hRo4, hRoBnd⟩, hSep, _⟩ := cryptoMemV2_focus hMem hG
              have hRoSize : bao1xBoot0Size = 93296 := rfl
              rw [hRoSize] at hRoBnd
              have hB0 : BOOT0_START.toNat = 0x60000000 := rfl
              have hBaseEqN : (BOOT0_START + BitVec.ofNat 32 roOff).toNat = 0x60000000 + roOff := by
                rw [BitVec.toNat_add, hB0, BitVec.toNat_ofNat,
                    Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
              have hSp := byteSlice_sep_split4 (BOOT0_START + BitVec.ofNat 32 roOff) roLen
                eff.toNat (fun i => boot0ByteAt (roOff + i)) hBnd0 (by omega)
              rw [bv32_ofNat_toNat_v2] at hSp
              dsimp only [CryptoRegionV2.asSep, CryptoRegionV2.toBytes, CryptoRegionV2.base] at hSep
              rw [hSp, Std.ExtHashMap.sep_assoc] at hSep
              have hLoad := Mem.loadInt_sep _ ((BOOT0_START + BitVec.ofNat 32 roOff) + eff)
                4 _ stIn.data.dmem hSep rfl (by decide)
              have hAddAssoc : ∀ k, roOff + (eff.toNat + k) = (roOff + eff.toNat) + k :=
                fun k => (Nat.add_assoc roOff eff.toNat k).symm
              rw [hAddAssoc 1, hAddAssoc 2, hAddAssoc 3] at hLoad
              exact hReg rd _ hEq.symm trivial (eval_lw_ok env hPc hAddrEq
                (isAligned_w32_add_v2 (BOOT0_START + BitVec.ofNat 32 roOff) eff
                  (by rw [hBaseEqN]; omega) hAl0 (by rw [hBaseEqN]; omega))
                ⟨_, hLoad, ofBytes4_boot0U32At _⟩)
            · cases hStep
    | _ => cases hStep
  | SW rs2 me =>
    rcases me with ⟨breg, offset⟩; cases offset with
    | int64 imm =>
      dsimp only at hStep
      cases hB : regs.get breg with
      | val _ => rw [hB] at hStep; cases hStep
      | ptr tag pbase off =>
        rw [hB] at hStep; dsimp only at hStep
        cases hG : mem.get tag with
        | none => rw [hG] at hStep; cases hStep
        | some reg =>
          rw [hG] at hStep
          have hBaseEq : pbase = reg.base := by
            have hv := (hRegs breg).2; rw [hB] at hv
            exact hv.trans (CryptoMemV2.baseOf_eq_of_get hG)
          let eff := off + imm.toBitVec.setWidth 32
          let v := (regs.get rs2).eval
          have hAddrEq : stIn.data.regs.get breg + imm.toBitVec.setWidth 32 = reg.base + eff := by
            rw [(hRegs breg).1, hB]; dsimp only [RVal.eval, eff]
            rw [hBaseEq]; exact BitVec.add_assoc reg.base off _
          have hValEq : (stIn.data.regs.get rs2).setWidth 32 = v := by
            rw [bv32_setWidth_self_v2, (hRegs rs2).1]
          cases reg with
          | empty | byte _ _ _ | rodata _ _ => cases hStep
          | word base nWords words =>
            dsimp only at hStep; split at hStep
            · rename_i hCond; rw [withVal1_eq_v2, CryptoMemV2.withSet_eq] at hStep
              injection hStep with hEq; subst hEq
              simp only [Bool.and_eq_true, beq_iff_eq, Nat.ble_eq] at hCond
              have hAl0 : eff.toNat % 4 = 0 := hCond.1
              have hBnd0 : eff.toNat + 4 ≤ 4 * nWords := hCond.2
              obtain ⟨Rest, ⟨hb4, hbWrap⟩, hSep, hRebuild⟩ := cryptoMemV2_focus hMem hG
              have hSp := wordWords_sep_split base nWords (eff.toNat / 4) words
                (by omega) (by omega)
              have hSp' := wordWords_update_eq base nWords (eff.toNat / 4) words
                (fun j => if j == eff.toNat / 4 then v else words j) v (by omega) (by omega)
                (fun _ _ => rfl)
              rw [show 4 * (eff.toNat / 4) = eff.toNat by omega, bv32_ofNat_toNat_v2] at hSp hSp'
              dsimp only [CryptoRegionV2.asSep, CryptoRegionV2.toBytes, CryptoRegionV2.base] at hSep
              rw [hSp, Std.ExtHashMap.sep_assoc] at hSep
              have hLoad := Mem.loadInt_sep (Int.toBytes 4 (words (eff.toNat / 4)).toInt)
                (base + eff) 4 _ stIn.data.dmem hSep (Int.toBytes_length 4 _) (by decide)
              have hSt := Mem.storeInt_sep (base + eff) 4
                (Int.toBytes 4 (words (eff.toNat / 4)).toInt)
                _ stIn.data.dmem ⟨hSep, Int.toBytes_length 4 _⟩ v.toInt
              rw [← Std.ExtHashMap.sep_assoc, ← hSp'] at hSt
              exact ⟨_, eval_sw_ok env hPc hAddrEq
                (isAligned_w32_add_v2 base eff hb4 hAl0 (by omega)) hLoad hValEq,
                rfl, CryptoRegsV2.agrees_set_mem hG rfl hRegs,
                hRebuild (CryptoRegionV2.word base nWords
                  (fun j => if j == eff.toNat / 4 then v else words j)) _ ⟨hb4, hbWrap⟩ hSt⟩
            · cases hStep
          | wordTree base depth nWords tree =>
            dsimp only at hStep; split at hStep
            · rename_i hCond
              rw [withVal1_eq_v2, Tree4.withSet_eq, CryptoMemV2.withSet_eq] at hStep
              injection hStep with hEq; subst hEq
              simp only [Bool.and_eq_true, beq_iff_eq, Nat.ble_eq] at hCond
              have hAl0 : eff.toNat % 4 = 0 := hCond.1
              have hBnd0 : eff.toNat + 4 ≤ 4 * nWords := hCond.2
              obtain ⟨Rest, ⟨hb4, hbWrap, hFit, hWf⟩, hSep, hRebuild⟩ := cryptoMemV2_focus hMem hG
              have hSp := wordWords_sep_split base nWords (eff.toNat / 4)
                (fun i => tree.get depth i) (by omega) (by omega)
              have hSp' := wordWords_update_eq base nWords (eff.toNat / 4)
                (fun i => tree.get depth i)
                (fun i => (tree.set depth (eff.toNat / 4) v).get depth i)
                v (by omega) (by omega)
                (fun j hj => WordTree4.get_set depth tree (eff.toNat / 4) j v hWf
                  (by omega) (by omega))
              rw [show 4 * (eff.toNat / 4) = eff.toNat by omega, bv32_ofNat_toNat_v2] at hSp hSp'
              dsimp only [CryptoRegionV2.asSep, CryptoRegionV2.toBytes, CryptoRegionV2.base] at hSep
              rw [hSp, Std.ExtHashMap.sep_assoc] at hSep
              have hLoad := Mem.loadInt_sep (Int.toBytes 4 (tree.get depth (eff.toNat / 4)).toInt)
                (base + eff) 4 _ stIn.data.dmem hSep (Int.toBytes_length 4 _) (by decide)
              have hSt := Mem.storeInt_sep (base + eff) 4
                (Int.toBytes 4 (tree.get depth (eff.toNat / 4)).toInt)
                _ stIn.data.dmem ⟨hSep, Int.toBytes_length 4 _⟩ v.toInt
              rw [← Std.ExtHashMap.sep_assoc, ← hSp'] at hSt
              exact ⟨_, eval_sw_ok env hPc hAddrEq
                (isAligned_w32_add_v2 base eff hb4 hAl0 (by omega)) hLoad hValEq,
                rfl, CryptoRegsV2.agrees_set_mem hG rfl hRegs,
                hRebuild (CryptoRegionV2.wordTree base depth nWords
                  (tree.set depth (eff.toNat / 4) v)) _
                  ⟨hb4, hbWrap, hFit, WordTree4.wf_set depth tree _ v hWf⟩ hSt⟩
            · cases hStep
    | _ => cases hStep
  | LBU rd me | LB rd me =>
    rcases me with ⟨breg, offset⟩; cases offset with
    | int64 imm =>
      dsimp only at hStep
      cases hB : regs.get breg with
      | val _ => rw [hB] at hStep; cases hStep
      | ptr tag pbase off =>
        rw [hB] at hStep; dsimp only at hStep
        cases hG : mem.get tag with
        | none => rw [hG] at hStep; cases hStep
        | some reg =>
          rw [hG] at hStep
          have hBaseEq : pbase = reg.base := by
            have hv := (hRegs breg).2; rw [hB] at hv
            exact hv.trans (CryptoMemV2.baseOf_eq_of_get hG)
          let eff := off + imm.toBitVec.setWidth 32
          have hAddrEq : stIn.data.regs.get breg + imm.toBitVec.setWidth 32 = reg.base + eff := by
            rw [(hRegs breg).1, hB]; dsimp only [RVal.eval, eff]
            rw [hBaseEq]; exact BitVec.add_assoc reg.base off _
          cases reg with
          | empty | word _ _ _ | wordTree _ _ _ _ => cases hStep
          | byte base nBytes bytes =>
            dsimp only at hStep; split at hStep
            · rename_i hBndB
              have hBnd : eff.toNat < nBytes := Nat.blt_eq.mp hBndB
              rw [CryptoRegsV2.withSet_eq] at hStep; injection hStep with hEq
              obtain ⟨Rest, hbWrap, hSep, _⟩ := cryptoMemV2_focus hMem hG
              dsimp only [CryptoRegionV2.Valid] at hbWrap
              have hSp := byteSlice_sep_split base nBytes eff.toNat bytes hBnd (by omega)
              rw [bv32_ofNat_toNat_v2] at hSp
              dsimp only [CryptoRegionV2.asSep, CryptoRegionV2.toBytes, CryptoRegionV2.base] at hSep
              rw [hSp, Std.ExtHashMap.sep_assoc] at hSep
              have hLoad := Mem.loadInt_sep [bytes eff.toNat] (base + eff) 1 _ stIn.data.dmem
                hSep rfl (by decide)
              refine hReg rd _ hEq.symm trivial ?_
              unfold execDecoded Instr.interp Operation.interp MemExpr.eval
                MachineData.load MachineData.setReg
              dsimp only [evalEffectsMmio, ConstExpr.interp!, Config.bits, Xlen.bits,
                          MemWidth.bytes, MemWidth.bits, isAligned, bao1xCfg, RVal.eval]
              simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
              rw [require_access_evalMmio_v2 env stIn tick log .require_read_access
                    (fun _ _ => rfl), hAddrEq]
              dsimp only [CryptoRegionV2.base]; rw [hLoad]
              dsimp only [evalEffectsMmio]; rw [bv8_ofInt_ofBytes_v2, hPc, pc64_add_nat_v2]
            · cases hStep
          | rodata roOff roLen =>
            dsimp only at hStep; split at hStep
            · rename_i hBndB
              have hBnd : eff.toNat < roLen := Nat.blt_eq.mp hBndB
              rw [CryptoRegsV2.withSet_eq] at hStep; injection hStep with hEq
              obtain ⟨Rest, ⟨_, hRoBnd⟩, hSep, _⟩ := cryptoMemV2_focus hMem hG
              have hRoSize : bao1xBoot0Size = 93296 := rfl
              have hSp := byteSlice_sep_split (BOOT0_START + BitVec.ofNat 32 roOff) roLen
                eff.toNat (fun i => boot0ByteAt (roOff + i)) hBnd (by omega)
              rw [bv32_ofNat_toNat_v2] at hSp
              dsimp only [CryptoRegionV2.asSep, CryptoRegionV2.toBytes, CryptoRegionV2.base] at hSep
              rw [hSp, Std.ExtHashMap.sep_assoc] at hSep
              have hLoad := Mem.loadInt_sep [boot0ByteAt (roOff + eff.toNat)]
                ((BOOT0_START + BitVec.ofNat 32 roOff) + eff) 1 _ stIn.data.dmem
                hSep rfl (by decide)
              refine hReg rd _ hEq.symm trivial ?_
              unfold execDecoded Instr.interp Operation.interp MemExpr.eval
                MachineData.load MachineData.setReg
              dsimp only [evalEffectsMmio, ConstExpr.interp!, Config.bits, Xlen.bits,
                          MemWidth.bytes, MemWidth.bits, isAligned, bao1xCfg, RVal.eval]
              simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
              rw [require_access_evalMmio_v2 env stIn tick log .require_read_access
                    (fun _ _ => rfl), hAddrEq]
              dsimp only [CryptoRegionV2.base]; rw [hLoad]
              dsimp only [evalEffectsMmio]; rw [bv8_ofInt_ofBytes_v2, hPc, pc64_add_nat_v2]
            · cases hStep
    | _ => cases hStep
  | SB rs2 me =>
    rcases me with ⟨breg, offset⟩; cases offset with
    | int64 imm =>
      dsimp only at hStep
      cases hB : regs.get breg with
      | val _ => rw [hB] at hStep; cases hStep
      | ptr tag pbase off =>
        rw [hB] at hStep; dsimp only at hStep
        cases hG : mem.get tag with
        | none => rw [hG] at hStep; cases hStep
        | some reg =>
          rw [hG] at hStep; cases reg with
          | empty | word _ _ _ | wordTree _ _ _ _ | rodata _ _ => cases hStep
          | byte base nBytes bytes =>
            dsimp only at hStep; split at hStep
            · rename_i hBndB
              have hBnd : (off + imm.toBitVec.setWidth 32).toNat < nBytes := Nat.blt_eq.mp hBndB
              rw [withVal1_eq_v2, CryptoMemV2.withSet_eq] at hStep; injection hStep with hEq
              subst hEq
              obtain ⟨Rest, hbWrap, hSep, hRebuild⟩ := cryptoMemV2_focus hMem hG
              dsimp only [CryptoRegionV2.Valid] at hbWrap
              let eff := off + imm.toBitVec.setWidth 32
              let b8 := (regs.get rs2).eval.setWidth 8
              have hSp := byteSlice_sep_split base nBytes eff.toNat bytes hBnd (by omega)
              have hSp' := byteSlice_update_eq base nBytes eff.toNat bytes
                (UInt8.ofBitVec b8) hBnd (by omega)
              rw [bv32_ofNat_toNat_v2] at hSp hSp'
              dsimp only [CryptoRegionV2.asSep, CryptoRegionV2.toBytes, CryptoRegionV2.base] at hSep
              rw [hSp, Std.ExtHashMap.sep_assoc] at hSep
              have hLoad := Mem.loadInt_sep [bytes eff.toNat] (base + eff) 1 _ stIn.data.dmem
                hSep rfl (by decide)
              have hSt := Mem.storeInt_sep (base + eff) 1 [bytes eff.toNat] _ stIn.data.dmem
                ⟨hSep, rfl⟩ b8.toInt
              have hEqB : Int.toBytes 1 b8.toInt = [UInt8.ofBitVec b8] :=
                (u8Bytes_eq_toBytes_v2 (UInt8.ofBitVec b8)).symm
              rw [hEqB, ← Std.ExtHashMap.sep_assoc, ← hSp'] at hSt
              have hMem' := hRebuild (CryptoRegionV2.byte base nBytes
                  (fun j => if j == eff.toNat then UInt8.ofBitVec b8 else bytes j))
                (Mem.storeInt stIn.data.dmem (base + eff) 1 b8.toInt) hbWrap hSt
              have hBaseEq : pbase = base := by
                have hv := (hRegs breg).2; rw [hB] at hv
                exact hv.trans (CryptoMemV2.baseOf_eq_of_get hG)
              have hAddrEq : stIn.data.regs.get breg + imm.toBitVec.setWidth 32 = base + eff := by
                rw [(hRegs breg).1, hB]; dsimp only [RVal.eval, eff]
                rw [hBaseEq]; exact BitVec.add_assoc base off _
              have hValEq : (stIn.data.regs.get rs2).setWidth 8 = b8 := by rw [(hRegs rs2).1]
              refine ⟨⟨{ stIn.data with
                  dmem := Mem.storeInt stIn.data.dmem (base + eff) 1 b8.toInt },
                pc64 (cpc + BitVec.ofNat 32 sz)⟩, ?_,
                rfl, CryptoRegsV2.agrees_set_mem hG rfl hRegs, hMem'⟩
              unfold execDecoded Instr.interp Operation.interp MemExpr.eval MachineData.store
              dsimp only [evalEffectsMmio, ConstExpr.interp!, Config.bits, Xlen.bits,
                          MemWidth.bytes, isAligned, bao1xCfg]
              simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
              rw [require_access_evalMmio_v2 env stIn tick log .require_write_access
                    (fun _ _ => rfl), hAddrEq, hLoad, hValEq]
              dsimp only [evalEffectsMmio]; rw [hPc, pc64_add_nat_v2]
            · cases hStep
    | _ => cases hStep
  | _ => cases hStep

private theorem cryptoSymOpV2_sound (env : MmioEnv 32) {sz : Nat} {op : Operation}
    {cs cs' : CryptoSymStateV2} {frame : Mem 32 → Prop}
    {stIn : MachineState 32} {tick : Nat} {log : List (MmioEvent 32)} {uCause : Nat}
    (hPc : stIn.pc = pc64 cs.pc) (hRegs : cs.regs.agrees cs.mem stIn.data.regs)
    (hMem : cs.mem.Matches frame stIn.data.dmem) (hStep : cryptoSymOpV2 sz op cs = some cs') :
    ∃ mach',
      evalEffectsMmio bao1xCfg.priv env stIn tick log
        (execDecoded bao1xCfg stIn sz ⟨op⟩ .done) uCause = some (mach', log) ∧
      cs'.Matches frame { mach := mach', mmioLog := log, tick := tick + 1 } := by
  unfold cryptoSymOpV2 at hStep
  cases hA : cryptoSymAluV2 sz op cs with
  | some s =>
    rw [hA] at hStep; injection hStep with hEq; subst hEq
    exact cryptoSymAluV2_sound env hPc hRegs hMem hA
  | none =>
    rw [hA] at hStep; exact cryptoSymMemV2_sound env hPc hRegs hMem hStep

private theorem cryptoSymStepV2_sound_gen (img : ByteArray) (env : MmioEnv 32)
    {sz : Nat} {op : Operation} {cs cs' : CryptoSymStateV2}
    {frame : Mem 32 → Prop} {st : MmioState 32}
    (hMatch : cs.Matches frame st)
    (hInImg : pcInImage BOOT0_START img.size (pc64 cs.pc))
    (hStepB : ∀ d : MachineData 32,
      stepB bao1xCfg img BOOT0_START ⟨d, pc64 cs.pc⟩ .done =
        execDecoded bao1xCfg ⟨d, pc64 cs.pc⟩ sz ⟨op⟩ .done)
    (hStep : cryptoSymOpV2 sz op cs = some cs') :
    ∃ st', MmioByteStep bao1xCfg img BOOT0_START env st st' ∧
      st'.mmioLog = st.mmioLog ∧ cs'.Matches frame st' := by
  rcases hMatch with ⟨hPc, hRegs, hMem⟩
  let stIn : MachineState 32 :=
    ⟨{ st.mach.data with csrs := { st.mach.data.csrs with mip := env.extMip st.tick } }, st.mach.pc⟩
  obtain ⟨mach', hEv, hMatch'⟩ :=
    cryptoSymOpV2_sound env (stIn := stIn) (tick := st.tick) (log := st.mmioLog)
      (uCause := unalignedCauseOfStep bao1xCfg img BOOT0_START stIn.pc) hPc hRegs hMem hStep
  have hStepBIn : stepB bao1xCfg img BOOT0_START stIn .done =
      execDecoded bao1xCfg stIn sz ⟨op⟩ .done := by dsimp only [stIn]; rw [hPc]; exact hStepB _
  exact ⟨{ mach := mach', mmioLog := st.mmioLog, tick := st.tick + 1 },
         ⟨by rw [hPc]; exact hInImg, by dsimp only; rw [hStepBIn, hEv]⟩, rfl, hMatch'⟩

/-- **Multi-Step Soundness of `CryptoSymV2` Directly over `Boot0Steps` (`<= std3`):** -/
public theorem cryptoSymTraceV2_sound (env : MmioEnv 32) :
    ∀ (tr : List (BitVec 32 × Nat × Operation)) {cs cs' : CryptoSymStateV2}
      {frame : Mem 32 → Prop} {st : MmioState 32},
      boot0CheckTrace tr → cs.Matches frame st → cryptoSymTraceV2 tr cs = some cs' →
      ∃ st', Boot0Steps env tr.length st st' ∧ st'.mmioLog = st.mmioLog ∧ cs'.Matches frame st'
  | [], _, _, _, st, _, hMatch, hRun => by
    unfold cryptoSymTraceV2 at hRun; injection hRun with hEq; subst hEq
    exact ⟨st, .refl (cfg := bao1xCfg) st, rfl, hMatch⟩
  | (pc, sz, op) :: rest, ⟨cpc, regs, mem⟩, cs', frame, st, hChk, hMatch, hRun => by
    rcases hChk with ⟨hDec, hChkRest⟩; unfold cryptoSymTraceV2 at hRun; split at hRun
    · rename_i hPcB; have hPcEq : cpc = pc := beq_iff_eq.mp hPcB; rw [← hPcEq] at hDec
      cases h1 : cryptoSymOpV2 sz op ⟨cpc, regs, mem⟩ with
      | none => rw [h1] at hRun; cases hRun
      | some cs1 =>
        rw [h1] at hRun
        obtain ⟨st1, hStep1, hLog1, hMatch1⟩ := cryptoSymStepV2_sound_gen bao1xBoot0Bytes env hMatch
          (pcInImage_of_boot0FetchDecode_v2 hDec) (stepB_of_boot0FetchDecode hDec) h1
        obtain ⟨st2, hSteps2, hLog2, hMatch2⟩ :=
          cryptoSymTraceV2_sound env rest hChkRest hMatch1 hRun
        exact ⟨st2, .step hStep1 hSteps2, hLog2.trans hLog1, hMatch2⟩
    · cases hRun

/-- **Flat Checkpoint Combinator (`O(N)` Chunked Re-Abstraction):**
Executes `tr`, verifies `summary cs' = exp` by `rfl` on a flat named checkpoint record `α`
(`≤ 12` fields), and returns `Boot0Steps` + `summary cs' = exp` with zero nested `Prod`s. -/
public theorem cryptoSymTraceV2_checkpoint {α : Type} (env : MmioEnv 32)
    (tr : List (BitVec 32 × Nat × Operation)) (hChk : boot0CheckTrace tr)
    (cs0 : CryptoSymStateV2) (frame : Mem 32 → Prop) (st0 : MmioState 32)
    (summary : CryptoSymStateV2 → α) (exp : α)
    (hMatch : cs0.Matches frame st0)
    (hRun : (cryptoSymTraceV2 tr cs0).map summary = some exp) :
    ∃ (cs1 : CryptoSymStateV2) (st1 : MmioState 32),
      Boot0Steps env tr.length st0 st1 ∧ st1.mmioLog = st0.mmioLog ∧
      cs1.Matches frame st1 ∧ summary cs1 = exp := by
  obtain ⟨cs1, hTr, hEq⟩ := option_map_some_exists hRun
  obtain ⟨st1, hB, hLog, hM⟩ := cryptoSymTraceV2_sound env tr hChk hMatch hTr
  exact ⟨cs1, st1, hB, hLog, hM, hEq⟩

/-- Parameterized pure-`Bool` (`Bool.casesOn`, zero `Prop` `ite`) fast fetch-decode so equivalence
proofs never unfold `BOOT0_START.toNat` or `boot0ChunkTree`, while concrete `rfl` reduces fast. -/
@[expose] public def fetchDecodeGenB (b0 sz : Nat) (r16 : Nat → BitVec 16) (r32 : Nat → BitVec 32)
    (p : Nat) : Option (Nat × Kraken.RISCV.Instr) :=
  match Nat.ble b0 p && Nat.blt p (b0 + sz) && (p % 2 == 0) with
  | true =>
    let off := p - b0
    match Nat.ble (off + 2) sz with
    | true =>
      let h16 := r16 off
      match h16.extractLsb' 0 2 == 3#2 with
      | true =>
        match Nat.ble (off + 4) sz with
        | true => (Kraken.RISCV.decode32 .RV32 (r32 off)).map (4, ·)
        | false => none
      | false => (Kraken.RISCV.decode16 .RV32 h16).map (2, ·)
    | false => none
  | false => none

private def fetchDecodeGenP (b0 sz : Nat) (r16 : Nat → BitVec 16) (r32 : Nat → BitVec 32)
    (p : Nat) : Option (Nat × Kraken.RISCV.Instr) :=
  if b0 ≤ p ∧ p < b0 + sz ∧ p % 2 = 0 then
    if p - b0 + 2 ≤ sz then
      if (r16 (p - b0)).extractLsb' 0 2 == 3#2 then
        if p - b0 + 4 ≤ sz then (Kraken.RISCV.decode32 .RV32 (r32 (p - b0))).map (4, ·) else none
      else (Kraken.RISCV.decode16 .RV32 (r16 (p - b0))).map (2, ·)
    else none
  else none

private theorem fetchDecodeGenB_eq (b0 sz : Nat) (r16 : Nat → BitVec 16) (r32 : Nat → BitVec 32)
    (p : Nat) : fetchDecodeGenB b0 sz r16 r32 p = fetchDecodeGenP b0 sz r16 r32 p := by
  unfold fetchDecodeGenB fetchDecodeGenP
  by_cases h1 : b0 ≤ p ∧ p < b0 + sz ∧ p % 2 = 0
  · have hb1 : (Nat.ble b0 p && Nat.blt p (b0 + sz) && (p % 2 == 0)) = true := by
      simp only [Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq, beq_iff_eq]
      exact ⟨⟨h1.1, h1.2.1⟩, h1.2.2⟩
    rw [hb1, ite_eq_left h1]; dsimp only
    by_cases h2 : p - b0 + 2 ≤ sz
    · rw [Nat.ble_eq.mpr h2, ite_eq_left h2]; dsimp only
      cases (r16 (p - b0)).extractLsb' 0 2 == 3#2
      · simp only [Bool.false_eq_true, ↓reduceIte]
      · simp only [↓reduceIte]
        by_cases h4 : p - b0 + 4 ≤ sz
        · rw [Nat.ble_eq.mpr h4, ite_eq_left h4]
        · rw [Bool.eq_false_iff.mpr fun h => h4 (Nat.ble_eq.mp h), ite_eq_right h4]
    · rw [Bool.eq_false_iff.mpr fun h => h2 (Nat.ble_eq.mp h), ite_eq_right h2]
  · have hf1 : (Nat.ble b0 p && Nat.blt p (b0 + sz) && (p % 2 == 0)) = false :=
      Bool.eq_false_iff.mpr fun h => by
        simp only [Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq, beq_iff_eq] at h
        exact h1 ⟨h.1.1, h.1.2, h.2⟩
    rw [hf1, ite_eq_right h1]

@[expose] public def boot0ByteAtB (off : Nat) : UInt8 :=
  byteAtGenB bao1xBoot0Size (boot0ChunkTree.get 5) off

@[expose] public def fetchDecodeChunkB (b0 sz : Nat) (getChunk : Nat → Nat) (p : Nat) :
    Option (Nat × Kraken.RISCV.Instr) :=
  match Nat.ble b0 p && (p % 2 == 0) with
  | true =>
    let off := p - b0
    match Nat.ble (off + 4) sz && Nat.ble (off &&& 127) 124 with
    | true =>
      let w := shrChunk1024 (getChunk (off >>> 7)) (off &&& 127)
      let h16 := BitVec.ofNat 16 w
      match h16.extractLsb' 0 2 == 3#2 with
      | true => (Kraken.RISCV.decode32 .RV32 (BitVec.ofNat 32 w)).map (4, ·)
      | false => (Kraken.RISCV.decode16 .RV32 h16).map (2, ·)
    | false =>
      fetchDecodeGenB b0 sz (u16AtOf (byteAtGenB sz getChunk)) (u32AtOf (byteAtGenB sz getChunk)) p
  | false => none

private theorem fetchDecodeChunkB_eq (b0 sz : Nat) (getChunk : Nat → Nat) (p : Nat) :
    fetchDecodeChunkB b0 sz getChunk p =
      fetchDecodeGenB b0 sz (u16AtOf (byteAtGenB sz getChunk))
        (u32AtOf (byteAtGenB sz getChunk)) p := by
  unfold fetchDecodeChunkB
  cases hb : Nat.ble b0 p && (p % 2 == 0) with
  | false =>
    unfold fetchDecodeGenB
    have hf : (Nat.ble b0 p && Nat.blt p (b0 + sz) && (p % 2 == 0)) = false := by
      cases h1 : Nat.ble b0 p <;> cases h2 : (p % 2 == 0) <;> simp [h1, h2] at hb ⊢
    rw [hf]
  | true =>
    dsimp only
    cases hc : Nat.ble (p - b0 + 4) sz && Nat.ble ((p - b0) &&& 127) 124 with
    | false => rfl
    | true =>
      simp only [Bool.and_eq_true, Nat.ble_eq, beq_iff_eq] at hb hc
      unfold fetchDecodeGenB
      have hg1 : (Nat.ble b0 p && Nat.blt p (b0 + sz) && (p % 2 == 0)) = true := by
        simp only [Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq, beq_iff_eq]
        exact ⟨⟨hb.1, by omega⟩, hb.2⟩
      rw [hg1]; dsimp only
      rw [Nat.ble_eq.mpr (by omega : p - b0 + 2 ≤ sz), Nat.ble_eq.mpr hc.1]; dsimp only
      rw [u16AtOf_in_chunk sz getChunk (p - b0) (by omega) (by omega),
          u32AtOf_in_chunk sz getChunk (p - b0) hc.1 hc.2]

@[expose] public def boot0FetchDecodeB (pc : BitVec 32) : Option (Nat × Kraken.RISCV.Instr) :=
  fetchDecodeChunkB BOOT0_START.toNat bao1xBoot0Size (boot0ChunkTree.get 5) pc.toNat

private theorem boot0FetchDecodeB_eq (pc : BitVec 32) :
    boot0FetchDecodeB pc = boot0FetchDecode pc := by
  have hb : byteAtGenB bao1xBoot0Size (boot0ChunkTree.get 5) = boot0ByteAt := funext fun o =>
    byteAtGenB_eq bao1xBoot0Size (boot0ChunkTree.get 5) o
  unfold boot0FetchDecodeB; rw [fetchDecodeChunkB_eq, hb]
  exact fetchDecodeGenB_eq BOOT0_START.toNat bao1xBoot0Size boot0U16At boot0U32At pc.toNat

/-- **Fused 32-Chunked Reflective Basic-Block Lifter & Symbolic Runner (`cryptoSymRunV2`):**
Fetches/decodes `n` RV32IMC instructions from `boot0ChunkTree` via `boot0FetchDecodeB` in 32-step
chunks with strict PC normalization so `whnf` stays `O(n)` and shallow (`<= std3`). -/
@[expose] public def cryptoSymRunChunk : Nat → CryptoSymStateV2 → Option CryptoSymStateV2
  | 0, cs => some cs
  | n + 1, ⟨cpc, regs, mem⟩ =>
    match boot0FetchDecodeB cpc with
    | some (sz, ⟨op⟩) =>
      match cryptoSymOpV2 sz op ⟨cpc, regs, mem⟩ with
      | some cs' => cryptoSymRunChunk n cs'
      | none => none
    | none => none

@[expose] public def cryptoSymRun32 : Nat → Nat → CryptoSymStateV2 → Option CryptoSymStateV2
  | 0, rem, cs => cryptoSymRunChunk rem cs
  | q + 1, rem, cs =>
    match cryptoSymRunChunk 32 cs with
    | some ⟨npc, r', m'⟩ => withStrictBv32 npc fun pc' => cryptoSymRun32 q rem ⟨pc', r', m'⟩
    | none => none

@[expose] public def cryptoSymRunV2 (n : Nat) (cs : CryptoSymStateV2) : Option CryptoSymStateV2 :=
  cryptoSymRun32 (n / 32) (n % 32) cs

private theorem cryptoSymRunChunk_add :
    ∀ (a b : Nat) (cs : CryptoSymStateV2),
      cryptoSymRunChunk (a + b) cs =
        match cryptoSymRunChunk a cs with | some cs' => cryptoSymRunChunk b cs' | none => none
  | 0, _, _ => by rw [Nat.zero_add]; rfl
  | a + 1, b, ⟨cpc, regs, mem⟩ => by
    rw [Nat.succ_add]; dsimp only [cryptoSymRunChunk]
    cases boot0FetchDecodeB cpc with
    | none => rfl
    | some p =>
      rcases p with ⟨sz, ⟨op⟩⟩; dsimp only
      cases cryptoSymOpV2 sz op ⟨cpc, regs, mem⟩ with
      | none => rfl
      | some cs1 => dsimp only; exact cryptoSymRunChunk_add a b cs1

private theorem cryptoSymRun32_eq :
    ∀ (q rem : Nat) (cs : CryptoSymStateV2),
      cryptoSymRun32 q rem cs = cryptoSymRunChunk (32 * q + rem) cs
  | 0, _, _ => by rw [Nat.mul_zero, Nat.zero_add]; rfl
  | q + 1, rem, cs => by
    unfold cryptoSymRun32
    rw [Nat.mul_succ, Nat.add_comm (32 * q) 32, Nat.add_assoc, cryptoSymRunChunk_add]
    cases cryptoSymRunChunk 32 cs with
    | none => rfl
    | some cs' =>
      rcases cs' with ⟨npc, r', m'⟩; dsimp only
      rw [withStrictBv32_eq]; exact cryptoSymRun32_eq q rem _

public theorem cryptoSymRunV2_eq_chunk (n : Nat) (cs : CryptoSymStateV2) :
    cryptoSymRunV2 n cs = cryptoSymRunChunk n cs := by
  unfold cryptoSymRunV2; rw [cryptoSymRun32_eq, Nat.div_add_mod]

private theorem cryptoSymRunChunk_sound (env : MmioEnv 32) :
    ∀ (n : Nat) {cs cs' : CryptoSymStateV2} {frame : Mem 32 → Prop} {st : MmioState 32},
      cryptoSymRunChunk n cs = some cs' → cs.Matches frame st →
      ∃ st', Boot0Steps env n st st' ∧ st'.mmioLog = st.mmioLog ∧ cs'.Matches frame st'
  | 0, _, _, _, st, hRun, hMatch => by
    unfold cryptoSymRunChunk at hRun; injection hRun with hEq; subst hEq
    exact ⟨st, .refl (cfg := bao1xCfg) st, rfl, hMatch⟩
  | n + 1, ⟨cpc, regs, mem⟩, cs', frame, st, hRun, hMatch => by
    unfold cryptoSymRunChunk at hRun; rw [boot0FetchDecodeB_eq] at hRun
    cases hDec : boot0FetchDecode cpc with
    | none => rw [hDec] at hRun; cases hRun
    | some p =>
      rcases p with ⟨sz, ⟨op⟩⟩; rw [hDec] at hRun; dsimp only at hRun
      cases h1 : cryptoSymOpV2 sz op ⟨cpc, regs, mem⟩ with
      | none => rw [h1] at hRun; cases hRun
      | some cs1 =>
        rw [h1] at hRun
        obtain ⟨st1, hStep1, hLog1, hMatch1⟩ := cryptoSymStepV2_sound_gen bao1xBoot0Bytes env
          hMatch (pcInImage_of_boot0FetchDecode_v2 hDec) (stepB_of_boot0FetchDecode hDec) h1
        obtain ⟨st2, hSteps2, hLog2, hMatch2⟩ := cryptoSymRunChunk_sound env n hRun hMatch1
        exact ⟨st2, .step hStep1 hSteps2, hLog2.trans hLog1, hMatch2⟩

public theorem cryptoSymRunV2_sound (env : MmioEnv 32) (n : Nat)
    {cs cs' : CryptoSymStateV2} {frame : Mem 32 → Prop} {st : MmioState 32}
    (hRun : cryptoSymRunV2 n cs = some cs') (hMatch : cs.Matches frame st) :
    ∃ st', Boot0Steps env n st st' ∧ st'.mmioLog = st.mmioLog ∧ cs'.Matches frame st' :=
  cryptoSymRunChunk_sound env n (by rwa [cryptoSymRunV2_eq_chunk] at hRun) hMatch

@[expose] public def IsNoStoreOpV2 : Operation → Prop
  | .LUI _ (.int64 _) | .AUIPC _ (.int64 _) | .ADDI _ _ (.int64 _) | .SLTI _ _ (.int64 _)
  | .SLTIU _ _ (.int64 _) | .XORI _ _ (.int64 _) | .ORI _ _ (.int64 _) | .ANDI _ _ (.int64 _)
  | .SLLI _ _ _ | .SRLI _ _ _ | .SRAI _ _ _ | .ADD _ _ _ | .SUB _ _ _ | .SLL _ _ _
  | .SLT _ _ _ | .SLTU _ _ _ | .XOR _ _ _ | .SRL _ _ _ | .SRA _ _ _ | .OR _ _ _
  | .AND _ _ _ | .MUL _ _ _ | .MULHU _ _ _ | .JAL _ (.int64 _) | .JALR _ _ (.int64 _)
  | .LW _ ⟨_, .int64 _⟩ | .LBU _ ⟨_, .int64 _⟩ | .LB _ ⟨_, .int64 _⟩ => True
  | _ => False

public theorem cryptoSymAluV2_mem_eq {sz : Nat} {op : Operation}
    {cpc : BitVec 32} {regs : CryptoRegsV2} {mem : CryptoMemV2} {sA : CryptoSymStateV2}
    (hA : cryptoSymAluV2 sz op ⟨cpc, regs, mem⟩ = some sA) :
    IsNoStoreOpV2 op ∧ sA.mem = mem := by
  have hWs : ∀ {rd v npc}, regs.withSet rd v (fun r' => some ⟨npc, r', mem⟩) = some sA →
      sA.mem = mem := fun h => by
    rw [CryptoRegsV2.withSet_eq] at h; injection h with he; subst he; rfl
  have hIf : ∀ {c : Bool} {o : Option CryptoSymStateV2},
      (if c then o else none) = some sA → o = some sA := fun {c} {_} h => by
    cases c with | false => cases h | true => exact h
  have hWv1 : ∀ {x} {f : BitVec 32 → Option CryptoSymStateV2},
      withVal1 x f = some sA → (∀ v, f v = some sA → sA.mem = mem) → sA.mem = mem :=
    fun {x} {_} h hf => by unfold withVal1 at h; cases x <;> exact hf _ h
  have hWv2 : ∀ {x y} {f : BitVec 32 → BitVec 32 → Option CryptoSymStateV2},
      withVal2 x y f = some sA → (∀ v1 v2, f v1 v2 = some sA → sA.mem = mem) → sA.mem = mem :=
    fun {x} {y} {_} h hf => by unfold withVal2 at h; cases x <;> cases y <;> exact hf _ _ h
  cases op with
  | LUI _ c | AUIPC _ c =>
    cases c with | int64 _ => unfold cryptoSymAluV2 at hA; exact ⟨trivial, hWs hA⟩ | _ => cases hA
  | ADDI _ rs1 c =>
    cases c with
    | int64 _ =>
      unfold cryptoSymAluV2 at hA; dsimp only at hA; refine ⟨trivial, ?_⟩
      cases hG : regs.get rs1 <;> (rw [hG] at hA; exact hWs hA)
    | _ => cases hA
  | SLTI _ _ c | SLTIU _ _ c | XORI _ _ c | ORI _ _ c | ANDI _ _ c =>
    cases c with
    | int64 _ => unfold cryptoSymAluV2 at hA; exact ⟨trivial, hWv1 hA (fun _ h => hWs h)⟩
    | _ => cases hA
  | SLLI _ _ _ | SRLI _ _ _ | SRAI _ _ _ =>
    unfold cryptoSymAluV2 at hA; dsimp only at hA
    exact ⟨trivial, hWv1 (hIf hA) (fun _ h => hWs h)⟩
  | ADD _ rs1 rs2 =>
    unfold cryptoSymAluV2 at hA; dsimp only at hA; refine ⟨trivial, ?_⟩
    cases h1 : regs.get rs1 <;> cases h2 : regs.get rs2 <;> (rw [h1, h2] at hA; exact hWs hA)
  | SUB _ _ _ | SLL _ _ _ | SLT _ _ _ | SLTU _ _ _ | XOR _ _ _ | SRL _ _ _ | SRA _ _ _
  | OR _ _ _ | AND _ _ _ | MUL _ _ _ | MULHU _ _ _ =>
    unfold cryptoSymAluV2 at hA; exact ⟨trivial, hWv2 hA (fun _ _ h => hWs h)⟩
  | JAL _ c =>
    cases c with
    | int64 _ => unfold cryptoSymAluV2 at hA; dsimp only at hA; exact ⟨trivial, hWs (hIf hA)⟩
    | _ => cases hA
  | JALR _ rs1 c =>
    cases c with
    | int64 _ =>
      unfold cryptoSymAluV2 at hA; dsimp only at hA; refine ⟨trivial, ?_⟩
      cases h1 : regs.get rs1 with
      | val _ => rw [h1] at hA; dsimp only at hA; exact hWs (hIf hA)
      | ptr _ _ _ => rw [h1] at hA; cases hA
    | _ => cases hA
  | _ => cases hA

public theorem cryptoSymRunV2_succ_some {n sz : Nat} {op : Operation}
    {cpc : BitVec 32} {regs : CryptoRegsV2} {mem : CryptoMemV2} {cs' : CryptoSymStateV2}
    (hDec : boot0FetchDecode cpc = some (sz, ⟨op⟩))
    (hStep : cryptoSymOpV2 sz op ⟨cpc, regs, mem⟩ = some cs') :
    cryptoSymRunV2 (n + 1) ⟨cpc, regs, mem⟩ = cryptoSymRunV2 n cs' := by
  rw [cryptoSymRunV2_eq_chunk, cryptoSymRunV2_eq_chunk]
  conv => lhs; unfold cryptoSymRunChunk
  rw [boot0FetchDecodeB_eq, hDec]; dsimp only; rw [hStep]

public theorem cryptoSymRunV2_checkpoint {α : Type} (env : MmioEnv 32)
    (n : Nat) (cs0 : CryptoSymStateV2) (frame : Mem 32 → Prop) (st0 : MmioState 32)
    (summary : CryptoSymStateV2 → α) (exp : α)
    (hMatch : cs0.Matches frame st0)
    (hRun : (cryptoSymRunV2 n cs0).map summary = some exp) :
    ∃ (cs1 : CryptoSymStateV2) (st1 : MmioState 32),
      Boot0Steps env n st0 st1 ∧ st1.mmioLog = st0.mmioLog ∧
      cs1.Matches frame st1 ∧ summary cs1 = exp := by
  obtain ⟨cs1, hTr, hEq⟩ := option_map_some_exists hRun
  obtain ⟨st1, hB, hLog, hM⟩ := cryptoSymRunV2_sound env n hTr hMatch
  exact ⟨cs1, st1, hB, hLog, hM, hEq⟩

/-! ## 5. Unsigned Branch Steps (`BLTU`, `BGEU`), `CryptoCallSpec`, & Loop Combinators -/

private theorem boot0Step_uBranch_gen (img : ByteArray) (env : MmioEnv 32)
    {st : MmioState 32} {pc : BitVec 32} {sz : Nat} {imm : Int64}
    {op : Operation} {cond : Bool}
    (hPc : st.mach.pc = pc64 pc) (hInImg : pcInImage BOOT0_START img.size (pc64 pc))
    (hStepB : ∀ d : MachineData 32,
      stepB bao1xCfg img BOOT0_START ⟨d, pc64 pc⟩ .done =
        execDecoded bao1xCfg ⟨d, pc64 pc⟩ sz ⟨op⟩ .done)
    (hEval : ∀ (stIn : MachineState 32) (uCause : Nat),
      stIn.pc = pc64 pc → stIn.data.regs = st.mach.data.regs →
      evalEffectsMmio bao1xCfg.priv env stIn st.tick st.mmioLog
        (execDecoded bao1xCfg stIn sz ⟨op⟩ .done) uCause =
        some (⟨stIn.data, pc64 (if cond then pc + imm.toBitVec.setWidth 32
                                else pc + BitVec.ofNat 32 sz)⟩, st.mmioLog)) :
    let nextPc := if cond then pc + imm.toBitVec.setWidth 32 else pc + BitVec.ofNat 32 sz
    ∃ st', MmioByteStep bao1xCfg img BOOT0_START env st st' ∧ st'.mmioLog = st.mmioLog ∧
      st'.mach.pc = pc64 nextPc ∧
      st'.mach.data.regs = st.mach.data.regs ∧ st'.mach.data.dmem = st.mach.data.dmem := by
  let stIn : MachineState 32 :=
    ⟨{ st.mach.data with csrs := { st.mach.data.csrs with mip := env.extMip st.tick } }, st.mach.pc⟩
  have hStepBIn : stepB bao1xCfg img BOOT0_START stIn .done =
      execDecoded bao1xCfg stIn sz ⟨op⟩ .done := by dsimp only [stIn]; rw [hPc]; exact hStepB _
  have hEv : ∀ uCause, evalEffectsMmio bao1xCfg.priv env stIn st.tick st.mmioLog
      (execDecoded bao1xCfg stIn sz ⟨op⟩ .done) uCause =
      some (⟨stIn.data, pc64 (if cond then pc + imm.toBitVec.setWidth 32
                              else pc + BitVec.ofNat 32 sz)⟩, st.mmioLog) :=
    fun uCause => hEval stIn uCause hPc rfl
  exact ⟨{ mach := ⟨stIn.data, pc64 (if cond then pc + imm.toBitVec.setWidth 32
                                     else pc + BitVec.ofNat 32 sz)⟩,
           mmioLog := st.mmioLog, tick := st.tick + 1 },
         ⟨by rw [hPc]; exact hInImg, by dsimp only; rw [hStepBIn, hEv]⟩,
         rfl, rfl, rfl, rfl⟩

public theorem boot0Step_bltu (env : MmioEnv 32) {st : MmioState 32} {pc : BitVec 32} {sz : Nat}
    {rs1 rs2 : Reg} {imm : Int64} (hPc : st.mach.pc = pc64 pc)
    (hDec : boot0FetchDecode pc = some (sz, ⟨.BLTU rs1 rs2 (.int64 imm)⟩))
    (hAl : (pc + imm.toBitVec.setWidth 32).toNat % 2 = 0) :
    let nextPc := if (st.mach.data.regs.get rs1).ult (st.mach.data.regs.get rs2)
      then pc + imm.toBitVec.setWidth 32 else pc + BitVec.ofNat 32 sz
    ∃ st', Boot0Step env st st' ∧ st'.mmioLog = st.mmioLog ∧ st'.mach.pc = pc64 nextPc ∧
      st'.mach.data.regs = st.mach.data.regs ∧ st'.mach.data.dmem = st.mach.data.dmem := by
  apply boot0Step_uBranch_gen bao1xBoot0Bytes env hPc (pcInImage_of_boot0FetchDecode_v2 hDec)
    (stepB_of_boot0FetchDecode hDec)
  intro stIn uCause hPcIn hRIn
  unfold execDecoded Instr.interp Operation.interp ConstExpr.evalBranchTarget
  dsimp only [evalEffectsMmio, Config.bits, Config.ialign, Xlen.bits, bao1xCfg]
  rw [hRIn, hPcIn]
  by_cases hc : (st.mach.data.regs.get rs1).ult (st.mach.data.regs.get rs2) = true
  · simp only [hc, ↓reduceIte, pc64_add_int64_setWidth32_v2, hAl]; rfl
  · simp only [hc, Bool.false_eq_true, ↓reduceIte, pc64_add_nat_v2]; rfl

public theorem boot0Step_bgeu (env : MmioEnv 32) {st : MmioState 32} {pc : BitVec 32} {sz : Nat}
    {rs1 rs2 : Reg} {imm : Int64} (hPc : st.mach.pc = pc64 pc)
    (hDec : boot0FetchDecode pc = some (sz, ⟨.BGEU rs1 rs2 (.int64 imm)⟩))
    (hAl : (pc + imm.toBitVec.setWidth 32).toNat % 2 = 0) :
    let nextPc := if !(st.mach.data.regs.get rs1).ult (st.mach.data.regs.get rs2)
      then pc + imm.toBitVec.setWidth 32 else pc + BitVec.ofNat 32 sz
    ∃ st', Boot0Step env st st' ∧ st'.mmioLog = st.mmioLog ∧ st'.mach.pc = pc64 nextPc ∧
      st'.mach.data.regs = st.mach.data.regs ∧ st'.mach.data.dmem = st.mach.data.dmem := by
  apply boot0Step_uBranch_gen bao1xBoot0Bytes env hPc (pcInImage_of_boot0FetchDecode_v2 hDec)
    (stepB_of_boot0FetchDecode hDec)
  intro stIn uCause hPcIn hRIn
  unfold execDecoded Instr.interp Operation.interp ConstExpr.evalBranchTarget
  dsimp only [evalEffectsMmio, Config.bits, Config.ialign, Xlen.bits, bao1xCfg]
  rw [hRIn, hPcIn]
  by_cases hc : (st.mach.data.regs.get rs1).ult (st.mach.data.regs.get rs2) = true
  · simp only [hc, Bool.not_true, Bool.false_eq_true, ↓reduceIte, pc64_add_nat_v2]; rfl
  · have hcf : (st.mach.data.regs.get rs1).ult (st.mach.data.regs.get rs2) = false :=
      Bool.eq_false_iff.mpr hc
    simp only [hcf, Bool.not_false, ↓reduceIte, pc64_add_int64_setWidth32_v2, hAl]; rfl

public theorem boot0Step_beq (env : MmioEnv 32) {st : MmioState 32} {pc : BitVec 32} {sz : Nat}
    {rs1 rs2 : Reg} {imm : Int64} (hPc : st.mach.pc = pc64 pc)
    (hDec : boot0FetchDecode pc = some (sz, ⟨.BEQ rs1 rs2 (.int64 imm)⟩))
    (hAl : (pc + imm.toBitVec.setWidth 32).toNat % 2 = 0) :
    let nextPc := if st.mach.data.regs.get rs1 == st.mach.data.regs.get rs2
      then pc + imm.toBitVec.setWidth 32 else pc + BitVec.ofNat 32 sz
    ∃ st', Boot0Step env st st' ∧ st'.mmioLog = st.mmioLog ∧ st'.mach.pc = pc64 nextPc ∧
      st'.mach.data.regs = st.mach.data.regs ∧ st'.mach.data.dmem = st.mach.data.dmem := by
  apply boot0Step_uBranch_gen bao1xBoot0Bytes env hPc (pcInImage_of_boot0FetchDecode_v2 hDec)
    (stepB_of_boot0FetchDecode hDec)
  intro stIn uCause hPcIn hRIn
  unfold execDecoded Instr.interp Operation.interp ConstExpr.evalBranchTarget
  dsimp only [evalEffectsMmio, Config.bits, Config.ialign, Xlen.bits, bao1xCfg]
  rw [hRIn, hPcIn]
  by_cases hc : (st.mach.data.regs.get rs1 == st.mach.data.regs.get rs2) = true
  · simp only [hc, ↓reduceIte, pc64_add_int64_setWidth32_v2, hAl]; rfl
  · simp only [hc, Bool.false_eq_true, ↓reduceIte, pc64_add_nat_v2]; rfl

public theorem boot0Step_bne (env : MmioEnv 32) {st : MmioState 32} {pc : BitVec 32} {sz : Nat}
    {rs1 rs2 : Reg} {imm : Int64} (hPc : st.mach.pc = pc64 pc)
    (hDec : boot0FetchDecode pc = some (sz, ⟨.BNE rs1 rs2 (.int64 imm)⟩))
    (hAl : (pc + imm.toBitVec.setWidth 32).toNat % 2 = 0) :
    let nextPc := if st.mach.data.regs.get rs1 != st.mach.data.regs.get rs2
      then pc + imm.toBitVec.setWidth 32 else pc + BitVec.ofNat 32 sz
    ∃ st', Boot0Step env st st' ∧ st'.mmioLog = st.mmioLog ∧ st'.mach.pc = pc64 nextPc ∧
      st'.mach.data.regs = st.mach.data.regs ∧ st'.mach.data.dmem = st.mach.data.dmem := by
  apply boot0Step_uBranch_gen bao1xBoot0Bytes env hPc (pcInImage_of_boot0FetchDecode_v2 hDec)
    (stepB_of_boot0FetchDecode hDec)
  intro stIn uCause hPcIn hRIn
  unfold execDecoded Instr.interp Operation.interp ConstExpr.evalBranchTarget
  dsimp only [evalEffectsMmio, Config.bits, Config.ialign, Xlen.bits, bao1xCfg]
  rw [hRIn, hPcIn]
  by_cases hc : (st.mach.data.regs.get rs1 != st.mach.data.regs.get rs2) = true
  · simp only [hc, ↓reduceIte, pc64_add_int64_setWidth32_v2, hAl]; rfl
  · simp only [hc, Bool.false_eq_true, ↓reduceIte, pc64_add_nat_v2]; rfl

private theorem boot0Step_ret_gen_v2 (img : ByteArray) (env : MmioEnv 32)
    {st : MmioState 32} {pc ra : BitVec 32} {sz : Nat}
    (hPc : st.mach.pc = pc64 pc) (hRa : st.mach.data.regs.get .ra = ra) (hAl : ra.toNat % 2 = 0)
    (hInImg : pcInImage BOOT0_START img.size (pc64 pc))
    (hStepB : ∀ d : MachineData 32,
      stepB bao1xCfg img BOOT0_START ⟨d, pc64 pc⟩ .done =
        execDecoded bao1xCfg ⟨d, pc64 pc⟩ sz ⟨.JALR .x0 .ra (.int64 0)⟩ .done) :
    ∃ st', MmioByteStep bao1xCfg img BOOT0_START env st st' ∧ st'.mmioLog = st.mmioLog ∧
      st'.mach.pc = pc64 ra ∧ st'.mach.data.regs = st.mach.data.regs ∧
      st'.mach.data.dmem = st.mach.data.dmem := by
  have hMask := bv32_even_mask_lsb_v2 ra hAl
  let stIn : MachineState 32 :=
    ⟨{ st.mach.data with csrs := { st.mach.data.csrs with mip := env.extMip st.tick } }, st.mach.pc⟩
  have hStepBIn : stepB bao1xCfg img BOOT0_START stIn .done =
      execDecoded bao1xCfg stIn sz ⟨.JALR .x0 .ra (.int64 0)⟩ .done := by
    dsimp only [stIn]; rw [hPc]; exact hStepB _
  have hEv : ∀ uCause, evalEffectsMmio bao1xCfg.priv env stIn st.tick st.mmioLog
      (execDecoded bao1xCfg stIn sz ⟨.JALR .x0 .ra (.int64 0)⟩ .done) uCause =
      some (⟨stIn.data, pc64 ra⟩, st.mmioLog) := by
    intro uCause
    unfold execDecoded Instr.interp Operation.interp MachineData.setReg
    dsimp only [evalEffectsMmio, ConstExpr.interp!, Config.bits, Config.ialign, Xlen.bits,
                bao1xCfg, RegFile.set]
    have hRaIn : stIn.data.regs.get .ra = ra := hRa
    have hTgt : (Int64.ofBitVec (ra.zeroExtend 64)).toBitVec.setWidth 32 = ra := pc32_pc64 ra
    simp only [hRaIn, hMask, hTgt, hAl, ↓reduceIte]; rfl
  exact ⟨{ mach := ⟨stIn.data, pc64 ra⟩, mmioLog := st.mmioLog, tick := st.tick + 1 },
         ⟨by rw [hPc]; exact hInImg, by dsimp only; rw [hStepBIn, hEv]⟩, rfl, rfl, rfl, rfl⟩

public theorem boot0Step_ret (env : MmioEnv 32) {st : MmioState 32} {pc ra : BitVec 32} {sz : Nat}
    (hPc : st.mach.pc = pc64 pc) (hRa : st.mach.data.regs.get .ra = ra) (hAl : ra.toNat % 2 = 0)
    (hDec : boot0FetchDecode pc = some (sz, ⟨.JALR .x0 .ra (.int64 0)⟩)) :
    ∃ st', Boot0Step env st st' ∧ st'.mmioLog = st.mmioLog ∧ st'.mach.pc = pc64 ra ∧
      st'.mach.data.regs = st.mach.data.regs ∧ st'.mach.data.dmem = st.mach.data.dmem :=
  boot0Step_ret_gen_v2 bao1xBoot0Bytes env hPc hRa hAl
    (pcInImage_of_boot0FetchDecode_v2 hDec) (stepB_of_boot0FetchDecode hDec)

private theorem boot0Step_mmio_sw_gen_v2 (img : ByteArray) (env : MmioEnv 32)
    {st : MmioState 32} {pc addr val : BitVec 32} {sz : Nat} {rs2 breg : Reg} {imm : Int64}
    (hPc : st.mach.pc = pc64 pc) (hInImg : pcInImage BOOT0_START img.size (pc64 pc))
    (hStepB : ∀ d : MachineData 32,
      stepB bao1xCfg img BOOT0_START ⟨d, pc64 pc⟩ .done =
        execDecoded bao1xCfg ⟨d, pc64 pc⟩ sz ⟨.SW rs2 ⟨breg, .int64 imm⟩⟩ .done)
    (hAddr : st.mach.data.regs.get breg + imm.toBitVec.setWidth 32 = addr)
    (hVal : st.mach.data.regs.get rs2 = val)
    (hAl : isAligned .W32 addr = true)
    (hUnmapped : Mem.loadInt st.mach.data.dmem addr 4 = none) :
    ∃ st', MmioByteStep bao1xCfg img BOOT0_START env st st' ∧
      st'.mmioLog = MmioEvent.write addr val 32 :: st.mmioLog ∧
      st'.mach.pc = pc64 (pc + BitVec.ofNat 32 sz) ∧
      st'.mach.data.regs = st.mach.data.regs ∧ st'.mach.data.dmem = st.mach.data.dmem := by
  let stIn : MachineState 32 :=
    ⟨{ st.mach.data with csrs := { st.mach.data.csrs with mip := env.extMip st.tick } }, st.mach.pc⟩
  have hStepBIn : stepB bao1xCfg img BOOT0_START stIn .done =
      execDecoded bao1xCfg stIn sz ⟨.SW rs2 ⟨breg, .int64 imm⟩⟩ .done := by
    dsimp only [stIn]; rw [hPc]; exact hStepB _
  have hEv : ∀ uCause, evalEffectsMmio bao1xCfg.priv env stIn st.tick st.mmioLog
      (execDecoded bao1xCfg stIn sz ⟨.SW rs2 ⟨breg, .int64 imm⟩⟩ .done) uCause =
      some (⟨stIn.data, pc64 (pc + BitVec.ofNat 32 sz)⟩,
            MmioEvent.write addr val 32 :: st.mmioLog) := by
    intro uCause
    unfold execDecoded Instr.interp Operation.interp MemExpr.eval MachineData.store
    dsimp only [evalEffectsMmio, ConstExpr.interp!, Config.bits, Xlen.bits,
                MemWidth.bytes, bao1xCfg]
    have hAIn : stIn.data.regs.get breg + imm.toBitVec.setWidth 32 = addr := hAddr
    have hVIn : (stIn.data.regs.get rs2).setWidth 32 = val := by
      rw [bv32_setWidth_self_v2]; exact hVal
    simp only [hAIn, hAl, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    rw [require_access_evalMmio_v2 env stIn st.tick st.mmioLog .require_write_access
          (fun _ _ => rfl)]
    rw [show Mem.loadInt stIn.data.dmem addr 4 = none from hUnmapped]
    dsimp only [evalEffectsMmio]; rw [hVIn, hPc, pc64_add_nat_v2]
    have hZ : val.zeroExtend 32 = val := by apply BitVec.eq_of_getLsbD_eq; intro i hi; simp [hi]
    rw [hZ]
  exact ⟨{ mach := ⟨stIn.data, pc64 (pc + BitVec.ofNat 32 sz)⟩,
           mmioLog := MmioEvent.write addr val 32 :: st.mmioLog, tick := st.tick + 1 },
         ⟨by rw [hPc]; exact hInImg, by dsimp only; rw [hStepBIn, hEv]⟩, rfl, rfl, rfl, rfl⟩

public theorem cryptoStep_mmio_sw (env : MmioEnv 32) {st : MmioState 32} {pc addr val : BitVec 32}
    {sz : Nat} {rs2 breg : Reg} {imm : Int64} (hPc : st.mach.pc = pc64 pc)
    (hDec : boot0FetchDecode pc = some (sz, ⟨.SW rs2 ⟨breg, .int64 imm⟩⟩))
    (hAddr : st.mach.data.regs.get breg + imm.toBitVec.setWidth 32 = addr)
    (hVal : st.mach.data.regs.get rs2 = val) (hAl : isAligned .W32 addr = true)
    (hUnmapped : Mem.loadInt st.mach.data.dmem addr 4 = none) :
    ∃ st', Boot0Step env st st' ∧
      st'.mmioLog = MmioEvent.write addr val 32 :: st.mmioLog ∧
      st'.mach.pc = pc64 (pc + BitVec.ofNat 32 sz) ∧
      st'.mach.data.regs = st.mach.data.regs ∧ st'.mach.data.dmem = st.mach.data.dmem :=
  boot0Step_mmio_sw_gen_v2 bao1xBoot0Bytes env hPc (pcInImage_of_boot0FetchDecode_v2 hDec)
    (stepB_of_boot0FetchDecode hDec) hAddr hVal hAl hUnmapped

/-- **Compositional Callee Contract (`CryptoCallSpec`):** Captures any verified `Boot0Steps`
callee at `entryPc` returning to `ra` with zero MMIO and framed memory transition `P → Q`. -/
public structure CryptoCallSpec (env : MmioEnv 32) (entryPc : BitVec 32) where
  Pre   : RegFile 32 → (Mem 32 → Prop) → Prop
  Post  : RegFile 32 → RegFile 32 → (Mem 32 → Prop) → Prop
  sound : ∀ (st : MmioState 32) (P frame : Mem 32 → Prop) (ra : BitVec 32),
    st.mach.pc = pc64 entryPc → st.mach.data.regs.get .ra = ra → ra.toNat % 2 = 0 →
    (st.mach.data.dmem =⋆ P ⋆ frame) → Pre st.mach.data.regs P →
    ∃ k st' Q, Boot0Steps env k st st' ∧ st'.mmioLog = st.mmioLog ∧
      st'.mach.pc = pc64 ra ∧ (st'.mach.data.dmem =⋆ Q ⋆ frame) ∧
      Post st.mach.data.regs st'.mach.data.regs Q

/-! ## 6. Region Conversion & Bridge Helpers (`WordTree4` ↔ `word`, V1 ↔ V2) -/

public theorem wordRegionV2_eq_wordTree (base : BitVec 32) (depth nWords : Nat)
    (words : Nat → BitVec 32) (hFit : nWords ≤ 4 ^ depth) :
    (CryptoRegionV2.word base nWords words).asSep =
      (CryptoRegionV2.wordTree base depth nWords (WordTree4.ofFn depth words)).asSep := by
  dsimp only [CryptoRegionV2.asSep, CryptoRegionV2.toBytes, CryptoRegionV2.base]
  congr 2; apply flatMap_congr_v2; intro i hi; rw [List.mem_range] at hi
  rw [WordTree4.get_ofFn depth words i (by omega)]

public theorem wordRegionV2_split_at (base : BitVec 32) (n1 n2 : Nat)
    (w : Nat → BitVec 32) (hSz : 4 * (n1 + n2) ≤ 2 ^ 32) :
    (CryptoRegionV2.word base (n1 + n2) w).asSep =
      (CryptoRegionV2.word base n1 w).asSep ⋆
      (CryptoRegionV2.word (base + BitVec.ofNat 32 (4 * n1)) n2 (fun i => w (n1 + i))).asSep := by
  unfold CryptoRegionV2.asSep CryptoRegionV2.toBytes CryptoRegionV2.base; dsimp only
  have hR : List.range (n1 + n2) = List.range n1 ++ (List.range n2).map (n1 + ·) := List.range_add
  have hL1 : ((List.range n1).flatMap (fun i => Int.toBytes 4 (w i).toInt)).length = 4 * n1 := by
    rw [flatMap_length_const4_v2 _ _ (fun _ => Int.toBytes_length 4 _), List.length_range]
  have hL2 :
      ((List.range n2).flatMap (fun i => Int.toBytes 4 (w (n1 + i)).toInt)).length = 4 * n2 := by
    rw [flatMap_length_const4_v2 _ _ (fun _ => Int.toBytes_length 4 _), List.length_range]
  rw [hR, List.flatMap_append, List.flatMap_map]
  rw [Mem.At_append_sep _ _ base (by rw [hL1, hL2]; omega), hL1]

public theorem cryptoMemV2_mk1_matches {r0 : CryptoRegionV2} {frame : Mem 32 → Prop}
    {dmem : Mem 32} (h0 : r0.Valid) (hSep : (dmem =⋆ r0.asSep ⋆ frame)) :
    (CryptoMemV2.mk r0 .empty .empty .empty .empty .empty).Matches frame dmem :=
  ⟨h0, trivial, trivial, trivial, trivial, trivial, by
    unfold CryptoMemV2.asSep
    simpa only [show CryptoRegionV2.empty.asSep = Std.ExtHashMap.emp from rfl,
                Std.ExtHashMap.sep_emp] using hSep⟩

public theorem cryptoMemV2_mk1_unmatch {r0 : CryptoRegionV2} {frame : Mem 32 → Prop}
    {dmem : Mem 32}
    (hM : (CryptoMemV2.mk r0 .empty .empty .empty .empty .empty).Matches frame dmem) :
    r0.Valid ∧ (dmem =⋆ r0.asSep ⋆ frame) := by
  rcases hM with ⟨h0, _, _, _, _, _, hSep⟩; unfold CryptoMemV2.asSep at hSep
  exact ⟨h0, by simpa only [show CryptoRegionV2.empty.asSep = Std.ExtHashMap.emp from rfl,
                            Std.ExtHashMap.sep_emp] using hSep⟩

public theorem cryptoMemV2_mk2_matches {r0 r1 : CryptoRegionV2} {frame : Mem 32 → Prop}
    {dmem : Mem 32} (h0 : r0.Valid) (h1 : r1.Valid)
    (hSep : (dmem =⋆ r0.asSep ⋆ r1.asSep ⋆ frame)) :
    (CryptoMemV2.mk r0 r1 .empty .empty .empty .empty).Matches frame dmem :=
  ⟨h0, h1, trivial, trivial, trivial, trivial, by
    unfold CryptoMemV2.asSep
    simpa only [show CryptoRegionV2.empty.asSep = Std.ExtHashMap.emp from rfl,
                Std.ExtHashMap.sep_emp] using hSep⟩

public theorem cryptoMemV2_mk2_unmatch {r0 r1 : CryptoRegionV2} {frame : Mem 32 → Prop}
    {dmem : Mem 32}
    (hM : (CryptoMemV2.mk r0 r1 .empty .empty .empty .empty).Matches frame dmem) :
    r0.Valid ∧ r1.Valid ∧ (dmem =⋆ r0.asSep ⋆ r1.asSep ⋆ frame) := by
  rcases hM with ⟨h0, h1, _, _, _, _, hSep⟩; unfold CryptoMemV2.asSep at hSep
  exact ⟨h0, h1, by simpa only [show CryptoRegionV2.empty.asSep = Std.ExtHashMap.emp from rfl,
                                Std.ExtHashMap.sep_emp] using hSep⟩

public theorem cryptoMemV2_mk3_matches {r0 r1 r2 : CryptoRegionV2} {frame : Mem 32 → Prop}
    {dmem : Mem 32} (h0 : r0.Valid) (h1 : r1.Valid) (h2 : r2.Valid)
    (hSep : (dmem =⋆ r0.asSep ⋆ r1.asSep ⋆ r2.asSep ⋆ frame)) :
    (CryptoMemV2.mk r0 r1 r2 .empty .empty .empty).Matches frame dmem :=
  ⟨h0, h1, h2, trivial, trivial, trivial, by
    unfold CryptoMemV2.asSep
    simpa only [show CryptoRegionV2.empty.asSep = Std.ExtHashMap.emp from rfl,
                Std.ExtHashMap.sep_emp] using hSep⟩

public theorem cryptoMemV2_mk3_unmatch {r0 r1 r2 : CryptoRegionV2} {frame : Mem 32 → Prop}
    {dmem : Mem 32}
    (hM : (CryptoMemV2.mk r0 r1 r2 .empty .empty .empty).Matches frame dmem) :
    r0.Valid ∧ r1.Valid ∧ r2.Valid ∧ (dmem =⋆ r0.asSep ⋆ r1.asSep ⋆ r2.asSep ⋆ frame) := by
  rcases hM with ⟨h0, h1, h2, _, _, _, hSep⟩; unfold CryptoMemV2.asSep at hSep
  exact ⟨h0, h1, h2, by simpa only [show CryptoRegionV2.empty.asSep = Std.ExtHashMap.emp from rfl,
                                    Std.ExtHashMap.sep_emp] using hSep⟩

public theorem boot0Steps_det_v2 {env : MmioEnv 32} :
    ∀ {n : Nat} {s s1 s2 : MmioState 32},
      Boot0Steps env n s s1 → Boot0Steps env n s s2 → s1 = s2
  | 0, _, _, _, .refl _, .refl _ => rfl
  | _ + 1, _, _, _, .step h1 r1, .step h2 r2 => by
    have heq := MmioByteStep.deterministic h1 h2
    subst heq; exact boot0Steps_det_v2 r1 r2

public theorem wordRegionV2_congr (base : BitVec 32) (nWords : Nat)
    (w1 w2 : Nat → BitVec 32) (h : ∀ i < nWords, w1 i = w2 i) :
    (CryptoRegionV2.word base nWords w1).asSep = (CryptoRegionV2.word base nWords w2).asSep := by
  unfold CryptoRegionV2.asSep CryptoRegionV2.toBytes CryptoRegionV2.base; dsimp only
  congr 2; apply flatMap_congr_v2; intro i hi; rw [List.mem_range] at hi; rw [h i hi]

public theorem byteRegionV2_congr (base : BitVec 32) (nBytes : Nat)
    (b1 b2 : Nat → UInt8) (h : ∀ i < nBytes, b1 i = b2 i) :
    (CryptoRegionV2.byte base nBytes b1).asSep = (CryptoRegionV2.byte base nBytes b2).asSep := by
  unfold CryptoRegionV2.asSep CryptoRegionV2.toBytes CryptoRegionV2.base; dsimp only
  congr 2; apply List.map_congr_left; intro i hi; rw [List.mem_range] at hi; exact h i hi

public theorem byteRegionV2_split_at (base : BitVec 32) (n1 n2 : Nat)
    (b : Nat → UInt8) (hSz : n1 + n2 ≤ 2 ^ 32) :
    (CryptoRegionV2.byte base (n1 + n2) b).asSep =
      (CryptoRegionV2.byte base n1 b).asSep ⋆
      (CryptoRegionV2.byte (base + BitVec.ofNat 32 n1) n2 (fun i => b (n1 + i))).asSep := by
  unfold CryptoRegionV2.asSep CryptoRegionV2.toBytes CryptoRegionV2.base; dsimp only
  rw [List.range_add, List.map_append, List.map_map]
  rw [Mem.At_append_sep _ _ base (by simp; omega)]
  simp only [List.length_map, List.length_range]; rfl

public theorem wordRegionV2_exists_byte (base : BitVec 32) (nWords : Nat)
    (w : Nat → BitVec 32) :
    ∃ b : Nat → UInt8,
      (CryptoRegionV2.word base nWords w).asSep =
        (CryptoRegionV2.byte base (4 * nWords) b).asSep := by
  let L := (List.range nWords).flatMap (fun i => Int.toBytes 4 (w i).toInt)
  have hLen : L.length = 4 * nWords := by
    rw [flatMap_length_const4_v2 _ _ (fun _ => Int.toBytes_length 4 _), List.length_range]
  refine ⟨fun j => L.getD j 0, ?_⟩
  have hEq : L = (List.range (4 * nWords)).map (fun j => L.getD j 0) := by
    apply List.ext_getElem
    · rw [List.length_map, List.length_range, hLen]
    · intro i hi1 _
      simp only [List.getElem_map, List.getElem_range, List.getD_eq_getElem?_getD,
                 List.getElem?_eq_getElem hi1, Option.getD_some]
  unfold CryptoRegionV2.asSep CryptoRegionV2.toBytes CryptoRegionV2.base; dsimp only
  exact congrArg (fun bs => Eq (bs.At base)) hEq

public theorem wordRegionV2_load_eq {base : BitVec 32} {nWords idx : Nat}
    {w1 w2 : Nat → BitVec 32} {f1 f2 : Mem 32 → Prop} {dmem : Mem 32}
    (hIdx : idx < nWords) (hSz : 4 * nWords ≤ 2 ^ 32)
    (h1 : dmem =⋆ (CryptoRegionV2.word base nWords w1).asSep ⋆ f1)
    (h2 : dmem =⋆ (CryptoRegionV2.word base nWords w2).asSep ⋆ f2) :
    w1 idx = w2 idx := by
  have hSp1 := wordWords_sep_split base nWords idx w1 hIdx hSz
  have hSp2 := wordWords_sep_split base nWords idx w2 hIdx hSz
  dsimp only [CryptoRegionV2.asSep, CryptoRegionV2.toBytes, CryptoRegionV2.base] at h1 h2
  rw [hSp1, Std.ExtHashMap.sep_assoc] at h1
  rw [hSp2, Std.ExtHashMap.sep_assoc] at h2
  have hL1 := Mem.loadInt_sep (Int.toBytes 4 (w1 idx).toInt) _ 4 _ dmem h1
    (Int.toBytes_length 4 _) (by decide)
  have hL2 := Mem.loadInt_sep (Int.toBytes 4 (w2 idx).toInt) _ 4 _ dmem h2
    (Int.toBytes_length 4 _) (by decide)
  rw [hL1] at hL2; injection hL2 with hEq
  have hB1 : BitVec.ofInt 32 (Int.ofBytes (Int.toBytes 4 (w1 idx).toInt)) = w1 idx :=
    BitVec.ofInt_ofBytes_toBytes 32 4 rfl (w1 idx)
  have hB2 : BitVec.ofInt 32 (Int.ofBytes (Int.toBytes 4 (w2 idx).toInt)) = w2 idx :=
    BitVec.ofInt_ofBytes_toBytes 32 4 rfl (w2 idx)
  rw [← hB1, ← hB2, hEq]

public theorem wordRegion_split_at (base : BitVec 32) (n1 n2 : Nat)
    (w : Nat → BitVec 32) (hSz : 4 * (n1 + n2) ≤ 2 ^ 32) :
    (CryptoRegion.word base (n1 + n2) w).asSep =
      (CryptoRegion.word base n1 w).asSep ⋆
      (CryptoRegion.word (base + BitVec.ofNat 32 (4 * n1)) n2 (fun i => w (n1 + i))).asSep :=
  wordRegionV2_split_at base n1 n2 w hSz

@[expose] public def CryptoRegion.toV2 : CryptoRegion → CryptoRegionV2
  | .word b n w  => .word b n w
  | .byte b n bs => .byte b n bs

@[expose] public def CryptoRegionV2.toV1D (dflt : CryptoRegion) : CryptoRegionV2 → CryptoRegion
  | .word b n w  => .word b n w
  | .byte b n bs => .byte b n bs
  | _            => dflt

@[expose] public def CryptoMem.toV2 : CryptoMem → CryptoMemV2
  | ⟨r0, r1, r2⟩ => ⟨r0.toV2, r1.toV2, r2.toV2, .empty, .empty, .empty⟩

private theorem CryptoRegion.toV2_valid_iff (r : CryptoRegion) : r.toV2.Valid ↔ r.Valid := by
  cases r <;> rfl

private theorem CryptoRegion.toV2_asSep (r : CryptoRegion) : r.toV2.asSep = r.asSep := by
  cases r <;> rfl

public theorem CryptoMem.matches_iff_toV2 (m : CryptoMem) (frame : Mem 32 → Prop) (dmem : Mem 32) :
    m.Matches frame dmem ↔ m.toV2.Matches frame dmem := by
  rcases m with ⟨r0, r1, r2⟩
  constructor
  · rintro ⟨h0, h1, h2, hSep⟩
    apply cryptoMemV2_mk3_matches ((CryptoRegion.toV2_valid_iff r0).mpr h0)
      ((CryptoRegion.toV2_valid_iff r1).mpr h1) ((CryptoRegion.toV2_valid_iff r2).mpr h2)
    simpa only [CryptoRegion.toV2_asSep] using hSep
  · intro hM
    obtain ⟨h0, h1, h2, hSep⟩ := cryptoMemV2_mk3_unmatch hM
    refine ⟨(CryptoRegion.toV2_valid_iff r0).mp h0, (CryptoRegion.toV2_valid_iff r1).mp h1,
            (CryptoRegion.toV2_valid_iff r2).mp h2, ?_⟩
    simpa only [CryptoRegion.toV2_asSep] using hSep

public theorem cryptoMemV2_eq_v1_word3 {b0 b1 b2 : BitVec 32} {n0 n1 n2 : Nat}
    {w0 w1 w2 : Nat → BitVec 32} {frame : Mem 32 → Prop} {dmem : Mem 32} :
    (CryptoMem.mk (.word b0 n0 w0) (.word b1 n1 w1) (.word b2 n2 w2)).Matches frame dmem ↔
      (CryptoMemV2.mk (.word b0 n0 w0) (.word b1 n1 w1) (.word b2 n2 w2)
        .empty .empty .empty).Matches frame dmem := by
  unfold CryptoMem.Matches CryptoMemV2.Matches CryptoMemV2.asSep
    CryptoRegion.Valid CryptoRegionV2.Valid CryptoRegion.asSep CryptoRegionV2.asSep
    CryptoRegion.toBytes CryptoRegionV2.toBytes CryptoRegion.base CryptoRegionV2.base
  simp only [Std.ExtHashMap.sep_emp, true_and]

/-! ## 7. RV32M 64-Bit Carry-Pair & Radix-`25.5` Polynomial Mod-`p25519` Lemma Kit -/

public theorem u32_mul_hi (a b : BitVec 32) :
    rvMulhu a b = (a.zeroExtend 64 * b.zeroExtend 64).extractLsb' 32 32 := rfl

/-- Bit-shift of limb `i ∈ Fin 10` in Curve25519's radix-`25.5` (`FieldElement2625`) layout. -/
@[expose] public def feShift : Fin 10 → Nat
  | ⟨0, _⟩ => 0   | ⟨1, _⟩ => 26  | ⟨2, _⟩ => 51  | ⟨3, _⟩ => 77  | ⟨4, _⟩ => 102
  | ⟨5, _⟩ => 128 | ⟨6, _⟩ => 153 | ⟨7, _⟩ => 179 | ⟨8, _⟩ => 204 | ⟨9, _⟩ => 230

private theorem pow2_255_mod_p25519 : 2 ^ 255 % p25519 = 19 % p25519 := by
  have h : (2 : Nat) ^ 255 = 19 + 1 * p25519 := beq_iff_eq.mp (by decide)
  rw [h, Nat.add_mul_mod_self_right]

private theorem feShift_formula (i : Fin 10) : feShift i = 25 * i.val + (i.val + 1) / 2 := by
  rcases i with ⟨k, hk⟩
  match k with | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 => dsimp only [feShift]

/-- **Pure Radix-`25.5` Polynomial Wrap-Around Identity (`<= std3`):** -/
public theorem fe2625_shift_mul (i j : Fin 10) :
    let s := i.val + j.val
    let idx : Fin 10 := ⟨s % 10, Nat.mod_lt s (by decide)⟩
    let odd2 : Nat := if i.val % 2 = 1 ∧ j.val % 2 = 1 then 2 else 1
    let wrap : Nat := if s < 10 then 1 else 19
    (2 ^ feShift i * 2 ^ feShift j) % p25519 = ((odd2 * wrap) * 2 ^ feShift idx) % p25519 := by
  intro s idx odd2 wrap
  have hi := feShift_formula i; have hj := feShift_formula j; have hidx := feShift_formula idx
  have hil := i.isLt; have hjl := j.isLt
  have hNoWrap : ∀ a b k, a + b = k → (2 ^ a * 2 ^ b) % p25519 = (1 * 1 * 2 ^ k) % p25519 := by
    intro a b k h; rw [← Nat.pow_add, h, Nat.mul_one, Nat.one_mul]
  have hOdd : ∀ a b k, a + b = 1 + k → (2 ^ a * 2 ^ b) % p25519 = (2 * 1 * 2 ^ k) % p25519 := by
    intro a b k h; rw [← Nat.pow_add, h, Nat.pow_add, Nat.pow_one, Nat.mul_one]
  have hWrap : ∀ a b k, a + b = 255 + k →
      (2 ^ a * 2 ^ b) % p25519 = (1 * 19 * 2 ^ k) % p25519 := by
    intro a b k h
    rw [← Nat.pow_add, h, Nat.pow_add, Nat.one_mul, Nat.mul_mod (2 ^ 255), pow2_255_mod_p25519,
        ← Nat.mul_mod]
  have hOddWrap : ∀ a b k, a + b = 1 + (255 + k) →
      (2 ^ a * 2 ^ b) % p25519 = (2 * 19 * 2 ^ k) % p25519 := by
    intro a b k h
    rw [← Nat.pow_add, h, Nat.pow_add, Nat.pow_one, Nat.pow_add, Nat.mul_assoc,
        Nat.mul_mod 2 (2 ^ 255 * 2 ^ k), Nat.mul_mod (2 ^ 255) (2 ^ k),
        pow2_255_mod_p25519, ← Nat.mul_mod 19 (2 ^ k), ← Nat.mul_mod 2 (19 * 2 ^ k),
        ← Nat.mul_assoc]
  by_cases hlt : s < 10 <;> by_cases ho : i.val % 2 = 1 ∧ j.val % 2 = 1
  · simp only [odd2, wrap, hlt, ho, ↓reduceIte]
    exact hOdd _ _ _ (by dsimp only [idx, s] at hidx ⊢; omega)
  · simp only [odd2, wrap, hlt, ho, ↓reduceIte]
    exact hNoWrap _ _ _ (by dsimp only [idx, s] at hidx ⊢; omega)
  · simp only [odd2, wrap, hlt, ho, ↓reduceIte]
    exact hOddWrap _ _ _ (by dsimp only [idx, s] at hidx ⊢; omega)
  · simp only [odd2, wrap, hlt, ho, ↓reduceIte]
    exact hWrap _ _ _ (by dsimp only [idx, s] at hidx ⊢; omega)

private theorem fe2625Val_p16LimbV2 : fe2625Val p16LimbV2 = 16 * p25519 :=
  beq_iff_eq.mp (by decide)

public theorem fe2625_neg_alg_v2 (a : Fin 10 → BitVec 32)
    (hBnd : ∀ i : Fin 10, (a i).toNat < 2 ^ 27) :
    let L : Fin 10 → BitVec 64 := fun i => (p16LimbV2 i - a i).zeroExtend 64
    (∀ i : Fin 10, (L i).toNat < 2 ^ 32) ∧
    fe2625Val64 L % p25519 = feNeg (fe2625Val a) := by
  intro L
  have hLe : ∀ i : Fin 10, (a i).toNat ≤ (p16LimbV2 i).toNat := fun ⟨k, hk⟩ => by
    have := hBnd ⟨k, hk⟩
    match k with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 =>
      dsimp only [p16LimbV2]; rw [BitVec.toNat_ofNat]; omega
  have hSub : ∀ i : Fin 10, (L i).toNat = (p16LimbV2 i).toNat - (a i).toNat := fun i => by
    dsimp only [L]; rw [zext64_toNat_v2, bv32_sub_toNat_of_le_v2 _ _ (hLe i)]
  refine ⟨fun i => by rw [hSub i]; have := (p16LimbV2 i).isLt; omega, ?_⟩
  have hAdd : fe2625Val64 L + fe2625Val a = 16 * p25519 := by
    rw [← fe2625Val_p16LimbV2]; unfold fe2625Val64 fe2625Val
    have hT : ∀ (x y s : Nat), y ≤ x → (x - y) * s + y * s = x * s := fun x y s hy => by
      rw [← Nat.add_mul, Nat.sub_add_cancel hy]
    rw [hSub ⟨0, by decide⟩, hSub ⟨1, by decide⟩, hSub ⟨2, by decide⟩, hSub ⟨3, by decide⟩,
        hSub ⟨4, by decide⟩, hSub ⟨5, by decide⟩, hSub ⟨6, by decide⟩, hSub ⟨7, by decide⟩,
        hSub ⟨8, by decide⟩, hSub ⟨9, by decide⟩, sum10_pair_v2,
        Nat.sub_add_cancel (hLe ⟨0, by decide⟩),
        hT _ _ (2 ^ 26) (hLe ⟨1, by decide⟩), hT _ _ (2 ^ 51) (hLe ⟨2, by decide⟩),
        hT _ _ (2 ^ 77) (hLe ⟨3, by decide⟩), hT _ _ (2 ^ 102) (hLe ⟨4, by decide⟩),
        hT _ _ (2 ^ 128) (hLe ⟨5, by decide⟩), hT _ _ (2 ^ 153) (hLe ⟨6, by decide⟩),
        hT _ _ (2 ^ 179) (hLe ⟨7, by decide⟩), hT _ _ (2 ^ 204) (hLe ⟨8, by decide⟩),
        hT _ _ (2 ^ 230) (hLe ⟨9, by decide⟩)]
  unfold feNeg feSub; rw [Nat.zero_add]
  exact nat_mod_neg16_eq p25519 (fe2625Val a) (fe2625Val64 L) p25519_pos hAdd

public theorem fe2625_sub_alg_v2 (a b : Fin 10 → BitVec 32)
    (hA : ∀ i : Fin 10, (a i).toNat < 2 ^ 27) (hB : ∀ i : Fin 10, (b i).toNat < 2 ^ 27) :
    let L : Fin 10 → BitVec 64 := fun i => (a i + p16LimbV2 i - b i).zeroExtend 64
    (∀ i : Fin 10, (L i).toNat < 2 ^ 32) ∧
    fe2625Val64 L % p25519 = feSub (fe2625Val a) (fe2625Val b) := by
  intro L
  have hLe : ∀ i : Fin 10, (b i).toNat ≤ (p16LimbV2 i).toNat := fun ⟨k, hk⟩ => by
    have := hB ⟨k, hk⟩
    match k with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 =>
      dsimp only [p16LimbV2]; rw [BitVec.toNat_ofNat]; omega
  have hNoOv : ∀ i : Fin 10, (a i).toNat + (p16LimbV2 i).toNat < 2 ^ 32 := fun ⟨k, hk⟩ => by
    have := hA ⟨k, hk⟩
    match k with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 =>
      dsimp only [p16LimbV2]; rw [BitVec.toNat_ofNat]; omega
  have hSub : ∀ i : Fin 10, (L i).toNat = (a i).toNat + (p16LimbV2 i).toNat - (b i).toNat :=
    fun i => by
      dsimp only [L]
      have hAdd : (a i + p16LimbV2 i).toNat = (a i).toNat + (p16LimbV2 i).toNat := by
        rw [BitVec.toNat_add, Nat.mod_eq_of_lt (hNoOv i)]
      rw [zext64_toNat_v2, bv32_sub_toNat_of_le_v2 _ _ (by rw [hAdd]; have := hLe i; omega), hAdd]
  refine ⟨fun i => by rw [hSub i]; have := hNoOv i; omega, ?_⟩
  have hAdd : fe2625Val64 L + fe2625Val b = fe2625Val a + 16 * p25519 := by
    rw [← fe2625Val_p16LimbV2]; unfold fe2625Val64 fe2625Val
    have hT : ∀ (x y z s : Nat), z ≤ y → (x + y - z) * s + z * s = x * s + y * s :=
      fun x y z s hz => by rw [← Nat.add_mul, Nat.sub_add_cancel (by omega), Nat.add_mul]
    rw [hSub ⟨0, by decide⟩, hSub ⟨1, by decide⟩, hSub ⟨2, by decide⟩, hSub ⟨3, by decide⟩,
        hSub ⟨4, by decide⟩, hSub ⟨5, by decide⟩, hSub ⟨6, by decide⟩, hSub ⟨7, by decide⟩,
        hSub ⟨8, by decide⟩, hSub ⟨9, by decide⟩, sum10_pair_v2,
        Nat.sub_add_cancel (by have := hLe ⟨0, by decide⟩; omega : (b ⟨0, by decide⟩).toNat ≤ _),
        hT _ _ _ (2 ^ 26) (hLe ⟨1, by decide⟩), hT _ _ _ (2 ^ 51) (hLe ⟨2, by decide⟩),
        hT _ _ _ (2 ^ 77) (hLe ⟨3, by decide⟩), hT _ _ _ (2 ^ 102) (hLe ⟨4, by decide⟩),
        hT _ _ _ (2 ^ 128) (hLe ⟨5, by decide⟩), hT _ _ _ (2 ^ 153) (hLe ⟨6, by decide⟩),
        hT _ _ _ (2 ^ 179) (hLe ⟨7, by decide⟩), hT _ _ _ (2 ^ 204) (hLe ⟨8, by decide⟩),
        hT _ _ _ (2 ^ 230) (hLe ⟨9, by decide⟩), ← sum10_pair_v2]
  unfold feSub
  exact nat_mod_sub16_eq p25519 (fe2625Val a) (fe2625Val b) (fe2625Val64 L) p25519_pos hAdd

/-! ## Axiom Audit (`<= std3`: strictly `propext`, `Classical.choice`, `Quot.sound`) -/

/-- info: 'LeanQbe.T.Examples.Quartz.Bao1x.Verify.Boot0.cryptoSymTraceV2_sound' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms cryptoSymTraceV2_sound
/-- info: 'LeanQbe.T.Examples.Quartz.Bao1x.Verify.Boot0.cryptoSymRunV2_sound' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms cryptoSymRunV2_sound
/-- info: 'LeanQbe.T.Examples.Quartz.Bao1x.Verify.Boot0.boot0Step_bltu' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms boot0Step_bltu
/-- info: 'LeanQbe.T.Examples.Quartz.Bao1x.Verify.Boot0.fe2625_shift_mul' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms fe2625_shift_mul

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.Boot0
